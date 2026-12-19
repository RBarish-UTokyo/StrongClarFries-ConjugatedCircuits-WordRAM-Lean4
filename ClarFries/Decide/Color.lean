module

public import ClarFries.Decide.Common

/-!
# 2-colouring on the random-access machine

A structured program `color` for the machine of `WordRAM` that reads a graph in the compressed
form of `ClarFries/Decide/Words.lean` (`n` vertices, `m` slots, flags, offsets, targets and
weights; every slot is an edge, the adjacency is symmetric) and, if the graph has a 2-colouring,
prints the same list of words with the flag of every vertex replaced by `col v + 2`, for a proper
colouring `col` of the vertices by `1` and `2`, in `O(n + m)` steps (`color_runsWithin`).

For each vertex `v` in turn, if `v` has no colour yet, the program gives it colour `1`, pushes it
and runs a depth-first search from it: it pops a vertex `u` and gives colour `3 - col u` to the
uncoloured targets of the slots of `u`, pushing them. Then it prints `n`, `m`, the flags
`col v + 2` and the rest of the input. Registers and memory are as in
`ClarFries/Decide/Common.lean`: `nmem g` (`g < n`) is the colour of `g` (`0` for none),
`nmem (n + k)` the `k`-th entry of the stack, `r11` the stack pointer, `r13` the colour given by the
current scan.
-/

@[expose] public section

namespace ClarFries

namespace Color

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs Finset Code

/-! ### The problem -/

/-- Adjacency: a slot of `u` points to `v`. -/
def Adj (d : List ℕ) (u v : ℕ) : Prop :=
  u < nv d ∧ ∃ i, off d u ≤ i ∧ i < off d (u + 1) ∧ tgt d i = v

/-- Well-formed inputs: consecutive slot ranges from `0` to `m`, slots pointing to vertices,
symmetric adjacency, the list of length `3 + 2n + 2m`, `W` bounding the words and the input
positions. -/
structure CEnc (d : List ℕ) (W : ℕ) : Prop where
  word_le : ∀ i, word d i ≤ W
  size : 4 + 2 * nv d + 2 * ns d ≤ W
  len : d.length = 3 + 2 * nv d + 2 * ns d
  off_zero : off d 0 = 0
  off_last : off d (nv d) = ns d
  off_mono : ∀ v < nv d, off d v ≤ off d (v + 1)
  tgt_lt : ∀ i < ns d, tgt d i < nv d
  symm : ∀ u v, Adj d u v → Adj d v u

/-- A 2-colouring `c0` (by parity). -/
def Bip (d : List ℕ) (c0 : ℕ → ℕ) : Prop := ∀ u v, Adj d u v → (c0 u + c0 v) % 2 = 1

/-- Word `i` of the output for the colours `col`: the flags replaced by `col v + 2`. -/
def outW (d : List ℕ) (col : ℕ → ℕ) (i : ℕ) : ℕ :=
  if 2 ≤ i ∧ i < 2 + nv d then col (i - 2) + 2 else word d i

/-- The output for the colours `col`. -/
def colOut (d : List ℕ) (col : ℕ → ℕ) : List ℕ :=
  (List.range (3 + 2 * nv d + 2 * ns d)).map (outW d col)

/-! ### The program -/

/-- Pop a vertex `u` into `r12`, set `r13 = 3 - col u`, read the range of its slots. -/
def popC : Stmt := block [.subN 11 11 1, .addN 10 2 11, .loadN 12 10, .loadN 9 12,
  .addN 13 14 1, .subN 13 13 9, .addN 10 12 3, .readIn 6 10, .addN 10 10 1, .readIn 7 10]

/-- One slot: colour its target with `r13` and push it if it has no colour yet. -/
def slotC : Stmt :=
  .seq readSlot (.seq (.instr (.loadN 9 8)) (.seq (.ifLtN 0 9 .skip
    (.seq (.instr (.storeN 8 13)) (push 8))) (.instr (.addN 6 6 1))))

/-- The depth-first search. -/
def dfs : Stmt := .whileLtN 0 11 (.seq popC (.whileLtN 6 7 slotC))

/-- One vertex: if it has no colour, colour it `1`, push it and search from it. -/
def vertO : Stmt :=
  .seq (.instr (.loadN 9 5)) (.seq (.ifLtN 0 9 .skip (.seq (.instr (.storeN 5 1))
    (.seq (push 5) dfs))) (.instr (.addN 5 5 1)))

/-- Print the flag `col v + 2` of the vertex `r5`. -/
def flagO : Stmt := block [.loadN 9 5, .addN 9 9 14, .outN 9, .addN 5 5 1]

/-- Print the input word `r5`. -/
def copyO : Stmt := block [.readIn 9 5, .outN 9, .addN 5 5 1]

/-- **2-colouring.** -/
def color : Stmt :=
  .seq init <| .seq (.whileLtN 5 2 vertO) <|
    .seq (block [.outN 2, .outN 16, .copyN 5 0]) <| .seq (.whileLtN 5 2 flagO) <|
    .seq (block [.copyN 5 3, .addN 15 4 16, .addN 15 15 16]) (.whileLtN 5 15 copyO)

/-! ### Loops with a ghost and a potential -/

/-- Loop rule with a ghost and a potential, keeping the final potential. -/
theorem whileLtN_ghost' {P : Input} {W : ℕ} {α : Type} {a b : ℕ} {body : Stmt}
    (I : α → Config → Prop) (Φ : α → Config → ℕ) (hI : ∀ x c, I x c → WordsBounded W c)
    (hbody : ∀ x c, I x c → c.nreg a < c.nreg b →
      ∃ x' c' k, Exec P W body c c' k ∧ I x' c' ∧ Φ x' c' + k + 2 ≤ Φ x c)
    {x : α} {c : Config} (hc : I x c) :
    ∃ x' c' k, Exec P W (.whileLtN a b body) c c' k ∧ I x' c' ∧ ¬ c'.nreg a < c'.nreg b ∧
      Φ x' c' + k ≤ Φ x c + 2 := by
  induction hn : Φ x c using Nat.strong_induction_on generalizing x c with
  | _ n ih =>
    by_cases ht : c.nreg a < c.nreg b
    · obtain ⟨x₁, c₁, k₁, hb, hI₁, hΦ⟩ := hbody x c hc ht
      obtain ⟨x', c', k₂, hl, hI', ht', hk₂⟩ := ih (Φ x₁ c₁) (by omega) hI₁ rfl
      exact ⟨x', c', k₁ + 2 + k₂, .whileLtN_true ht hb hl, hI', ht', by omega⟩
    · exact ⟨x, c, 2, .whileLtN_false ht (hI x c hc), hc, ht, by omega⟩

section blocks
variable {d : List ℕ} {W : ℕ} {c0 : ℕ → ℕ}

/-! ### Reachability -/

/-- Reachability along slots. -/
def Reach (d : List ℕ) : ℕ → ℕ → Prop := Relation.ReflTransGen (Adj d)

theorem reach_symm (he : CEnc d W) {x y : ℕ} (h : Reach d x y) : Reach d y x := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (he.symm _ _ hbc) ih

theorem Adj.lt_right (he : CEnc d W) {u v : ℕ} (h : Adj d u v) : v < nv d := by
  obtain ⟨hu, i, h1, h2, rfl⟩ := h
  have := off_le_off_of_mono he.off_mono (u := u + 1) (v := nv d) hu le_rfl
  rw [he.off_last] at this
  exact he.tgt_lt i (by omega)

theorem reach_lt (he : CEnc d W) {x y : ℕ} (hx : x < nv d) (h : Reach d x y) : y < nv d := by
  induction h with
  | refl => exact hx
  | tail _ hbc _ => exact hbc.lt_right he

/-- The colours agree with `c0` up to a constant on each connected set of coloured vertices. -/
def ColOk (d : List ℕ) (c0 : ℕ → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ x y, x < nv d → mem x ≠ 0 → mem y ≠ 0 → Reach d x y →
    (mem x + c0 x) % 2 = (mem y + c0 y) % 2

/-! ### The invariants -/

/-- The state at the head of the outer loop, with `Dn` the set of coloured vertices. -/
structure IO (d : List ℕ) (W : ℕ) (c0 : ℕ → ℕ) (Dn : Finset ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  consts : Consts d c
  v_le : c.nreg 5 ≤ nv d
  sp : c.nreg 11 = 0
  low : ∀ g < c.nreg 5, c.nmem g ≠ 0
  m2 : ∀ g < nv d, c.nmem g ≤ 2
  vis : ∀ g < nv d, c.nmem g ≠ 0 → g ∈ Dn
  done_sub : ∀ u ∈ Dn, u < nv d ∧ c.nmem u ≠ 0
  closed : ∀ u ∈ Dn, ∀ w, Adj d u w → c.nmem w ≠ 0
  col : ColOk d c0 c.nmem
  out : c.output = []

/-- The state during the search from `v`, with `Dn` the set of vertices whose slots have been
scanned. -/
structure IB (d : List ℕ) (W : ℕ) (c0 : ℕ → ℕ) (v : ℕ) (Dn : Finset ℕ) (c : Config) :
    Prop where
  wb : WordsBounded W c
  consts : Consts d c
  r5 : c.nreg 5 = v
  v_lt : v < nv d
  low : ∀ g ≤ v, c.nmem g ≠ 0
  m2 : ∀ g < nv d, c.nmem g ≤ 2
  done_sub : ∀ u ∈ Dn, u < nv d ∧ c.nmem u ≠ 0
  stk_mem : ∀ k < c.nreg 11, stk d c k < nv d ∧ c.nmem (stk d c k) ≠ 0 ∧ stk d c k ∉ Dn
  stk_inj : ∀ k < c.nreg 11, ∀ l < c.nreg 11, stk d c k = stk d c l → k = l
  cover : ∀ g < nv d, c.nmem g ≠ 0 → g ∉ Dn → ∃ k < c.nreg 11, stk d c k = g
  closed : ∀ u ∈ Dn, ∀ w, Adj d u w → c.nmem w ≠ 0
  col : ColOk d c0 c.nmem
  out : c.output = []

/-- The state while scanning the slots of the popped vertex `f`. -/
structure JB (d : List ℕ) (W : ℕ) (c0 : ℕ → ℕ) (v : ℕ) (Dn : Finset ℕ) (f : ℕ) (c : Config) :
    Prop where
  wb : WordsBounded W c
  consts : Consts d c
  r5 : c.nreg 5 = v
  v_lt : v < nv d
  low : ∀ g ≤ v, c.nmem g ≠ 0
  m2 : ∀ g < nv d, c.nmem g ≤ 2
  f_lt : f < nv d
  f_notMem : f ∉ Dn
  f_mark : c.nmem f ≠ 0
  r13 : c.nreg 13 = 3 - c.nmem f
  r7 : c.nreg 7 = off d (f + 1)
  r6_ge : off d f ≤ c.nreg 6
  r6_le : c.nreg 6 ≤ c.nreg 7
  done_sub : ∀ u ∈ Dn, u < nv d ∧ c.nmem u ≠ 0
  stk_mem : ∀ k < c.nreg 11, stk d c k < nv d ∧ c.nmem (stk d c k) ≠ 0 ∧ stk d c k ∉ insert f Dn
  stk_inj : ∀ k < c.nreg 11, ∀ l < c.nreg 11, stk d c k = stk d c l → k = l
  cover : ∀ g < nv d, c.nmem g ≠ 0 → g ∉ insert f Dn → ∃ k < c.nreg 11, stk d c k = g
  closed : ∀ u ∈ Dn, ∀ w, Adj d u w → c.nmem w ≠ 0
  closed_f : ∀ i, off d f ≤ i → i < c.nreg 6 → c.nmem (tgt d i) ≠ 0
  col : ColOk d c0 c.nmem
  out : c.output = []

theorem JB.toIB {v : ℕ} {Dn : Finset ℕ} {f : ℕ} {c : Config} (hJ : JB d W c0 v Dn f c)
    (hend : ¬ c.nreg 6 < c.nreg 7) : IB d W c0 v (insert f Dn) c := by
  have h67 : c.nreg 6 = c.nreg 7 := le_antisymm hJ.r6_le (not_lt.1 hend)
  refine ⟨hJ.wb, hJ.consts, hJ.r5, hJ.v_lt, hJ.low, hJ.m2, fun u hu => ?_, hJ.stk_mem,
    hJ.stk_inj, hJ.cover, fun u hu w huw => ?_, hJ.col, hJ.out⟩
  · rcases mem_insert.1 hu with rfl | hu
    · exact ⟨hJ.f_lt, hJ.f_mark⟩
    · exact hJ.done_sub u hu
  · rcases mem_insert.1 hu with rfl | hu
    · obtain ⟨-, i, h1, h2, rfl⟩ := huw
      exact hJ.closed_f i h1 (by rw [h67, hJ.r7]; exact h2)
    · exact hJ.closed u hu w huw

/-- A slot whose target is already coloured. -/
theorem JB.next_skip {v : ℕ} {Dn : Finset ℕ} {f : ℕ} {c c' : Config} (hJ : JB d W c0 v Dn f c)
    (hi : c.nreg 6 < c.nreg 7) (hcase : c.nmem (tgt d (c.nreg 6)) ≠ 0)
    (hwb : WordsBounded W c') (hC : KeepsConsts c c') (h5 : c'.nreg 5 = c.nreg 5)
    (h6 : c'.nreg 6 = c.nreg 6 + 1) (h7 : c'.nreg 7 = c.nreg 7) (h11 : c'.nreg 11 = c.nreg 11)
    (h13 : c'.nreg 13 = c.nreg 13) (hout : c'.output = c.output) (hmem : c'.nmem = c.nmem) :
    JB d W c0 v Dn f c' := by
  have hs : stk d c' = stk d c := by funext k; simp [stk, hmem]
  refine ⟨hwb, consts_of_frame hJ.consts hC, h5.trans hJ.r5, hJ.v_lt,
    fun g hg => hmem ▸ hJ.low g hg, fun g hg => hmem ▸ hJ.m2 g hg, hJ.f_lt, hJ.f_notMem,
    hmem ▸ hJ.f_mark, by rw [h13, hmem]; exact hJ.r13, h7.trans hJ.r7,
    by have := hJ.r6_ge; omega, by omega, fun u hu => hmem ▸ hJ.done_sub u hu,
    fun k hk => ?_, fun k hk l hl => ?_, fun g hg h1 h2 => ?_,
    fun u hu w huw => hmem ▸ hJ.closed u hu w huw, fun i h1 h2 => ?_, hmem ▸ hJ.col,
    hout.trans hJ.out⟩
  · rw [h11] at hk; rw [hs, hmem]; exact hJ.stk_mem k hk
  · rw [h11] at hk hl; rw [hs]; exact hJ.stk_inj k hk l hl
  · obtain ⟨k, hk, he⟩ := hJ.cover g hg (hmem ▸ h1) h2; exact ⟨k, h11 ▸ hk, hs ▸ he⟩
  · rw [hmem]; rw [h6] at h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
    · exact hJ.closed_f i h1 h2
    · exact hcase

/-- A slot whose target `g` has no colour: `g` is coloured `3 - col f` and pushed. -/
theorem JB.next_mark (he : CEnc d W) (hb : Bip d c0) {v : ℕ} {Dn : Finset ℕ} {f : ℕ}
    {c c' : Config} (hJ : JB d W c0 v Dn f c) (hi : c.nreg 6 < c.nreg 7)
    (h0 : c.nmem (tgt d (c.nreg 6)) = 0)
    (hwb : WordsBounded W c') (hC : KeepsConsts c c') (h5 : c'.nreg 5 = c.nreg 5)
    (h6 : c'.nreg 6 = c.nreg 6 + 1) (h7 : c'.nreg 7 = c.nreg 7)
    (h11 : c'.nreg 11 = c.nreg 11 + 1) (h13 : c'.nreg 13 = c.nreg 13)
    (hout : c'.output = c.output)
    (hmem : c'.nmem = upd (upd c.nmem (tgt d (c.nreg 6)) (c.nreg 13)) (nv d + c.nreg 11)
      (tgt d (c.nreg 6))) : JB d W c0 v Dn f c' := by
  have hm : c.nreg 6 < ns d := by
    have := off_le_off_of_mono he.off_mono (u := f + 1) (v := nv d) hJ.f_lt le_rfl
    rw [he.off_last, ← hJ.r7] at this; omega
  have hgn : tgt d (c.nreg 6) < nv d := he.tgt_lt _ hm
  have harc : Adj d f (tgt d (c.nreg 6)) := ⟨hJ.f_lt, c.nreg 6, hJ.r6_ge, hJ.r7 ▸ hi, rfl⟩
  have hf12 : c.nmem f = 1 ∨ c.nmem f = 2 := by
    have := hJ.m2 f hJ.f_lt; have := hJ.f_mark; omega
  have h13v : c.nreg 13 = 3 - c.nmem f := hJ.r13
  generalize hg : tgt d (c.nreg 6) = g at h0 hmem hgn harc
  have hne : ∀ k < c.nreg 11, stk d c k ≠ g := fun k hk h => by
    have := (hJ.stk_mem k hk).2.1; rw [h] at this; omega
  have hlow : ∀ x < nv d, c'.nmem x = if x = g then c.nreg 13 else c.nmem x := fun x hx => by
    rw [hmem, upd_other _ _ _ (by omega), upd_apply]
  have hs : ∀ k, stk d c' k = if k = c.nreg 11 then g else stk d c k := by
    intro k; simp only [stk, hmem, upd_apply]
    by_cases hk : k = c.nreg 11
    · simp [hk]
    · simp only [hk, ↓reduceIte, show nv d + k ≠ nv d + c.nreg 11 by omega,
        show nv d + k ≠ g by omega]
  have hgf : g ≠ f := fun h => by have := hJ.f_mark; rw [← h] at this; omega
  have hgD : g ∉ Dn := fun h => by have := (hJ.done_sub g h).2; omega
  have hmono : ∀ x < nv d, c.nmem x ≠ 0 → c'.nmem x = c.nmem x := fun x hx h1 => by
    rw [hlow x hx]; split_ifs with h
    · subst h; omega
    · rfl
  have hmono' : ∀ x < nv d, c.nmem x ≠ 0 → c'.nmem x ≠ 0 := fun x hx h1 => by
    rw [hmono x hx h1]; exact h1
  have hfm : c'.nmem f = c.nmem f := hmono f hJ.f_lt hJ.f_mark
  -- the new colour against an old coloured vertex `x` reaching `g`
  have hcolg : ∀ x, x < nv d → c.nmem x ≠ 0 → Reach d x g →
      (c.nmem x + c0 x) % 2 = (c.nreg 13 + c0 g) % 2 := by
    intro x hx hx0 hr
    have hxf : Reach d x f := hr.trans (reach_symm he (Relation.ReflTransGen.single harc))
    have h1 := hJ.col x f hx hx0 hJ.f_mark hxf
    have h2 := hb f g harc
    rw [h13v]; omega
  refine ⟨hwb, consts_of_frame hJ.consts hC, h5.trans hJ.r5, hJ.v_lt,
    fun x hx => hmono' x (by have := hJ.v_lt; omega) (hJ.low x hx), fun x hx => ?_,
    hJ.f_lt, hJ.f_notMem, hmono' f hJ.f_lt hJ.f_mark, by rw [h13, hfm]; exact hJ.r13,
    h7.trans hJ.r7, by have := hJ.r6_ge; omega, by omega,
    fun u hu => ⟨(hJ.done_sub u hu).1, hmono' u (hJ.done_sub u hu).1 (hJ.done_sub u hu).2⟩,
    fun k hk => ?_, fun k hk l hl => ?_, fun x hx h1 h2 => ?_,
    fun u hu w huw => ?_, fun i h1 h2 => ?_, ?_, hout.trans hJ.out⟩
  · rw [hlow x hx]; split_ifs
    · omega
    · exact hJ.m2 x hx
  · rw [h11] at hk; rw [hs]
    split_ifs with h
    · refine ⟨hgn, by rw [hlow g hgn]; simp; omega, ?_⟩
      simp only [mem_insert, not_or]; exact ⟨hgf, hgD⟩
    · have := hJ.stk_mem k (by omega)
      exact ⟨this.1, hmono' _ this.1 this.2.1, this.2.2⟩
  · rw [h11] at hk hl; rw [hs, hs]
    split_ifs with h1 h2 h2
    · omega
    · intro h; exact absurd h.symm (hne l (by omega))
    · intro h; exact absurd h (hne k (by omega))
    · exact hJ.stk_inj k (by omega) l (by omega)
  · rw [hlow x hx] at h1
    by_cases hxg : x = g
    · exact ⟨c.nreg 11, by omega, by rw [hs]; simp [hxg]⟩
    · simp only [hxg, ↓reduceIte] at h1
      obtain ⟨k, hk, he⟩ := hJ.cover x hx h1 h2
      exact ⟨k, by omega, by rw [hs]; simp only [show k ≠ c.nreg 11 by omega, ↓reduceIte, he]⟩
  · exact hmono' w (huw.lt_right he) (hJ.closed u hu w huw)
  · rw [h6] at h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
    · have hin : tgt d i < nv d :=
        Adj.lt_right he ⟨hJ.f_lt, i, h1, by rw [← hJ.r7]; omega, rfl⟩
      exact hmono' _ hin (hJ.closed_f i h1 h2)
    · rw [hg, hlow g hgn]; simp; omega
  · intro x y hx hx0 hy0 hr
    have hy := reach_lt he hx hr
    rw [hlow x hx] at hx0 ⊢
    rw [hlow y hy] at hy0 ⊢
    by_cases hxg : x = g <;> by_cases hyg : y = g
    · subst hxg; subst hyg; rfl
    · subst hxg
      simp only [↓reduceIte, hyg] at hy0 ⊢
      exact (hcolg y hy hy0 (reach_symm he hr)).symm
    · subst hyg
      simp only [↓reduceIte, hxg] at hx0 ⊢
      exact hcolg x hx hx0 hr
    · simp only [hxg, hyg, ↓reduceIte] at hx0 hy0 ⊢
      exact hJ.col x y hx hx0 hy0 hr

theorem JB.sp_le {v : ℕ} {Dn : Finset ℕ} {f : ℕ} {c : Config} (hJ : JB d W c0 v Dn f c) :
    c.nreg 11 ≤ nv d := by
  have := sp_le_card (S := range (nv d)) (fun k hk => mem_range.2 (hJ.stk_mem k hk).1)
    hJ.stk_inj
  simpa using this

theorem slotC_exec (he : CEnc d W) (hb : Bip d c0) {v : ℕ} {Dn : Finset ℕ} {f : ℕ}
    (c : Config) (hJ : JB d W c0 v Dn f c) (hi : c.nreg 6 < c.nreg 7) :
    ∃ c' k, Exec (inp d) W slotC c c' k ∧ JB d W c0 v Dn f c' ∧
      (c'.nreg 7 - c'.nreg 6) * 16 + k + 2 ≤ (c.nreg 7 - c.nreg 6) * 16 := by
  have hs := he.size
  have hc := hJ.wb
  have hC := hJ.consts
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hJ.consts
  have hm : c.nreg 6 < ns d := by
    have := off_le_off_of_mono he.off_mono (u := f + 1) (v := nv d) hJ.f_lt le_rfl
    rw [he.off_last] at this; have := hJ.r7; omega
  have hsp := hJ.sp_le
  have e₁ := readSlot_exec' he.word_le he.size c hc hC hm
  have hw₁ := e₁.wb_right
  unfold slotC
  refine spec_seq ⟨_, 5, e₁, ?_⟩
  unfold afterRead at hw₁ ⊢
  refine spec_seq ⟨_, 1, Exec.loadN hw₁ 9 8, ?_⟩
  have hw₂ := (Exec.loadN (P := inp d) hw₁ 9 8).wb_right
  config_simp at hw₂
  config_simp
  refine spec_seq ?_
  have hK : ∀ c' : Config, (∀ r, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 14 ∨ r = 16 →
      c'.nreg r = c.nreg r) → KeepsConsts c c' := fun _ h => h
  by_cases hz : c.nmem (tgt d (c.nreg 6)) = 0
  · refine spec_ifLtN_false (by config_simp; omega) ?_
    refine spec_seq ?_
    have e3 := Exec.storeN (P := inp d) (W := W) hw₂ 8 13
    have hw3 := e3.wb_right
    refine ⟨_, 1, e3, ?_⟩
    unfold push
    exec_block
    · config_simp; omega
    · config_simp; omega
    refine spec_instr (Exec.addN ‹_› _ _ _ (by config_simp; omega)) fun hw => ?_
    refine ⟨hJ.next_mark he hb hi hz hw (hK _ fun r hr => ?_) ?_ ?_ ?_ ?_ ?_ rfl ?_, ?_⟩
    · config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals config_simp
    · rw [h1]
    · rw [h1]
    · rw [h2]
    · omega
  · refine spec_ifLtN_true (by config_simp; omega) ?_
    refine spec_skip hw₂ ?_
    refine spec_instr (Exec.addN hw₂ _ _ _ (by config_simp; omega)) fun hw => ?_
    refine ⟨hJ.next_skip hi hz hw (hK _ fun r hr => ?_) ?_ ?_ ?_ ?_ ?_ rfl rfl, ?_⟩
    · config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals config_simp
    · rw [h1]
    · omega

theorem IB.sp_le {v : ℕ} {Dn : Finset ℕ} {c : Config} (hI : IB d W c0 v Dn c) :
    c.nreg 11 ≤ nv d := by
  have := sp_le_card (S := range (nv d)) (fun k hk => mem_range.2 (hI.stk_mem k hk).1)
    hI.stk_inj
  simpa using this

/-- Popping the top `f` of the stack. -/
theorem IB.toJB {v : ℕ} {Dn : Finset ℕ} {c c' : Config} (hI : IB d W c0 v Dn c)
    (hsp : 0 < c.nreg 11) (hwb : WordsBounded W c') (hC : KeepsConsts c c')
    (h5 : c'.nreg 5 = c.nreg 5) (h11 : c'.nreg 11 = c.nreg 11 - 1)
    (h13 : c'.nreg 13 = 3 - c.nmem (stk d c (c.nreg 11 - 1)))
    (h6 : c'.nreg 6 = off d (stk d c (c.nreg 11 - 1)))
    (h7 : c'.nreg 7 = off d (stk d c (c.nreg 11 - 1) + 1))
    (hout : c'.output = c.output) (hmem : c'.nmem = c.nmem) (he : CEnc d W) :
    JB d W c0 v Dn (stk d c (c.nreg 11 - 1)) c' := by
  set f := stk d c (c.nreg 11 - 1) with hf
  have hfm := hI.stk_mem _ (show c.nreg 11 - 1 < c.nreg 11 by omega)
  have hs : stk d c' = stk d c := by funext k; simp [stk, hmem]
  have hne : ∀ k < c.nreg 11 - 1, stk d c k ≠ f := fun k hk h =>
    absurd (hI.stk_inj k (by omega) _ (by omega) h) (by omega)
  refine ⟨hwb, consts_of_frame hI.consts hC, h5.trans hI.r5, hI.v_lt,
    fun g hg => hmem ▸ hI.low g hg, fun g hg => hmem ▸ hI.m2 g hg, hfm.1, hfm.2.2,
    hmem ▸ hfm.2.1, by rw [h13, hmem], h7, h6.ge, by rw [h6, h7]; exact he.off_mono _ hfm.1,
    fun u hu => hmem ▸ hI.done_sub u hu, fun k hk => ?_, fun k hk l hl => ?_,
    fun g hg h1 h2 => ?_, fun u hu w huw => hmem ▸ hI.closed u hu w huw,
    fun i h1 h2 => by omega, hmem ▸ hI.col, hout.trans hI.out⟩
  · rw [h11] at hk; rw [hs, hmem]
    have := hI.stk_mem k (by omega)
    refine ⟨this.1, this.2.1, ?_⟩
    simp only [mem_insert, not_or]; exact ⟨hne k hk, this.2.2⟩
  · rw [h11] at hk hl; rw [hs]; exact hI.stk_inj k (by omega) l (by omega)
  · simp only [mem_insert, not_or] at h2
    obtain ⟨k, hk, he⟩ := hI.cover g hg (hmem ▸ h1) h2.2
    refine ⟨k, ?_, hs ▸ he⟩
    rw [h11]
    by_contra hk'
    have : k = c.nreg 11 - 1 := by omega
    rw [this] at he
    exact h2.1 he.symm

theorem popC_exec (he : CEnc d W) {v : ℕ} {Dn : Finset ℕ} (c : Config) (hI : IB d W c0 v Dn c)
    (hsp : 0 < c.nreg 11) :
    ∃ c' k, Exec (inp d) W popC c c' k ∧ JB d W c0 v Dn (stk d c (c.nreg 11 - 1)) c' ∧
      k = 10 := by
  have hs := he.size
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI.consts
  have hspn := hI.sp_le
  have hfn := (hI.stk_mem _ (show c.nreg 11 - 1 < c.nreg 11 by omega)).1
  have hst : c.nmem (c.nreg 2 + (c.nreg 11 - c.nreg 1)) = stk d c (c.nreg 11 - 1) := by
    rw [h1, h2]; rfl
  unfold popC
  exec_block
  · config_simp; omega
  · config_simp; omega
  · config_simp; rw [hst]; omega
  · exact he.word_le _
  · config_simp; rw [hst]; omega
  · exact he.word_le _
  refine ⟨hI.toJB hsp ‹_› (fun r hr => ?_) ?_ ?_ ?_ ?_ ?_ rfl rfl he, rfl⟩
  · config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  all_goals config_simp
  · rw [h1]
  · rw [hst, h14, h1]
  · rw [hst]; simp only [inp, off, word, h3]; congr 1; omega
  · rw [hst]; simp only [inp, off, word, h3, h1]; congr 1; omega

/-- The potential of the search. -/
def ΦB (d : List ℕ) (Dn : Finset ℕ) : ℕ :=
  14 * (range (nv d) \ Dn).card + 16 * ∑ u ∈ range (nv d) \ Dn, nslots d u

theorem ΦB_insert {Dn : Finset ℕ} {f : ℕ} (hf : f ∈ range (nv d) \ Dn) :
    ΦB d Dn = ΦB d (insert f Dn) + 14 + 16 * nslots d f := by
  unfold ΦB
  rw [sdiff_insert_eq hf, sum_insert (by simp), card_insert_of_notMem (by simp)]
  ring

theorem ΦB_le (he : CEnc d W) (Dn : Finset ℕ) : ΦB d Dn ≤ 14 * nv d + 16 * ns d := by
  unfold ΦB
  have h1 : (range (nv d) \ Dn).card ≤ nv d := (card_le_card sdiff_subset).trans (by simp)
  have h2 : ∑ u ∈ range (nv d) \ Dn, nslots d u ≤ ns d := by
    refine (sum_le_sum_of_subset sdiff_subset).trans ?_
    have : ∀ k ≤ nv d, ∑ u ∈ range k, nslots d u = off d k - off d 0 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, ih (by omega), nslots]
        have := he.off_mono k (by omega)
        have := off_le_off_of_mono he.off_mono (Nat.zero_le k) (by omega : k ≤ nv d)
        omega
    rw [this _ le_rfl, he.off_last]; omega
  omega

/-- One round of the search. -/
theorem roundB_exec (he : CEnc d W) (hb : Bip d c0) {v : ℕ} {Dn : Finset ℕ} (c : Config)
    (hI : IB d W c0 v Dn c) (hsp : c.nreg 0 < c.nreg 11) :
    ∃ Dn' c' k, Exec (inp d) W (.seq popC (.whileLtN 6 7 slotC)) c c' k ∧
      IB d W c0 v Dn' c' ∧ ΦB d Dn' + k + 2 ≤ ΦB d Dn := by
  rw [hI.consts.1] at hsp
  obtain ⟨c₁, k₁, e₁, hJ, rfl⟩ := popC_exec he c hI hsp
  obtain ⟨c', k₂, e₂, hJ', hend, hk₂⟩ := Exec.whileLtN_potential (a := 6) (b := 7)
    (JB d W c0 v Dn (stk d c (c.nreg 11 - 1))) (fun c => (c.nreg 7 - c.nreg 6) * 16)
    (fun c h => h.wb) (fun c hc hlt => slotC_exec he hb c hc hlt) hJ
  have hf : stk d c (c.nreg 11 - 1) ∈ range (nv d) \ Dn :=
    mem_sdiff.2 ⟨mem_range.2 hJ.f_lt, hJ.f_notMem⟩
  refine ⟨_, c', 10 + k₂, .seq e₁ e₂, hJ'.toIB hend, ?_⟩
  rw [ΦB_insert hf]
  have : c₁.nreg 7 - c₁.nreg 6 ≤ nslots d (stk d c (c.nreg 11 - 1)) := by
    have := hJ.r6_ge; rw [hJ.r7] at *; unfold nslots; omega
  omega

/-- **The search.** -/
theorem dfs_exec (he : CEnc d W) (hb : Bip d c0) {v : ℕ} {Dn : Finset ℕ} (c : Config)
    (hI : IB d W c0 v Dn c) :
    ∃ Dn' c' k, Exec (inp d) W dfs c c' k ∧ IB d W c0 v Dn' c' ∧ c'.nreg 11 = 0 ∧
      ΦB d Dn' + k ≤ ΦB d Dn + 2 := by
  obtain ⟨Dn', c', k, e, hI', hn, hk⟩ := whileLtN_ghost' (a := 0) (b := 11) (IB d W c0 v)
    (fun Dn _ => ΦB d Dn) (fun _ _ h => h.wb) (fun Dn c hc hlt => roundB_exec he hb c hc hlt) hI
  refine ⟨Dn', c', k, e, hI', ?_, hk⟩
  rw [hI'.consts.1] at hn; omega

/-! ### The outer loop -/

/-- In the outer loop the coloured vertices reach only coloured vertices. -/
theorem IO.reach_vis (he : CEnc d W) {Dn : Finset ℕ} {c : Config} (hI : IO d W c0 Dn c)
    {x y : ℕ} (hx : x < nv d) (hx0 : c.nmem x ≠ 0) (h : Reach d x y) : c.nmem y ≠ 0 := by
  induction h with
  | refl => exact hx0
  | tail hab hbc ih =>
    exact hI.closed _ (hI.vis _ (reach_lt he hx hab) ih) _ hbc

/-- Starting a search from an uncoloured vertex `v`. -/
theorem IO.toIB (he : CEnc d W) {Dn : Finset ℕ} {c c' : Config} (hI : IO d W c0 Dn c)
    (hv : c.nreg 5 < nv d) (h0 : c.nmem (c.nreg 5) = 0)
    (hwb : WordsBounded W c') (hC : KeepsConsts c c') (h5 : c'.nreg 5 = c.nreg 5)
    (h11 : c'.nreg 11 = 1) (hout : c'.output = c.output)
    (hmem : c'.nmem = upd (upd c.nmem (c.nreg 5) 1) (nv d) (c.nreg 5)) :
    IB d W c0 (c.nreg 5) Dn c' := by
  set v := c.nreg 5 with hvdef
  have hlow : ∀ x < nv d, c'.nmem x = if x = v then 1 else c.nmem x := fun x hx => by
    rw [hmem, upd_other _ _ _ (by omega), upd_apply]
  have hvD : v ∉ Dn := fun h => (hI.done_sub v h).2 h0
  have hmono : ∀ x < nv d, c.nmem x ≠ 0 → c'.nmem x = c.nmem x := fun x hx h1 => by
    rw [hlow x hx]; split_ifs with h
    · subst h; exact absurd h0 h1
    · rfl
  have hmono' : ∀ x < nv d, c.nmem x ≠ 0 → c'.nmem x ≠ 0 := fun x hx h1 => by
    rw [hmono x hx h1]; exact h1
  have hst : stk d c' 0 = v := by simp [stk, hmem]
  -- no coloured vertex reaches `v`
  have hnr : ∀ x < nv d, c.nmem x ≠ 0 → ¬ Reach d x v := fun x hx hx0 hr =>
    hI.reach_vis he hx hx0 hr h0
  refine ⟨hwb, consts_of_frame hI.consts hC, h5, hv, fun g hg => ?_, fun g hg => ?_,
    fun u hu => ⟨(hI.done_sub u hu).1, hmono' u (hI.done_sub u hu).1 (hI.done_sub u hu).2⟩,
    fun k hk => ?_, fun k hk l hl => by rw [h11] at hk hl; omega, fun g hg h1 h2 => ?_,
    fun u hu w huw => hmono' w (huw.lt_right he) (hI.closed u hu w huw), ?_, hout.trans hI.out⟩
  · rw [hlow g (by omega)]
    split_ifs with h
    · omega
    · exact hI.low g (by omega)
  · rw [hlow g hg]; split_ifs
    · omega
    · exact hI.m2 g hg
  · rw [h11] at hk
    obtain rfl : k = 0 := by omega
    rw [hst, hlow v hv]; simp [hv, hvD]
  · rw [hlow g hg] at h1
    by_cases hgv : g = v
    · exact ⟨0, by omega, by rw [hst, hgv]⟩
    · simp only [hgv, ↓reduceIte] at h1
      exact absurd (hI.vis g hg h1) h2
  · intro x y hx hx0 hy0 hr
    have hy := reach_lt he hx hr
    rw [hlow x hx] at hx0 ⊢
    rw [hlow y hy] at hy0 ⊢
    by_cases hxv : x = v <;> by_cases hyv : y = v
    · subst hxv; subst hyv; rfl
    · subst hxv
      simp only [↓reduceIte, hyv] at hy0
      exact absurd (reach_symm he hr) (hnr y hy hy0)
    · subst hyv
      simp only [↓reduceIte, hxv] at hx0
      exact absurd hr (hnr x hx hx0)
    · simp only [hxv, hyv, ↓reduceIte] at hx0 hy0 ⊢
      exact hI.col x y hx hx0 hy0 hr

/-- The end of a search: back to the outer loop, at the next vertex. -/
theorem IB.toIO {v : ℕ} {Dn : Finset ℕ} {c c' : Config} (hI : IB d W c0 v Dn c)
    (hsp : c.nreg 11 = 0) (hwb : WordsBounded W c') (hC : KeepsConsts c c')
    (h5 : c'.nreg 5 = c.nreg 5 + 1) (h11 : c'.nreg 11 = c.nreg 11)
    (hout : c'.output = c.output) (hmem : c'.nmem = c.nmem) : IO d W c0 Dn c' := by
  refine ⟨hwb, consts_of_frame hI.consts hC, by rw [h5, hI.r5]; exact hI.v_lt, h11.trans hsp,
    fun g hg => ?_, fun g hg => hmem ▸ hI.m2 g hg, fun g hg h1 => ?_,
    fun u hu => hmem ▸ hI.done_sub u hu, fun u hu w huw => hmem ▸ hI.closed u hu w huw,
    hmem ▸ hI.col, hout.trans hI.out⟩
  · rw [hmem]; rw [h5, hI.r5] at hg; exact hI.low g (by omega)
  · by_contra h2
    obtain ⟨k, hk, -⟩ := hI.cover g hg (hmem ▸ h1) h2
    omega

/-- A vertex that is already coloured. -/
theorem IO.next_skip {Dn : Finset ℕ} {c c' : Config} (hI : IO d W c0 Dn c)
    (hv : c.nreg 5 < nv d) (h1 : c.nmem (c.nreg 5) ≠ 0)
    (hwb : WordsBounded W c') (hC : KeepsConsts c c')
    (h5 : c'.nreg 5 = c.nreg 5 + 1) (h11 : c'.nreg 11 = c.nreg 11)
    (hout : c'.output = c.output) (hmem : c'.nmem = c.nmem) : IO d W c0 Dn c' := by
  refine ⟨hwb, consts_of_frame hI.consts hC, by omega, h11.trans hI.sp, fun g hg => ?_,
    fun g hg => hmem ▸ hI.m2 g hg, fun g hg h => hI.vis g hg (hmem ▸ h),
    fun u hu => hmem ▸ hI.done_sub u hu, fun u hu w huw => hmem ▸ hI.closed u hu w huw,
    hmem ▸ hI.col, hout.trans hI.out⟩
  rw [hmem]; rw [h5] at hg
  rcases Nat.lt_succ_iff_lt_or_eq.1 hg with hg | rfl
  · exact hI.low g hg
  · exact h1

theorem vertO_exec (he : CEnc d W) (hb : Bip d c0) {Dn : Finset ℕ} (c : Config)
    (hI : IO d W c0 Dn c) (hv : c.nreg 5 < nv d) :
    ∃ Dn' c' k, Exec (inp d) W vertO c c' k ∧ IO d W c0 Dn' c' ∧
      (nv d - c'.nreg 5) * 12 + ΦB d Dn' + k + 2 ≤ (nv d - c.nreg 5) * 12 + ΦB d Dn := by
  suffices h : ∃ c' k, Exec (inp d) W vertO c c' k ∧ ∃ Dn', IO d W c0 Dn' c' ∧
      (nv d - c'.nreg 5) * 12 + ΦB d Dn' + k + 2 ≤ (nv d - c.nreg 5) * 12 + ΦB d Dn by
    obtain ⟨c', k, e, Dn', h1, h2⟩ := h; exact ⟨Dn', c', k, e, h1, h2⟩
  have hs := he.size
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI.consts
  have hK : ∀ c' : Config, (∀ r, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 14 ∨ r = 16 →
      c'.nreg r = c.nreg r) → KeepsConsts c c' := fun _ h => h
  have hsp0 := hI.sp
  unfold vertO
  refine spec_seq ⟨_, 1, Exec.loadN hc 9 5, ?_⟩
  have hw₁ := (Exec.loadN (P := inp d) hc 9 5).wb_right
  refine spec_seq ?_
  by_cases hz : c.nmem (c.nreg 5) = 0
  · refine spec_ifLtN_false (by config_simp; omega) ?_
    refine spec_seq ?_
    have e2 := Exec.storeN (P := inp d) (W := W) hw₁ 5 1
    have hw2 := e2.wb_right
    refine ⟨_, 1, e2, ?_⟩
    refine spec_seq ?_
    unfold push
    exec_block
    · config_simp; omega
    · config_simp; omega
    have hIB : IB d W c0 (c.nreg 5) Dn _ := hI.toIB he hv hz ‹_› (hK _ fun r hr => by
      config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (by config_simp) (by config_simp; simp [hI.sp, h1]) (by config_simp)
      (by config_simp; rw [hI.sp, h2, h1]; simp)
    obtain ⟨Dn', c₃, k₃, e₃, hI₃, h11₃, hk₃⟩ := dfs_exec he hb _ hIB
    refine ⟨c₃, k₃, e₃, ?_⟩
    have hw₃ := hI₃.wb
    refine spec_instr (Exec.addN hw₃ _ _ _ (by rw [hI₃.r5, hI₃.consts.2.1]; omega))
      fun hw => ?_
    refine ⟨Dn', hI₃.toIO h11₃ hw (fun r hr => ?_) ?_ ?_ rfl rfl, ?_⟩
    · config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · config_simp; rw [hI₃.consts.2.1]
    · config_simp
    · config_simp
      rw [hI₃.r5, hI₃.consts.2.1]
      omega
  · refine spec_ifLtN_true (by config_simp; omega) ?_
    refine spec_skip hw₁ ?_
    refine spec_instr (Exec.addN hw₁ _ _ _ (by config_simp; omega)) fun hw => ?_
    refine ⟨Dn, hI.next_skip hv hz hw (hK _ fun r hr => ?_) ?_ ?_ rfl rfl, ?_⟩
    · config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals config_simp
    · rw [h1]
    · rw [h1]; omega

/-- **The outer loop.** -/
theorem outer_exec (he : CEnc d W) (hb : Bip d c0) (c : Config) (hI : IO d W c0 ∅ c)
    (h5 : c.nreg 5 = 0) :
    ∃ Dn c' k, Exec (inp d) W (.whileLtN 5 2 vertO) c c' k ∧ IO d W c0 Dn c' ∧
      c'.nreg 5 = nv d ∧ k ≤ 26 * nv d + 16 * ns d + 2 := by
  obtain ⟨Dn, c', k, e, hI', hn, hk⟩ := whileLtN_ghost' (a := 5) (b := 2) (IO d W c0)
    (fun Dn c => (nv d - c.nreg 5) * 12 + ΦB d Dn) (fun _ _ h => h.wb)
    (fun Dn c hc hlt => vertO_exec he hb c hc (by rwa [hc.consts.2.2.1] at hlt)) hI
  refine ⟨Dn, c', k, e, hI', ?_, ?_⟩
  · have := hI'.v_le; rw [hI'.consts.2.2.1] at hn; omega
  · have := ΦB_le he (d := d) ∅; rw [h5] at hk; omega

/-! ### The output -/

/-- The state while printing the flags; the colours `Mf` are fixed. -/
structure IF (d : List ℕ) (W : ℕ) (Mf : ℕ → ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  consts : Consts d c
  v_le : c.nreg 5 ≤ nv d
  mem : c.nmem = Mf
  m2 : ∀ g < nv d, Mf g ≤ 2
  out : c.output = (List.range (2 + c.nreg 5)).map (outW d Mf)

theorem flagO_exec (he : CEnc d W) {Mf : ℕ → ℕ} (c : Config) (hI : IF d W Mf c)
    (hv : c.nreg 5 < nv d) :
    ∃ c' k, Exec (inp d) W flagO c c' k ∧ IF d W Mf c' ∧
      (nv d - c'.nreg 5) * 6 + k + 2 ≤ (nv d - c.nreg 5) * 6 := by
  have hs := he.size
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI.consts
  have hm := hI.m2 _ hv
  have hmem := hI.mem
  unfold flagO
  exec_block
  · config_simp; rw [hmem]; omega
  · config_simp; omega
  refine ⟨⟨‹_›, consts_of_frame hI.consts fun r hr => ?_, ?_, hmem, hI.m2, ?_⟩, ?_⟩
  · config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · config_simp; omega
  · config_simp
    rw [hI.out, h1, hmem, h14, show 2 + (c.nreg 5 + 1) = 2 + c.nreg 5 + 1 by omega,
      List.range_succ, List.map_append]
    have hc' : 2 ≤ 2 + c.nreg 5 ∧ 2 + c.nreg 5 < 2 + nv d := ⟨by omega, by omega⟩
    simp only [List.map_cons, List.map_nil, outW, hc', and_self, ↓reduceIte,
      Nat.add_sub_cancel_left]
  · config_simp; omega

theorem phaseF_exec (he : CEnc d W) {Mf : ℕ → ℕ} (c : Config) (hI : IF d W Mf c) :
    ∃ c' k, Exec (inp d) W (.whileLtN 5 2 flagO) c c' k ∧ IF d W Mf c' ∧ c'.nreg 5 = nv d ∧
      k ≤ (nv d - c.nreg 5) * 6 + 2 := by
  obtain ⟨c', k, e, hI', hn, hk⟩ := Exec.whileLtN_potential (a := 5) (b := 2) (IF d W Mf)
    (fun c => (nv d - c.nreg 5) * 6) (fun c h => h.wb)
    (fun c hc hlt => flagO_exec he c hc (by rwa [hc.consts.2.2.1] at hlt)) hI
  refine ⟨c', k, e, hI', ?_, hk⟩
  have := hI'.v_le
  rw [hI'.consts.2.2.1] at hn
  omega

/-- The state while copying the rest of the input. -/
structure IC (d : List ℕ) (W : ℕ) (Mf : ℕ → ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  consts : Consts d c
  r15 : c.nreg 15 = 3 + 2 * nv d + 2 * ns d
  v_ge : 2 + nv d ≤ c.nreg 5
  v_le : c.nreg 5 ≤ 3 + 2 * nv d + 2 * ns d
  mem : c.nmem = Mf
  out : c.output = (List.range (c.nreg 5)).map (outW d Mf)

theorem copyO_exec (he : CEnc d W) {Mf : ℕ → ℕ} (c : Config) (hI : IC d W Mf c)
    (hv : c.nreg 5 < c.nreg 15) :
    ∃ c' k, Exec (inp d) W copyO c c' k ∧ IC d W Mf c' ∧
      (c'.nreg 15 - c'.nreg 5) * 5 + k + 2 ≤ (c.nreg 15 - c.nreg 5) * 5 := by
  have hs := he.size
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI.consts
  have h15 := hI.r15
  have hv' := hI.v_ge
  unfold copyO
  exec_block
  · exact he.word_le _
  · config_simp; omega
  refine ⟨⟨‹_›, consts_of_frame hI.consts fun r hr => ?_, ?_, ?_, ?_, hI.mem, ?_⟩, ?_⟩
  · config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · config_simp; exact h15
  · config_simp; omega
  · config_simp; omega
  · config_simp
    rw [hI.out, h1, List.range_succ, List.map_append]
    have hc' : ¬ (2 ≤ c.nreg 5 ∧ c.nreg 5 < 2 + nv d) := by omega
    simp only [List.map_cons, List.map_nil, outW, hc', ↓reduceIte]
    rfl
  · config_simp; omega

theorem phaseC_exec (he : CEnc d W) {Mf : ℕ → ℕ} (c : Config) (hI : IC d W Mf c) :
    ∃ c' k, Exec (inp d) W (.whileLtN 5 15 copyO) c c' k ∧ IC d W Mf c' ∧
      c'.nreg 5 = 3 + 2 * nv d + 2 * ns d ∧ k ≤ (c.nreg 15 - c.nreg 5) * 5 + 2 := by
  obtain ⟨c', k, e, hI', hn, hk⟩ := Exec.whileLtN_potential (a := 5) (b := 15) (IC d W Mf)
    (fun c => (c.nreg 15 - c.nreg 5) * 5) (fun c h => h.wb)
    (fun c hc hlt => copyO_exec he c hc hlt) hI
  refine ⟨c', k, e, hI', ?_, hk⟩
  have := hI'.v_le
  rw [hI'.r15] at hn
  omega

end blocks

section main
variable {d : List ℕ} {W : ℕ} {c0 : ℕ → ℕ}

/-- **The colouring runs in `O(n + m)` steps and prints the input with proper colours.** -/
theorem color_exec (he : CEnc d W) (hb : Bip d c0) :
    ∃ (col : ℕ → ℕ) (c' : Config) (k : ℕ), Exec (inp d) W color initConfig c' k ∧
      c'.output = colOut d col ∧ (∀ g < nv d, col g = 1 ∨ col g = 2) ∧
      (∀ u v, Adj d u v → col u ≠ col v) ∧ k ≤ 37 * nv d + 26 * ns d + 29 := by
  obtain ⟨c₁, k₁, e₁, hw₁, hC₁, h5₁, h11₁, hm₁, ho₁, rfl⟩ := init_exec_gen he.word_le he.size
  have hIO : IO d W c0 ∅ c₁ :=
    ⟨hw₁, hC₁, by omega, h11₁, fun g hg => by omega, fun g _ => by rw [hm₁]; omega,
      fun g _ h => absurd (hm₁ g) h, fun u hu => absurd hu (notMem_empty _),
      fun u hu => absurd hu (notMem_empty _), fun x _ _ hx0 => absurd (hm₁ x) hx0, ho₁⟩
  obtain ⟨Dn, c₂, k₂, e₂, hI₂, h5₂, hk₂⟩ := outer_exec he hb c₁ hIO h5₁
  have hw₂ := hI₂.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI₂.consts
  have hall : ∀ g < nv d, c₂.nmem g ≠ 0 := fun g hg => hI₂.low g (by omega)
  refine ⟨c₂.nmem, ?_⟩
  have hs := he.size
  suffices h : ∃ c' k, Exec (inp d) W
      (.seq (block [.outN 2, .outN 16, .copyN 5 0]) <| .seq (.whileLtN 5 2 flagO) <|
        .seq (block [.copyN 5 3, .addN 15 4 16, .addN 15 15 16]) (.whileLtN 5 15 copyO))
      c₂ c' k ∧ c'.output = colOut d c₂.nmem ∧ k ≤ 11 * nv d + 10 * ns d + 15 by
    obtain ⟨c', k, e, ho, hk⟩ := h
    refine ⟨c', _, Exec.seq e₁ (Exec.seq e₂ e), ho, fun g hg => ?_, fun u v huv => ?_, ?_⟩
    · have := hI₂.m2 g hg; have := hall g hg; omega
    · have hu := huv.1
      have hv := huv.lt_right he
      have h1 := hI₂.col u v hu (hall u hu) (hall v hv) (Relation.ReflTransGen.single huv)
      have h2 := hb u v huv
      omega
    · omega
  refine spec_seq ?_
  exec_block
  have hIF : IF d W c₂.nmem _ := ⟨‹_›, consts_of_frame hI₂.consts fun r hr => by
      config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
    by config_simp; omega, by config_simp, hI₂.m2, by
      config_simp; rw [hI₂.out, h0, h2, h16]; simp [outW, List.range_succ, nv, ns]⟩
  obtain ⟨c₃, k₃, e₃, hI₃, h5₃, hk₃⟩ := phaseF_exec he _ hIF
  refine spec_seq ⟨c₃, k₃, e₃, ?_⟩
  have hw₃ := hI₃.wb
  obtain ⟨-, -, h2', h3', h4', -, h16'⟩ := hI₃.consts
  refine spec_seq ?_
  exec_block
  · config_simp; omega
  · config_simp; omega
  have hIC : IC d W c₂.nmem _ := ⟨‹_›, consts_of_frame hI₃.consts fun r hr => by
      config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
    by config_simp; omega, by config_simp; omega, by config_simp; omega,
    by config_simp; exact hI₃.mem,
    by config_simp; rw [hI₃.out, h5₃, h3']⟩
  obtain ⟨c₄, k₄, e₄, hI₄, h5₄, hk₄⟩ := phaseC_exec he _ hIC
  refine ⟨c₄, k₄, e₄, ?_, ?_⟩
  · rw [hI₄.out, h5₄]; rfl
  · config_simp at hk₄; simp only at hk₃ hk₄
    have := hI₃.consts.2.2.2.1
    omega

/-- **2-colouring on the machine**: on a well-formed input with `n` vertices and `m` slots and a
2-colouring `c0`, the compiled program halts within `37 n + 26 m + 30` steps, all words bounded
by `W`, printing the input with the flag of every vertex `v` replaced by `col v + 2`, for a
proper colouring `col` by `1` and `2`. -/
theorem color_runsWithin (he : CEnc d W) (hb : Bip d c0) :
    ∃ col : ℕ → ℕ, (∀ g < nv d, col g = 1 ∨ col g = 2) ∧ (∀ u v, Adj d u v → col u ≠ col v) ∧
      RunsWithin (compile color 0 ++ [Instr.halt]) (inp d) W (37 * nv d + 26 * ns d + 30)
        (colOut d col) := by
  obtain ⟨col, c', k, e, hout, h12, hp, hk⟩ := color_exec he hb
  obtain ⟨k', hk', h1, h2⟩ := runsWithin_of_exec_output e hout
  exact ⟨col, h12, hp, k', by omega, h1, h2⟩

end main

end Color

end ClarFries
