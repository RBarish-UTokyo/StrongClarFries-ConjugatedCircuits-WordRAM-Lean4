module

public import ClarFries.Decide.Common

/-!
# Reachability on the random-access machine

A structured program `search` for the machine of `WordRAM` that reads a digraph in the compressed
form of `ClarFries/Decide/Words.lean` (`n` vertices, `m` slots, flags, offsets, targets and
weights) and decides whether every *target* (flag `1`) is reachable from some *source* (flag at
least `2`) along arcs (slots of positive weight), in `O(n + m)` steps (`search_runsWithin`).

The program marks the sources and pushes them on a stack, then repeatedly pops a vertex and marks
and pushes the unmarked targets of its arc slots (a depth-first search), and finally checks the
marks of the targets. Registers and memory are as in `ClarFries/Decide/Common.lean`: `nmem g`
(`g < n`) is the mark of `g`, `nmem (n + k)` the `k`-th entry of the stack, `r11` the stack
pointer, `r12` the answer.
-/

@[expose] public section

namespace ClarFries

namespace Search

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs Finset Code

/-! ### The problem -/

/-- Well-formed inputs: consecutive slot ranges from `0` to `m`, arc slots pointing to vertices,
`W` bounding the words and the input positions. -/
structure REnc (d : List ℕ) (W : ℕ) : Prop where
  word_le : ∀ i, word d i ≤ W
  size : 4 + 2 * nv d + 2 * ns d ≤ W
  off_zero : off d 0 = 0
  off_last : off d (nv d) = ns d
  off_mono : ∀ v < nv d, off d v ≤ off d (v + 1)
  arc_tgt : ∀ i < ns d, 0 < wt d i → tgt d i < nv d

/-- An arc: an arc slot of `u` pointing to `v`. -/
def RArc (d : List ℕ) (u v : ℕ) : Prop :=
  u < nv d ∧ ∃ i, off d u ≤ i ∧ i < off d (u + 1) ∧ 0 < wt d i ∧ tgt d i = v

/-- A source. -/
def IsSrc (d : List ℕ) (v : ℕ) : Prop := v < nv d ∧ 1 < flag d v

/-- A target. -/
def IsTgt (d : List ℕ) (v : ℕ) : Prop := v < nv d ∧ flag d v = 1

/-- Every target is reachable from a source. -/
def AllReached (d : List ℕ) : Prop :=
  ∀ v, IsTgt d v → ∃ s, IsSrc d s ∧ Relation.ReflTransGen (RArc d) s v

/-- The expected output. -/
noncomputable def answer (d : List ℕ) : List ℕ := by
  classical exact [if AllReached d then 1 else 0]

/-! ### The program -/

/-- Mark the vertex in register `r` and push it. -/
def mark (r : ℕ) : Stmt := .seq (.instr (.storeN r 1)) (push r)

/-- Phase A, one vertex: mark and push it if it is a source. -/
def vertA : Stmt :=
  .seq (block [.addN 10 5 14, .readIn 9 10]) (.seq (.ifLtN 1 9 (mark 5) .skip)
    (.instr (.addN 5 5 1)))

/-- Phase B, pop a vertex and read the range of its slots. -/
def popR : Stmt := block [.subN 11 11 1, .addN 10 2 11, .loadN 5 10, .addN 10 5 3, .readIn 6 10,
  .addN 10 10 1, .readIn 7 10]

/-- Phase B, one slot: if it is an arc to an unmarked vertex, mark and push the vertex. -/
def slotR : Stmt :=
  .seq readSlot (.seq (.ifLtN 0 9 (.seq (.instr (.loadN 9 8)) (.ifLtN 0 9 .skip (mark 8))) .skip)
    (.instr (.addN 6 6 1)))

/-- Phase C, one vertex: clear the answer if it is an unmarked target. -/
def vertC : Stmt :=
  .seq (block [.addN 10 5 14, .readIn 9 10]) (.seq (.ifLtN 0 9 (.ifLtN 9 14
    (.seq (.instr (.loadN 9 5)) (.ifLtN 0 9 .skip (.instr (.copyN 12 0)))) .skip) .skip)
    (.instr (.addN 5 5 1)))

/-- **Search.** -/
def search : Stmt :=
  .seq init <| .seq (.whileLtN 5 2 vertA) <|
    .seq (.whileLtN 0 11 (.seq popR (.whileLtN 6 7 slotR))) <|
    .seq (block [.copyN 5 0, .copyN 12 1]) <| .seq (.whileLtN 5 2 vertC) (.instr (.outN 12))

section blocks
variable {d : List ℕ} {W : ℕ}

theorem sp_lt_nv {c : Config} {sp g : ℕ} (hS : ∀ k < sp, stk d c k < nv d ∧ stk d c k ≠ g)
    (hinj : ∀ k < sp, ∀ l < sp, stk d c k = stk d c l → k = l) (hg : g < nv d) : sp < nv d := by
  have := sp_le_card (S := (range (nv d)).erase g) (fun k hk => by
    simp only [mem_erase, mem_range]; exact ⟨(hS k hk).2, (hS k hk).1⟩) hinj
  rw [card_erase_of_mem (mem_range.2 hg), card_range] at this
  omega

/-- The state at the start. -/
theorem init_exec' (he : REnc d W) :
    ∃ c' k, Exec (inp d) W init initConfig c' k ∧ WordsBounded W c' ∧ Consts d c' ∧
      c'.nreg 5 = 0 ∧ c'.nreg 11 = 0 ∧ (∀ g, c'.nmem g = 0) ∧ c'.output = [] ∧ k = 12 := by
  have hs := he.size
  have hw : WordsBounded W initConfig := ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  unfold init
  exec_block
  · exact he.word_le _
  · omega
  · exact he.word_le _
  · omega
  · config_simp; simp only [initConfig, inp]; unfold nv word at hs; omega
  · config_simp; simp only [initConfig, inp]; unfold nv word at hs; omega
  · config_simp; simp only [initConfig, inp]; unfold nv word at hs; omega
  · refine ⟨‹_›, ?_, ?_, ?_, fun g => ?_, ?_, rfl⟩
    all_goals config_simp
    all_goals simp [initConfig, inp, nv, ns, Consts, word]
    all_goals omega

/-- The state during phase A. -/
structure IA (d : List ℕ) (W : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  consts : Consts d c
  v_le : c.nreg 5 ≤ nv d
  mem : ∀ g < nv d, c.nmem g = if g < c.nreg 5 ∧ 1 < flag d g then 1 else 0
  stk_mem : ∀ k < c.nreg 11, stk d c k < c.nreg 5 ∧ 1 < flag d (stk d c k)
  stk_inj : ∀ k < c.nreg 11, ∀ l < c.nreg 11, stk d c k = stk d c l → k = l
  cover : ∀ g < c.nreg 5, 1 < flag d g → ∃ k < c.nreg 11, stk d c k = g
  out : c.output = []

/-- Phase A, a vertex that is not a source. -/
theorem IA.next_skip {c c' : Config} (hI : IA d W c) (hv : c.nreg 5 < nv d)
    (hns : ¬ 1 < flag d (c.nreg 5)) (hwb : WordsBounded W c') (hC : KeepsConsts c c')
    (h5 : c'.nreg 5 = c.nreg 5 + 1) (h11 : c'.nreg 11 = c.nreg 11)
    (hout : c'.output = c.output) (hmem : c'.nmem = c.nmem) : IA d W c' := by
  have hs : stk d c' = stk d c := by funext k; simp [stk, hmem]
  refine ⟨hwb, consts_of_frame hI.consts hC, by omega, fun g hg => ?_, fun k hk => ?_,
    fun k hk l hl => ?_, fun g hg hf => ?_, hout.trans hI.out⟩
  · rw [hmem, hI.mem g hg, h5]
    by_cases hgv : g = c.nreg 5
    · subst hgv; simp [hns]
    · have : g < c.nreg 5 + 1 ↔ g < c.nreg 5 := by omega
      simp only [this]
  · rw [h11] at hk; rw [hs, h5]; have := hI.stk_mem k hk; exact ⟨by omega, this.2⟩
  · rw [h11] at hk hl; rw [hs]; exact hI.stk_inj k hk l hl
  · rw [h5] at hg
    rcases Nat.lt_succ_iff_lt_or_eq.1 hg with hg | rfl
    · obtain ⟨k, hk, he⟩ := hI.cover g hg hf; exact ⟨k, h11 ▸ hk, hs ▸ he⟩
    · exact absurd hf hns

/-- Phase A, a source: marked and pushed. -/
theorem IA.next_src {c c' : Config} (hI : IA d W c) (hv : c.nreg 5 < nv d)
    (hsrc : 1 < flag d (c.nreg 5)) (hwb : WordsBounded W c') (hC : KeepsConsts c c')
    (h5 : c'.nreg 5 = c.nreg 5 + 1) (h11 : c'.nreg 11 = c.nreg 11 + 1)
    (hout : c'.output = c.output)
    (hmem : c'.nmem = upd (upd c.nmem (c.nreg 5) 1) (nv d + c.nreg 11) (c.nreg 5)) :
    IA d W c' := by
  have hlow : ∀ g < nv d, c'.nmem g = if g = c.nreg 5 then 1 else c.nmem g := fun g hg => by
    rw [hmem, upd_other _ _ _ (by omega), upd_apply]
  have hs : ∀ k, stk d c' k = if k = c.nreg 11 then c.nreg 5 else stk d c k := by
    intro k; simp only [stk, hmem, upd_apply]
    by_cases hk : k = c.nreg 11
    · simp [hk]
    · simp only [hk, ↓reduceIte, show nv d + k ≠ nv d + c.nreg 11 by omega,
        show nv d + k ≠ c.nreg 5 by omega]
  refine ⟨hwb, consts_of_frame hI.consts hC, by omega, fun g hg => ?_, fun k hk => ?_,
    fun k hk l hl => ?_, fun g hg hf => ?_, hout.trans hI.out⟩
  · rw [hlow g hg, h5]
    by_cases hgv : g = c.nreg 5
    · subst hgv; simp [hsrc]
    · rw [hI.mem g hg]
      have : g < c.nreg 5 + 1 ↔ g < c.nreg 5 := by omega
      simp only [hgv, this, ↓reduceIte]
  · rw [h11] at hk; rw [hs, h5]
    split_ifs with h
    · exact ⟨by omega, hsrc⟩
    · have := hI.stk_mem k (by omega); exact ⟨by omega, this.2⟩
  · rw [h11] at hk hl; rw [hs, hs]
    split_ifs with h1 h2 h2
    · omega
    · intro h; have := (hI.stk_mem l (by omega)).1; omega
    · intro h; have := (hI.stk_mem k (by omega)).1; omega
    · exact hI.stk_inj k (by omega) l (by omega)
  · rw [h5] at hg
    rcases Nat.lt_succ_iff_lt_or_eq.1 hg with hg | rfl
    · obtain ⟨k, hk, he⟩ := hI.cover g hg hf
      exact ⟨k, by omega, by rw [hs]; simp only [show k ≠ c.nreg 11 by omega, ↓reduceIte, he]⟩
    · exact ⟨c.nreg 11, by omega, by rw [hs]; simp⟩

theorem vertA_exec (he : REnc d W) (c : Config) (hI : IA d W c) (hv : c.nreg 5 < nv d) :
    ∃ c' k, Exec (inp d) W vertA c c' k ∧ IA d W c' ∧ (nv d - c'.nreg 5) * 10 + k + 2 ≤
      (nv d - c.nreg 5) * 10 := by
  have hs := he.size
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI.consts
  have hfl : (inp d).data.getD (c.nreg 5 + c.nreg 14) 0 = flag d (c.nreg 5) := by
    simp only [inp, flag, word, h14]; congr 1; omega
  have hstn : ∀ k < c.nreg 11, stk d c k < nv d := fun k hk => by
    have := (hI.stk_mem k hk).1; omega
  unfold vertA
  refine spec_seq ?_
  exec_block
  · omega
  · exact he.word_le _
  refine spec_seq ?_
  config_simp
  simp only [hfl] at *
  by_cases hsrc : 1 < flag d (c.nreg 5)
  · have hsp : c.nreg 11 < nv d := sp_lt_nv (g := c.nreg 5)
      (fun k hk => ⟨hstn k hk, by have := (hI.stk_mem k hk).1; omega⟩) hI.stk_inj hv
    refine spec_ifLtN_true (by config_simp; omega) ?_
    unfold mark push
    refine spec_seq ?_
    have e1 := Exec.storeN (P := inp d) (W := W) ‹WordsBounded W _› 5 1
    have hw1 := e1.wb_right
    refine ⟨_, 1, e1, ?_⟩
    exec_block
    · config_simp; omega
    · config_simp; omega
    refine spec_instr (Exec.addN ‹_› _ _ _ (by config_simp; omega)) fun hw => ?_
    refine ⟨hI.next_src hv hsrc hw (fun r hr => ?_) ?_ ?_ rfl ?_, ?_⟩
    · config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals config_simp
    · rw [h1]
    · rw [h1]
    · rw [h1, h2]
    · omega
  · refine spec_ifLtN_false (by config_simp; omega) ?_
    refine spec_skip ‹_› ?_
    refine spec_instr (Exec.addN ‹_› _ _ _ (by config_simp; omega)) fun hw => ?_
    refine ⟨hI.next_skip hv hsrc hw (fun r hr => ?_) ?_ ?_ rfl rfl, ?_⟩
    · config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals config_simp
    · rw [h1]
    · omega

/-- **Phase A.** -/
theorem phaseA_exec (he : REnc d W) (c : Config) (hI : IA d W c) :
    ∃ c' k, Exec (inp d) W (.whileLtN 5 2 vertA) c c' k ∧ IA d W c' ∧ c'.nreg 5 = nv d ∧
      k ≤ (nv d - c.nreg 5) * 10 + 2 := by
  obtain ⟨c', k, e, hI', hn, hk⟩ := Exec.whileLtN_potential (a := 5) (b := 2) (IA d W)
    (fun c => (nv d - c.nreg 5) * 10) (fun c h => h.wb)
    (fun c hc hlt => vertA_exec he c hc (by rwa [hc.consts.2.2.1] at hlt)) hI
  refine ⟨c', k, e, hI', ?_, hk⟩
  have := hI'.v_le
  rw [hI'.consts.2.2.1] at hn
  omega

/-- The state during phase B, with `Dn` the set of vertices whose slots have been scanned. -/
structure IB (d : List ℕ) (W : ℕ) (Dn : Finset ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  consts : Consts d c
  m01 : ∀ g < nv d, c.nmem g = 0 ∨ c.nmem g = 1
  done_sub : ∀ u ∈ Dn, u < nv d ∧ c.nmem u = 1
  stk_mem : ∀ k < c.nreg 11, stk d c k < nv d ∧ c.nmem (stk d c k) = 1 ∧ stk d c k ∉ Dn
  stk_inj : ∀ k < c.nreg 11, ∀ l < c.nreg 11, stk d c k = stk d c l → k = l
  cover : ∀ g < nv d, c.nmem g = 1 → g ∉ Dn → ∃ k < c.nreg 11, stk d c k = g
  src : ∀ g, IsSrc d g → c.nmem g = 1
  reach : ∀ g < nv d, c.nmem g = 1 → ∃ s, IsSrc d s ∧ Relation.ReflTransGen (RArc d) s g
  closed : ∀ u ∈ Dn, ∀ v, RArc d u v → c.nmem v = 1
  out : c.output = []

theorem IA.toIB {c : Config} (hI : IA d W c) (h5 : c.nreg 5 = nv d) : IB d W ∅ c where
  wb := hI.wb
  consts := hI.consts
  m01 g hg := by rw [hI.mem g hg]; split_ifs <;> simp
  done_sub _ h := absurd h (notMem_empty _)
  stk_mem k hk := by
    have := hI.stk_mem k hk
    refine ⟨by omega, ?_, notMem_empty _⟩
    rw [hI.mem _ (by omega)]; simp [this.1, this.2]
  stk_inj := hI.stk_inj
  cover g hg h1 _ := by
    rw [hI.mem g hg] at h1
    by_cases h : g < c.nreg 5 ∧ 1 < flag d g
    · exact hI.cover g h.1 h.2
    · simp [h] at h1
  src g hg := by rw [hI.mem g hg.1]; simp [h5, hg.1, hg.2]
  reach g hg h1 := by
    rw [hI.mem g hg] at h1
    by_cases h : g < c.nreg 5 ∧ 1 < flag d g
    · exact ⟨g, ⟨hg, h.2⟩, .refl⟩
    · simp [h] at h1
  closed _ h := absurd h (notMem_empty _)
  out := hI.out

/-- The state while scanning the slots of the popped vertex `f`. -/
structure JB (d : List ℕ) (W : ℕ) (Dn : Finset ℕ) (f : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  consts : Consts d c
  f_lt : f < nv d
  f_notMem : f ∉ Dn
  f_mark : c.nmem f = 1
  r7 : c.nreg 7 = off d (f + 1)
  r6_ge : off d f ≤ c.nreg 6
  r6_le : c.nreg 6 ≤ c.nreg 7
  m01 : ∀ g < nv d, c.nmem g = 0 ∨ c.nmem g = 1
  done_sub : ∀ u ∈ Dn, u < nv d ∧ c.nmem u = 1
  stk_mem : ∀ k < c.nreg 11, stk d c k < nv d ∧ c.nmem (stk d c k) = 1 ∧ stk d c k ∉ insert f Dn
  stk_inj : ∀ k < c.nreg 11, ∀ l < c.nreg 11, stk d c k = stk d c l → k = l
  cover : ∀ g < nv d, c.nmem g = 1 → g ∉ insert f Dn → ∃ k < c.nreg 11, stk d c k = g
  src : ∀ g, IsSrc d g → c.nmem g = 1
  reach : ∀ g < nv d, c.nmem g = 1 → ∃ s, IsSrc d s ∧ Relation.ReflTransGen (RArc d) s g
  closed : ∀ u ∈ Dn, ∀ v, RArc d u v → c.nmem v = 1
  closed_f : ∀ i, off d f ≤ i → i < c.nreg 6 → 0 < wt d i → c.nmem (tgt d i) = 1
  out : c.output = []

theorem JB.toIB {Dn : Finset ℕ} {f : ℕ} {c : Config} (hJ : JB d W Dn f c)
    (hend : ¬ c.nreg 6 < c.nreg 7) : IB d W (insert f Dn) c := by
  have h67 : c.nreg 6 = c.nreg 7 := le_antisymm hJ.r6_le (not_lt.1 hend)
  refine ⟨hJ.wb, hJ.consts, hJ.m01, fun u hu => ?_, hJ.stk_mem, hJ.stk_inj, hJ.cover, hJ.src,
    hJ.reach, fun u hu v huv => ?_, hJ.out⟩
  · rcases mem_insert.1 hu with rfl | hu
    · exact ⟨hJ.f_lt, hJ.f_mark⟩
    · exact hJ.done_sub u hu
  · rcases mem_insert.1 hu with rfl | hu
    · obtain ⟨-, i, h1, h2, h3, rfl⟩ := huv
      exact hJ.closed_f i h1 (by rw [h67, hJ.r7]; exact h2) h3
    · exact hJ.closed u hu v huv

/-- Phase B, a slot that adds no vertex. -/
theorem JB.next_skip {Dn : Finset ℕ} {f : ℕ} {c c' : Config} (hJ : JB d W Dn f c)
    (hi : c.nreg 6 < c.nreg 7) (hcase : 0 < wt d (c.nreg 6) → c.nmem (tgt d (c.nreg 6)) = 1)
    (hwb : WordsBounded W c') (hC : KeepsConsts c c') (h6 : c'.nreg 6 = c.nreg 6 + 1)
    (h7 : c'.nreg 7 = c.nreg 7) (h11 : c'.nreg 11 = c.nreg 11)
    (hout : c'.output = c.output) (hmem : c'.nmem = c.nmem) : JB d W Dn f c' := by
  have hs : stk d c' = stk d c := by funext k; simp [stk, hmem]
  refine ⟨hwb, consts_of_frame hJ.consts hC, hJ.f_lt, hJ.f_notMem, hmem ▸ hJ.f_mark,
    h7.trans hJ.r7, by have := hJ.r6_ge; omega, by omega, fun g hg => hmem ▸ hJ.m01 g hg,
    fun u hu => hmem ▸ hJ.done_sub u hu, fun k hk => ?_, fun k hk l hl => ?_,
    fun g hg h1 h2 => ?_, fun g hg => hmem ▸ hJ.src g hg, fun g hg h1 => hJ.reach g hg (hmem ▸ h1),
    fun u hu v huv => hmem ▸ hJ.closed u hu v huv, fun i h1 h2 h3 => ?_, hout.trans hJ.out⟩
  · rw [h11] at hk; rw [hs, hmem]; exact hJ.stk_mem k hk
  · rw [h11] at hk hl; rw [hs]; exact hJ.stk_inj k hk l hl
  · obtain ⟨k, hk, he⟩ := hJ.cover g hg (hmem ▸ h1) h2; exact ⟨k, h11 ▸ hk, hs ▸ he⟩
  · rw [hmem]; rw [h6] at h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
    · exact hJ.closed_f i h1 h2 h3
    · exact hcase h3

/-- Phase B, an arc slot to an unmarked vertex: the vertex is marked and pushed. -/
theorem JB.next_mark (he : REnc d W) {Dn : Finset ℕ} {f : ℕ} {c c' : Config}
    (hJ : JB d W Dn f c) (hi : c.nreg 6 < c.nreg 7) (hw : 0 < wt d (c.nreg 6))
    (h0 : c.nmem (tgt d (c.nreg 6)) = 0)
    (hwb : WordsBounded W c') (hC : KeepsConsts c c') (h6 : c'.nreg 6 = c.nreg 6 + 1)
    (h7 : c'.nreg 7 = c.nreg 7) (h11 : c'.nreg 11 = c.nreg 11 + 1)
    (hout : c'.output = c.output)
    (hmem : c'.nmem = upd (upd c.nmem (tgt d (c.nreg 6)) 1) (nv d + c.nreg 11)
      (tgt d (c.nreg 6))) : JB d W Dn f c' := by
  have hm : c.nreg 6 < ns d := by
    have := off_le_off_of_mono he.off_mono (u := f + 1) (v := nv d) hJ.f_lt le_rfl
    rw [he.off_last, ← hJ.r7] at this; omega
  have hgn : tgt d (c.nreg 6) < nv d := he.arc_tgt _ hm hw
  have harc : RArc d f (tgt d (c.nreg 6)) := ⟨hJ.f_lt, c.nreg 6, hJ.r6_ge, hJ.r7 ▸ hi, hw, rfl⟩
  generalize hg : tgt d (c.nreg 6) = g at h0 hmem hgn harc
  have hne : ∀ k < c.nreg 11, stk d c k ≠ g := fun k hk h => by
    have := (hJ.stk_mem k hk).2.1; rw [h] at this; omega
  have hstn : ∀ k < c.nreg 11, stk d c k < nv d := fun k hk => (hJ.stk_mem k hk).1
  have hlow : ∀ x < nv d, c'.nmem x = if x = g then 1 else c.nmem x := fun x hx => by
    rw [hmem, upd_other _ _ _ (by omega), upd_apply]
  have hs : ∀ k, stk d c' k = if k = c.nreg 11 then g else stk d c k := by
    intro k; simp only [stk, hmem, upd_apply]
    by_cases hk : k = c.nreg 11
    · simp [hk]
    · simp only [hk, ↓reduceIte, show nv d + k ≠ nv d + c.nreg 11 by omega,
        show nv d + k ≠ g by omega]
  have hgf : g ≠ f := fun h => by have := hJ.f_mark; rw [← h] at this; omega
  have hgD : g ∉ Dn := fun h => by have := (hJ.done_sub g h).2; omega
  have hmono : ∀ x < nv d, c.nmem x = 1 → c'.nmem x = 1 := fun x hx h1 => by
    rw [hlow x hx]; split_ifs <;> simp [h1]
  refine ⟨hwb, consts_of_frame hJ.consts hC, hJ.f_lt, hJ.f_notMem,
    hmono f hJ.f_lt hJ.f_mark, h7.trans hJ.r7, by have := hJ.r6_ge; omega, by omega,
    fun x hx => ?_, fun u hu => ⟨(hJ.done_sub u hu).1, hmono u (hJ.done_sub u hu).1
      (hJ.done_sub u hu).2⟩, fun k hk => ?_, fun k hk l hl => ?_, fun x hx h1 h2 => ?_,
    fun x hx => hmono x hx.1 (hJ.src x hx), fun x hx h1 => ?_, fun u hu v huv => ?_,
    fun i h1 h2 h3 => ?_, hout.trans hJ.out⟩
  · rw [hlow x hx]; split_ifs
    · simp
    · exact hJ.m01 x hx
  · rw [h11] at hk; rw [hs]
    split_ifs with h
    · refine ⟨hgn, by rw [hlow g hgn]; simp, ?_⟩
      simp only [mem_insert, not_or]; exact ⟨hgf, hgD⟩
    · have := hJ.stk_mem k (by omega)
      exact ⟨this.1, hmono _ this.1 this.2.1, this.2.2⟩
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
  · rw [hlow x hx] at h1
    by_cases hxg : x = g
    · subst hxg
      obtain ⟨s, hs, hr⟩ := hJ.reach f hJ.f_lt hJ.f_mark
      exact ⟨s, hs, hr.tail harc⟩
    · simp only [hxg, ↓reduceIte] at h1; exact hJ.reach x hx h1
  · have hv : v < nv d := by
      obtain ⟨-, i, h1, h2, h3, rfl⟩ := huv
      have := off_le_off_of_mono he.off_mono (u := u + 1) (v := nv d)
        (hJ.done_sub u hu).1 le_rfl
      rw [he.off_last] at this
      exact he.arc_tgt i (by omega) h3
    exact hmono v hv (hJ.closed u hu v huv)
  · rw [h6] at h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
    · have := hJ.closed_f i h1 h2 h3
      have hin : tgt d i < nv d := by
        have := off_le_off_of_mono he.off_mono (u := f + 1) (v := nv d) hJ.f_lt le_rfl
        rw [he.off_last] at this
        exact he.arc_tgt i (by rw [hJ.r7] at hi; omega) h3
      exact hmono _ hin this
    · rw [hg, hlow g hgn]; simp

theorem JB.sp_lt {Dn : Finset ℕ} {f : ℕ} {c : Config} (hJ : JB d W Dn f c) {g : ℕ}
    (hg : g < nv d) (h0 : c.nmem g = 0) : c.nreg 11 < nv d :=
  sp_lt_nv (g := g) (fun k hk => ⟨(hJ.stk_mem k hk).1, fun h => by
    have := (hJ.stk_mem k hk).2.1; rw [h] at this; omega⟩) hJ.stk_inj hg

theorem slotR_exec (he : REnc d W) {Dn : Finset ℕ} {f : ℕ} (c : Config) (hJ : JB d W Dn f c)
    (hi : c.nreg 6 < c.nreg 7) :
    ∃ c' k, Exec (inp d) W slotR c c' k ∧ JB d W Dn f c' ∧
      (c'.nreg 7 - c'.nreg 6) * 16 + k + 2 ≤ (c.nreg 7 - c.nreg 6) * 16 := by
  have hs := he.size
  have hc := hJ.wb
  have hC := hJ.consts
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hJ.consts
  have hm : c.nreg 6 < ns d := by
    have := off_le_off_of_mono he.off_mono (u := f + 1) (v := nv d) hJ.f_lt le_rfl
    rw [he.off_last] at this; have := hJ.r7; omega
  have e₁ := readSlot_exec' he.word_le he.size c hc hC hm
  have hw₁ := e₁.wb_right
  unfold slotR
  refine spec_seq ⟨_, 5, e₁, ?_⟩
  unfold afterRead at hw₁ ⊢
  refine spec_seq ?_
  have hK : ∀ c' : Config, (∀ r, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 14 ∨ r = 16 →
      c'.nreg r = c.nreg r) → KeepsConsts c c' := fun _ h => h
  by_cases hwt : 0 < wt d (c.nreg 6)
  · have hgn : tgt d (c.nreg 6) < nv d := he.arc_tgt _ hm hwt
    refine spec_ifLtN_true (by config_simp; omega) ?_
    refine spec_seq ⟨_, 1, Exec.loadN hw₁ 9 8, ?_⟩
    have hw₂ := (Exec.loadN (P := inp d) hw₁ 9 8).wb_right
    config_simp at hw₂
    config_simp
    rcases hJ.m01 _ hgn with hz | hz
    · have hsp := hJ.sp_lt hgn hz
      refine spec_ifLtN_false (by config_simp; omega) ?_
      unfold mark push
      refine spec_seq ?_
      have e3 := Exec.storeN (P := inp d) (W := W) hw₂ 8 1
      have hw3 := e3.wb_right
      refine ⟨_, 1, e3, ?_⟩
      exec_block
      · config_simp; omega
      · config_simp; omega
      refine spec_instr (Exec.addN ‹_› _ _ _ (by config_simp; omega)) fun hw => ?_
      refine ⟨hJ.next_mark he hi hwt hz hw (hK _ fun r hr => ?_) ?_ ?_ ?_ rfl ?_, ?_⟩
      · config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      all_goals config_simp
      · rw [h1]
      · rw [h1]
      · rw [h1, h2]
      · omega
    · refine spec_ifLtN_true (by config_simp; omega) ?_
      refine spec_skip hw₂ ?_
      refine spec_instr (Exec.addN hw₂ _ _ _ (by config_simp; omega)) fun hw => ?_
      refine ⟨hJ.next_skip hi (fun _ => hz) hw (hK _ fun r hr => ?_) ?_ ?_ ?_ rfl rfl, ?_⟩
      · config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      all_goals config_simp
      · rw [h1]
      · omega
  · refine spec_ifLtN_false (by config_simp; omega) ?_
    refine spec_skip hw₁ ?_
    refine spec_instr (Exec.addN hw₁ _ _ _ (by config_simp; omega)) fun hw => ?_
    refine ⟨hJ.next_skip hi (fun h => absurd h hwt) hw (hK _ fun r hr => ?_) ?_ ?_ ?_ rfl rfl,
      ?_⟩
    · config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals config_simp
    · rw [h1]
    · omega

/-- Popping the top `f` of the stack. -/
theorem IB.toJB (he : REnc d W) {Dn : Finset ℕ} {c c' : Config} (hI : IB d W Dn c) (hsp : 0 < c.nreg 11)
    (hwb : WordsBounded W c') (hC : KeepsConsts c c') (h11 : c'.nreg 11 = c.nreg 11 - 1)
    (h6 : c'.nreg 6 = off d (stk d c (c.nreg 11 - 1)))
    (h7 : c'.nreg 7 = off d (stk d c (c.nreg 11 - 1) + 1))
    (hout : c'.output = c.output) (hmem : c'.nmem = c.nmem) :
    JB d W Dn (stk d c (c.nreg 11 - 1)) c' := by
  set f := stk d c (c.nreg 11 - 1) with hf
  have hfm := hI.stk_mem _ (show c.nreg 11 - 1 < c.nreg 11 by omega)
  have hs : stk d c' = stk d c := by funext k; simp [stk, hmem]
  have hne : ∀ k < c.nreg 11 - 1, stk d c k ≠ f := fun k hk h =>
    absurd (hI.stk_inj k (by omega) _ (by omega) h) (by omega)
  refine ⟨hwb, consts_of_frame hI.consts hC, hfm.1, hfm.2.2, hmem ▸ hfm.2.1, h7, h6.ge,
    by rw [h6, h7]; exact he.off_mono _ hfm.1, fun g hg => hmem ▸ hI.m01 g hg, fun u hu => hmem ▸ hI.done_sub u hu,
    fun k hk => ?_, fun k hk l hl => ?_, fun g hg h1 h2 => ?_, fun g hg => hmem ▸ hI.src g hg,
    fun g hg h1 => hI.reach g hg (hmem ▸ h1), fun u hu v huv => hmem ▸ hI.closed u hu v huv,
    fun i h1 h2 _ => by omega, hout.trans hI.out⟩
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

theorem IB.sp_le {Dn : Finset ℕ} {c : Config} (hI : IB d W Dn c) : c.nreg 11 ≤ nv d := by
  have := sp_le_card (S := range (nv d)) (fun k hk => mem_range.2 (hI.stk_mem k hk).1) hI.stk_inj
  simpa using this

theorem popR_exec (he : REnc d W) {Dn : Finset ℕ} (c : Config) (hI : IB d W Dn c)
    (hsp : 0 < c.nreg 11) :
    ∃ c' k, Exec (inp d) W popR c c' k ∧ JB d W Dn (stk d c (c.nreg 11 - 1)) c' ∧ k = 7 := by
  have hs := he.size
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI.consts
  have hspn := hI.sp_le
  have hfn := (hI.stk_mem _ (show c.nreg 11 - 1 < c.nreg 11 by omega)).1
  have hst : c.nmem (c.nreg 2 + (c.nreg 11 - c.nreg 1)) = stk d c (c.nreg 11 - 1) := by
    rw [h1, h2]; rfl
  unfold popR
  exec_block
  · config_simp; omega
  · config_simp; rw [hst]; omega
  · exact he.word_le _
  · config_simp; rw [hst]; omega
  · exact he.word_le _
  refine ⟨hI.toJB he hsp ‹_› (fun r hr => ?_) ?_ ?_ ?_ rfl rfl, rfl⟩
  · config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  all_goals config_simp
  · rw [h1]
  · rw [hst]; simp only [inp, off, word, h3]; congr 1; omega
  · rw [hst]; simp only [inp, off, word, h3, h1]; congr 1; omega

/-- The potential of phase B. -/
def ΦB (d : List ℕ) (Dn : Finset ℕ) : ℕ :=
  12 * (range (nv d) \ Dn).card + 16 * ∑ u ∈ range (nv d) \ Dn, nslots d u

theorem ΦB_insert {Dn : Finset ℕ} {f : ℕ} (hf : f ∈ range (nv d) \ Dn) :
    ΦB d Dn = ΦB d (insert f Dn) + 12 + 16 * nslots d f := by
  unfold ΦB
  rw [sdiff_insert_eq hf, sum_insert (by simp), card_insert_of_notMem (by simp)]
  ring

theorem ΦB_le (he : REnc d W) (Dn : Finset ℕ) : ΦB d Dn ≤ 12 * nv d + 16 * ns d := by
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

/-- One round of phase B. -/
theorem roundB_exec (he : REnc d W) {Dn : Finset ℕ} (c : Config) (hI : IB d W Dn c)
    (hsp : c.nreg 0 < c.nreg 11) :
    ∃ Dn' c' k, Exec (inp d) W (.seq popR (.whileLtN 6 7 slotR)) c c' k ∧ IB d W Dn' c' ∧
      ΦB d Dn' + k + 2 ≤ ΦB d Dn := by
  rw [hI.consts.1] at hsp
  obtain ⟨c₁, k₁, e₁, hJ, rfl⟩ := popR_exec he c hI hsp
  obtain ⟨c', k₂, e₂, hJ', hend, hk₂⟩ := Exec.whileLtN_potential (a := 6) (b := 7)
    (JB d W Dn (stk d c (c.nreg 11 - 1))) (fun c => (c.nreg 7 - c.nreg 6) * 16)
    (fun c h => h.wb) (fun c hc hlt => slotR_exec he c hc hlt) hJ
  have hf : stk d c (c.nreg 11 - 1) ∈ range (nv d) \ Dn :=
    mem_sdiff.2 ⟨mem_range.2 hJ.f_lt, hJ.f_notMem⟩
  refine ⟨_, c', 7 + k₂, .seq e₁ e₂, hJ'.toIB hend, ?_⟩
  rw [ΦB_insert hf]
  have : c₁.nreg 7 - c₁.nreg 6 ≤ nslots d (stk d c (c.nreg 11 - 1)) := by
    have := hJ.r6_ge; rw [hJ.r7] at *; unfold nslots; omega
  omega

/-- **Phase B.** -/
theorem phaseB_exec (he : REnc d W) (c : Config) (hI : IB d W ∅ c) :
    ∃ Dn c' k, Exec (inp d) W (.whileLtN 0 11 (.seq popR (.whileLtN 6 7 slotR))) c c' k ∧
      IB d W Dn c' ∧ c'.nreg 11 = 0 ∧ k ≤ 12 * nv d + 16 * ns d + 2 := by
  obtain ⟨Dn, c', k, e, hI', hn, hk⟩ := Exec.whileLtN_ghost (a := 0) (b := 11) (IB d W)
    (fun Dn _ => ΦB d Dn) (fun _ _ h => h.wb) (fun Dn c hc hlt => roundB_exec he c hc hlt) hI
  refine ⟨Dn, c', k, e, hI', ?_, ?_⟩
  · rw [hI'.consts.1] at hn; omega
  · have := ΦB_le he (d := d) ∅; omega

/-- At the end of phase B the marked vertices are those reachable from a source. -/
theorem IB.mark_iff {Dn : Finset ℕ} {c : Config} (hI : IB d W Dn c)
    (h11 : c.nreg 11 = 0) {g : ℕ} (hg : g < nv d) :
    c.nmem g = 1 ↔ ∃ s, IsSrc d s ∧ Relation.ReflTransGen (RArc d) s g := by
  constructor
  · exact hI.reach g hg
  · rintro ⟨s, hs, hr⟩
    -- the marked vertices are the scanned ones, closed under arcs
    have hdone : ∀ x < nv d, c.nmem x = 1 → x ∈ Dn := fun x hx h1 => by
      by_contra hn
      obtain ⟨k, hk, -⟩ := hI.cover x hx h1 hn
      omega
    induction hr with
    | refl => exact hI.src s hs
    | tail _ hbc ih =>
      have hb := ih (by
        obtain ⟨hb, -⟩ := hbc; exact hb)
      exact hI.closed _ (hdone _ hbc.1 hb) _ hbc

open Classical in
/-- The state during phase C; the marks `Mf` are fixed. -/
structure IC (d : List ℕ) (W : ℕ) (Mf : ℕ → ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  consts : Consts d c
  v_le : c.nreg 5 ≤ nv d
  mem : c.nmem = Mf
  m01 : ∀ g < nv d, Mf g = 0 ∨ Mf g = 1
  r12 : c.nreg 12 = if ∀ g < c.nreg 5, IsTgt d g → Mf g = 1 then 1 else 0
  out : c.output = []

theorem vertC_exec (he : REnc d W) {Mf : ℕ → ℕ} (c : Config) (hI : IC d W Mf c)
    (hv : c.nreg 5 < nv d) :
    ∃ c' k, Exec (inp d) W vertC c c' k ∧ IC d W Mf c' ∧ (nv d - c'.nreg 5) * 11 + k + 2 ≤
      (nv d - c.nreg 5) * 11 := by
  classical
  have hs := he.size
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI.consts
  have hfl : (inp d).data.getD (c.nreg 5 + c.nreg 14) 0 = flag d (c.nreg 5) := by
    simp only [inp, flag, word, h14]; congr 1; omega
  -- the answer after one more vertex
  have hstep : ∀ b : Prop, [Decidable b] → (b ↔ (IsTgt d (c.nreg 5) → Mf (c.nreg 5) = 1)) →
      ((∀ g < c.nreg 5 + 1, IsTgt d g → Mf g = 1) ↔
        (∀ g < c.nreg 5, IsTgt d g → Mf g = 1) ∧ b) := by
    intro b _ hb
    rw [hb]
    constructor
    · intro h; exact ⟨fun g hg => h g (by omega), h _ (by omega)⟩
    · rintro ⟨h, h'⟩ g hg
      rcases Nat.lt_succ_iff_lt_or_eq.1 hg with hg | rfl
      · exact h g hg
      · exact h'
  have hK : ∀ c' : Config, (∀ r, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 14 ∨ r = 16 →
      c'.nreg r = c.nreg r) → KeepsConsts c c' := fun _ h => h
  unfold vertC
  refine spec_seq ?_
  exec_block
  · omega
  · exact he.word_le _
  refine spec_seq ?_
  config_simp
  simp only [hfl] at *
  -- the common conclusion: only `r5` and `r12` change
  have fin : ∀ (c' : Config) (k : ℕ), WordsBounded W c' → KeepsConsts c c' →
      c'.nreg 5 = c.nreg 5 + 1 → c'.nmem = c.nmem → c'.output = c.output →
      ((IsTgt d (c.nreg 5) → Mf (c.nreg 5) = 1) →
        c'.nreg 12 = c.nreg 12) →
      (¬ (IsTgt d (c.nreg 5) → Mf (c.nreg 5) = 1) → c'.nreg 12 = 0) → k + 2 ≤ 11 →
      IC d W Mf c' ∧ (nv d - c'.nreg 5) * 11 + k + 2 ≤ (nv d - c.nreg 5) * 11 := by
    intro c' k hw hC h5 hm ho hy hn hk
    refine ⟨⟨hw, consts_of_frame hI.consts hC, by omega, hm.trans hI.mem, hI.m01, ?_,
      ho.trans hI.out⟩, by omega⟩
    rw [h5]
    by_cases hb : IsTgt d (c.nreg 5) → Mf (c.nreg 5) = 1
    · rw [hy hb, hI.r12]
      exact if_congr ((hstep _ Iff.rfl).trans (and_iff_left hb)).symm rfl rfl
    · rw [hn hb]
      have : ¬ ∀ g < c.nreg 5 + 1, IsTgt d g → Mf g = 1 := fun h => hb (h _ (by omega))
      simp [this]
  have hmem := hI.mem
  by_cases hf0 : 0 < flag d (c.nreg 5)
  · refine spec_ifLtN_true (by config_simp; omega) ?_
    by_cases hf1 : flag d (c.nreg 5) < 2
    · have htg : IsTgt d (c.nreg 5) := ⟨hv, by omega⟩
      refine spec_ifLtN_true (by config_simp; omega) ?_
      refine spec_seq ⟨_, 1, Exec.loadN ‹_› 9 5, ?_⟩
      have hw₂ := (Exec.loadN (P := inp d) ‹WordsBounded W _› 9 5).wb_right
      config_simp at hw₂
      config_simp
      rcases hI.m01 _ hv with hz | hz
      · refine spec_ifLtN_false (by config_simp; rw [hmem]; omega) ?_
        refine spec_instr (Exec.copyN hw₂ 12 0) fun hw₃ => ?_
        refine spec_instr (Exec.addN hw₃ _ _ _ (by config_simp; omega)) fun hw => ?_
        exact fin _ _ hw (hK _ fun r hr => by
          config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          (by config_simp; rw [h1]) (by config_simp) (by config_simp)
          (fun h => absurd (h htg) (by omega)) (fun _ => by config_simp; exact h0)
          (by omega)
      · refine spec_ifLtN_true (by config_simp; rw [hmem]; omega) ?_
        refine spec_skip hw₂ ?_
        refine spec_instr (Exec.addN hw₂ _ _ _ (by config_simp; omega)) fun hw => ?_
        exact fin _ _ hw (hK _ fun r hr => by
          config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          (by config_simp; rw [h1]) (by config_simp) (by config_simp)
          (fun _ => by config_simp) (fun h => absurd (fun _ => hz) h) (by omega)
    · have htg : ¬ IsTgt d (c.nreg 5) := fun h => hf1 (by rw [h.2]; omega)
      refine spec_ifLtN_false (by config_simp; omega) ?_
      refine spec_skip ‹_› ?_
      refine spec_instr (Exec.addN ‹_› _ _ _ (by config_simp; omega)) fun hw => ?_
      exact fin _ _ hw (hK _ fun r hr => by
        config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by config_simp; rw [h1]) (by config_simp) (by config_simp)
        (fun _ => by config_simp) (fun h => absurd (fun h' => absurd h' htg) h) (by omega)
  · have htg : ¬ IsTgt d (c.nreg 5) := fun h => hf0 (by rw [h.2]; omega)
    refine spec_ifLtN_false (by config_simp; omega) ?_
    refine spec_skip ‹_› ?_
    refine spec_instr (Exec.addN ‹_› _ _ _ (by config_simp; omega)) fun hw => ?_
    exact fin _ _ hw (hK _ fun r hr => by
      config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (by config_simp; rw [h1]) (by config_simp) (by config_simp)
      (fun _ => by config_simp) (fun h => absurd (fun h' => absurd h' htg) h) (by omega)

/-- **Phase C.** -/
theorem phaseC_exec (he : REnc d W) {Mf : ℕ → ℕ} (c : Config) (hI : IC d W Mf c) :
    ∃ c' k, Exec (inp d) W (.whileLtN 5 2 vertC) c c' k ∧ IC d W Mf c' ∧ c'.nreg 5 = nv d ∧
      k ≤ (nv d - c.nreg 5) * 11 + 2 := by
  obtain ⟨c', k, e, hI', hn, hk⟩ := Exec.whileLtN_potential (a := 5) (b := 2) (IC d W Mf)
    (fun c => (nv d - c.nreg 5) * 11) (fun c h => h.wb)
    (fun c hc hlt => vertC_exec he c hc (by rwa [hc.consts.2.2.1] at hlt)) hI
  refine ⟨c', k, e, hI', ?_, hk⟩
  have := hI'.v_le
  rw [hI'.consts.2.2.1] at hn
  omega

end blocks

section main
variable {d : List ℕ} {W : ℕ}

/-- **The search runs in `O(n + m)` steps and decides whether all targets are reached.** -/
theorem search_exec (he : REnc d W) :
    ∃ c' k, Exec (inp d) W search initConfig c' k ∧ c'.output = answer d ∧
      k ≤ 33 * nv d + 16 * ns d + 21 := by
  classical
  obtain ⟨c₁, k₁, e₁, hw₁, hC₁, h5₁, h11₁, hm₁, ho₁, rfl⟩ := init_exec' he
  have hIA : IA d W c₁ :=
    ⟨hw₁, hC₁, by omega, fun g _ => by rw [hm₁, h5₁]; simp, fun k hk => by omega,
      fun k hk => by omega, fun g hg => by omega, ho₁⟩
  obtain ⟨c₂, k₂, e₂, hI₂, h5₂, hk₂⟩ := phaseA_exec he c₁ hIA
  obtain ⟨Dn, c₃, k₃, e₃, hI₃, h11₃, hk₃⟩ := phaseB_exec he c₂ (hI₂.toIB h5₂)
  -- reset `r5` and set the answer to `1`
  have hw₃ := hI₃.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI₃.consts
  have e₄ := Exec.seq (Exec.copyN (P := inp d) hw₃ 5 0)
    (Exec.seq (Exec.copyN (P := inp d) (Exec.copyN (P := inp d) hw₃ 5 0).wb_right 12 1)
      (Exec.skip (Exec.copyN (P := inp d) (Exec.copyN (P := inp d) hw₃ 5 0).wb_right
        12 1).wb_right))
  set c₄ := { ({ c₃ with nreg := upd c₃.nreg 5 (c₃.nreg 0) } : Config) with
    nreg := upd (upd c₃.nreg 5 (c₃.nreg 0)) 12 (c₃.nreg 1) } with hc₄
  have hIC : IC d W c₃.nmem c₄ := by
    refine ⟨(Exec.copyN (P := inp d) (Exec.copyN (P := inp d) hw₃ 5 0).wb_right 12 1).wb_right,
      consts_of_frame hI₃.consts fun r hr => ?_, ?_, rfl, hI₃.m01, ?_, hI₃.out⟩
    · simp only [hc₄]
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp [hc₄, h0]
    · simp [hc₄, h0, h1]
  obtain ⟨c₅, k₅, e₅, hI₅, h5₅, hk₅⟩ := phaseC_exec he c₄ hIC
  have hw₅ := hI₅.wb
  refine ⟨_, _, Exec.seq e₁ (Exec.seq e₂ (Exec.seq e₃ (Exec.seq e₄
    (Exec.seq e₅ (Exec.outN hw₅ 12))))), ?_, ?_⟩
  · show c₅.output ++ [c₅.nreg 12] = answer d
    rw [hI₅.out, hI₅.r12, h5₅]
    have : (∀ g < nv d, IsTgt d g → c₃.nmem g = 1) ↔ AllReached d := by
      constructor
      · intro h g hg; exact (hI₃.mark_iff h11₃ hg.1).1 (h g hg.1 hg)
      · intro h g hgn hg; exact (hI₃.mark_iff h11₃ hgn).2 (h g hg)
    simp only [answer, this, List.nil_append]
  · have := Nat.sub_le (nv d) (c₂.nreg 5)
    have := Nat.sub_le (nv d) (c₄.nreg 5)
    have := Nat.sub_le (nv d) (c₁.nreg 5)
    omega

/-- **Reachability on the machine**: on a well-formed input with `n` vertices and `m` slots, the
compiled program halts within `33 n + 16 m + 22` steps, all words bounded by `W`, with output
`[1]` if every target is reachable from a source and `[0]` otherwise. -/
theorem search_runsWithin (he : REnc d W) :
    RunsWithin (compile search 0 ++ [Instr.halt]) (inp d) W (33 * nv d + 16 * ns d + 22)
      (answer d) := by
  obtain ⟨c', k, e, hout, hk⟩ := search_exec he
  obtain ⟨k', hk', h1, h2⟩ := runsWithin_of_exec_output e hout
  exact ⟨k', by omega, h1, h2⟩

end main

end Search

end ClarFries
