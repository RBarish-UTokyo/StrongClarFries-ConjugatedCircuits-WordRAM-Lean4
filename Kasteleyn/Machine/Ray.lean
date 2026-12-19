module

public import Kasteleyn.Machine.Orient

/-!
# A path to the root face in the search tree of the dual graph, on the machine

The program `Orient.ray` reads the input of `Orient.orient` followed by a target face `t`
(the word after the dart table). It runs the same breadth-first search of the dual graph from
the root face and then follows the parent darts from `t` to the root, counting how often each
slot is used. It prints these counts slot by slot, within `O(F + S)` steps
(`Orient.ray_runsWithin`). The slots used form a walk `SPath` from `t` to the root: each slot
lies in the current face and leads to the face across it.

Memory: as in `orient`, and the counts at `S + 3F + i`.
-/

@[expose] public section

namespace Kasteleyn

namespace Orient

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs Finset

/-- The target face: the word after the dart table. -/
def target (d : List ℕ) : ℕ := word d (4 + nf d + 3 * nd d)

/-- A walk of slots from face `u` to face `v`: each slot lies in the current face and leads to
the face across it. -/
def SPath (d : List ℕ) : ℕ → List ℕ → ℕ → Prop
  | u, [], v => u = v
  | u, i :: L, v => InFace d u i ∧ SPath d (tg d i) L v

theorem SPath.snoc {d : List ℕ} {i : ℕ} :
    ∀ {u v : ℕ} {L : List ℕ}, SPath d u L v → InFace d v i → SPath d u (L ++ [i]) (tg d i)
  | _, _, [], h, hi => by simp only [SPath] at h; subst h; exact ⟨hi, rfl⟩
  | _, _, _ :: _, h, hi => ⟨h.1, SPath.snoc h.2 hi⟩

/-! ### The program -/

/-- The base `r24 = S + 3F` of the counts; `r9 = 0`. -/
def rsetup : Stmt := block [.addN 24 7 2, .copyN 9 0]

/-- Clear the count of slot `r9`. -/
def rclear : Stmt := block [.addN 10 24 9, .storeN 10 0, .addN 9 9 1]

/-- Read the target face into `r25`; `r21 = 0`. -/
def rstart : Stmt := block [.mulN 10 3 5, .addN 10 10 4, .readIn 25 10, .copyN 21 0]

/-- Follow the parent dart `r16` of the face `r25`, counting it. -/
def wstep : Stmt := block [.addN 10 6 25, .loadN 16 10, .addN 10 24 16, .loadN 17 10,
  .addN 17 17 1, .storeN 10 17, .mulN 10 16 5, .addN 10 10 4, .readIn 25 10]

/-- One step of the walk, unless the root is reached. -/
def walk : Stmt := .seq (.ifLtN 25 8 wstep (.ifLtN 8 25 wstep .skip)) (.instr (.addN 21 21 1))

/-- Print the count of slot `r9`. -/
def rout : Stmt := block [.addN 10 24 9, .loadN 10 10, .outN 10, .addN 9 9 1]

/-- **The path to the root.** -/
def ray : Stmt :=
  .seq setup <| .seq (.whileLtN 9 3 iniStep) <| .seq bfsStart <|
  .seq (.whileLtN 12 11 (.seq deq (.whileLtN 14 15 slot))) <|
  .seq rsetup <| .seq (.whileLtN 9 3 rclear) <| .seq rstart <| .seq (.whileLtN 21 2 walk) <|
  .seq (.instr (.copyN 9 0)) (.whileLtN 9 3 rout)

/-! ### Invariants -/

/-- The state of the clearing loop, from the end `c₀` of the search. -/
structure IC (d : List ℕ) (W : ℕ) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  regs : ORegs d c
  r24 : c.nreg 24 = nd d + 3 * nf d
  r9 : c.nreg 9 ≤ nd d
  lo : ∀ a < nd d + 3 * nf d, c.nmem a = c₀.nmem a
  clr : ∀ i < c.nreg 9, c.nmem (nd d + 3 * nf d + i) = 0
  out : c.output = []

/-- The state of the walk after `n` steps. -/
structure IW (d : List ℕ) (W : ℕ) (c₀ c : Config) (n : ℕ) : Prop where
  wb : WordsBounded W c
  regs : ORegs d c
  r24 : c.nreg 24 = nd d + 3 * nf d
  lo : ∀ a < nd d + 3 * nf d, c.nmem a = c₀.nmem a
  cur : ∃ k < nf d, qu d c₀ k = c.nreg 25 ∧ (k = 0 ∨ k + n < nf d)
  path : ∃ L : List ℕ, SPath d (target d) L (c.nreg 25) ∧ L.length ≤ n ∧
    ∀ i < nd d, c.nmem (nd d + 3 * nf d + i) = L.count i
  out : c.output = []

/-- The state of the output loop. -/
structure IRo (d : List ℕ) (W : ℕ) (w : ℕ → ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  regs : ORegs d c
  r24 : c.nreg 24 = nd d + 3 * nf d
  r9 : c.nreg 9 ≤ nd d
  mem : ∀ i < nd d, c.nmem (nd d + 3 * nf d + i) = w i
  out : c.output = (List.range (c.nreg 9)).map w

section ray
variable {d : List ℕ} {W : ℕ}

theorem IW.of_regs {c₀ c c' : Config} {n : ℕ} (hI : IW d W c₀ c n) (hw : WordsBounded W c')
    (hr : ∀ r, r ≠ 21 → c'.nreg r = c.nreg r) (hm : c'.nmem = c.nmem)
    (ho : c'.output = c.output) : IW d W c₀ c' n := by
  have h25 := hr 25 (by omega)
  refine ⟨hw, oregs_of hI.regs fun r hr' => hr r (by omega), by rw [hr 24 (by omega), hI.r24],
    fun a ha => by rw [hm, hI.lo a ha], by rw [h25]; exact hI.cur, ?_, by rw [ho, hI.out]⟩
  obtain ⟨L, h1, h2, h3⟩ := hI.path
  exact ⟨L, by rw [h25]; exact h1, h2, fun i hi => by rw [hm, h3 i hi]⟩

theorem rsetup_exec (he : OEnc d W) {c₀ : Config} (hB : IB d W c₀) :
    ∃ c k, Exec (inp d) W rsetup c₀ c k ∧ IC d W c₀ c ∧ k = 2 := by
  have hs := he.size
  have hc := hB.wb
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h20⟩ := hB.regs
  unfold rsetup
  exec_block
  · rw [h7, h2]; omega
  refine ⟨⟨‹_›, oregs_of hB.regs fun r hr => ?_, by config_simp; rw [h7, h2]; omega,
    by config_simp; rw [h0]; omega, fun a _ => rfl, fun i hi => ?_, hB.out⟩, rfl⟩
  · config_simp
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · config_simp at hi; rw [h0] at hi; omega

theorem rclear_exec (he : OEnc d W) {c₀ : Config} (c : Config) (hI : IC d W c₀ c)
    (hlt : c.nreg 9 < c.nreg 3) :
    ∃ c' k, Exec (inp d) W rclear c c' k ∧ IC d W c₀ c' ∧
      (nd d - c'.nreg 9) * 5 + k + 2 ≤ (nd d - c.nreg 9) * 5 := by
  have hs := he.size
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h20⟩ := hI.regs
  have h24 := hI.r24
  rw [h3] at hlt
  unfold rclear
  exec_block
  · rw [h24]; omega
  · config_simp; rw [h1]; omega
  refine ⟨⟨‹_›, oregs_of hI.regs fun r hr => ?_, by config_simp; exact h24,
    by config_simp; rw [h1]; omega, fun a ha => ?_, fun i hi => ?_, by config_simp; exact hI.out⟩,
    by config_simp; rw [h1]; omega⟩
  · config_simp
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · config_simp; rw [upd_other _ _ _ (by rw [h24]; omega)]; exact hI.lo a ha
  · config_simp at hi; config_simp; rw [h1] at hi
    rw [upd_apply, h24, h0]
    split_ifs with e
    · rfl
    · exact hI.clr i (by omega)

theorem rstart_exec (he : OEnc d W) {c₀ : Config} (hall : ∀ v < nf d, ∃ k < nf d, qu d c₀ k = v)
    (ht : target d < nf d) (c : Config) (hI : IC d W c₀ c) (hend : ¬ c.nreg 9 < c.nreg 3) :
    ∃ c' k, Exec (inp d) W rstart c c' k ∧ IW d W c₀ c' (c'.nreg 21) ∧ c'.nreg 21 = 0 ∧
      k = 4 := by
  have hs := he.size
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h20⟩ := hI.regs
  have h9 : c.nreg 9 = nd d := by have := hI.r9; rw [h3] at hend; omega
  have htw : (inp d).data.getD (c.nreg 3 * c.nreg 5 + c.nreg 4) 0 = target d := by
    simp only [inp, target, word, h3, h5, h4]; congr 1; omega
  unfold rstart
  exec_block
  · rw [h3, h5]; omega
  · config_simp; rw [h3, h5, h4]; omega
  · config_simp; exact he.word_le _
  simp only [htw] at *
  obtain ⟨k, hk, hqk⟩ := hall _ ht
  refine ⟨⟨‹_›, oregs_of hI.regs fun r hr => ?_, by config_simp; exact hI.r24,
    fun a ha => by config_simp; exact hI.lo a ha, ⟨k, hk, by config_simp; exact hqk, ?_⟩,
    ⟨[], by config_simp; rfl, by simp, fun i hi => ?_⟩, by config_simp; exact hI.out⟩,
    by config_simp; exact h0, by first | rfl | trivial⟩
  · config_simp
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · config_simp; rw [h0]; omega
  · config_simp; rw [hI.clr i (by omega)]; simp

theorem wstep_exec (he : OEnc d W) {c₀ : Config} (hB : IB d W c₀) (hF : c₀.nreg 11 = nf d)
    (c : Config) (hI : IW d W c₀ c (c.nreg 21)) (h21 : c.nreg 21 < nf d)
    (hne : c.nreg 25 ≠ root d) :
    ∃ c' k, Exec (inp d) W wstep c c' k ∧ IW d W c₀ c' (c.nreg 21 + 1) ∧
      (∀ r, r ≠ 10 → r ≠ 16 → r ≠ 17 → r ≠ 25 → c'.nreg r = c.nreg r) ∧ k = 9 := by
  have hs := he.size
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h20⟩ := hI.regs
  have h24 := hI.r24
  obtain ⟨k, hk, hqk, hk'⟩ := hI.cur
  have hk0 : k ≠ 0 := fun e => hne (by rw [← hqk, e, hB.q0.2])
  have hkr : k + c.nreg 21 < nf d := hk'.resolve_left hk0
  have hv := hB.q_lt k (by rw [hF]; exact hk)
  obtain ⟨hpF, k', hk'', htp⟩ := hB.par_ok k (by omega) (by rw [hF]; exact hk)
  rw [hqk] at hv hpF htp
  obtain ⟨L, hL, hlen, hcnt⟩ := hI.path
  generalize hp : par d c₀ (c.nreg 25) = p at hpF htp
  have hpS := inFace_lt he hv hpF
  have hpm : c.nmem (c.nreg 6 + c.nreg 25) = p := by
    rw [h6, hI.lo _ (by omega), ← hp]; rfl
  have hcm : c.nmem (c.nreg 24 + p) = L.count p := by rw [h24]; exact hcnt p hpS
  have hcl : L.count p ≤ L.length := List.count_le_length
  have htw : (inp d).data.getD (p * c.nreg 5 + c.nreg 4) 0 = tg d p := by
    simp only [inp, tg, word, h5, h4]; congr 1; omega
  unfold wstep
  exec_block
  any_goals first
    | exact he.word_le _
    | (config_simp; (try rw [hpm]); (try rw [hcm]); (try rw [h24]); (try rw [h6]);
        (try rw [h5]); (try rw [h4]); (try rw [h1]); omega)
  refine ⟨⟨‹_›, oregs_of hI.regs fun r hr => ?_, by config_simp; exact h24, fun a ha => ?_,
    ⟨k', by omega, by config_simp; rw [hpm, htw]; exact htp.symm, Or.inr (by omega)⟩,
    ⟨L ++ [p], by config_simp; rw [hpm, htw]; exact hL.snoc hpF, by simp; omega, fun i hi => ?_⟩,
    by config_simp; exact hI.out⟩, fun r a b e f => ?_, by first | rfl | trivial⟩
  · config_simp
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · config_simp; rw [hpm, upd_other _ _ _ (by rw [h24]; omega)]; exact hI.lo a ha
  · config_simp; rw [hpm, upd_apply, h24, List.count_append]
    split_ifs with e
    · obtain rfl : i = p := by omega
      rw [hcnt i hi, h1]; simp
    · rw [hcnt i hi]
      have : p ≠ i := by omega
      simp [this]
  · config_simp; simp only [upd_apply, a, b, e, f, ↓reduceIte]

theorem walk_exec (he : OEnc d W) {c₀ : Config} (hB : IB d W c₀) (hF : c₀.nreg 11 = nf d)
    (c : Config) (hI : IW d W c₀ c (c.nreg 21) ∧ c.nreg 21 ≤ nf d)
    (hlt : c.nreg 21 < c.nreg 2) :
    ∃ c' k, Exec (inp d) W walk c c' k ∧ (IW d W c₀ c' (c'.nreg 21) ∧ c'.nreg 21 ≤ nf d) ∧
      (nf d - c'.nreg 21) * 15 + k + 2 ≤ (nf d - c.nreg 21) * 15 := by
  obtain ⟨hI, -⟩ := hI
  have hs := he.size
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h20⟩ := hI.regs
  rw [h2] at hlt
  have key : ∃ c₁ k₁, Exec (inp d) W (.ifLtN 25 8 wstep (.ifLtN 8 25 wstep .skip)) c c₁ k₁ ∧
      IW d W c₀ c₁ (c.nreg 21 + 1) ∧
      (∀ r, r ≠ 10 → r ≠ 16 → r ≠ 17 → r ≠ 25 → c₁.nreg r = c.nreg r) ∧ k₁ ≤ 12 := by
    rcases lt_trichotomy (c.nreg 25) (c.nreg 8) with h | h | h
    · refine spec_ifLtN_true h ?_
      obtain ⟨c₁, k₁, e₁, hI₁, hr₁, rfl⟩ := wstep_exec he hB hF c hI hlt (by have := h8; omega)
      exact ⟨c₁, _, e₁, hI₁, hr₁, by omega⟩
    · refine spec_ifLtN_false (by omega) (spec_ifLtN_false (by omega) (spec_skip hI.wb ?_))
      refine ⟨?_, fun _ _ _ _ _ => rfl, by omega⟩
      obtain ⟨k, hk, hqk, -⟩ := hI.cur
      have hk0 : k = 0 := by
        have := hB.q0
        refine hB.q_inj k (by rw [hF]; exact hk) 0 (by rw [hF]; omega) ?_
        rw [hqk, h, h8, this.2]
      refine ⟨hI.wb, hI.regs, hI.r24, hI.lo, ⟨k, hk, hqk, Or.inl hk0⟩, ?_, hI.out⟩
      obtain ⟨L, h1', h2', h3'⟩ := hI.path
      exact ⟨L, h1', by omega, h3'⟩
    · refine spec_ifLtN_false (by omega) (spec_ifLtN_true h ?_)
      obtain ⟨c₁, k₁, e₁, hI₁, hr₁, rfl⟩ := wstep_exec he hB hF c hI hlt (by have := h8; omega)
      exact ⟨c₁, _, e₁, hI₁, hr₁, by omega⟩
  obtain ⟨c₁, k₁, e₁, hI₁, hr₁, hk₁⟩ := key
  have h21₁ : c₁.nreg 21 = c.nreg 21 := hr₁ 21 (by omega) (by omega) (by omega) (by omega)
  have g1 : c₁.nreg 1 = 1 := by rw [hr₁ 1 (by omega) (by omega) (by omega) (by omega), h1]
  unfold walk
  refine spec_seq ⟨c₁, k₁, e₁, ?_⟩
  refine spec_instr (Exec.addN hI₁.wb 21 21 1 (by rw [h21₁, g1]; omega)) fun hw => ?_
  have e21 : ({ c₁ with nreg := upd c₁.nreg 21 (c₁.nreg 21 + c₁.nreg 1) } : Config).nreg 21 =
      c.nreg 21 + 1 := by config_simp; rw [h21₁, g1]
  refine ⟨⟨?_, by rw [e21]; omega⟩, by rw [e21]; omega⟩
  rw [e21]
  exact hI₁.of_regs hw (fun r hr => by config_simp; simp [hr]) rfl rfl

theorem rout_exec (he : OEnc d W) {w : ℕ → ℕ} (c : Config) (hI : IRo d W w c)
    (hlt : c.nreg 9 < c.nreg 3) :
    ∃ c' k, Exec (inp d) W rout c c' k ∧ IRo d W w c' ∧
      (nd d - c'.nreg 9) * 6 + k + 2 ≤ (nd d - c.nreg 9) * 6 := by
  have hc := hI.wb
  have hs := he.size
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h20⟩ := hI.regs
  have h24 := hI.r24
  rw [h3] at hlt
  unfold rout
  exec_block
  · rw [h24]; omega
  · config_simp; rw [h1]; omega
  refine ⟨⟨‹_›, oregs_of hI.regs fun r hr => ?_, by config_simp; exact h24,
    by config_simp; rw [h1]; omega, fun i hi => by config_simp; exact hI.mem i hi, ?_⟩,
    by config_simp; rw [h1]; omega⟩
  · config_simp
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · config_simp
    rw [h1, hI.out, List.range_succ, List.map_append, h24, hI.mem _ hlt]; simp

theorem ray_exec (he : OEnc d W) (ht : target d < nf d) :
    ∃ L : List ℕ, SPath d (target d) L (root d) ∧ L.length ≤ nf d ∧ ∃ c' k,
      Exec (inp d) W ray initConfig c' k ∧ c'.output = (List.range (nd d)).map (L.count ·) ∧
      k ≤ 26 * nf d + 37 * nd d + 33 := by
  obtain ⟨c₁, k₁, e₁, hI₁, rfl⟩ := setup_exec he
  obtain ⟨c₂, k₂, e₂, hI₂, hn₂, hk₂⟩ := Exec.whileLtN_potential (P := inp d) (W := W) (a := 9)
    (b := 3) (body := iniStep) (I1 d W) (fun c => (nd d - c.nreg 9) * 8) (fun c h => h.wb)
    (fun c hc hlt => iniStep_exec he c hc hlt) hI₁
  have h9₂ : c₂.nreg 9 = nd d := by
    have := hI₂.r9; rw [hI₂.regs.2.2.2.1] at hn₂; omega
  obtain ⟨c₃, k₃, e₃, hB₃, rfl⟩ := bfsStart_exec he c₂ hI₂ h9₂
  obtain ⟨c₄, k₄, e₄, hB₄, hn₄, hk₄⟩ := bfs_exec he c₃ hB₃
  obtain ⟨hF, hall⟩ := IB.all he hB₄ hn₄
  rw [hF] at hall
  obtain ⟨c₅, k₅, e₅, hC₅, rfl⟩ := rsetup_exec he hB₄
  obtain ⟨c₆, k₆, e₆, hC₆, hn₆, hk₆⟩ := Exec.whileLtN_potential (P := inp d) (W := W) (a := 9)
    (b := 3) (body := rclear) (IC d W c₄) (fun c => (nd d - c.nreg 9) * 5) (fun c h => h.wb)
    (fun c hc hlt => rclear_exec he c hc hlt) hC₅
  obtain ⟨c₇, k₇, e₇, hW₇, h21₇, rfl⟩ := rstart_exec he hall ht c₆ hC₆ hn₆
  obtain ⟨c₈, k₈, e₈, ⟨hW₈, h21le⟩, hn₈, hk₈⟩ := Exec.whileLtN_potential (P := inp d) (W := W)
    (a := 21) (b := 2) (body := walk) (fun c => IW d W c₄ c (c.nreg 21) ∧ c.nreg 21 ≤ nf d)
    (fun c => (nf d - c.nreg 21) * 15) (fun c h => h.1.wb)
    (fun c hc hlt => walk_exec he hB₄ hF c hc hlt) ⟨hW₇, by omega⟩
  have h21₈ : c₈.nreg 21 = nf d := by rw [hW₈.regs.2.2.1] at hn₈; omega
  obtain ⟨L, hL, hlen, hcnt⟩ := hW₈.path
  have hroot : c₈.nreg 25 = root d := by
    obtain ⟨k, hk, hqk, hk'⟩ := hW₈.cur
    rw [h21₈] at hk'
    obtain rfl : k = 0 := by omega
    rw [← hqk, hB₄.q0.2]
  rw [hroot] at hL
  have hw₈ := hW₈.wb
  have e₉ := Exec.copyN (P := inp d) hw₈ 9 0
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g20⟩ := hW₈.regs
  have hIo : IRo d W (L.count ·) { c₈ with nreg := upd c₈.nreg 9 (c₈.nreg 0) } := by
    refine ⟨e₉.wb_right, oregs_of hW₈.regs fun r hr => ?_, by config_simp; exact hW₈.r24,
      by config_simp; omega, fun i hi => by config_simp; exact hcnt i hi, ?_⟩
    · config_simp
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · config_simp; rw [hW₈.out, g0]; rfl
  obtain ⟨c₁₀, k₁₀, e₁₀, hO₁₀, hn₁₀, hk₁₀⟩ := Exec.whileLtN_potential (P := inp d) (W := W)
    (a := 9) (b := 3) (body := rout) (IRo d W (L.count ·)) (fun c => (nd d - c.nreg 9) * 6)
    (fun c h => h.wb) (fun c hc hlt => rout_exec he c hc hlt) hIo
  have h9₁₀ : c₁₀.nreg 9 = nd d := by
    have := hO₁₀.r9; rw [hO₁₀.regs.2.2.2.1] at hn₁₀; omega
  refine ⟨L, hL, by rw [← h21₈]; exact hlen, c₁₀, _, .seq e₁ (.seq e₂ (.seq e₃ (.seq e₄
    (.seq e₅ (.seq e₆ (.seq e₇ (.seq e₈ (.seq e₉ e₁₀)))))))), by rw [hO₁₀.out, h9₁₀], ?_⟩

  have a1 := Nat.sub_le (nd d) (c₁.nreg 9)
  have a2 := Nat.sub_le (nd d) (c₅.nreg 9)
  have a3 := Nat.sub_le (nf d) (c₇.nreg 21)
  have a4 := Nat.sub_le (nd d) (({ c₈ with nreg := upd c₈.nreg 9 (c₈.nreg 0) } : Config).nreg 9)
  omega

/-- **The path to the root on the machine.** On a well-formed input whose target word is a face,
the program halts within `26 F + 37 S + 34` steps and prints, for every slot, how often a walk
`L` of slots from the target face to the root face uses it. -/
theorem ray_runsWithin (he : OEnc d W) (ht : target d < nf d) :
    ∃ L : List ℕ, SPath d (target d) L (root d) ∧ L.length ≤ nf d ∧
      RunsWithin (compile ray 0 ++ [Instr.halt]) (inp d) W (26 * nf d + 37 * nd d + 34)
        ((List.range (nd d)).map (L.count ·)) := by
  obtain ⟨L, hL, hlen, c', k, e, hout, hk⟩ := ray_exec he ht
  obtain ⟨k', hk', h1, h2⟩ := runsWithin_of_exec_output e hout
  exact ⟨L, hL, hlen, k', by omega, h1, h2⟩

end ray

end Orient

end Kasteleyn
