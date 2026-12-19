module

public import ClarFries.Decide.HKPhase

/-!
# Hopcroft–Karp on the random-access machine: phases and the main program

A phase (`hkPhase`): the breadth-first search with levels; if it meets a free white, the
depth-first search records a maximal set of disjoint level paths and the flip pass applies them,
else the loop stops with the cover certificate. The number of phases is at most
`2 ⌊√n⌋ + 3` (`hkPhase_exec`, potential `ΦH`): while the shortest augmenting length `g` is at
most `T = ⌊√n⌋ + 1` it grows by one per phase, and once it exceeds `T` the deficiency, at most
`n / T` by `deficiency_le`, drops by one per phase.
-/

@[expose] public section

namespace ClarFries

namespace HK

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs Finset Code Matching

/-! ### The potential of the phases -/

/-- The size of a maximum matching. -/
noncomputable def maxM (d : List ℕ) : ℕ := by
  classical exact Nat.findGreatest (fun k => ∃ ν, IsMat d ν ∧ (matchedB d ν).card = k) (nv d)

/-- The threshold `⌊√n⌋ + 1`. -/
def hT (d : List ℕ) : ℕ := Nat.sqrt (nv d) + 1

/-- A bound on the number of phases left, `g` a lower bound on augmenting lengths. -/
noncomputable def Rph (d : List ℕ) (g : ℕ) (μ : ℕ → ℕ) : ℕ :=
  if g ≤ hT d then hT d + 1 - g + nv d / hT d else maxM d - (matchedB d μ).card

section pot
variable {d : List ℕ}

theorem le_maxM {ν : ℕ → ℕ} (hν : IsMat d ν) : (matchedB d ν).card ≤ maxM d := by
  classical
  unfold maxM
  exact Nat.le_findGreatest (card_matchedB_le ν) ⟨ν, hν, rfl⟩

theorem exists_maxM : ∃ ν, IsMat d ν ∧ (matchedB d ν).card = maxM d := by
  classical
  unfold maxM
  refine Nat.findGreatest_spec (P := fun k => ∃ ν, IsMat d ν ∧ (matchedB d ν).card = k)
    (Nat.zero_le _) ⟨fun _ => 0, ⟨fun v h => absurd rfl h, fun v h => absurd rfl h⟩, ?_⟩
  rw [card_eq_zero]; ext x; simp [mem_matchedB]

theorem Rph_step {g s : ℕ} {μ μ' : ℕ → ℕ} (hgs : g ≤ s)
    (hdef : s * (maxM d - (matchedB d μ).card) ≤ nv d)
    (hinc : (matchedB d μ).card + 1 ≤ (matchedB d μ').card)
    (hle : (matchedB d μ').card ≤ maxM d) : Rph d (s + 1) μ' + 1 ≤ Rph d g μ := by
  unfold Rph
  have hT1 : 1 ≤ hT d := by unfold hT; omega
  split_ifs with h1 h2 h2
  · omega
  · omega
  · have hTD : hT d * (maxM d - (matchedB d μ).card) ≤ nv d :=
      (Nat.mul_le_mul_right _ (by omega)).trans hdef
    have : maxM d - (matchedB d μ).card ≤ nv d / hT d :=
      (Nat.le_div_iff_mul_le hT1).2 (by rw [Nat.mul_comm]; exact hTD)
    omega
  · omega

theorem Rph_zero_le (μ : ℕ → ℕ) : Rph d 0 μ ≤ 2 * Nat.sqrt (nv d) + 2 := by
  unfold Rph
  simp only [Nat.zero_le, ↓reduceIte]
  have : nv d / hT d ≤ Nat.sqrt (nv d) := by
    unfold hT
    have := Nat.lt_succ_sqrt (nv d)
    have : nv d / (Nat.sqrt (nv d) + 1) < Nat.sqrt (nv d) + 1 :=
      (Nat.div_lt_iff_lt_mul (by omega)).2 (by nlinarith)
    omega
  unfold hT at *
  omega

end pot

/-! ### One phase -/

/-- **One Hopcroft–Karp phase.** -/
def hkPhase : Stmt :=
  .seq (.seq (.instr (.copyN 5 0)) (.whileLtN 5 2 clearV)) <|
  .seq (.seq (block [.copyN 5 0, .copyN 11 0]) (.whileLtN 5 2 seedV)) <|
  .seq (.seq (.instr (.copyN 24 0)) (.whileLtN 24 2 levClr)) <|
  .seq (.seq (.instr (.copyN 24 0)) (.whileLtN 24 11 levSeed)) <|
  .seq (.seq (block [.copyN 12 0, .copyN 13 0, .addN 25 11 0])
      (.whileLtN 12 25 (.seq deq (.whileLtN 6 7 slotL))))
    (.ifLtN 0 13 (.seq dInit (.seq dfs flipAll)) (.instr (.copyN 21 0)))

/-- The step bound of one phase. -/
def hkCost (d : List ℕ) : ℕ := 310 * nv d + 110 * ns d + 100

/-- The state between phases, `g` a lower bound on the lengths of augmenting walks. -/
structure JH (d : List ℕ) (W : ℕ) (g : ℕ) (c : Config) : Prop where
  ph : IPh d W c
  aug : ∀ b w t, AugPath d (mateOf d c) b w t → g ≤ t

/-- The potential of the phases. -/
noncomputable def ΦH (d : List ℕ) (g : ℕ) (c : Config) : ℕ :=
  hkCost d * (Rph d g (mateOf d c) + c.nreg 21)

section phase
variable {d : List ℕ} {W : ℕ}

theorem hkPhase_exec (he : HEnc d W) (g : ℕ) (c : Config) (hJ : JH d W g c)
    (h21 : c.nreg 0 < c.nreg 21) :
    ∃ g' c' k, Exec (inp d) W hkPhase c c' k ∧ JH d W g' c' ∧ ΦH d g' c' + k + 2 ≤ ΦH d g c := by
  classical
  have hI := hJ.ph
  have hm := he.menc
  have h21' : c.nreg 21 = 1 := by have := hI.consts.1; rcases hI.r21 with h | h <;> omega
  have hC2 : Consts2 d c := ⟨hI.c17, hI.c18, hI.c19, hI.c20, h21'⟩
  set μ := mateOf d c with hμ
  -- clearing
  have e₀ := Exec.copyN (P := inp d) hI.wb 5 0
  have hI₀ : ICl d W μ { c with nreg := upd c.nreg 5 (c.nreg 0) } :=
    ICl.ofInit hI.wb hI.consts hC2 hI.out e₀.wb_right (fun r hr => by
      config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> simp) (by config_simp; exact hI.consts.1) rfl rfl
  obtain ⟨c₁, k₁, e₁, hI₁, hn₁, hk₁⟩ := Exec.whileLtN_potential (a := 5) (b := 2) (ICl d W μ)
    (fun c => (nv d - c.nreg 5) * 5) (fun c h => h.wb)
    (fun c hc hlt => clearV_exec hm c hc (by rwa [hc.consts.2.2.1] at hlt)) hI₀
  have h5₁ : c₁.nreg 5 = nv d := by
    have := hI₁.v_le; rw [hI₁.consts.2.2.1] at hn₁; omega
  -- seeding
  have hw₁ := hI₁.wb
  have hc0₁ := hI₁.consts.1
  have hseed : ∃ c₂ k₂, Exec (inp d) W (block [.copyN 5 0, .copyN 11 0]) c₁ c₂ k₂ ∧
      ISd d W μ c₂ ∧ k₂ = 2 := by
    exec_block
    refine ⟨hI₁.toISd h5₁ hI.ismat ‹_› (fun r hr => ?_) ?_ ?_ rfl rfl, rfl⟩
    · config_simp
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals config_simp; exact hc0₁
  obtain ⟨c₂, k₂, e₂, hI₂, rfl⟩ := hseed
  obtain ⟨c₃, k₃, e₃, hI₃, hn₃, hk₃⟩ := Exec.whileLtN_potential (a := 5) (b := 2) (ISd d W μ)
    (fun c => (nv d - c.nreg 5) * 14) (fun c h => h.wb)
    (fun c hc hlt => seedV_exec hm c hc (by rwa [hc.consts.2.2.1] at hlt)) hI₂
  have h5₃ : c₃.nreg 5 = nv d := by
    have := hI₃.v_le; rw [hI₃.consts.2.2.1] at hn₃; omega
  have hk₁' : k₁ ≤ 5 * nv d + 2 := by
    have := Nat.sub_le (nv d) (({ c with nreg := upd c.nreg 5 (c.nreg 0) } : Config).nreg 5)
    omega
  have hk₃' : k₃ ≤ 14 * nv d + 2 := by have := Nat.sub_le (nv d) (c₂.nreg 5); omega
  have htl₃ : c₃.nreg 11 ≤ nv d := by
    have := sp_le_card (f := qu d c₃) (sp := c₃.nreg 11) (S := range (nv d))
      (fun k hk => mem_range.2 (hI₃.q_mem k hk).1.1) hI₃.q_inj
    simpa using this
  obtain ⟨a0, a1, a2, a3, a4, a14, a16⟩ := hI₃.consts
  -- clearing the levels
  have hw₃ := hI₃.wb
  have e₄ := Exec.copyN (P := inp d) hw₃ 24 0
  have hL1 : IL1 d W c₃ { c₃ with nreg := upd c₃.nreg 24 (c₃.nreg 0) } :=
    ⟨e₄.wb_right, fun r _ _ h => by config_simp; simp [h], fun _ _ => rfl,
      by config_simp; omega, fun x hx => by config_simp at hx; omega, rfl⟩
  obtain ⟨c₅, k₅, e₅, hL1', hn₅, hk₅⟩ := Exec.whileLtN_potential (P := inp d) (W := W) (a := 24)
    (b := 2) (body := levClr) (IL1 d W c₃) (fun c => (nv d - c.nreg 24) * 5) (fun c h => h.wb)
    (fun c hc hlt => levClr_exec hm hI₃.consts hI₃.consts2 c hc (by
      rwa [hc.regs 2 (by omega) (by omega) (by omega), a2] at hlt)) hL1
  have h24₅ : c₅.nreg 24 = nv d := by
    have := hL1'.r24; rw [hL1'.regs 2 (by omega) (by omega) (by omega), a2] at hn₅; omega
  have hk₅' : k₅ ≤ 5 * nv d + 2 := by
    have := Nat.sub_le (nv d) (({ c₃ with nreg := upd c₃.nreg 24 (c₃.nreg 0) } : Config).nreg 24)
    omega
  -- the levels of the free black atoms
  have hw₅ := hL1'.wb
  have e₆ := Exec.copyN (P := inp d) hw₅ 24 0
  have e0₅ : c₅.nreg 0 = 0 := by rw [hL1'.regs 0 (by omega) (by omega) (by omega), a0]
  have hL2 : IL2 d W c₃ { c₅ with nreg := upd c₅.nreg 24 (c₅.nreg 0) } :=
    ⟨e₆.wb_right, fun r h9 h10 h => by
      config_simp; simp only [upd_apply, h, ↓reduceIte]; exact hL1'.regs r h9 h10 h,
      fun a ha => hL1'.mem a ha, by config_simp; omega, fun x hx => by
        config_simp; rw [e0₅, hL1'.lv x (by omega)]; simp, hL1'.out⟩
  obtain ⟨c₇, k₇, e₇, hL2', hn₇, hk₇⟩ := Exec.whileLtN_potential (P := inp d) (W := W) (a := 24)
    (b := 11) (body := levSeed) (IL2 d W c₃) (fun c => (c₃.nreg 11 - c.nreg 24) * 7)
    (fun c h => h.wb)
    (fun c hc hlt => levSeed_exec hm hI₃.consts hI₃.consts2 (fun k hk => (hI₃.q_mem k hk).1.1)
      htl₃ c hc (by rwa [hc.regs 11 (by omega) (by omega) (by omega)] at hlt)) hL2
  have h24₇ : c₇.nreg 24 = c₃.nreg 11 := by
    have := hL2'.r24; rw [hL2'.regs 11 (by omega) (by omega) (by omega)] at hn₇; omega
  have hk₇' : k₇ ≤ 7 * nv d + 2 := by
    have := Nat.sub_le (c₃.nreg 11) (({ c₅ with nreg := upd c₅.nreg 24 (c₅.nreg 0) } : Config).nreg 24)
    omega
  -- the search with levels
  have hw₇ := hL2'.wb
  have e0₇ : c₇.nreg 0 = 0 := by rw [hL2'.regs 0 (by omega) (by omega) (by omega), a0]
  have hbfs0 : ∃ c₈ k₈, Exec (inp d) W (block [.copyN 12 0, .copyN 13 0, .addN 25 11 0]) c₇ c₈ k₈ ∧
      IBL d W μ c₈ ∧ k₈ = 3 := by
    exec_block
    · config_simp; rw [e0₇]; have := hw₇.1 11; omega
    refine ⟨hL2'.toIBL hI₃ h5₃ h24₇ ‹_› (fun r a b e f g h => ?_) ?_ ?_ ?_ ?_ ?_, rfl⟩
    · config_simp; simp only [upd_apply, e, f, h, ↓reduceIte]
    all_goals config_simp
    all_goals first | exact e0₇ | (rw [e0₇]; omega) | rfl
  obtain ⟨c₈, k₈, e₈, hI₈, rfl⟩ := hbfs0
  obtain ⟨c₉, k₉, e₉, hI₉, hn₉, hk₉⟩ := bfsL_exec hm c₈ hI₈
  have hmt₉ : mateOf d c₉ = μ := by
    funext v; unfold mateOf; split_ifs with hv
    · rw [hI₉.mate v hv]
    · simp [hμ, mateOf, hv]
  obtain ⟨b0, b1, b2, b3, b4, b14, b16⟩ := hI₉.consts
  obtain ⟨b17, b18, b19, b20, b21⟩ := hI₉.consts2
  have hcost : ∀ K, K ≤ 240 * nv d + 80 * ns d + 60 →
      1 + k₁ + (2 + k₃ + (1 + k₅ + (1 + k₇ + (3 + k₉ + K)))) + 2 ≤ hkCost d := by
    intro K hK; unfold hkCost; omega
  unfold hkPhase
  by_cases hf : c₉.nreg 13 = 0
  · -- no free white: the matching is maximum
    have hcert := IBL.cert hm hI₉ hf hn₉
    have e₁₀ := Exec.copyN (P := inp d) hI₉.wb 21 0
    refine ⟨g, _, _, .seq (.seq e₀ e₁) (.seq (.seq e₂ e₃) (.seq (.seq e₄ e₅) (.seq (.seq e₆ e₇)
      (.seq (.seq e₈ e₉) (.ifLtN_false (by rw [hf, b0]; omega) e₁₀))))), ?_, ?_⟩
    · have hmt : mateOf d ({ c₉ with nreg := upd c₉.nreg 21 (c₉.nreg 0) } : Config) = μ := hmt₉
      refine ⟨⟨e₁₀.wb_right, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      all_goals try rw [hmt]
      all_goals config_simp
      · exact consts_of_frame hI₉.consts fun r hr => by
          config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · exact b17
      · exact b18
      · exact b19
      · exact b20
      · exact hI.ismat
      · left; exact b0
      · intro _; exact hcert
      · exact hI₉.out
      · exact hJ.aug
    · unfold ΦH
      have hmt : mateOf d ({ c₉ with nreg := upd c₉.nreg 21 (c₉.nreg 0) } : Config) = μ := hmt₉
      rw [hmt, ← hμ]
      config_simp; rw [b0, h21']
      have := hcost 3 (by omega)
      simp only [Nat.add_zero, Nat.mul_add, Nat.mul_one, Nat.mul_zero]
      omega
  · -- a free white was found: the depth-first search and the flips
    have hG := hm.graph
    have hμm : IsMat d μ := hI.ismat
    have hLv := IBL.levels hm hI₉ hf
    obtain ⟨pb, pw, hP⟩ := IBL.levelPath hI₉ hf
    have hgs : g ≤ c₉.nreg 13 - 1 := hJ.aug pb pw _ hP.1
    have hroot1 : ∀ b, lev d c₉ b = 1 → μ b = 0 := fun b hb => hI₉.lv_root b hb
    obtain ⟨c₁₀, k₁₀, e₁₀, hD₁₀, hp₁₀, hk₁₀, hr₁₀, hm₁₀⟩ := dInit_exec he hI₉ hf
    obtain ⟨c₁₁, k₁₁, e₁₁, hD₁₁, h32₁₁, h33₁₁, hk₁₁⟩ := dfs_exec he hμm hLv hroot1 c₁₀ hD₁₀
    obtain ⟨hN, hroot⟩ := hD₁₁.final hLv h33₁₁
    obtain ⟨hmat', hlen⟩ := phase_progress hG hμm hLv hN hroot
    obtain ⟨n0, n1, n2, n3, n4, n14, n16⟩ := hD₁₁.consts
    obtain ⟨n17, n18, n19, n20, n21⟩ := hD₁₁.consts2
    obtain ⟨c₁₂, k₁₂, e₁₂, hr₁₂, hm₁₂, ho₁₂, hw₁₂, hk₁₂⟩ :=
      flipAll_exec he hD₁₁.consts hD₁₁.consts3.2.2.1 hD₁₁.wb
    set nm := nmf d c₁₁ with hnm
    have hmt : mateOf d c₁₂ = flipNm μ nm := by
      funext v; unfold mateOf; split_ifs with hv
      · rw [hm₁₂ v hv]; unfold flipNm; split_ifs
        · rfl
        · exact hD₁₁.mate v hv
      · have : nm v = 0 := nmf_ge (by omega)
        simp [flipNm, this, hμ, mateOf, hv]
    -- a path was recorded
    have hx : ∃ x, nm x ≠ 0 := by
      by_contra hno
      push Not at hno
      rcases hroot (pb 0) (hP.2 0 (Nat.zero_le _)) with h | h
      · exact h (hno _)
      · exact h (reachFree_of_levelPath hP fun i _ => ⟨by simp [hno], by simp [hno]⟩)
    obtain ⟨x, hx⟩ := hx
    have hinc := matchedB_flip hG hμm hN hx
    have hle := le_maxM hmat'
    obtain ⟨ν, hν, hνc⟩ := exists_maxM (d := d)
    have hdef := deficiency_le hG hμm hLv hν
    rw [hνc] at hdef
    have hR := Rph_step hgs hdef hinc hle
    have hreg : ∀ r, r ≠ 9 → r ≠ 10 → r ≠ 24 → c₁₂.nreg r = c₁₁.nreg r := hr₁₂
    refine ⟨c₉.nreg 13 - 1 + 1, c₁₂, _, .seq (.seq e₀ e₁) (.seq (.seq e₂ e₃) (.seq (.seq e₄ e₅)
      (.seq (.seq e₆ e₇) (.seq (.seq e₈ e₉) (.ifLtN_true (by rw [b0]; omega)
        (.seq e₁₀ (.seq e₁₁ e₁₂))))))), ⟨⟨hw₁₂, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr ?_, fun h => ?_, ?_⟩,
        ?_⟩, ?_⟩
    · exact consts_of_frame hD₁₁.consts fun r hr => hreg r (by omega) (by omega) (by omega)
    · rw [hreg 17 (by omega) (by omega) (by omega)]; exact n17
    · rw [hreg 18 (by omega) (by omega) (by omega)]; exact n18
    · rw [hreg 19 (by omega) (by omega) (by omega)]; exact n19
    · rw [hreg 20 (by omega) (by omega) (by omega)]; exact n20
    · rw [hmt]; exact hmat'
    · rw [hreg 21 (by omega) (by omega) (by omega)]; exact n21
    · rw [hreg 21 (by omega) (by omega) (by omega), n21] at h; omega
    · rw [ho₁₂]; exact hD₁₁.out
    · rw [hmt]; exact hlen
    · unfold ΦH
      rw [hmt, ← hμ, hreg 21 (by omega) (by omega) (by omega), n21, h21']
      have := hcost (1 + (k₁₀ + (k₁₁ + k₁₂))) (by omega)
      have hR' : hkCost d * (Rph d (c₉.nreg 13 - 1 + 1) (flipNm μ nm) + 1) + hkCost d ≤
          hkCost d * (Rph d g μ + 1) := by
        rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ (by omega)
      omega

end phase

/-! ### The main program -/

/-- **Hopcroft–Karp.** The output is `Matching.answer` (`[b]` with `b = 1` iff a perfect matching
exists), then the mates. -/
def hk : Stmt := .seq (.seq init matchStart) (.seq (.whileLtN 0 21 hkPhase) matchTail)

section main
variable {d : List ℕ} {W : ℕ}

theorem hk_exec (he : HEnc d W) :
    ∃ c' k μ, Exec (inp d) W hk initConfig c' k ∧
      c'.output = Matching.answer d ++ (List.range (nv d)).map μ ∧ IsMat d μ ∧
      (HasPM d → IsPerfect d μ) ∧
      k ≤ hkCost d * (2 * Nat.sqrt (nv d) + 3) + 17 * nv d + 31 := by
  classical
  obtain ⟨c₂, k₂, e₂, hI₂, h21₂, hm₂, rfl⟩ := start_exec (d := d) he.menc
  have hJ₂ : JH d W 0 c₂ := ⟨hI₂, fun _ _ _ _ => Nat.zero_le _⟩
  obtain ⟨g₃, c₃, k₃, e₃, hJ₃, hn₃, hk₃⟩ := Exec.whileLtN_ghost (P := inp d) (W := W) (a := 0)
    (b := 21) (body := hkPhase) (JH d W) (ΦH d) (fun _ c h => h.ph.wb)
    (fun g c hc hlt => hkPhase_exec he g c hc hlt) hJ₂
  have h21₃ : c₃.nreg 21 = 0 := by
    rcases hJ₃.ph.r21 with h | h
    · exact h
    · rw [hJ₃.ph.consts.1, h] at hn₃; omega
  obtain ⟨c', k', e', hout, hk'⟩ := tail_exec he.menc hJ₃.ph h21₃
  refine ⟨c', _, mateOf d c₃, .seq e₂ (.seq e₃ e'), hout, hJ₃.ph.ismat,
    fun h v hv => ?_, ?_⟩
  · obtain ⟨ν, hν, hνp⟩ := h
    exact hJ₃.ph.cert h21₃ ν hν hνp v hv
  · have hΦ : ΦH d 0 c₂ ≤ hkCost d * (2 * Nat.sqrt (nv d) + 3) := by
      unfold ΦH
      rw [h21₂]
      exact Nat.mul_le_mul_left _ (by have := Rph_zero_le (d := d) (mateOf d c₂); omega)
    omega

/-- **Hopcroft–Karp on the machine**: on a well-formed graph with `n` vertices and `m`
slots (and words of at least `9 n + 2m + 4` values), the compiled program halts within
`(310 n + 110 m + 100)(2 ⌊√n⌋ + 3) + 17 n + 32` steps and outputs `[b] ++ [μ 0, …, μ (n - 1)]`,
where `b = 1` iff the graph has a perfect matching, `μ` is a matching, and `μ` is perfect if a
perfect matching exists. -/
theorem hk_runsWithin (he : HEnc d W) :
    ∃ μ, IsMat d μ ∧ (HasPM d → IsPerfect d μ) ∧
      RunsWithin (compile hk 0 ++ [Instr.halt]) (inp d) W
        (hkCost d * (2 * Nat.sqrt (nv d) + 3) + 17 * nv d + 32)
        (Matching.answer d ++ (List.range (nv d)).map μ) := by
  obtain ⟨c', k, μ, e, hout, hμ, hp, hk⟩ := hk_exec he
  obtain ⟨k', hk', h1, h2⟩ := runsWithin_of_exec_output e hout
  exact ⟨μ, hμ, hp, k', by omega, h1, h2⟩

end main

end HK

end ClarFries
