module

public import ClarFries.Decide.Runs
public import ClarFries.ToLib
public import ClarFries.Decide.BkmnwPipe
public import ClarFries.Decide.Bipartite
public import PlanarFlow.BKMNW.Nf9aV
public import WordRAM.Machine.IsWord

/-!
# The bipartite decision by maximum flow, for skeletons of the specification

`bipartite_flow_decision : Spec.BipartiteFlowRuns`, from `Code.color_gcode` (the colouring
program) and `Skeleton.bipartite_pipeline_bkmnw` (the encoder of the matching network, a
maximum-flow program, the decoder, the glue program and two searches) with the maximum-flow
program of `PlanarFlow.BKMNW.Pp.maxFlowMachine_holds`, along `Spec.Skeleton.toLib`. The drawing
`Spec.Skeleton.bkIn` of the specification is the drawing `Skeleton.bkIn` of the library
(`Spec.Skeleton.bkIn_eq`).
-/

@[expose] public section

namespace ClarFries

open Code WordRAM WordRAM.Machine
open PlanarFlow.BKMNW.PmP (MaxFlowMachineTW encP decP penc)

namespace Spec.Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (X : Spec.Skeleton G) (col : V → ZMod 2)

theorem bkW_eq {j : ℕ} (hj : j < 3 + 5 * Fintype.card G.Dart + 2 * ClarFries.Skeleton.nB G) :
    X.bkW col j = X.toLib.bkW col j := by
  unfold Spec.Skeleton.bkW ClarFries.Skeleton.bkW
  by_cases h0 : j = 0
  · simp only [h0, if_true]; rfl
  by_cases h1 : j = 1
  · simp only [h1, if_true, one_ne_zero, if_false]; rfl
  by_cases h2 : j = 2
  · simp only [h2, if_true, two_ne_zero, if_false, OfNat.ofNat_ne_one]
  simp only [h0, h1, h2, if_false]
  have hc : (3 ≤ j ∧ (j - 3) / 5 < Fintype.card G.Dart) ↔
      (3 ≤ j ∧ j < 3 + 5 * Fintype.card G.Dart) := by
    omega
  by_cases h3 : 3 ≤ j ∧ j < 3 + 5 * Fintype.card G.Dart
  · rw [dif_pos (hc.mpr h3), dif_pos h3]
    unfold ClarFries.Skeleton.bkDW
    have hr : (j - 3) % 5 < 5 := Nat.mod_lt _ (by norm_num)
    generalize (j - 3) % 5 = r at hr ⊢
    interval_cases r <;> rfl
  · rw [dif_neg (fun h => h3 (hc.mp h)), dif_neg h3]
    have hv : (j - 3 - 5 * Fintype.card G.Dart) / 2 < ClarFries.Skeleton.nB G := by omega
    rw [dif_pos hv]
    set a₀ := (X.toLib.vNum col).symm ⟨_, hv⟩ with ha₀
    have hanum : Code.anum G a₀ = (j - 3 - 5 * Fintype.card G.Dart) / 2 := by
      rw [← X.toLib.vNum_val col a₀, ha₀, Equiv.apply_symm_apply]
    have hex : (∃ a, Code.anum G a = (j - 3 - 5 * Fintype.card G.Dart) / 2 ∧ col a ≠ 0) ↔
        col a₀ ≠ 0 := by
      constructor
      · rintro ⟨a, ha, hc⟩
        rwa [X.toLib.anum_injective (ha.trans hanum.symm)] at hc
      · exact fun hc => ⟨a₀, hanum, hc⟩
    have hb : (if ∃ a, Code.anum G a = (j - 3 - 5 * Fintype.card G.Dart) / 2 ∧ col a ≠ 0
        then 1 else 0) = ClarFries.Skeleton.bitc col a₀ := by
      unfold ClarFries.Skeleton.bitc
      by_cases hc : col a₀ = 0
      · rw [if_neg (by rw [hex]; exact not_not.mpr hc), if_pos hc]
      · rw [if_pos (hex.mpr hc), if_neg hc]
    show (if (j - 3 - 5 * Fintype.card G.Dart) % 2 = 0 then _ else _) = _
    unfold ClarFries.Skeleton.bkVW
    rw [← hb]
    rfl

/-- The drawing of the specification is the drawing of the library. -/
theorem bkIn_eq : X.toLib.bkIn col = X.bkIn col := by
  apply List.ext_getElem
  · simp [ClarFries.Skeleton.bkIn, Spec.Skeleton.bkIn, Spec.ofFun]; rfl
  · intro j h₁ h₂
    simp only [ClarFries.Skeleton.bkIn, List.length_map, List.length_range] at h₁
    simp only [ClarFries.Skeleton.bkIn, Spec.Skeleton.bkIn, Spec.ofFun, List.getElem_map,
      List.getElem_range, List.getElem_ofFn]
    exact (X.bkW_eq col h₁).symm

end Spec.Skeleton

/-- For `D ≤ 3 n` darts:
`c (D + 4n + 1)(⌊log₂ (D + 2n)⌋ + 1)³ ≤ 448 c (n + 1)(⌊log₂ n⌋ + 1)³`. -/
theorem flow_cost_le (c D n : ℕ) (hD : D ≤ 3 * n) :
    c * (D + 4 * n + 1) * (Nat.log 2 (D + 2 * n) + 1) ^ 3 ≤
      448 * c * (n + 1) * (Nat.log 2 n + 1) ^ 3 := by
  have hlog : Nat.log 2 (D + 2 * n) + 1 ≤ 4 * (Nat.log 2 n + 1) := by
    have := Nat.log_mono_right (b := 2) (show D + 2 * n ≤ 5 * n by omega)
    have := Skeleton.log_five_le n
    omega
  calc c * (D + 4 * n + 1) * (Nat.log 2 (D + 2 * n) + 1) ^ 3
      ≤ c * (7 * (n + 1)) * (4 * (Nat.log 2 n + 1)) ^ 3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left hlog 3)
    _ = 448 * c * (n + 1) * (Nat.log 2 n + 1) ^ 3 := by ring

/-- **The bipartite decision on the word RAM in `O(n log³ n)` steps**
(`Spec.BipartiteFlowRuns`). -/
theorem bipartite_flow_decision : Spec.BipartiteFlowRuns := by
  obtain ⟨prog, c, k, hw, hMF⟩ := PlanarFlow.BKMNW.Pp.maxFlowMachine_holds
  have hTW : MaxFlowMachineTW prog c c k := fun d W he hW => by
    obtain ⟨p, Z, q, hp, -, h1, h2, h3⟩ := hMF d W he hW
    exact ⟨p, Z, q, hp, h1, h2, h3⟩
  refine ⟨Stmt.compile Color.color 0 ++ [Instr.halt], encP, prog, decP,
    Stmt.compile DW.dw 0 ++ [Instr.halt], Stmt.compile Search.search 0 ++ [Instr.halt], 448 * c, k,
    ⟨Stmt.isWord_compile_halt (by kernel_rfl), Stmt.isWord_compile_halt (by kernel_rfl), hw,
      Stmt.isWord_compile_halt (by kernel_rfl), Stmt.isWord_compile_halt (by kernel_rfl),
      Stmt.isWord_compile_halt (by kernel_rfl)⟩, ?_⟩
  intro V _ _ G _ X ⟨col0, hcol0⟩ W hW hWc
  have hdart := X.toLib.exists_dart
  have hNu : nv (ucode G) ≤ Fintype.card V := by
    have := nv_gcode_le hcol0 hdart; rw [nv_code] at this ⊢; exact this
  have hnsu : ns (ucode G) = Fintype.card G.Dart := ns_code
  have hD₀ := Skeleton.card_dart_le_three X.toLib
  obtain ⟨col, hcol, hcolor⟩ := color_gcode hdart hcol0 (W := 15 * Fintype.card V + 4)
    (by omega)
  have hWc' : c * (84 * Fintype.card V + 14) ^ k ≤ W :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hWc
  obtain ⟨out, μ, h1, h2, h3, hiff, hrun, hdec, -⟩ :=
    Skeleton.bipartite_pipeline_bkmnw (X := X.toLib) hcol hTW hW hWc'
  rw [Spec.Skeleton.bkIn_eq] at h1 h2 h3
  have hD := Skeleton.card_dart_le_three X.toLib
  obtain ⟨b, hb, hbl⟩ : ∃ b, Matching.answer (gcode G col) = [b] ∧ b ≤ 1 := by
    have hans : Matching.answer (gcode G col) = [1] ∨ Matching.answer (gcode G col) = [0] := by
      unfold Matching.answer; split_ifs <;> simp
    rcases hans with h | h
    · exact ⟨1, h, le_rfl⟩
    · exact ⟨0, h, by omega⟩
  obtain ⟨h0, s0⟩ := hrun 0 (by omega)
  obtain ⟨h1', s1⟩ := hrun 1 le_rfl
  obtain ⟨a₀, ha₀⟩ : ∃ a, Search.answer (rcode (faceOf X.toLib.rot)
      (fun x : G.Dart => x.symm) X.toLib.outer X.toLib.defects (Skeleton.arcμ col μ 0)) = [a] :=
    ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a, Search.answer (rcode (faceOf X.toLib.rot)
      (fun x : G.Dart => x.symm) X.toLib.outer X.toLib.defects (Skeleton.arcμ col μ 1)) = [a] :=
    ⟨_, rfl⟩
  rw [hb] at h3 hiff hdec h0 h1'
  rw [ha₀] at s0 hdec
  rw [ha₁] at s1 hdec
  refine ⟨col, penc (X.bkIn col), out, b, (List.range (nv (gcode G col))).map μ,
    rcode (faceOf X.toLib.rot) (fun x : G.Dart => x.symm) X.toLib.outer X.toLib.defects
      (Skeleton.arcμ col μ 0),
    rcode (faceOf X.toLib.rot) (fun x : G.Dart => x.symm) X.toLib.outer X.toLib.defects
      (Skeleton.arcμ col μ 1), a₀, a₁, hcol, ?_, ?_, ?_, ?_, hbl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Skeleton.runsWithin_mono hcolor le_rfl (by omega)
  · exact Skeleton.runsWithin_mono h1 le_rfl (by omega)
  · exact Skeleton.runsWithin_mono h2 le_rfl
      (flow_cost_le c _ _ hD)
  · exact Skeleton.runsWithin_mono h3 (by omega) (by omega)
  · simpa using hiff
  · exact Skeleton.runsWithin_mono h0 (by omega) (by omega)
  · exact Skeleton.runsWithin_mono h1' (by omega) (by omega)
  · exact Skeleton.runsWithin_mono s0 (by omega) (by omega)
  · exact Skeleton.runsWithin_mono s1 (by omega) (by omega)
  · show X.toLib.FlipConnected ↔ _
    rw [X.toLib.flipConnected_iff_unenclosed, hdec]; simp

end ClarFries
