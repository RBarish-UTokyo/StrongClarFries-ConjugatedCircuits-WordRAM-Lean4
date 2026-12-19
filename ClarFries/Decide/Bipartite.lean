module

public import ClarFries.Decide.Runs
public import ClarFries.ToLib
public import ClarFries.Decide.BipartitePipeline
public import ClarFries.Decide.ColorGraph
public import ClarFries.Flip.Basic
public import WordRAM.Machine.IsWord

/-!
# The bipartite decision, for skeletons of the specification

`bipartite_decision : Spec.BipartiteRuns`, from `Code.color_gcode` (the colouring program),
`Skeleton.bipartite_pipeline` (Hopcroft–Karp, the glue program and two searches) and
`Skeleton.flipConnected_iff_unenclosed`, along `Spec.Skeleton.toLib`; the codes of the
specification and of the library agree by unfolding.
-/

@[expose] public section

namespace ClarFries

open Code WordRAM WordRAM.Machine

/-- **The runs of the bipartite decision on the word RAM** (`Spec.BipartiteRuns`). -/
theorem bipartite_decision : Spec.BipartiteRuns := by
  refine ⟨Stmt.compile Color.color 0 ++ [Instr.halt], Stmt.compile HK.hk 0 ++ [Instr.halt],
    Stmt.compile DW.dw 0 ++ [Instr.halt], Stmt.compile Search.search 0 ++ [Instr.halt],
    ⟨Stmt.isWord_compile_halt (by kernel_rfl), Stmt.isWord_compile_halt (by kernel_rfl),
      Stmt.isWord_compile_halt (by kernel_rfl), Stmt.isWord_compile_halt (by kernel_rfl)⟩, ?_⟩
  intro V _ _ G _ X ⟨col0, hcol0⟩
  have hdart := X.toLib.exists_dart
  have hD := Skeleton.card_dart_le_three X.toLib
  have hNu : nv (ucode G) ≤ Fintype.card V := by
    have := nv_gcode_le hcol0 hdart; rw [nv_code] at this ⊢; exact this
  have hnsu : ns (ucode G) = Fintype.card G.Dart := ns_code
  obtain ⟨col, hcol, hcolor⟩ := color_gcode hdart hcol0 (W := 15 * Fintype.card V + 4)
    (by omega)
  obtain ⟨μ, hhk, hiff, hrun, hdec, -⟩ := Skeleton.bipartite_pipeline (X := X.toLib) hcol
  have hN : nv (gcode G col) ≤ Fintype.card V := nv_gcode_le hcol hdart
  have hns : ns (gcode G col) = Fintype.card G.Dart := ns_code
  have hsq : Nat.sqrt (nv (gcode G col)) ≤ Nat.sqrt (Fintype.card V) := Nat.sqrt_le_sqrt hN
  have hcost : HK.hkCost (gcode G col) ≤ 640 * Fintype.card V + 100 := by
    unfold HK.hkCost; rw [hns]; omega
  have hmul := Nat.mul_le_mul hcost (show 2 * Nat.sqrt (nv (gcode G col)) + 3 ≤
    2 * Nat.sqrt (Fintype.card V) + 3 by omega)
  obtain ⟨b, hb, hbl⟩ : ∃ b, Matching.answer (gcode G col) = [b] ∧ b ≤ 1 := by
    have hans : Matching.answer (gcode G col) = [1] ∨ Matching.answer (gcode G col) = [0] := by
      unfold Matching.answer; split_ifs <;> simp
    rcases hans with h | h
    · exact ⟨1, h, le_rfl⟩
    · exact ⟨0, h, by omega⟩
  obtain ⟨h0, s0⟩ := hrun 0 (by omega)
  obtain ⟨h1, s1⟩ := hrun 1 le_rfl
  obtain ⟨a₀, ha₀⟩ : ∃ a, Search.answer (rcode (faceOf X.toLib.rot) (fun x : G.Dart => x.symm)
      X.toLib.outer X.toLib.defects (Skeleton.arcμ col μ 0)) = [a] := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a, Search.answer (rcode (faceOf X.toLib.rot) (fun x : G.Dart => x.symm)
      X.toLib.outer X.toLib.defects (Skeleton.arcμ col μ 1)) = [a] := ⟨_, rfl⟩
  rw [hb] at hhk hiff hdec h0 h1
  rw [ha₀] at s0 hdec
  rw [ha₁] at s1 hdec
  refine ⟨col, b, (List.range (nv (gcode G col))).map μ,
    rcode (faceOf X.toLib.rot) (fun x : G.Dart => x.symm) X.toLib.outer X.toLib.defects
      (Skeleton.arcμ col μ 0),
    rcode (faceOf X.toLib.rot) (fun x : G.Dart => x.symm) X.toLib.outer X.toLib.defects
      (Skeleton.arcμ col μ 1), a₀, a₁, hcol, ?_, ?_, hbl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Skeleton.runsWithin_mono hcolor le_rfl (by omega)
  · exact Skeleton.runsWithin_mono hhk (by omega) (by omega)
  · simpa using hiff
  · exact Skeleton.runsWithin_mono h0 (by omega) (by omega)
  · exact Skeleton.runsWithin_mono h1 (by omega) (by omega)
  · exact Skeleton.runsWithin_mono s0 (by omega) (by omega)
  · exact Skeleton.runsWithin_mono s1 (by omega) (by omega)
  · show X.toLib.FlipConnected ↔ _
    rw [X.toLib.flipConnected_iff_unenclosed, hdec]; simp

end ClarFries
