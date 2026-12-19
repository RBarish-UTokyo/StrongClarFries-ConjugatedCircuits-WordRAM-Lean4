module

public import ClarFries.ToLib
public import ClarFries.Decide.ParityPipeline
public import ClarFries.Flip.Basic
public import WordRAM.Machine.IsWord

/-!
# The Pfaffian test, proved from a small part of the library

`PfaffianRun.pfaffian_test : Spec.PfaffianTest`, proved importing only the modules it needs (the
parity pipeline, `Skeleton.parity_decision` and `Skeleton.flipConnected_iff_unenclosed`),
so that the test can be used without the rest of the library.
-/

@[expose] public section

namespace ClarFries

namespace Spec

open Finset

/-! ## The Pfaffian test -/

/-- **The Pfaffian test on the word RAM (Monte Carlo), any skeleton.** Five fixed word
programs (no real instruction, `WordRAM.Program.IsWord`), each reading the output of the previous
one. For any numbering `eF` of the faces, `eD` of the darts and `eV` of the vertices:

1. `orient` on the encoding of the rotation system (root: the outer face) prints a list `a` (an
   orientation, one bit per dart slot);
2. for each defect `D`, `ray` on the encoding followed by the number of `D` prints a list `r D`
   (the counts per dart slot of a ray from `D` to the outer face);
3. for each prime `p`, defect `D` and `z = ±1`, `signs` on `X.sigIn eF eD eV p a' b'` (the
   edges, the bits `a' t = a[t]`, and the counts `b' t = (r D)[t]` for `z = -1` or zeros for
   `z = 1`) prints a list `s`; `build` on `s` prints a list `b`; `detMod` on `b` prints one word
   `val p D z`.

The words compared are the determinants `det K_D(1)` and `det K_D(-1)` modulo `p` of the signed
adjacency matrices of the Kasteleyn orientation with the edges crossed by the ray weighted by `z`,
that is the squares of the two Pfaffians (the program computes `det K_D(z) mod p` by Gaussian
elimination). The test is one-sided: if the skeleton is flip connected,
`val p D 1 = val p D (-1)` for every prime `p` and every defect; if not, at most `2 #E + 2` of the
primes up to any bound `N` pass for all defects. With `n` vertices, `orient` takes at most
`225 n + 99` steps and `ray` `189 n + 86` (words at most `27 n + 16`); `signs`, `build` and `detMod`
take at most `84 n + 18`, `9 n² + 66 n + 21` and `11 n³ + 37 n² + 12 n ⌊log₂ p⌋ + 62 n + 17` steps
(words at most `n² + p² + p + 45 n + 24`): per defect, the ray and the two chains take at most
`22 n³ + 92 n² + 24 n ⌊log₂ p⌋ + 613 n + 198` steps, `O(n³ + n log p)`. -/
def PfaffianTest : Prop :=
  ∃ orient ray signs build detMod : WordRAM.Program,
    (WordRAM.Program.IsWord orient ∧ WordRAM.Program.IsWord ray ∧ WordRAM.Program.IsWord signs ∧
      WordRAM.Program.IsWord build ∧ WordRAM.Program.IsWord detMod) ∧
    ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (X : Skeleton G) (eF : Face X.rot ≃ Fin (Fintype.card (Face X.rot)))
      (eD : G.Dart ≃ Fin (Fintype.card G.Dart)) (eV : V ≃ Fin (Fintype.card V)),
      ∃ (a : List ℕ) (r : Finset G.Dart → List ℕ) (val : ℕ → Finset G.Dart → ℤ → ℕ),
        WordRAM.RunsWithin orient (inp (rotEnc X.rot eF eD X.outerFace))
          (27 * Fintype.card V + 16) (225 * Fintype.card V + 99) a ∧
        (∀ D (hD : D ∈ X.defects),
          WordRAM.RunsWithin ray
            (inp (rotEnc X.rot eF eD X.outerFace ++ [(eF (X.defectFace hD) : ℕ)]))
            (27 * Fintype.card V + 16) (189 * Fintype.card V + 86) (r D)) ∧
        (∀ p : ℕ, p.Prime → ∀ D ∈ X.defects, ∀ z : ℤ, (z = 1 ∨ z = -1) →
          ∃ s b : List ℕ,
            WordRAM.RunsWithin signs
              (inp (X.sigIn eF eD eV p (fun t => a.getD t 0)
                (fun t => if z = -1 then (r D).getD t 0 else 0)))
              (Fintype.card V * Fintype.card V + p * p + p + 45 * Fintype.card V + 24)
              (84 * Fintype.card V + 18) s ∧
            WordRAM.RunsWithin build (inp s)
              (Fintype.card V * Fintype.card V + p * p + p + 45 * Fintype.card V + 24)
              (9 * (Fintype.card V * Fintype.card V) + 66 * Fintype.card V + 21) b ∧
            WordRAM.RunsWithin detMod (inp b)
              (Fintype.card V * Fintype.card V + p * p + p + 45 * Fintype.card V + 24)
              (11 * Fintype.card V ^ 3 + 37 * Fintype.card V ^ 2 +
                12 * Fintype.card V * Nat.log 2 p + 62 * Fintype.card V + 17) [val p D z]) ∧
        (X.FlipConnected → ∀ p : ℕ, p.Prime → ∀ D ∈ X.defects, val p D 1 = val p D (-1)) ∧
        (¬ X.FlipConnected → ∀ N : ℕ,
          ((Nat.primesLE N).filter fun p => ∀ D ∈ X.defects, val p D 1 = val p D (-1)).card ≤
            2 * G.edgeFinset.card + 2)

end Spec

namespace PfaffianRun

open WordRAM

section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (X : Spec.Skeleton G)

theorem toLib_flipConnected : X.toLib.FlipConnected ↔ X.FlipConnected := Iff.rfl

end

section
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (X : Spec.Skeleton G) (eF : Spec.Face X.rot ≃ Fin (Fintype.card (Spec.Face X.rot)))
  (eD : G.Dart ≃ Fin (Fintype.card G.Dart)) (eV : V ≃ Fin (Fintype.card V))

theorem toLib_rotEnc :
    Kasteleyn.Orient.rotEnc X.toLib.toRot eF eD X.toLib.outerFace =
      Spec.rotEnc X.rot eF eD X.outerFace := rfl

theorem toLib_defectFace {D : Finset G.Dart} (hD : D ∈ X.defects) :
    ((eF (X.toLib.defectFace hD) : ℕ)) = (eF (X.defectFace hD) : ℕ) := rfl

theorem toLib_sigIn (p : ℕ) (a b : ℕ → ℕ) :
    X.toLib.sigIn eF eD eV p a b = X.sigIn eF eD eV p a b := rfl

/-- `sigIn` reads its bits and counts only below the number of darts. -/
theorem sigIn_congr (p : ℕ) {a b a' b' : ℕ → ℕ} (ha : ∀ t < Fintype.card G.Dart, a t = a' t)
    (hb : ∀ t < Fintype.card G.Dart, b t = b' t) :
    X.sigIn eF eD eV p a b = X.sigIn eF eD eV p a' b' := by
  unfold Spec.Skeleton.sigIn Spec.ofFun
  congr 1
  funext j
  have hj := j.2
  unfold Spec.Skeleton.sigW
  split_ifs <;> first | rfl | (apply ha; omega) | (apply hb; omega)

end

section
open Skeleton Kasteleyn Kasteleyn.Orient Machine Machine.Stmt
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X : ClarFries.Skeleton G} {eF : X.toRot.Face ≃ Fin (Fintype.card X.toRot.Face)}
  {eD : G.Dart ≃ Fin (Fintype.card G.Dart)}

/-- Flip form of `parity_decision`: the same statement with `FlipConnected` for
`Unenclosed`. -/
theorem parity_decision' {o : ℕ → ℕ} {P : Finset G.Dart → List G.Dart}
    (hK : X.toRot.IsKasteleyn (oDec X eF eD o) X.outerFace)
    (hP : ∀ D ∈ X.defects, X.DualPath D (P D) X.outer) (N : ℕ) :
    (X.FlipConnected ↔ ∀ D ∈ X.defects,
      (kmatK (oDec X eF eD o) (P D) 1).det = (kmatK (oDec X eF eD o) (P D) (-1)).det) ∧
    (X.FlipConnected → ∀ p : ℕ, p.Prime → ∀ D ∈ X.defects,
      [((kmatK (oDec X eF eD o) (P D) 1).det : ZMod p).val] =
        [((kmatK (oDec X eF eD o) (P D) (-1)).det : ZMod p).val]) ∧
    (¬ X.FlipConnected → ((Nat.primesLE N).filter fun p => ∀ D ∈ X.defects,
      [((kmatK (oDec X eF eD o) (P D) 1).det : ZMod p).val] =
        [((kmatK (oDec X eF eD o) (P D) (-1)).det : ZMod p).val]).card ≤
      2 * G.edgeFinset.card + 2) := by
  rw [X.flipConnected_iff_unenclosed]; exact parity_decision (X := X) (eF := eF) (eD := eD) hK hP N

end

theorem getD_map_range (f : ℕ → ℕ) {S t : ℕ} (ht : t < S) :
    ((List.range S).map f).getD t 0 = f t := by
  simp [List.getD_eq_getElem?_getD, ht]

theorem detCost_le (d : List ℕ) {n p : ℕ} (h1 : NestedDissection.DetMod.dim d = n)
    (h2 : NestedDissection.DetMod.prm d = p) :
    NestedDissection.DetMod.detCost d + 1 ≤
      11 * n ^ 3 + 37 * n ^ 2 + 12 * n * Nat.log 2 p + 62 * n + 17 := by
  have h := Nat.mul_le_mul_left (NestedDissection.DetMod.dim d)
    (NestedDissection.DetMod.colCost_le d)
  unfold NestedDissection.DetMod.detCost
  rw [h1, h2] at h
  rw [h1]
  have e : n * (11 * n * n + 30 * n + 12 * Nat.log 2 p + 62) =
      11 * n ^ 3 + 30 * n ^ 2 + 12 * n * Nat.log 2 p + 62 * n := by ring
  have e2 : 7 * n * n = 7 * n ^ 2 := by ring
  omega

open Kasteleyn Kasteleyn.Orient Machine Machine.Stmt in
/-- **The Pfaffian test on the word RAM (Monte Carlo)** (`Spec.PfaffianTest`), from the
library theorems `Skeleton.parity_pipeline` and `Skeleton.parity_decision`. -/
theorem pfaffian_test : Spec.PfaffianTest := by
  refine ⟨compile Orient.orient 0 ++ [Instr.halt], compile Orient.ray 0 ++ [Instr.halt],
    compile NestedDissection.DetMod.signs 0 ++ [Instr.halt],
    compile NestedDissection.DetMod.build 0 ++ [Instr.halt],
    compile NestedDissection.DetMod.detMod 0 ++ [Instr.halt],
    ⟨Stmt.isWord_compile_halt (by kernel_rfl), Stmt.isWord_compile_halt (by kernel_rfl),
      Stmt.isWord_compile_halt (by kernel_rfl), Stmt.isWord_compile_halt (by kernel_rfl),
      Stmt.isWord_compile_halt (by kernel_rfl)⟩, ?_⟩
  intro V _ _ G _ X eF eD eV
  obtain ⟨o, P, hO, hbit, hK, hR, hS⟩ := Skeleton.parity_pipeline (X := X.toLib) (eF := eF) (eD := eD) (eV := eV)
  have hF := Skeleton.card_face_le X.toLib
  have hSd := Skeleton.card_dart_le X.toLib
  have hm := edList_length_le (G := G)
  have hP : ∀ D ∈ X.defects, X.toLib.DualPath D (P D) X.toLib.outer := fun D hD => (hR D hD).1
  have hW : rotW X.toLib.toRot ≤ 27 * Fintype.card V + 16 := by unfold rotW; omega
  have hpW : ∀ p, X.toLib.pipeW p ≤
      Fintype.card V * Fintype.card V + p * p + p + 45 * Fintype.card V + 24 := by
    intro p; unfold Skeleton.pipeW; omega
  refine ⟨(List.range (Fintype.card G.Dart)).map o,
    fun D => (List.range (Fintype.card G.Dart)).map (Skeleton.cnt X.toLib eF eD (-1) (P D)),
    fun p D z => ((Skeleton.kmatK (Skeleton.oDec X.toLib eF eD o) (P D) z).det : ZMod p).val,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← toLib_rotEnc X]
    exact Machine.RunsWithin.mono hO hW (by omega)
  · intro D hD
    have h := (hR D hD).2
    exact Machine.RunsWithin.mono h hW (by omega)
  · intro p hp D hD z hz
    obtain ⟨h1, h2, h3⟩ := hS p hp D hD z hz
    have e : X.toLib.sigIn eF eD eV p o (Skeleton.cnt X.toLib eF eD z (P D)) =
        X.sigIn eF eD eV p (fun t => ((List.range (Fintype.card G.Dart)).map o).getD t 0)
          (fun t => if z = -1 then ((List.range (Fintype.card G.Dart)).map
            (Skeleton.cnt X.toLib eF eD (-1) (P D))).getD t 0 else 0) := by
      rw [toLib_sigIn X]
      refine sigIn_congr X eF eD eV p (fun t ht => (getD_map_range _ ht).symm)
        (fun t ht => ?_)
      rw [getD_map_range _ ht]
      unfold Skeleton.cnt
      by_cases hz' : z = -1 <;> simp [hz']
    have hdim := Skeleton.dim_sigIn (X := X.toLib) (eF := eF) (eD := eD) (eV := eV) (p := p)
      (a := o) (b := Skeleton.cnt X.toLib eF eD z (P D))
    have hprm := Skeleton.prm_sigIn (X := X.toLib) (eF := eF) (eD := eD) (eV := eV) (p := p)
      (a := o) (b := Skeleton.cnt X.toLib eF eD z (P D))
    have hdc := detCost_le _ hdim hprm
    rw [e] at h1 h2 h3 hdc
    have hb1 : 28 * (edList G).length + 18 ≤ 84 * Fintype.card V + 18 := by omega
    have hb2 : 9 * (Fintype.card V * Fintype.card V) + 22 * (edList G).length + 21 ≤
        9 * (Fintype.card V * Fintype.card V) + 66 * Fintype.card V + 21 := by omega
    exact ⟨_, _, Machine.RunsWithin.mono h1 (hpW p) hb1, Machine.RunsWithin.mono h2 (hpW p) hb2,
      Machine.RunsWithin.mono h3 (hpW p) hdc⟩
  · intro hfc p hp D hD
    have h := (parity_decision' (X := X.toLib) (eF := eF) (eD := eD) hK hP 0).2.1
      hfc p hp D hD
    simpa using h
  · intro hfc N
    have h := (parity_decision' (X := X.toLib) (eF := eF) (eD := eD) hK hP N).2.2 hfc
    refine le_trans (le_of_eq (congrArg Finset.card (Finset.filter_congr fun p _ => ?_))) h
    simp only [List.cons.injEq, and_true]
    exact Iff.rfl

end PfaffianRun

end ClarFries
