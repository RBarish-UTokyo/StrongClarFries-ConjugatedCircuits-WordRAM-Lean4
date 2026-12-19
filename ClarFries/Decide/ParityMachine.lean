module

public import ClarFries.Decide.KasteleynHex
public import Kasteleyn.Machine.RayBridge

/-!
# The Pfaffian parity test on the machine: orientation and rays

A skeleton is encoded for the machine through its rotation system
(`Kasteleyn.Orient.rotEnc`), with the outer face as the root face. On the same input, followed by
the index of a defect, `Kasteleyn.Orient.orient` prints a Kasteleyn orientation and
`Kasteleyn.Orient.ray` prints the slot counts of a ray of the defect (`Skeleton.machine_ray`),
each in linear time.
-/

@[expose] public section

namespace ClarFries

open Finset Equiv Kasteleyn Kasteleyn.Orient WordRAM WordRAM.Machine WordRAM.Machine.Stmt

universe u

variable {V : Type u} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Skeleton

variable (X : Skeleton G)

theorem toRot_face_eq_iff {a b : G.Dart} :
    X.toRot.face a = X.toRot.face b ↔ faceOf X.rot a = faceOf X.rot b := by
  rw [RotationSystem.face_eq_face_iff]
  constructor
  · intro h
    ext x; simp only [faceOf, mem_filter, mem_univ, true_and]
    exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩
  · intro h
    have : b ∈ faceOf X.rot a := by
      rw [h]; simp [faceOf, Equiv.Perm.SameCycle.refl]
    simp only [faceOf, mem_filter, mem_univ, true_and] at this
    exact this

/-- A walk of darts across the faces of `X.toRot` is a dual path. -/
theorem dualPath_of_facePath :
    ∀ (L : List G.Dart) (a b : G.Dart),
      FacePath X.toRot (X.toRot.face a) L (X.toRot.face b) →
      X.DualPath (faceOf X.rot a) L (faceOf X.rot b)
  | [], a, b, h => (X.toRot_face_eq_iff).1 h
  | x :: L, a, b, ⟨h1, h2⟩ => ⟨(X.toRot_face_eq_iff).1 h1, dualPath_of_facePath L x.symm b h2⟩

/-- The number of darts of `L` on the edge of `x`. -/
theorem edgeCrossings_eq (L : List G.Dart) (x : G.Dart) :
    edgeCrossings L s(x.fst, x.snd) = L.count x + L.count x.symm := by
  classical
  unfold edgeCrossings
  induction L with
  | nil => simp
  | cons y L ih =>
    have hxy : s(y.fst, y.snd) = s(x.fst, x.snd) ↔ y = x ∨ y = x.symm := by
      have := SimpleGraph.dart_edge_eq_iff y x
      simpa [SimpleGraph.Dart.edge, Sym2.mk] using this
    have hne : x ≠ x.symm := x.symm_ne.symm
    rw [List.countP_cons, List.count_cons, List.count_cons]
    convert congrArg (· + if y = x ∨ y = x.symm then 1 else 0) ih using 1
    · congr 1
      by_cases h : y = x ∨ y = x.symm
      · simp [hxy.2 h, h]
      · simp only [h, ↓reduceIte]; simp only [hxy, h, decide_false]; rfl
    · rcases eq_or_ne y x with rfl | h1
      · simp [hne]; omega
      · rcases eq_or_ne y x.symm with rfl | h2
        · simp [h1]; omega
        · simp [h1, h2]

omit [Fintype V] in
/-- **The entries of `K(z)`** for `z = ±1`: on the dart `x`, a sign from the orientation times
`(-1)` to the number of crossings of the edge of `x` when `z = -1`. -/
theorem kmatK_dart (o : G.Dart → Bool) (L : List G.Dart) {z : ℤ} (hz : z = 1 ∨ z = -1)
    (x : G.Dart) :
    kmatK o L z x.fst x.snd =
      (-1) ^ ((if o x then 0 else 1) + if z = -1 then edgeCrossings L s(x.fst, x.snd) else 0) := by
  unfold kmatK signedAdj
  rw [dif_pos x.adj]
  change (if o x then _ else _) = _
  rcases hz with rfl | rfl
  · cases o x <;> simp
  · cases o x <;> simp [pow_add]

/-- A dart of a face. -/
noncomputable def dartOf {F : Finset G.Dart} (hF : F ∈ faces X.rot) : G.Dart :=
  (by simpa only [faces, mem_image, mem_univ, true_and] using hF :
    ∃ a, faceOf X.rot a = F).choose

theorem faceOf_dartOf {F : Finset G.Dart} (hF : F ∈ faces X.rot) :
    faceOf X.rot (X.dartOf hF) = F :=
  (by simpa only [faces, mem_image, mem_univ, true_and] using hF :
    ∃ a, faceOf X.rot a = F).choose_spec

theorem mem_faces_of_defect {D : Finset G.Dart} (hD : D ∈ X.defects) : D ∈ faces X.rot :=
  (mem_erase.1 (X.defects_subset hD)).2

/-- The outer face as a face of `X.toRot`. -/
noncomputable def outerFace : X.toRot.Face := X.toRot.face (X.dartOf X.outer_mem)

/-- A defect as a face of `X.toRot`. -/
noncomputable def defectFace {D : Finset G.Dart} (hD : D ∈ X.defects) : X.toRot.Face :=
  X.toRot.face (X.dartOf (X.mem_faces_of_defect hD))

variable (eF : X.toRot.Face ≃ Fin (Fintype.card X.toRot.Face))
  (eD : G.Dart ≃ Fin (Fintype.card G.Dart))

/-- **The ray of a defect on the machine.** On the encoding of `X` with the outer face as root,
followed by the index of the defect `D`, the program `ray` halts within `26 F + 37 S + 34` steps
and prints the slot counts of a dual path from `D` to the outer face. -/
theorem machine_ray {D : Finset G.Dart} (hD : D ∈ X.defects) :
    ∃ Ld : List G.Dart, X.DualPath D Ld X.outer ∧ Ld.length ≤ Fintype.card X.toRot.Face ∧
      RunsWithin (compile ray 0 ++ [Instr.halt])
        (inp (rotEnc X.toRot eF eD X.outerFace ++ [(eF (X.defectFace hD) : ℕ)])) (rotW X.toRot)
        (26 * Fintype.card X.toRot.Face + 37 * Fintype.card G.Dart + 34)
        ((List.range (Fintype.card G.Dart)).map ((Ld.map (pos X.toRot eF eD)).count ·)) := by
  obtain ⟨Ld, hLd, hlen, hR⟩ := ray_rotationSystem (eF := eF) (eD := eD) X.twoConnected.2.1
    X.outerFace (X.defectFace hD)
  refine ⟨Ld, ?_, hlen, hR⟩
  have := X.dualPath_of_facePath Ld _ _ hLd
  rwa [X.faceOf_dartOf, X.faceOf_dartOf] at this

end Skeleton

end ClarFries
