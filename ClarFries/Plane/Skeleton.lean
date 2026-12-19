module

public import ClarFries.Torus.Main

/-!
# Skeletons satisfy the core hypotheses

Hexagons are faces; every atom has two or three darts; at an atom of degree two only one face can be
a hexagon, since the atom lies on the outer face or on a defect; so two distinct hexagons through an
atom meet there as in a cubic graph (`Skeleton.coreHyp`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset HexSystem

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace HexSystem

variable (P : HexSystem G)

theorem orbitOf_rot (x : G.Dart) :
    orbitOf P.rot x = ({d : G.Dart | d.fst = x.fst} : Finset G.Dart) := by
  ext d; simp [P.sameCycle_iff, eq_comm]

theorem period_rot_eq_degree (x : G.Dart) : period P.rot x = G.degree x.fst := by
  rw [← card_orbitOf, orbitOf_rot, G.dart_fst_fiber_card_eq_degree]

end HexSystem

namespace Skeleton

variable (X : Skeleton G)

theorem hexes_sub_faces {H : Finset G.Dart} (hH : H ∈ X.hexes) : H ∈ faces X.rot := by
  rw [X.hexes_eq] at hH
  exact mem_of_mem_erase (mem_sdiff.1 hH).1

theorem outer_not_hex : X.outer ∉ X.hexes := by
  rw [X.hexes_eq]; simp

theorem defect_not_hex {D : Finset G.Dart} (hD : D ∈ X.defects) : D ∉ X.hexes := by
  rw [X.hexes_eq]; simp [hD]

theorem faceOf_eq_of_mem_faces {F : Finset G.Dart} (hF : F ∈ faces X.rot) {x : G.Dart}
    (hx : x ∈ F) : faceOf X.rot x = F := by
  rw [faces, mem_image] at hF
  obtain ⟨d, -, rfl⟩ := hF
  rw [faceOf_eq_orbitOf] at hx ⊢
  rw [faceOf_eq_orbitOf]
  exact orbitOf_eq_of_mem _ hx

theorem hexesAreFaces : X.HexesAreFaces :=
  fun H hH x hx => X.faceOf_eq_of_mem_faces (X.hexes_sub_faces hH) hx

theorem rot_pow_period (x : G.Dart) : (X.rot ^ G.degree x.fst) x = x := by
  rw [← X.toHexSystem.period_rot_eq_degree]; exact pow_period _ x

theorem rot_ne (d : G.Dart) : X.rot d ≠ d := by
  intro h
  have := period_le X.rot d one_pos (by simpa using h)
  rw [X.toHexSystem.period_rot_eq_degree] at this
  rcases X.degree_two_or_three d.fst with h' | h' <;> omega

theorem deg3 (d : G.Dart) : X.rot (X.rot (X.rot d)) = d ∨ X.rot (X.rot d) = d := by
  have := X.rot_pow_period d
  rcases X.degree_two_or_three d.fst with h | h <;> rw [h] at this
  · right; simpa [pow_succ, Equiv.Perm.mul_apply] using this
  · left; simpa [pow_succ, Equiv.Perm.mul_apply] using this

theorem sectors : X.Sectors := by
  intro H hH H' hH' hne x hx x' hx' hfst
  have hxx' : x ≠ x' := by
    rintro rfl
    exact hne ((X.hexesAreFaces H hH x hx).symm.trans (X.hexesAreFaces H' hH' x hx'))
  have hsc : X.rot.SameCycle x x' := (X.toHexSystem.sameCycle_iff).2 hfst
  obtain ⟨i, hi, hix⟩ := (sameCycle_iff_exists_pow_lt X.rot x).1 hsc
  rw [X.toHexSystem.period_rot_eq_degree] at hi
  rcases X.degree_two_or_three x.fst with hd | hd
  · -- degree two: the atom lies on the outer face or on a defect, which is `face x` or
    -- `face (rot x)`
    exfalso
    have h2 : X.rot (X.rot x) = x := by
      have := X.rot_pow_period x
      rw [hd] at this
      simpa [pow_succ, Equiv.Perm.mul_apply] using this
    rw [hd] at hi
    interval_cases i
    · simp at hix; exact hxx' hix
    · have e : x' = X.rot x := by simpa using hix.symm
      -- every dart at the atom is `x` or `rot x`
      have hdarts : ∀ y : G.Dart, y.fst = x.fst → y = x ∨ y = X.rot x := by
        intro y hy
        obtain ⟨j, hj, hjy⟩ := (sameCycle_iff_exists_pow_lt X.rot x).1
          ((X.toHexSystem.sameCycle_iff).2 hy.symm)
        rw [X.toHexSystem.period_rot_eq_degree, hd] at hj
        interval_cases j
        · left; simpa using hjy.symm
        · right; simpa using hjy.symm
      have hface : ∀ F ∈ faces X.rot, (∃ y ∈ F, y.fst = x.fst) → F = H ∨ F = H' := by
        rintro F hF ⟨y, hy, hyv⟩
        rcases hdarts y hyv with rfl | rfl
        · left
          rw [← X.faceOf_eq_of_mem_faces hF hy, X.hexesAreFaces H hH _ hx]
        · right
          rw [← X.faceOf_eq_of_mem_faces hF hy, ← e, X.hexesAreFaces H' hH' _ hx']
      rcases X.degree_two x.fst hd with ho | ⟨D, hD, hDv⟩
      · obtain ⟨y, hy, hyv⟩ := mem_image.1 ho
        rcases hface _ X.outer_mem ⟨y, hy, hyv⟩ with h | h
        · exact X.outer_not_hex (h ▸ hH)
        · exact X.outer_not_hex (h ▸ hH')
      · obtain ⟨y, hy, hyv⟩ := mem_image.1 hDv
        have hDf : D ∈ faces X.rot := mem_of_mem_erase (X.defects_subset hD)
        rcases hface _ hDf ⟨y, hy, hyv⟩ with h | h
        · exact X.defect_not_hex hD (h ▸ hH)
        · exact X.defect_not_hex hD (h ▸ hH')
  · rw [hd] at hi
    have h3 : X.rot (X.rot (X.rot x)) = x := by
      have := X.rot_pow_period x
      rw [hd] at this
      simpa [pow_succ, Equiv.Perm.mul_apply] using this
    interval_cases i
    · simp at hix; exact absurd hix hxx'
    · have e : x' = X.rot x := by simpa using hix.symm
      left
      refine ⟨e, fun h => ?_⟩
      rw [e] at h
      have h3' := h3
      rw [← h] at h3'
      exact X.rot_ne x h3'
    · have e : x' = X.rot (X.rot x) := by simpa [pow_succ, Equiv.Perm.mul_apply] using hix.symm
      right
      refine ⟨by rw [e, h3], fun h => ?_⟩
      rw [e] at h
      exact X.rot_ne x (X.rot.injective h)

theorem coreHyp : X.CoreHyp := ⟨X.hexesAreFaces, X.sectors, X.rot_ne, X.deg3⟩

end Skeleton

end ClarFries
