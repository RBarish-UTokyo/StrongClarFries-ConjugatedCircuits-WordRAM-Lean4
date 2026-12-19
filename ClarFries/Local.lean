module

public import ClarFries.Torus.Basic

/-!
# Local facts about hexagons

A hexagon `H` of a hexagon system whose hexagons are faces is the orbit of any of its darts under
`next`; it has six darts with six distinct tails, so it contains exactly one dart leaving each of
its atoms, `next` maps it to itself, and it never contains both darts of a bond.

`HexSystem.Sectors`: two distinct hexagons through a common atom leave it by darts `x`, `x'` with
`x' = rot x` or `x = rot x'`, but not both. Skeletons and nanotori satisfy this
(`Nanotorus.sectors`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace HexSystem

variable (P : HexSystem G)

/-- Every hexagon is a face (the face of each of its darts). -/
def HexesAreFaces : Prop := ∀ H ∈ P.hexes, ∀ x ∈ H, faceOf P.rot x = H

section Faces

variable {P}

theorem faceOf_rot_symm (x : G.Dart) : faceOf P.rot (P.rot x.symm) = faceOf P.rot x := by
  rw [faceOf_eq_orbitOf, faceOf_eq_orbitOf]
  exact orbitOf_apply (faceNext P.rot) x

theorem next_mem (hf : P.HexesAreFaces) {H : Finset G.Dart} (hH : H ∈ P.hexes) {x : G.Dart}
    (hx : x ∈ H) : P.next x ∈ H := by
  rw [← hf H hH x hx, faceOf_eq_orbitOf]
  show faceNext P.rot x ∈ orbitOf (faceNext P.rot) x
  rw [mem_orbitOf]; exact ⟨1, by simp⟩

theorem tail_injOn {H : Finset G.Dart} (hH : H ∈ P.hexes) :
    Set.InjOn (fun d : G.Dart => d.fst) H := by
  have h := P.hexagon H hH
  exact Finset.card_image_iff.1 (by rw [h.1, h.2])

/-- `next` is injective on darts, and on a hexagon two darts with the same tail are equal. -/
theorem eq_of_fst_eq {H : Finset G.Dart} (hH : H ∈ P.hexes) {x y : G.Dart} (hx : x ∈ H)
    (hy : y ∈ H) (h : x.fst = y.fst) : x = y := P.tail_injOn hH hx hy h

/-- If `rot` fixes no dart, a hexagon never contains both darts of a bond. -/
theorem symm_not_mem (hf : P.HexesAreFaces) (hrot : ∀ d, P.rot d ≠ d) {H : Finset G.Dart}
    (hH : H ∈ P.hexes) {x : G.Dart} (hx : x ∈ H) : x.symm ∉ H := by
  intro hs
  have h1 := P.next_mem hf hH hx
  have : P.next x = x.symm := P.eq_of_fst_eq hH h1 hs (by rw [P.next_fst]; rfl)
  have h2 : P.rot x.symm = x.symm := by rw [← P.next_eq]; exact this
  exact hrot _ h2

end Faces

/-- Two distinct hexagons through a common atom leave it by consecutive darts of the rotation. -/
def Sectors : Prop :=
  ∀ H ∈ P.hexes, ∀ H' ∈ P.hexes, H ≠ H' → ∀ x ∈ H, ∀ x' ∈ H', x.fst = x'.fst →
    (x' = P.rot x ∧ x ≠ P.rot x') ∨ (x = P.rot x' ∧ x' ≠ P.rot x)

end HexSystem

namespace Nanotorus

variable (T : Nanotorus G)

theorem hexesAreFaces : T.HexesAreFaces := by
  intro H hH x hx
  rw [T.hexes_eq, faces, Finset.mem_image] at hH
  obtain ⟨d, -, rfl⟩ := hH
  rw [faceOf_eq_orbitOf] at hx
  rw [faceOf_eq_orbitOf, faceOf_eq_orbitOf]
  exact orbitOf_eq_of_mem _ hx

theorem rot_ne (d : G.Dart) : T.rot d ≠ d := by
  intro h
  have := period_le T.rot d one_pos (by simpa using h)
  rw [T.period_rot] at this
  omega

theorem rot_rot_rot (d : G.Dart) : T.rot (T.rot (T.rot d)) = d := by
  have := pow_period T.rot d
  rw [T.period_rot] at this
  simpa [pow_succ, Equiv.Perm.mul_apply] using this

theorem sectors : T.Sectors := by
  intro H hH H' hH' hne x hx x' hx' hfst
  have hxx' : x ≠ x' := by
    rintro rfl
    exact hne ((T.hexesAreFaces H hH x hx).symm.trans (T.hexesAreFaces H' hH' x hx'))
  -- the darts at an atom are `x, rot x, rot (rot x)`
  have hsc : T.rot.SameCycle x x' := (T.toHexSystem.sameCycle_iff).2 hfst
  obtain ⟨i, hi, hix⟩ := (sameCycle_iff_exists_pow_lt T.rot x).1 hsc
  rw [T.period_rot] at hi
  interval_cases i
  · simp at hix; exact absurd hix hxx'
  · have e : x' = T.rot x := by simpa using hix.symm
    left
    refine ⟨e, fun h => ?_⟩
    rw [e] at h
    have h3 := T.rot_rot_rot x
    rw [← h] at h3
    exact T.rot_ne x h3
  · have e : x' = T.rot (T.rot x) := by simpa [pow_succ, Equiv.Perm.mul_apply] using hix.symm
    right
    refine ⟨by rw [e, T.rot_rot_rot], fun h => ?_⟩
    rw [e] at h
    exact T.rot_ne x (T.rot.injective h)

end Nanotorus

end ClarFries
