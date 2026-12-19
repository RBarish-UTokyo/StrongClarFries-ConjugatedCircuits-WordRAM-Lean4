module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Combinatorial maps

A combinatorial map on a finite type `D` of darts is a permutation `rot` together with a
fixed-point-free involution `rev`. Its vertices are the orbits of `rot`, its edges the orbits of
`rev` and its faces the orbits of `faceNext = rot ∘ rev`. Orbits are recorded as finsets
(`orbitOf`), in the same way as `ClarFries.faceOf` records faces.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]

open Classical in
/-- The orbit of `d` under `σ`, as a finset. -/
noncomputable def orbitOf (σ : Equiv.Perm D) (d : D) : Finset D := {d' | σ.SameCycle d d'}

/-- The orbits of `σ`. -/
noncomputable def orbits (σ : Equiv.Perm D) : Finset (Finset D) := univ.image (orbitOf σ)

section Orbits

variable (σ : Equiv.Perm D)

@[simp] theorem mem_orbitOf {d d' : D} : d' ∈ orbitOf σ d ↔ σ.SameCycle d d' := by
  simp [orbitOf]

theorem self_mem_orbitOf (d : D) : d ∈ orbitOf σ d := by
  simp [Equiv.Perm.SameCycle.refl]

theorem orbitOf_mem_orbits (d : D) : orbitOf σ d ∈ orbits σ := by simp [orbits]

theorem orbitOf_eq_iff {d d' : D} : orbitOf σ d = orbitOf σ d' ↔ σ.SameCycle d d' := by
  constructor
  · intro h
    have : d' ∈ orbitOf σ d := h ▸ self_mem_orbitOf σ d'
    simpa using this
  · intro h
    ext x
    simp only [mem_orbitOf]
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

theorem orbitOf_eq_of_mem {d d' : D} (h : d' ∈ orbitOf σ d) : orbitOf σ d' = orbitOf σ d :=
  (orbitOf_eq_iff σ).2 ((mem_orbitOf σ).1 h).symm

@[simp] theorem orbitOf_apply (d : D) : orbitOf σ (σ d) = orbitOf σ d :=
  (orbitOf_eq_iff σ).2 (Equiv.Perm.SameCycle.refl σ d).apply_left

@[simp] theorem orbitOf_symm_apply (d : D) : orbitOf σ (σ.symm d) = orbitOf σ d := by
  conv_rhs => rw [← Equiv.apply_symm_apply σ d]
  rw [orbitOf_apply]

theorem orbitOf_zpow (d : D) (n : ℤ) : orbitOf σ ((σ ^ n) d) = orbitOf σ d :=
  (orbitOf_eq_iff σ).2 ⟨-n, by simp [← Equiv.Perm.mul_apply]⟩

theorem mem_orbits {O : Finset D} : O ∈ orbits σ ↔ ∃ d, orbitOf σ d = O := by
  simp [orbits]

theorem apply_mem_orbitOf_iff {d x : D} : σ x ∈ orbitOf σ d ↔ x ∈ orbitOf σ d := by
  simp

theorem symm_apply_mem_orbitOf_iff {d x : D} : σ.symm x ∈ orbitOf σ d ↔ x ∈ orbitOf σ d := by
  simp

/-- A sum over an orbit is invariant under precomposition with `σ`. -/
theorem sum_orbitOf_comp {β : Type*} [AddCommMonoid β] (d : D) (g : D → β) :
    ∑ x ∈ orbitOf σ d, g (σ x) = ∑ x ∈ orbitOf σ d, g x := by
  refine Finset.sum_nbij' (fun x => σ x) (fun x => σ.symm x) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simpa using hx
  · intro x hx; simpa using hx
  · intro x _; simp
  · intro x _; simp
  · intro x _; rfl

/-- Two orbits are equal or disjoint. -/
theorem orbitOf_disjoint_or_eq (d d' : D) :
    orbitOf σ d = orbitOf σ d' ∨ Disjoint (orbitOf σ d) (orbitOf σ d') := by
  by_cases h : σ.SameCycle d d'
  · exact Or.inl ((orbitOf_eq_iff σ).2 h)
  · right
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_orbitOf] at hx hx'
    exact h (hx.trans hx'.symm)

/-- Summing a function over all orbits sums it over all darts. -/
theorem sum_orbits_sum {β : Type*} [AddCommMonoid β] (g : D → β) :
    ∑ O ∈ orbits σ, ∑ x ∈ O, g x = ∑ x, g x := by
  rw [← Finset.sum_biUnion]
  · congr 1
    ext x
    simp only [mem_biUnion, mem_univ, iff_true]
    exact ⟨orbitOf σ x, orbitOf_mem_orbits σ x, self_mem_orbitOf σ x⟩
  · intro O hO O' hO' hne
    obtain ⟨d, rfl⟩ := (mem_orbits σ).1 hO
    obtain ⟨d', rfl⟩ := (mem_orbits σ).1 hO'
    exact ((orbitOf_disjoint_or_eq σ d d').resolve_left hne)

end Orbits

/-- A combinatorial map: a rotation `rot` and a fixed-point-free involution `rev` of the darts. -/
structure CMap (D : Type*) [Fintype D] [DecidableEq D] where
  /-- The rotation: the next dart around the common vertex. -/
  rot : Equiv.Perm D
  /-- The reversal of darts. -/
  rev : Equiv.Perm D
  rev_rev : ∀ d, rev (rev d) = d
  rev_ne : ∀ d, rev d ≠ d

namespace CMap

variable (M : CMap D)

/-- The face permutation: `faceNext d = rot (rev d)`. -/
def faceNext : Equiv.Perm D := M.rev.trans M.rot

@[simp] theorem faceNext_apply (d : D) : M.faceNext d = M.rot (M.rev d) := rfl

/-- The vertices: orbits of `rot`. -/
noncomputable def vertices : Finset (Finset D) := orbits M.rot

/-- The faces: orbits of `faceNext`. -/
noncomputable def faces : Finset (Finset D) := orbits M.faceNext

/-- The vertex of a dart. -/
noncomputable def vert (d : D) : Finset D := orbitOf M.rot d

/-- The face of a dart. -/
noncomputable def face (d : D) : Finset D := orbitOf M.faceNext d

@[simp] theorem vert_mem (d : D) : M.vert d ∈ M.vertices := orbitOf_mem_orbits _ d

@[simp] theorem face_mem (d : D) : M.face d ∈ M.faces := orbitOf_mem_orbits _ d

@[simp] theorem vert_rot (d : D) : M.vert (M.rot d) = M.vert d := orbitOf_apply _ d

@[simp] theorem face_faceNext (d : D) : M.face (M.faceNext d) = M.face d := orbitOf_apply _ d

/-- The face of `rot d` is the face of `rev d`. -/
theorem face_rot (d : D) : M.face (M.rot d) = M.face (M.rev d) := by
  have : M.rot d = M.faceNext (M.rev d) := by simp [M.rev_rev]
  rw [this, face_faceNext]

@[simp] theorem rev_rev' (d : D) : M.rev (M.rev d) = d := M.rev_rev d

/-- The map is connected: any dart is reached from any other by `rot` and `rev` steps. -/
def Connected : Prop :=
  ∀ d d', Relation.ReflTransGen (fun a b => b = M.rot a ∨ b = M.rev a) d d'

/-- The dual map: rotation `faceNext`, same reversal. Its faces are the vertices of `M`. -/
def dual : CMap D where
  rot := M.faceNext
  rev := M.rev
  rev_rev := M.rev_rev
  rev_ne := M.rev_ne

@[simp] theorem dual_rot : M.dual.rot = M.faceNext := rfl
@[simp] theorem dual_rev : M.dual.rev = M.rev := rfl

theorem dual_faceNext : M.dual.faceNext = M.rot := by
  ext d; simp [dual, faceNext, M.rev_rev]

theorem dual_faces : M.dual.faces = M.vertices := by
  simp [faces, vertices, dual_faceNext]

theorem dual_vertices : M.dual.vertices = M.faces := rfl

theorem dual_face (d : D) : M.dual.face d = M.vert d := by
  simp [face, vert, dual_faceNext]

theorem dual_vert (d : D) : M.dual.vert d = M.face d := rfl

/-- `rot` steps are generated by `faceNext` and `rev` steps, so the dual is connected iff the map
is. -/
theorem Connected.dual (h : M.Connected) : M.dual.Connected := by
  intro d d'
  induction h d d' with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    rename_i a b
    rcases hab with rfl | rfl
    · -- `rot a = faceNext (rev a)`
      refine (ih.tail (Or.inr rfl)).tail (Or.inl ?_)
      simp [faceNext, M.rev_rev]
    · exact ih.tail (Or.inr rfl)

end CMap

end ClarFries
