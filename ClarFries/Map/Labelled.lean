module

public import ClarFries.Map.Exact
public import ClarFries.Map.Period
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases

/-!
# Labelled tori

A *labelling* of a combinatorial map is a function `lab : D → ZMod 6` with
`lab (rot x) = lab x + 2` and `lab (rev x) = lab x + 3`, on a map whose vertices have three
darts and whose faces have six. `lab mod 2` is then a bipartition of the vertices and
`lab mod 3` a direction of the edges, each vertex having one edge of each direction. Every face
meets every label exactly once, and the map satisfies `#V + #F = #E`.

`labelSum t c` is the sum of a cochain over the darts labelled `t`. These functionals vanish on
coboundaries, and `labelSum 0`, `labelSum 2` map the closed cochains onto `ℚ²`, so a closed
cochain with `labelSum 0 c = labelSum 2 c = 0` is a coboundary (`Labelling.exact`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

theorem zmod6_add_three_add_three (a : ZMod 6) : a + 3 + 3 = a := by
  rw [add_assoc]; exact add_eq_left.2 (by decide)

/-- Two label cochains, closed, with label sums `(1, 0)` and `(0, 1)` at labels `0, 2`. -/
def ψ₁ : ZMod 6 → ℤ := fun a => if a = 0 ∨ a = 1 then 1 else if a = 3 ∨ a = 4 then -1 else 0
def ψ₂ : ZMod 6 → ℤ := fun a => if a = 1 ∨ a = 2 then 1 else if a = 4 ∨ a = 5 then -1 else 0
def φ₁ : ZMod 6 → ℚ := fun a => ψ₁ a
def φ₂ : ZMod 6 → ℚ := fun a => ψ₂ a

theorem φ₁_spec : (∀ a, φ₁ (a + 3) = - φ₁ a) ∧ (∀ a, φ₁ a + φ₁ (a + 2) + φ₁ (a + 4) = 0) := by
  have h1 : ∀ a, ψ₁ (a + 3) = - ψ₁ a := by decide
  have h2 : ∀ a, ψ₁ a + ψ₁ (a + 2) + ψ₁ (a + 4) = 0 := by decide
  exact ⟨fun a => by simp only [φ₁]; exact_mod_cast h1 a,
    fun a => by simp only [φ₁]; exact_mod_cast h2 a⟩

theorem φ₂_spec : (∀ a, φ₂ (a + 3) = - φ₂ a) ∧ (∀ a, φ₂ a + φ₂ (a + 2) + φ₂ (a + 4) = 0) := by
  have h1 : ∀ a, ψ₂ (a + 3) = - ψ₂ a := by decide
  have h2 : ∀ a, ψ₂ a + ψ₂ (a + 2) + ψ₂ (a + 4) = 0 := by decide
  exact ⟨fun a => by simp only [φ₂]; exact_mod_cast h1 a,
    fun a => by simp only [φ₂]; exact_mod_cast h2 a⟩

theorem φ_values : φ₁ 0 = 1 ∧ φ₁ 2 = 0 ∧ φ₂ 0 = 0 ∧ φ₂ 2 = 1 := by
  have : ψ₁ 0 = 1 ∧ ψ₁ 2 = 0 ∧ ψ₂ 0 = 0 ∧ ψ₂ 2 = 1 := by decide
  simp only [φ₁, φ₂, this.1, this.2.1, this.2.2.1, this.2.2.2]
  norm_num

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

/-- A labelling of the darts by `ZMod 6` compatible with `rot` and `rev`, on a map whose
vertices have three darts and whose faces have six. -/
structure Labelling where
  lab : D → ZMod 6
  lab_rot : ∀ x, lab (M.rot x) = lab x + 2
  lab_rev : ∀ x, lab (M.rev x) = lab x + 3
  period_rot : ∀ x, period M.rot x = 3
  period_faceNext : ∀ x, period M.faceNext x = 6

namespace Labelling

variable {M} (L : M.Labelling)
include L

theorem lab_faceNext (x : D) : L.lab (M.faceNext x) = L.lab x + 5 := by
  rw [faceNext_apply, L.lab_rot, L.lab_rev, add_assoc]; rfl

theorem lab_rot_pow (n : ℕ) (x : D) : L.lab ((M.rot ^ n) x) = L.lab x + 2 * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, L.lab_rot, ih]; push_cast; ring

theorem lab_faceNext_pow (n : ℕ) (x : D) : L.lab ((M.faceNext ^ n) x) = L.lab x + 5 * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, L.lab_faceNext, ih]; push_cast; ring

theorem euler : M.vertices.card + M.faces.card + 2 = M.orient.card + 2 := by
  have h1 := card_orbits_mul M.rot L.period_rot
  have h2 := card_orbits_mul M.faceNext L.period_faceNext
  have h3 := M.card_orient
  simp only [CMap.vertices, CMap.faces] at *
  omega

/-- The face of a dart meets every label exactly once. -/
theorem card_filter_face (y : D) (t : ZMod 6) :
    ((M.face y).filter (fun w => L.lab w = t)).card = 1 := by
  classical
  rw [Finset.card_eq_one]
  set i₀ : ℕ := (5 * (t - L.lab y)).val
  refine ⟨(M.faceNext ^ i₀) y, ?_⟩
  have hface : M.face y = (range 6).image (fun i => (M.faceNext ^ i) y) := by
    rw [CMap.face, orbitOf_eq_image, L.period_faceNext]
  ext w
  simp only [mem_filter, hface, mem_image, mem_range, mem_singleton]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hw⟩
    rw [L.lab_faceNext_pow] at hw
    have hi' : (i : ZMod 6) = 5 * (t - L.lab y) := by
      rw [← hw]; ring_nf
      have : (25 : ZMod 6) = 1 := by decide
      rw [this, mul_one]
    have : i = i₀ := by
      have h1 : ((i : ZMod 6)).val = i := ZMod.val_natCast_of_lt hi
      rw [← h1, hi']
    rw [this]
  · rintro rfl
    refine ⟨⟨i₀, ZMod.val_lt _, rfl⟩, ?_⟩
    rw [L.lab_faceNext_pow]
    simp only [i₀, ZMod.natCast_val, ZMod.cast_id', id]
    ring_nf
    have : (25 : ZMod 6) = 1 := by decide
    have h24 : (24 : ZMod 6) = 0 := by decide
    rw [this, h24]; ring

/-- The sum of a cochain over the darts with label `t`. -/
noncomputable def labelSum (t : ZMod 6) : (D → ℚ) →ₗ[ℚ] ℚ :=
  ∑ y ∈ (univ.filter fun y : D => L.lab y = t), LinearMap.proj y

theorem labelSum_apply (t : ZMod 6) (c : D → ℚ) :
    L.labelSum t c = ∑ y ∈ (univ.filter fun y : D => L.lab y = t), c y := by
  simp [labelSum]

/-- Summing over the darts with one label sums over the faces. -/
theorem sum_label_face (t : ZMod 6) (h : M.faces → ℚ) :
    ∑ y ∈ (univ.filter fun y : D => L.lab y = t),
        h ⟨M.face y, M.face_mem y⟩ = ∑ F, h F := by
  classical
  let f : Finset (D) → ℚ := fun O => if hO : O ∈ M.faces then h ⟨O, hO⟩ else 0
  have hf : ∀ y, h ⟨M.face y, M.face_mem y⟩ = f (M.face y) := by
    intro y; simp [f, M.face_mem y]
  rw [Finset.sum_filter, ← sum_orbits_sum M.faceNext]
  have : ∑ F : M.faces, h F = ∑ O ∈ M.faces, f O := by
    rw [← Finset.sum_coe_sort M.faces]
    refine Finset.sum_congr rfl fun F _ => ?_
    simp [f, F.2]
  rw [this]
  refine Finset.sum_congr rfl fun O hO => ?_
  obtain ⟨z, rfl⟩ := (mem_orbits _).1 hO
  have hz : ∀ w ∈ orbitOf M.faceNext z, M.face w = orbitOf M.faceNext z :=
    fun w hw => orbitOf_eq_of_mem _ hw
  have hc : ((orbitOf M.faceNext z).filter (fun w => L.lab w = t)).card = 1 :=
    L.card_filter_face z t
  rw [Finset.sum_congr rfl (g := fun w => if L.lab w = t then f (orbitOf M.faceNext z) else 0)
    (fun w hw => by rw [hf, hz w hw]), ← Finset.sum_filter, Finset.sum_const, hc, one_smul]

theorem labelSum_cob (t : ZMod 6) (h : M.faces → ℚ) :
    L.labelSum t (M.cob h) = 0 := by
  classical
  rw [labelSum_apply]
  simp only [CMap.cob_apply, Finset.sum_sub_distrib]
  rw [L.sum_label_face t h]
  have : ∑ y ∈ (univ.filter fun y : D => L.lab y = t),
      h ⟨M.face (M.rev y), M.face_mem _⟩ =
      ∑ y ∈ (univ.filter fun y : D => L.lab y = t + 3),
      h ⟨M.face y, M.face_mem _⟩ := by
    refine Finset.sum_nbij' (fun y => M.rev y) (fun y => M.rev y) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      rw [L.lab_rev, hy]
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      rw [L.lab_rev, hy, zmod6_add_three_add_three]
    · intro y _; exact M.rev_rev y
    · intro y _; exact M.rev_rev y
    · intro y _; rfl
  rw [this, L.sum_label_face (t + 3) h, sub_self]

/-- A cochain that depends only on the label. -/
def labelCochain (φ : ZMod 6 → ℚ) : D → ℚ := fun y => φ (L.lab y)

theorem labelCochain_isClosed (φ : ZMod 6 → ℚ) (h3 : ∀ a, φ (a + 3) = - φ a)
    (h0 : ∀ a, φ a + φ (a + 2) + φ (a + 4) = 0) :
    M.IsClosed (L.labelCochain φ) := by
  classical
  refine ⟨fun y => by simp only [labelCochain, L.lab_rev]; exact h3 _, fun y => ?_⟩
  have e : ∀ i : ℕ, L.labelCochain φ ((M.rot ^ i) y) = φ (L.lab y + 2 * i) := fun i => by
    simp only [labelCochain]; rw [L.lab_rot_pow]
  rw [CMap.vert, orbitOf_eq_image, L.period_rot, Finset.sum_image]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, e, e, e]
    have := h0 (L.lab y)
    push_cast
    convert this using 3 <;> ring_nf
  · intro i hi j hj hij
    exact pow_injOn M.rot y (by rw [L.period_rot]; simpa using hi)
      (by rw [L.period_rot]; simpa using hj) hij

theorem labelSum_labelCochain (φ : ZMod 6 → ℚ) (t : ZMod 6) :
    L.labelSum t (L.labelCochain φ) = M.faces.card * φ t := by
  rw [labelSum_apply]
  have : ∀ y ∈ (univ.filter fun y : D => L.lab y = t), L.labelCochain φ y =
      (fun _ => φ t : M.faces → ℚ) ⟨M.face y, M.face_mem y⟩ := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    simp [labelCochain, hy]
  rw [Finset.sum_congr rfl this, L.sum_label_face t (fun _ => φ t)]
  simp

/-- The two label sums that control exactness. -/
noncomputable def labelMap : (D → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.pi ![L.labelSum 0, L.labelSum 2]

theorem faces_pos [Nonempty D] : 0 < M.faces.card := by
  obtain ⟨y⟩ := ‹Nonempty D›
  exact Finset.card_pos.2 ⟨M.face y, M.face_mem _⟩

theorem labelMap_surj [Nonempty D] (y : Fin 2 → ℚ) :
    ∃ c, M.IsClosed c ∧ L.labelMap c = y := by
  set N : ℚ := (M.faces.card : ℚ)
  have hN : N ≠ 0 := by
    have := L.faces_pos
    simp only [N]; positivity
  refine ⟨(y 0 / N) • L.labelCochain φ₁ + (y 1 / N) • L.labelCochain φ₂, ?_, ?_⟩
  · obtain ⟨a1, b1⟩ := φ₁_spec
    obtain ⟨a2, b2⟩ := φ₂_spec
    have c1 := L.labelCochain_isClosed φ₁ a1 b1
    have c2 := L.labelCochain_isClosed φ₂ a2 b2
    refine ⟨fun d => ?_, fun d => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c1.1 d, c2.1 d]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, c1.2 d, c2.2 d]; ring
  · funext i
    fin_cases i <;>
      simp [labelMap, map_add, map_smul, labelSum_labelCochain, φ_values] <;>
      exact div_mul_cancel₀ _ hN

/-- **Exactness on a labelled torus.** A closed cochain with vanishing label sums at `0` and
`2` is a coboundary. -/
theorem exact [Nonempty D] (hconn : M.Connected) {c : D → ℚ} (hc : M.IsClosed c)
    (h0 : L.labelSum 0 c = 0) (h2 : L.labelSum 2 c = 0) :
    ∃ h, M.cob h = c := by
  refine M.exact hconn L.labelMap ?_ L.labelMap_surj
    (L.euler) hc ?_
  · intro h
    funext i
    fin_cases i <;> simp [labelMap, labelSum_cob]
  · funext i
    fin_cases i <;> simp [labelMap, h0, h2]

theorem card_label (t : ZMod 6) :
    (univ.filter fun y : D => L.lab y = t).card = M.faces.card := by
  have := L.sum_label_face t (fun _ => (1 : ℚ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_coe] at this
  exact_mod_cast this

theorem labelSum_add_three (t : ZMod 6) (c : D → ℚ) :
    L.labelSum (t + 3) c = ∑ y ∈ (univ.filter fun y : D => L.lab y = t), c (M.rev y) := by
  rw [labelSum_apply]
  symm
  refine Finset.sum_nbij' (fun y => M.rev y) (fun y => M.rev y) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    rw [L.lab_rev, hy]
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    rw [L.lab_rev, hy, zmod6_add_three_add_three]
  · intro y _; exact M.rev_rev y
  · intro y _; exact M.rev_rev y
  · intro y _; rfl

theorem labelSum_add_two (t : ZMod 6) (c : D → ℚ) :
    L.labelSum (t + 2) c = ∑ y ∈ (univ.filter fun y : D => L.lab y = t), c (M.rot y) := by
  rw [labelSum_apply]
  symm
  refine Finset.sum_nbij' (fun y => M.rot y) (fun y => M.rot.symm y) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    rw [L.lab_rot, hy]
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    have e := L.lab_rot (M.rot.symm y)
    rw [Equiv.apply_symm_apply, hy] at e
    calc L.lab (M.rot.symm y) = L.lab (M.rot.symm y) + 2 - 2 := by ring
      _ = t := by rw [← e]; ring
  · intro y _; simp
  · intro y _; simp
  · intro y _; rfl

/-- The darts of a vertex are `y`, `rot y`, `rot (rot y)`. -/
theorem sum_vert (y : D) (c : D → ℚ) :
    ∑ x ∈ M.vert y, c x = c y + c (M.rot y) + c (M.rot (M.rot y)) := by
  rw [CMap.vert, orbitOf_eq_image, L.period_rot, Finset.sum_image]
  · simp [Finset.sum_range_succ, pow_succ, Equiv.Perm.mul_apply]
  · intro i hi j hj hij
    exact pow_injOn M.rot y (by rw [L.period_rot]; simpa using hi)
      (by rw [L.period_rot]; simpa using hj) hij

/-- The label sums at `0, 2, 4` add up to the sum, over the darts labelled `0`, of the vertex
sums. -/
theorem labelSum_even (c : D → ℚ) :
    L.labelSum 0 c + L.labelSum 2 c + L.labelSum 4 c =
      ∑ y ∈ (univ.filter fun y : D => L.lab y = 0), ∑ x ∈ M.vert y, c x := by
  have e2 := L.labelSum_add_two 0 c
  have e4 := L.labelSum_add_two 2 c
  rw [zero_add] at e2
  have h22 : (2 : ZMod 6) + 2 = 4 := by decide
  rw [h22] at e4
  have e5 := L.labelSum_add_two 0 (fun y => c (M.rot y))
  rw [zero_add, labelSum_apply] at e5
  rw [e2, e4, e5, labelSum_apply]
  simp only [← Finset.sum_add_distrib, L.sum_vert]

end Labelling

end CMap

end ClarFries
