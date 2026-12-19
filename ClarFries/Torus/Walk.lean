module

public import ClarFries.Torus.Types

/-!
# The monotone walk

Lifts compose, invert and shift by constants. Flipping a set of hexagons of type A raises the lift
by one on them (`isLift_flipSet`); flipping hexagons of type B lowers it (`isLift_flipSet_B`). Lifts
preserve the direction counts (`count_eq_of_lift`), which are positive as soon as some hexagon is
benzene-like (`count_pos_of_alt`).

**The monotone walk** (`walk`). Let `Δ ≥ 0` be an integer lift of the passage from `U` to `M'`, with
all counts of `U` positive, and let the hexagons of type A of `U` with `Δ > 0` have a Hall pairing
at `U`. Then `M'` has at most as many hexagons of type A as `U`. Proof: flip all hexagons of type A
with `Δ > 0`, lower `Δ` by one on them and repeat; the pairing propagates (`propagate`) and the
configuration lemma bounds the new hexagons of type A at each step.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset HexSystem

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Nanotorus

variable (T : Nanotorus G)

/-! ### Lift algebra -/

theorem isLift_add {M₁ M₂ M₃ : G.Subgraph} {Δ₁ Δ₂ : T.cmap.faces → ℚ} (h₁ : T.IsLift M₁ M₂ Δ₁)
    (h₂ : T.IsLift M₂ M₃ Δ₂) : T.IsLift M₁ M₃ (Δ₁ + Δ₂) := by
  intro x
  have e₁ := h₁ x
  have e₂ := h₂ x
  simp only [Pi.add_apply]
  linear_combination e₁ + e₂

theorem isLift_neg {M M' : G.Subgraph} {Δ : T.cmap.faces → ℚ} (h : T.IsLift M M' Δ) :
    T.IsLift M' M (-Δ) := by
  intro x
  have e := h x
  simp only [Pi.neg_apply]
  linear_combination -e

theorem isLift_add_const {M M' : G.Subgraph} {Δ : T.cmap.faces → ℚ} (h : T.IsLift M M' Δ)
    (k : ℚ) : T.IsLift M M' (fun F => Δ F + k) := by
  intro x
  have e := h x
  simp only
  linear_combination e

theorem face_mem_iff {S : Finset (Finset G.Dart)} (hS : S ⊆ T.hexes) (z : G.Dart) :
    T.cmap.face z ∈ S ↔ ∃ s ∈ S, z ∈ s := by
  constructor
  · intro h
    exact ⟨_, h, self_mem_orbitOf _ z⟩
  · rintro ⟨s, hs, hz⟩
    have hsf : s ∈ T.cmap.faces := by rw [T.cmap_faces, ← T.hexes_eq]; exact hS hs
    rw [T.face_eq_of_mem (F := ⟨s, hsf⟩) hz]
    exact hs

/-- In a set of disjoint hexagons, a dart and its reverse do not both lie on hexagons of the set. -/
theorem not_both {S : Finset (Finset G.Dart)} (hS : S ⊆ T.hexes) (hdisj : PairwiseDisjoint S)
    {x : G.Dart} {s s' : Finset G.Dart} (hs : s ∈ S) (hs' : s' ∈ S) (hx : x ∈ s)
    (hx' : x.symm ∈ s') : False := by
  have hne : s ≠ s' := by
    rintro rfl
    exact symm_not_mem T.coreHyp.faces T.rot_ne (hS hs) hx hx'
  exact Finset.disjoint_left.1 (hdisj s hs s' hs' hne) (mem_atoms.2 ⟨x, hx, rfl⟩)
    (atoms_of_symm_mem T.coreHyp (hS hs') hx')

open Classical in
/-- Flipping a set of hexagons of type A raises the lift by one on them. -/
theorem isLift_flipSet {M : G.Subgraph} (hM : M.IsPerfectMatching) {S : Finset (Finset G.Dart)}
    (hS : S ⊆ T.typeASet M) :
    T.IsLift M (flip M S) (fun F => if F.1 ∈ S then 1 else 0) := by
  have hSr : S ⊆ T.hexes := fun s hs => (T.mem_typeASet.1 (hS hs)).1
  have hdisj := (T.typeASet_disjoint hM).subset hS
  intro x
  rw [mval_flip, onBoundary_iff T.coreHyp]
  simp only [T.face_mem_iff hSr]
  by_cases h1 : ∃ s ∈ S, x ∈ s
  · have h2 : ¬ ∃ s ∈ S, x.symm ∈ s := by
      rintro ⟨s', hs', hx'⟩
      obtain ⟨s, hs, hx⟩ := h1
      exact T.not_both hSr hdisj hs hs' hx hx'
    obtain ⟨s, hs, hx⟩ := h1
    have hA := (T.typeA_iff M s).1 (T.mem_typeASet.1 (hS hs)).2 x hx
    simp only [show ∃ s ∈ S, x ∈ s ∨ x.symm ∈ s from ⟨s, hs, Or.inl hx⟩, ite_true,
      show ∃ s ∈ S, x ∈ s from ⟨s, hs, hx⟩, h2, ite_false]
    by_cases hb : T.IsBlack x <;> simp_all [sgn, mval, Dbl]
  · by_cases h2 : ∃ s ∈ S, x.symm ∈ s
    · obtain ⟨s, hs, hx⟩ := h2
      have hA := (T.typeA_iff M s).1 (T.mem_typeASet.1 (hS hs)).2 x.symm hx
      rw [T.isBlack_symm, dbl_symm] at hA
      simp only [show ∃ s ∈ S, x ∈ s ∨ x.symm ∈ s from ⟨s, hs, Or.inr hx⟩, ite_true,
        show ∃ s ∈ S, x.symm ∈ s from ⟨s, hs, hx⟩, h1, ite_false]
      by_cases hb : T.IsBlack x <;> simp_all [sgn, mval, Dbl]
    · have h3 : ¬ ∃ s ∈ S, x ∈ s ∨ x.symm ∈ s := by
        rintro ⟨s, hs, hx | hx⟩
        · exact h1 ⟨s, hs, hx⟩
        · exact h2 ⟨s, hs, hx⟩
      simp [h1, h2, h3]

open Classical in
/-- Flipping a set of hexagons of type B lowers the lift by one on them. -/
theorem isLift_flipSet_B {M : G.Subgraph} (hM : M.IsPerfectMatching)
    {S : Finset (Finset G.Dart)} (hS : S ⊆ T.typeBSet M) :
    T.IsLift M (flip M S) (fun F => if F.1 ∈ S then -1 else 0) := by
  have hSr : S ⊆ T.hexes := fun s hs => (T.mem_typeBSet.1 (hS hs)).1
  have hdisj := (T.typeBSet_disjoint hM).subset hS
  intro x
  rw [mval_flip, onBoundary_iff T.coreHyp]
  simp only [T.face_mem_iff hSr]
  by_cases h1 : ∃ s ∈ S, x ∈ s
  · have h2 : ¬ ∃ s ∈ S, x.symm ∈ s := by
      rintro ⟨s', hs', hx'⟩
      obtain ⟨s, hs, hx⟩ := h1
      exact T.not_both hSr hdisj hs hs' hx hx'
    obtain ⟨s, hs, hx⟩ := h1
    have hB := (T.typeB_iff M s).1 (T.mem_typeBSet.1 (hS hs)).2 x hx
    simp only [show ∃ s ∈ S, x ∈ s ∨ x.symm ∈ s from ⟨s, hs, Or.inl hx⟩, ite_true,
      show ∃ s ∈ S, x ∈ s from ⟨s, hs, hx⟩, h2, ite_false]
    by_cases hb : T.IsBlack x <;> simp_all [sgn, mval, Dbl]
  · by_cases h2 : ∃ s ∈ S, x.symm ∈ s
    · obtain ⟨s, hs, hx⟩ := h2
      have hB := (T.typeB_iff M s).1 (T.mem_typeBSet.1 (hS hs)).2 x.symm hx
      rw [T.isBlack_symm, dbl_symm] at hB
      simp only [show ∃ s ∈ S, x ∈ s ∨ x.symm ∈ s from ⟨s, hs, Or.inr hx⟩, ite_true,
        show ∃ s ∈ S, x.symm ∈ s from ⟨s, hs, hx⟩, h1, ite_false]
      by_cases hb : T.IsBlack x <;> simp_all [sgn, mval, Dbl]
    · have h3 : ¬ ∃ s ∈ S, x ∈ s ∨ x.symm ∈ s := by
        rintro ⟨s, hs, hx | hx⟩
        · exact h1 ⟨s, hs, hx⟩
        · exact h2 ⟨s, hs, hx⟩
      simp [h1, h2, h3]

/-! ### Direction counts -/

theorem count_eq_of_lift {M M' : G.Subgraph} {Δ : T.cmap.faces → ℚ} (h : T.IsLift M M' Δ)
    (t : ZMod 6) : T.count M t = T.count M' t := by
  have heven : ∀ t : ZMod 6, (t = 0 ∨ t = 2 ∨ t = 4) → T.count M t = T.count M' t := by
    intro t ht
    have hc : T.labelling.labelSum t (T.cmap.cob Δ) = 0 := T.labelling.labelSum_cob t Δ
    rw [CMap.Labelling.labelSum_apply] at hc
    have : ∀ y ∈ (univ.filter fun y : G.Dart => T.labelling.lab y = t),
        T.cmap.cob Δ y = -(mval M' y - mval M y) := by
      intro y hy
      have hy' : T.label y = t := (Finset.mem_filter.1 hy).2
      have hb : T.IsBlack y := T.isBlack_of_label_even hy' ht
      have e := h y
      rw [CMap.cob_apply]
      have hr : T.cmap.rev y = y.symm := rfl
      rw [hr]
      simp only [sgn, hb, ite_true, one_mul] at e
      linarith
    rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, Finset.sum_sub_distrib] at hc
    have e1 : T.count M' t = ∑ y ∈ (univ.filter fun y : G.Dart => T.labelling.lab y = t),
        mval M' y := CMap.Labelling.labelSum_apply _ _ _
    have e2 : T.count M t = ∑ y ∈ (univ.filter fun y : G.Dart => T.labelling.lab y = t),
        mval M y := CMap.Labelling.labelSum_apply _ _ _
    linarith
  have i0 := heven 0 (by simp)
  have i2 := heven 2 (by simp)
  have i4 := heven 4 (by simp)
  have k : ∀ s, T.count M (s + 3) = T.count M' (s + 3) ↔ T.count M s = T.count M' s := by
    intro s; rw [T.count_add_three, T.count_add_three]
  fin_cases t
  · exact i0
  · exact (k 1).1 i4
  · exact i2
  · exact (k 0).2 i0
  · exact i4
  · exact (k 2).2 i2

theorem count_pos_of_alt {M : G.Subgraph} {H : Finset G.Dart}
    (hH : H ∈ T.hexes) (ha : T.IsAlternating M H) (t : ZMod 6) : 0 < T.count M t := by
  classical
  obtain ⟨x₀, hx₀⟩ : H.Nonempty := by
    rw [← Finset.card_pos, (T.hexagon H hH).1]; norm_num
  have hface : T.cmap.face x₀ = H := by
    rw [T.cmap_face]; exact T.hexesAreFaces H hH x₀ hx₀
  -- the dart of `H` with a given label
  have dart : ∀ t' : ZMod 6, ∃ y ∈ H, T.label y = t' := by
    intro t'
    have := T.labelling.card_filter_face x₀ t'
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (by rw [this]; norm_num)
    rw [mem_filter, hface] at hy
    exact ⟨y, hy.1, hy.2⟩
  have pos_of : ∀ t' : ZMod 6, (∃ y ∈ H, T.label y = t' ∧ Dbl M y) → 0 < T.count M t' := by
    rintro t' ⟨y, -, hyt, hyd⟩
    rw [count, CMap.Labelling.labelSum_apply]
    have hmem : y ∈ (univ.filter fun y : G.Dart => T.labelling.lab y = t') :=
      Finset.mem_filter.2 ⟨mem_univ _, hyt⟩
    calc (0 : ℚ) < mval M y := by simp [mval, Dbl] at hyd ⊢; simp [hyd]
      _ ≤ _ := Finset.single_le_sum (fun z _ => by unfold mval; split_ifs <;> norm_num) hmem
  have parity : ∀ s : ZMod 6, ((s.val % 2 = 0 ∨ (s + 3).val % 2 = 0) ∧
      (s.val % 2 = 1 ∨ (s + 3).val % 2 = 1)) := by decide
  rcases (T.alt_iff_typeA_or_typeB M hH).1 ha with hA | hB
  · rw [typeA_iff] at hA
    rcases (parity t).1 with h0 | h0
    · obtain ⟨y, hy, hyt⟩ := dart t
      exact pos_of t ⟨y, hy, hyt, (hA y hy).2 (by unfold IsBlack; rw [hyt]; exact h0)⟩
    · obtain ⟨y, hy, hyt⟩ := dart (t + 3)
      rw [← T.count_add_three]
      exact pos_of _ ⟨y, hy, hyt, (hA y hy).2 (by unfold IsBlack; rw [hyt]; exact h0)⟩
  · rw [typeB_iff] at hB
    rcases (parity t).2 with h0 | h0
    · obtain ⟨y, hy, hyt⟩ := dart t
      exact pos_of t ⟨y, hy, hyt, (hB y hy).2 (by unfold IsBlack; rw [hyt]; omega)⟩
    · obtain ⟨y, hy, hyt⟩ := dart (t + 3)
      rw [← T.count_add_three]
      exact pos_of _ ⟨y, hy, hyt, (hB y hy).2 (by unfold IsBlack; rw [hyt]; omega)⟩

end Nanotorus

end ClarFries
