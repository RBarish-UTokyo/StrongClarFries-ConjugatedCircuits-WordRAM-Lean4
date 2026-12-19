module

public import ClarFries.Torus.Lift
public import ClarFries.Core.Hall

/-!
# Nanotori: the core hypotheses and the two types of benzene-like hexagons

A nanotorus satisfies `HexSystem.CoreHyp` and `HexSystem.AltProper` (from `proper`).

A benzene-like hexagon is of type A (its double bonds are its darts with black tails) or of type B
(with white tails), not both (`alt_iff_typeA_or_typeB`). Two benzene-like hexagons that share a
bond have opposite types, so hexagons of one type are pairwise disjoint: `typeA M` and `typeB M` are
Clar sets, and the Fries set is their disjoint union (`card_friesSet`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset HexSystem

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Nanotorus

variable (T : Nanotorus G)

theorem coreHyp : T.CoreHyp :=
  ⟨T.hexesAreFaces, T.sectors, T.rot_ne, fun d => Or.inl (T.rot_rot_rot d)⟩

theorem altProper : T.AltProper := by
  intro N _ H hH H' hH' _ _ x hx y hy hx' hy'
  by_cases hne : H = H'
  · subst hne
    exact absurd hx' (symm_not_mem T.coreHyp.faces T.rot_ne hH hx)
  · exact T.proper H hH H' hH' hne x hx y hy hx' hy'

theorem isBlack_next (x : G.Dart) : T.IsBlack (T.next x) ↔ ¬ T.IsBlack x := by
  rw [next_eq, T.isBlack_rot, T.isBlack_symm]

theorem typeA_iff (M : G.Subgraph) (H : Finset G.Dart) :
    T.TypeA M H ↔ ∀ x ∈ H, (Dbl M x ↔ T.IsBlack x) := by
  unfold TypeA Discordant
  refine forall₂_congr fun x _ => ?_
  simp only [Dbl]
  tauto

theorem typeB_iff (M : G.Subgraph) (H : Finset G.Dart) :
    T.TypeB M H ↔ ∀ x ∈ H, (Dbl M x ↔ ¬ T.IsBlack x) := by
  unfold TypeB Discordant
  refine forall₂_congr fun x _ => ?_
  simp only [Dbl]
  tauto

/-- **Types.** A hexagon is benzene-like iff it is of type A or of type B. -/
theorem alt_iff_typeA_or_typeB (M : G.Subgraph) {H : Finset G.Dart} (hH : H ∈ T.hexes) :
    T.IsAlternating M H ↔ T.TypeA M H ∨ T.TypeB M H := by
  have hf := T.hexesAreFaces
  constructor
  · intro ha
    -- the relation between double and black propagates along the hexagon
    obtain ⟨x₀, hx₀⟩ : H.Nonempty := by
      rw [← Finset.card_pos, (T.hexagon H hH).1]; norm_num
    have prop : ∀ c : Prop, (Dbl M x₀ ↔ (T.IsBlack x₀ ↔ c)) →
        ∀ i : ℕ, Dbl M ((faceNext T.rot ^ i) x₀) ↔ (T.IsBlack ((faceNext T.rot ^ i) x₀) ↔ c) := by
      intro c hc i
      induction i with
      | zero => simpa using hc
      | succ i ih =>
        have hm : (faceNext T.rot ^ i) x₀ ∈ H := by
          clear ih
          induction i with
          | zero => simpa using hx₀
          | succ j ihj => rw [pow_succ', Equiv.Perm.mul_apply]; exact next_mem hf hH ihj
        rw [pow_succ', Equiv.Perm.mul_apply]
        show Dbl M (T.next _) ↔ (T.IsBlack (T.next _) ↔ c)
        have := ha _ hm
        rw [T.isBlack_next]
        simp only [Dbl] at this ih ⊢
        tauto
    have hall : ∀ c : Prop, (Dbl M x₀ ↔ (T.IsBlack x₀ ↔ c)) →
        ∀ x ∈ H, Dbl M x ↔ (T.IsBlack x ↔ c) := by
      intro c hc x hx
      rw [hex_eq_image T.coreHyp hH hx₀, mem_image] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact prop c hc i
    by_cases hd : Dbl M x₀ ↔ T.IsBlack x₀
    · left
      rw [typeA_iff]
      intro x hx
      have := hall True (by simpa using hd) x hx
      simpa using this
    · right
      rw [typeB_iff]
      intro x hx
      have := hall False (by tauto) x hx
      simp only [iff_false] at this
      exact this
  · rintro (hA | hB) x hx
    · rw [typeA_iff] at hA
      have h1 := hA x hx
      have h2 := hA _ (next_mem hf hH hx)
      rw [T.isBlack_next] at h2
      simp only [Dbl] at h1 h2
      tauto
    · rw [typeB_iff] at hB
      have h1 := hB x hx
      have h2 := hB _ (next_mem hf hH hx)
      rw [T.isBlack_next] at h2
      simp only [Dbl] at h1 h2
      tauto

theorem not_typeA_and_typeB (M : G.Subgraph) {H : Finset G.Dart} (hH : H ∈ T.hexes)
    (hA : T.TypeA M H) (hB : T.TypeB M H) : False := by
  obtain ⟨x, hx⟩ : H.Nonempty := by
    rw [← Finset.card_pos, (T.hexagon H hH).1]; norm_num
  exact hA x hx (hB x hx)

/-- Two benzene-like hexagons that share a bond have opposite types. -/
theorem typeB_of_touch_typeA {M : G.Subgraph} (hM : M.IsPerfectMatching) {H H' : Finset G.Dart}
    (hH : H ∈ T.hexes) (hH' : H' ∈ T.hexes) (hA : T.TypeA M H) (ha' : T.IsAlternating M H')
    {x : G.Dart} (hx : x ∈ H) (hx' : x.symm ∈ H') : T.TypeB M H' := by
  have ha : T.IsAlternating M H := (T.alt_iff_typeA_or_typeB M hH).2 (Or.inl hA)
  have hd := alt_touch_dbl T.coreHyp hM hH hH' ha ha' hx hx'
  rcases (T.alt_iff_typeA_or_typeB M hH').1 ha' with hA' | hB'
  · exfalso
    rw [typeA_iff] at hA hA'
    have h1 := (hA x hx).1 hd
    have h2 := (hA' _ hx').1 ((dbl_symm M x).2 hd)
    rw [T.isBlack_symm] at h2
    exact h2 h1
  · exact hB'

theorem typeA_of_touch_typeB {M : G.Subgraph} (hM : M.IsPerfectMatching) {H H' : Finset G.Dart}
    (hH : H ∈ T.hexes) (hH' : H' ∈ T.hexes) (hB : T.TypeB M H) (ha' : T.IsAlternating M H')
    {x : G.Dart} (hx : x ∈ H) (hx' : x.symm ∈ H') : T.TypeA M H' := by
  rcases (T.alt_iff_typeA_or_typeB M hH').1 ha' with hA' | hB'
  · exact hA'
  · exfalso
    have ha := (T.alt_iff_typeA_or_typeB M hH).2 (Or.inr hB)
    have hd := alt_touch_dbl T.coreHyp hM hH hH' ha ha' hx hx'
    rw [typeB_iff] at hB hB'
    have h1 := (hB x hx).1 hd
    have h2 := (hB' _ hx').1 ((dbl_symm M x).2 hd)
    rw [T.isBlack_symm] at h2
    exact h2 h1

open Classical in
/-- The hexagons of type A of `M`. -/
noncomputable def typeASet (M : G.Subgraph) : Finset (Finset G.Dart) := T.hexes.filter (T.TypeA M)

open Classical in
/-- The hexagons of type B of `M`. -/
noncomputable def typeBSet (M : G.Subgraph) : Finset (Finset G.Dart) := T.hexes.filter (T.TypeB M)

theorem mem_typeASet {M : G.Subgraph} {H : Finset G.Dart} :
    H ∈ T.typeASet M ↔ H ∈ T.hexes ∧ T.TypeA M H := by
  classical
  simp [typeASet]

theorem mem_typeBSet {M : G.Subgraph} {H : Finset G.Dart} :
    H ∈ T.typeBSet M ↔ H ∈ T.hexes ∧ T.TypeB M H := by
  classical
  simp [typeBSet]

/-- Hexagons of one type are pairwise disjoint. -/
theorem typeASet_disjoint {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    PairwiseDisjoint (T.typeASet M) := by
  intro H hH H' hH' hne
  rw [mem_typeASet] at hH hH'
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨x, hx, rfl⟩ := mem_atoms.1 hv
  obtain ⟨x', hx', hx'v⟩ := mem_atoms.1 hv'
  have ha' := (T.alt_iff_typeA_or_typeB M hH'.1).2 (Or.inl hH'.2)
  have ha := (T.alt_iff_typeA_or_typeB M hH.1).2 (Or.inl hH.2)
  rcases meet_touch T.coreHyp hH.1 hH'.1 hne hx hx' hx'v.symm with ⟨-, h⟩ | ⟨-, h⟩
  · exact T.not_typeA_and_typeB M hH'.1 hH'.2 (T.typeB_of_touch_typeA hM hH.1 hH'.1 hH.2 ha' hx h)
  · exact T.not_typeA_and_typeB M hH.1 hH.2 (T.typeB_of_touch_typeA hM hH'.1 hH.1 hH'.2 ha hx' h)

theorem typeBSet_disjoint {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    PairwiseDisjoint (T.typeBSet M) := by
  intro H hH H' hH' hne
  rw [mem_typeBSet] at hH hH'
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨x, hx, rfl⟩ := mem_atoms.1 hv
  obtain ⟨x', hx', hx'v⟩ := mem_atoms.1 hv'
  have ha' := (T.alt_iff_typeA_or_typeB M hH'.1).2 (Or.inr hH'.2)
  have ha := (T.alt_iff_typeA_or_typeB M hH.1).2 (Or.inr hH.2)
  rcases meet_touch T.coreHyp hH.1 hH'.1 hne hx hx' hx'v.symm with ⟨-, h⟩ | ⟨-, h⟩
  · exact T.not_typeA_and_typeB M hH'.1 (T.typeA_of_touch_typeB hM hH.1 hH'.1 hH.2 ha' hx h) hH'.2
  · exact T.not_typeA_and_typeB M hH.1 (T.typeA_of_touch_typeB hM hH'.1 hH.1 hH'.2 ha hx' h) hH.2

theorem isClarSet_typeASet {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    T.IsClarSet (T.typeASet M) :=
  ⟨fun H hH => (T.mem_typeASet.1 hH).1, T.typeASet_disjoint hM,
    M, hM, fun H hH => (T.alt_iff_typeA_or_typeB M (T.mem_typeASet.1 hH).1).2
      (Or.inl (T.mem_typeASet.1 hH).2)⟩

theorem isClarSet_typeBSet {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    T.IsClarSet (T.typeBSet M) :=
  ⟨fun H hH => (T.mem_typeBSet.1 hH).1, T.typeBSet_disjoint hM,
    M, hM, fun H hH => (T.alt_iff_typeA_or_typeB M (T.mem_typeBSet.1 hH).1).2
      (Or.inr (T.mem_typeBSet.1 hH).2)⟩

/-- The Fries set is the disjoint union of the two types. -/
theorem card_friesSet (M : G.Subgraph) :
    (T.friesSet M).card = (T.typeASet M).card + (T.typeBSet M).card := by
  classical
  have e : T.friesSet M = T.typeASet M ∪ T.typeBSet M := by
    ext H
    simp only [HexSystem.friesSet, mem_filter, mem_union, mem_typeASet, mem_typeBSet]
    constructor
    · rintro ⟨hH, ha⟩
      rcases (T.alt_iff_typeA_or_typeB M hH).1 ha with h | h
      · exact Or.inl ⟨hH, h⟩
      · exact Or.inr ⟨hH, h⟩
    · rintro (⟨hH, h⟩ | ⟨hH, h⟩)
      · exact ⟨hH, (T.alt_iff_typeA_or_typeB M hH).2 (Or.inl h)⟩
      · exact ⟨hH, (T.alt_iff_typeA_or_typeB M hH).2 (Or.inr h)⟩
  rw [e, card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro H hA hB
  rw [mem_typeASet] at hA
  rw [mem_typeBSet] at hB
  exact T.not_typeA_and_typeB M hA.1 hA.2 hB.2

end Nanotorus

end ClarFries
