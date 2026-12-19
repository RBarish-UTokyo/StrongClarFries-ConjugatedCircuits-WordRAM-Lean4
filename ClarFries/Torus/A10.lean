module

public import ClarFries.Torus.Walk

/-!
# The monotone walk

`upSet U Δ`: the hexagons of type A of `U` on which `Δ` is positive.

`walk`: if `Δ = n ≥ 0` (integer values) lifts the passage from `U` to `M'`, all counts of `U`
are positive and `upSet U Δ` has a Hall pairing at `U`, then `M'` has at most as many hexagons of
type A as `U`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset HexSystem

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Nanotorus

variable (T : Nanotorus G)

open Classical in
/-- The hexagons of type A of `U` on which `Δ` is positive. -/
noncomputable def upSet (U : G.Subgraph) (Δ : T.cmap.faces → ℚ) : Finset (Finset G.Dart) :=
  (T.typeASet U).filter fun H => ∃ hH : H ∈ T.cmap.faces, 0 < Δ ⟨H, hH⟩

theorem mem_upSet {U : G.Subgraph} {Δ : T.cmap.faces → ℚ} {H : Finset G.Dart} :
    H ∈ T.upSet U Δ ↔ H ∈ T.typeASet U ∧ ∃ hH : H ∈ T.cmap.faces, 0 < Δ ⟨H, hH⟩ := by
  classical
  simp [upSet]

theorem upSet_subset (U : G.Subgraph) (Δ : T.cmap.faces → ℚ) : T.upSet U Δ ⊆ T.typeASet U :=
  fun _ h => (T.mem_upSet.1 h).1

theorem hexes_sub_faces {H : Finset G.Dart} (hH : H ∈ T.hexes) : H ∈ T.cmap.faces := by
  rw [T.cmap_faces, ← T.hexes_eq]; exact hH

/-- A flipped hexagon of type A becomes a hexagon of type B. -/
theorem typeB_flip_of_mem {U : G.Subgraph} {S : Finset (Finset G.Dart)} {s : Finset G.Dart}
    (hs : s ∈ S) (hA : T.TypeA U s) : T.TypeB (flip U S) s := by
  rw [typeB_iff]
  rw [typeA_iff] at hA
  intro x hx
  have hb : OnBoundary S x.fst x.snd := (onBoundary_iff T.coreHyp S x).2 ⟨s, hs, Or.inl hx⟩
  have := dbl_flip U S x
  rw [this, ← hA x hx]
  tauto

/-- The hexagons of type A after flipping `S ⊆ typeASet U`: old ones outside `S`, or new ones. -/
theorem typeA_flip_cases {U : G.Subgraph} (hU : U.IsPerfectMatching) {S : Finset (Finset G.Dart)}
    (hS : S ⊆ T.typeASet U) {r : Finset G.Dart} (hr : r ∈ T.typeASet (flip U S)) :
    (r ∈ T.typeASet U ∧ r ∉ S) ∨ r ∈ T.newHexes U S := by
  have hc := T.coreHyp
  have hSr : S ⊆ T.hexes := fun s hs => (T.mem_typeASet.1 (hS hs)).1
  have hdisj := (T.typeASet_disjoint hU).subset hS
  have halts : ∀ s ∈ S, T.IsAlternating U s := fun s hs =>
    (T.alt_iff_typeA_or_typeB U (hSr hs)).2 (Or.inl (T.mem_typeASet.1 (hS hs)).2)
  obtain ⟨hrr, hrA⟩ := T.mem_typeASet.1 hr
  have hralt' := (T.alt_iff_typeA_or_typeB _ hrr).2 (Or.inl hrA)
  by_cases halt : T.IsAlternating U r
  · left
    have hrS : r ∉ S := fun h =>
      T.not_typeA_and_typeB _ hrr hrA (T.typeB_flip_of_mem h (T.mem_typeASet.1 (hS h)).2)
    refine ⟨T.mem_typeASet.2 ⟨hrr, ?_⟩, hrS⟩
    rcases (T.alt_iff_typeA_or_typeB U hrr).1 halt with hA | hB
    · exact hA
    · exfalso
      by_cases htouch : ∃ y ∈ r, ∃ s ∈ S, y.symm ∈ s
      · obtain ⟨y, hy, s, hs, hys⟩ := htouch
        exact touched_destroyed hc hU hSr hdisj halts hs hrr halt hys
          (by rwa [SimpleGraph.Dart.symm_symm]) hralt'
      · push Not at htouch
        apply T.not_typeA_and_typeB _ hrr hrA
        rw [typeB_iff] at hB ⊢
        intro x hx
        have hb : ¬ OnBoundary S x.fst x.snd := by
          rw [bdry_iff hc hSr hrr hrS hx]
          rintro ⟨s, hs, h⟩; exact htouch x hx s hs h
        rw [dbl_flip, ← hB x hx]
        tauto
  · right
    exact mem_newHexes.2 ⟨hrr, hralt', halt⟩

/-- **The monotone walk.** -/
theorem walk (M' : G.Subgraph) (m : ℕ) : ∀ (U : G.Subgraph) (Δ : T.cmap.faces → ℚ)
    (π : Finset G.Dart → Finset G.Dart) (n : T.cmap.faces → ℕ), U.IsPerfectMatching →
    (∀ t, 0 < T.count U t) → T.IsLift U M' Δ → (∀ F, Δ F = n F) → ∑ F, n F = m →
    T.IsPairing U (T.upSet U Δ) π → (T.typeASet M').card ≤ (T.typeASet U).card := by
  classical
  have hc := T.coreHyp
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro U Δ π n hU hpos hΔ hn hsum hπ
  by_cases hz : ∀ F, n F = 0
  · -- nothing left to flip: `M' = U` on every dart
    have hconst : ∀ F F', Δ F = Δ F' := fun F F' => by rw [hn, hn, hz, hz]
    have hm := T.mval_eq_of_lift_const hΔ hconst
    have hd : ∀ x, Dbl M' x ↔ Dbl U x := by
      intro x
      have := hm x
      simp only [mval, Dbl] at this ⊢
      by_cases h1 : M'.Adj x.fst x.snd <;> by_cases h2 : U.Adj x.fst x.snd <;>
        simp_all
    have : T.typeASet M' = T.typeASet U := by
      ext H
      simp only [mem_typeASet, typeA_iff, hd]
    rw [this]
  push Not at hz
  obtain ⟨F₀, hF₀⟩ := hz
  have hF₀pos : 0 < Δ F₀ := by rw [hn]; exact_mod_cast Nat.pos_of_ne_zero hF₀
  obtain ⟨F₁, hF₁A, hF₁⟩ := T.upward_step U M' hU hpos Δ hΔ ⟨F₀, hF₀pos⟩
  set S := T.upSet U Δ with hSdef
  have hSA : S ⊆ T.typeASet U := T.upSet_subset U Δ
  have hSr : S ⊆ T.hexes := fun s hs => (T.mem_typeASet.1 (hSA hs)).1
  have hdisj := (T.typeASet_disjoint hU).subset hSA
  have halts : ∀ s ∈ S, T.IsAlternating U s := fun s hs =>
    (T.alt_iff_typeA_or_typeB U (hSr hs)).2 (Or.inl (T.mem_typeASet.1 (hSA hs)).2)
  have hF₁S : F₁.1 ∈ S := by
    have hF₁r : F₁.1 ∈ T.hexes := by rw [T.hexes_eq, ← T.cmap_faces]; exact F₁.2
    exact T.mem_upSet.2 ⟨T.mem_typeASet.2 ⟨hF₁r, hF₁A⟩, F₁.2, hF₁⟩
  set U' := flip U S
  have hU' : U'.IsPerfectMatching := flip_isPerfectMatching hc hU hSr hdisj halts
  have hl1 := T.isLift_flipSet hU hSA
  set Δ' : T.cmap.faces → ℚ := fun F => Δ F - (if F.1 ∈ S then 1 else 0)
  have hΔ' : T.IsLift U' M' Δ' := by
    have := T.isLift_add (T.isLift_neg hl1) hΔ
    convert this using 1
    funext F; simp only [Δ', Pi.add_apply, Pi.neg_apply]; ring
  set n' : T.cmap.faces → ℕ := fun F => n F - (if F.1 ∈ S then 1 else 0)
  have hn' : ∀ F, Δ' F = n' F := by
    intro F
    simp only [Δ', n']
    by_cases hF : F.1 ∈ S
    · have hpos' : 0 < Δ F := by
        obtain ⟨-, hH, hp⟩ := T.mem_upSet.1 hF
        exact hp
      have : 1 ≤ n F := by
        have := hn F; rw [this] at hpos'; exact_mod_cast hpos'
      simp only [hF, ite_true]
      rw [hn, Nat.cast_sub this]; norm_num
    · simp [hF, hn]
  have hlt : ∑ F, n' F < m := by
    rw [← hsum]
    apply Finset.sum_lt_sum
    · intro F _; simp only [n']; omega
    · exact ⟨F₁, mem_univ _, by
        simp only [n', hF₁S, ite_true]
        have : 0 < n F₁ := by
          have := hn F₁; rw [this] at hF₁; exact_mod_cast hF₁
        omega⟩
  have hpos' : ∀ t, 0 < T.count U' t := fun t => by
    rw [← T.count_eq_of_lift hl1]; exact hpos t
  -- the next set to flip consists of new hexagons
  have hS' : T.upSet U' Δ' ⊆ T.newHexes U S := by
    intro r hr
    obtain ⟨hrA, hrf, hrp⟩ := T.mem_upSet.1 hr
    rcases T.typeA_flip_cases hU hSA hrA with ⟨hrA0, hrS⟩ | hnew
    · exfalso
      have hle : ¬ 0 < Δ ⟨r, hrf⟩ := fun h => hrS (T.mem_upSet.2 ⟨hrA0, hrf, h⟩)
      simp only [Δ', hrS, ite_false, sub_zero] at hrp
      exact hle hrp
    · exact hnew
  have hS'disj := (T.typeASet_disjoint hU').subset (T.upSet_subset U' Δ')
  obtain ⟨π', hπ', -⟩ := propagate hc T.altProper hU hπ hS' hS'disj
  have hrec := ih _ hlt U' Δ' π' n' hU' hpos' hΔ' hn' rfl hπ'
  -- the hexagons of type A do not increase
  have hsub : T.typeASet U' ⊆ (T.typeASet U \ S) ∪ T.newHexes U S := by
    intro r hr
    rcases T.typeA_flip_cases hU hSA hr with ⟨h1, h2⟩ | h
    · exact mem_union_left _ (mem_sdiff.2 ⟨h1, h2⟩)
    · exact mem_union_right _ h
  have hconf := config hc T.altProper _ rfl hU hπ
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := card_sdiff_of_subset hSA
  have h3 := card_le_card hSA
  omega

end Nanotorus

end ClarFries
