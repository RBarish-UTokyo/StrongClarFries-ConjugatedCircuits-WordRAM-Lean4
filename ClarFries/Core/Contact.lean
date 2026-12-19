module

public import ClarFries.Core.Basic

/-!
# Contacts between flipped, new and paired hexagons

Setting of the configuration lemma: a perfect matching `N`, a set `S` of pairwise disjoint hexagons
alternating in `N`, and `M' = flip N S`. `newHexes N S` is the set `T` of hexagons alternating in
`M'` but not in `N`.

* Every hexagon of `T` shares a bond with a hexagon of `S` (`new_touch`), and such a bond is double
  in `M'` and single in `N` (`new_contact`).
* *Mixed contacts* (`mixed_single`, `mixed_double`): let `t ∈ T` and a hexagon `p` alternating in
  `N`, not in `S`, share the bond of `x ∈ t`. If it is single, at each end of it a hexagon of `S`
  contains the other bond of `t`; if it is double, no hexagon of `S` passes through its ends.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace HexSystem

variable {P : HexSystem G}

open Classical in
/-- The hexagons alternating in `flip N S` but not in `N`. -/
noncomputable def newHexes (P : HexSystem G) (N : G.Subgraph) (S : Finset (Finset G.Dart)) :
    Finset (Finset G.Dart) :=
  P.hexes.filter fun H => P.IsAlternating (flip N S) H ∧ ¬ P.IsAlternating N H

theorem mem_newHexes {N : G.Subgraph} {S : Finset (Finset G.Dart)} {H : Finset G.Dart} :
    H ∈ P.newHexes N S ↔ H ∈ P.hexes ∧ P.IsAlternating (flip N S) H ∧ ¬ P.IsAlternating N H := by
  classical
  simp [newHexes]

variable (hc : P.CoreHyp)
include hc

/-- The darts of a hexagon are `next^i x`, `i < 6`. -/
theorem hex_eq_image {H : Finset G.Dart} (hH : H ∈ P.hexes) {x : G.Dart} (hx : x ∈ H) :
    H = (range 6).image fun i => (faceNext P.rot ^ i) x := by
  have h6 : period (faceNext P.rot) x = 6 := by
    rw [← card_orbitOf, ← faceOf_eq_orbitOf, hc.faces H hH x hx]
    exact (P.hexagon H hH).1
  rw [← hc.faces H hH x hx, faceOf_eq_orbitOf, orbitOf_eq_image, h6]

theorem next_pow_six {H : Finset G.Dart} (hH : H ∈ P.hexes) {x : G.Dart} (hx : x ∈ H) :
    (faceNext P.rot ^ 6) x = x := by
  have h6 : period (faceNext P.rot) x = 6 := by
    rw [← card_orbitOf, ← faceOf_eq_orbitOf, hc.faces H hH x hx]
    exact (P.hexagon H hH).1
  rw [← h6]; exact pow_period _ x

/-- On a hexagon outside `S`, a bond is on the boundary of `S` iff a hexagon of `S` contains its
reverse dart. -/
theorem bdry_iff {S : Finset (Finset G.Dart)} (hS : S ⊆ P.hexes) {H : Finset G.Dart}
    (hH : H ∈ P.hexes) (hHS : H ∉ S) {y : G.Dart} (hy : y ∈ H) :
    OnBoundary S y.fst y.snd ↔ ∃ s ∈ S, y.symm ∈ s := by
  rw [onBoundary_iff hc]
  constructor
  · rintro ⟨s, hs, h | h⟩
    · exact absurd (hex_eq_of_mem hc.faces hH (hS hs) hy h ▸ hs) hHS
    · exact ⟨s, hs, h⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, Or.inr h⟩

variable {N : G.Subgraph} (hN : N.IsPerfectMatching) {S : Finset (Finset G.Dart)}
  (hS : S ⊆ P.hexes) (halt : ∀ s ∈ S, P.IsAlternating N s)
include hN hS halt

theorem new_not_mem {t : Finset G.Dart} (ht : t ∈ P.newHexes N S) : t ∉ S := by
  intro h
  exact (mem_newHexes.1 ht).2.2 (halt t h)

/-- A new hexagon touches a hexagon of `S`. -/
theorem new_touch {t : Finset G.Dart} (ht : t ∈ P.newHexes N S) :
    ∃ y ∈ t, ∃ s ∈ S, y.symm ∈ s := by
  obtain ⟨htr, h1, h2⟩ := mem_newHexes.1 ht
  by_contra hno
  push Not at hno
  refine h2 ((flip_alt_iff_of_not_bdry hc htr fun y hy hb => ?_).1 h1)
  obtain ⟨s, hs, h⟩ := (bdry_iff hc hS htr (new_not_mem hc hN hS halt ht) hy).1 hb
  exact hno y hy s hs h

/-- A bond shared by a new hexagon and a hexagon of `S` is double in `flip N S` and single in `N`.
-/
theorem new_contact (hdisj : PairwiseDisjoint S) {t : Finset G.Dart} (ht : t ∈ P.newHexes N S)
    {y : G.Dart} (hy : y ∈ t) {s : Finset G.Dart} (hs : s ∈ S) (hys : y.symm ∈ s) :
    Dbl (flip N S) y ∧ ¬ Dbl N y := by
  obtain ⟨htr, h1, -⟩ := mem_newHexes.1 ht
  have hM' := flip_isPerfectMatching hc hN hS hdisj halt
  have hsalt := flip_alt_of_mem hc (hS hs) hs (halt s hs)
  have hd := alt_touch_dbl hc hM' htr (hS hs) h1 hsalt hy hys
  refine ⟨hd, fun hn => ?_⟩
  have hb : OnBoundary S y.fst y.snd := (onBoundary_iff hc S y).2 ⟨s, hs, Or.inr hys⟩
  have := (dbl_flip N S y).1 hd
  exact (this.1 hn) hb

/-- **Mixed contact, double bond.** If a new hexagon `t` and a hexagon `p` alternating in `N` (not
in `S`) share a double bond of `N`, no hexagon of `S` passes through its tail. -/
theorem mixed_double {t p : Finset G.Dart} (ht : t ∈ P.newHexes N S) (hp : p ∈ P.hexes)
    (hpS : p ∉ S) {x : G.Dart} (hx : x ∈ t) (hxp : x.symm ∈ p) (hd : Dbl N x) :
    ∀ r ∈ S, x.fst ∉ atoms r := by
  intro r hr hv
  obtain ⟨z, hz, hzv⟩ := mem_atoms.1 hv
  rcases alt_contains hc hN (hS hr) (halt r hr) hz hzv.symm hd with h | h
  · exact new_not_mem hc hN hS halt ht
      (hex_eq_of_mem hc.faces (hS hr) (mem_newHexes.1 ht).1 (h ▸ hz) hx ▸ hr)
  · exact hpS (hex_eq_of_mem hc.faces (hS hr) hp h hxp ▸ hr)

/-- **Mixed contact, single bond.** If a new hexagon `t` and a hexagon `p` alternating in `N` (not
in `S`) share a single bond of `N`, then at the tail of `x ∈ t` a hexagon of `S` contains the
reverse of the dart of `t` before `x`. -/
theorem mixed_single (hdisj : PairwiseDisjoint S) {t p : Finset G.Dart} (ht : t ∈ P.newHexes N S)
    (hp : p ∈ P.hexes) (hpS : p ∉ S) (hpalt : P.IsAlternating N p) {x : G.Dart} (hx : x ∈ t)
    (hxp : x.symm ∈ p) (hd : ¬ Dbl N x) :
    ∃ r ∈ S, (P.prev x).symm ∈ r ∧ (P.rot x).symm ∈ r := by
  obtain ⟨htr, h1, -⟩ := mem_newHexes.1 ht
  have htS := new_not_mem hc hN hS halt ht
  have hM' := flip_isPerfectMatching hc hN hS hdisj halt
  -- the bond of `x` is not on the boundary
  have hxb : ¬ OnBoundary S x.fst x.snd := by
    intro hb
    obtain ⟨s, hs, h⟩ := (bdry_iff hc hS htr htS hx).1 hb
    exact hpS (hex_eq_of_mem hc.faces (hS hs) hp h hxp ▸ hs)
  have hd' : ¬ Dbl (flip N S) x := by
    rw [dbl_flip]; tauto
  -- in `N` the atom uses the next dart of `p`, which is `rot x`
  have hpn : Dbl N (P.next x.symm) := by
    by_contra h2
    exact hd ((dbl_symm N x).1 ((hpalt _ hxp).2 h2))
  have e1 : P.next x.symm = P.rot x := by rw [next_eq, SimpleGraph.Dart.symm_symm]
  rw [e1] at hpn
  -- in `M'` the atom uses the dart before `x` on `t`
  have htn : Dbl (flip N S) (P.prev x) :=
    ((isAlternating_iff hc hM' htr).1 h1 x hx).resolve_left hd'
  have htn' : Dbl (flip N S) (P.prev x).symm := (dbl_symm _ _).2 htn
  -- the two darts differ, so the matching changed at the tail of `x`
  have hne : P.rot x ≠ (P.prev x).symm := by
    intro h
    have hrr : P.rot (P.rot x) = x := by rw [h, rot_prev_symm]
    have hnx := next_mem hc.faces hp hxp
    rw [e1] at hnx
    have hne' : t ≠ p := by
      rintro rfl
      exact symm_not_mem hc.faces hc.rot_ne htr hx hxp
    rcases hc.sectors t htr p hp hne' x hx (P.rot x) hnx (P.rot_fst x).symm with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact h' hrr.symm
    · exact h' rfl
  -- `rot x` is double in `N` but not in `M'`, so it lies on a hexagon of `S`
  have hb1 : OnBoundary S (P.rot x).fst (P.rot x).snd := by
    by_contra hb
    have := (dbl_flip N S (P.rot x)).2 ⟨fun _ => hb, fun _ => hpn⟩
    exact hne (eq_of_dbl hM' (by rw [P.rot_fst, prev_symm_fst]) this htn')
  obtain ⟨r, hr, hr1⟩ := (onBoundary_iff hc S _).1 hb1
  have hvr : x.fst ∈ atoms r := by
    rcases hr1 with h | h
    · exact mem_atoms.2 ⟨_, h, P.rot_fst x⟩
    · rw [← P.rot_fst x]; exact atoms_of_symm_mem hc (hS hr) h
  -- `(prev x).symm` is double in `M'` but not in `N`
  have hb2 : OnBoundary S (P.prev x).symm.fst (P.prev x).symm.snd := by
    by_contra hb
    have := ((dbl_flip N S _).1 htn').2 hb
    exact hne (eq_of_dbl hN (by rw [P.rot_fst, prev_symm_fst]) hpn this)
  obtain ⟨r', hr', hr2⟩ := (onBoundary_iff hc S _).1 hb2
  have hvr' : x.fst ∈ atoms r' := by
    rcases hr2 with h | h
    · exact mem_atoms.2 ⟨_, h, prev_symm_fst x⟩
    · rw [← prev_symm_fst x]; exact atoms_of_symm_mem hc (hS hr') h
  have hrr' : r' = r := by
    by_contra h
    exact Finset.disjoint_left.1 (hdisj r' hr' r hr h) hvr' hvr
  have hrot : (P.rot x).symm ∈ r := by
    rcases hr1 with h | h
    · exfalso
      have hnx := next_mem hc.faces hp hxp
      rw [e1] at hnx
      exact hpS (hex_eq_of_mem hc.faces hp (hS hr) hnx h ▸ hr)
    · exact h
  subst hrr'
  rcases hr2 with h | h
  · exact ⟨r', hr', h, hrot⟩
  · -- `prev x ∈ r'` would put `prev x` on two faces
    exfalso
    have := hex_eq_of_mem hc.faces htr (hS hr') (prev_mem hc.faces htr hx)
      (by rwa [SimpleGraph.Dart.symm_symm] at h)
    exact htS (this ▸ hr')

/-- **Mixed contact, single bond, at the head.** Under the hypotheses of `mixed_single`, at the
head of `x` a hexagon of `S` contains the reverse of the dart of `t` after `x`. -/
theorem mixed_single' (hdisj : PairwiseDisjoint S) {t p : Finset G.Dart}
    (ht : t ∈ P.newHexes N S) (hp : p ∈ P.hexes) (hpS : p ∉ S) (hpalt : P.IsAlternating N p)
    {x : G.Dart} (hx : x ∈ t) (hxp : x.symm ∈ p) (hd : ¬ Dbl N x) :
    ∃ r ∈ S, (P.next x).symm ∈ r ∧ (P.prev x.symm).symm ∈ r := by
  obtain ⟨htr, h1, -⟩ := mem_newHexes.1 ht
  have htS := new_not_mem hc hN hS halt ht
  have hM' := flip_isPerfectMatching hc hN hS hdisj halt
  have hne' : t ≠ p := by
    rintro rfl
    exact symm_not_mem hc.faces hc.rot_ne htr hx hxp
  have hxb : ¬ OnBoundary S x.fst x.snd := by
    intro hb
    obtain ⟨s, hs, h⟩ := (bdry_iff hc hS htr htS hx).1 hb
    exact hpS (hex_eq_of_mem hc.faces (hS hs) hp h hxp ▸ hs)
  have hd' : ¬ Dbl (flip N S) x := by
    rw [dbl_flip]; tauto
  -- in `N` the head of `x` uses the dart of `p` before `x.symm`
  have hpn : Dbl N (P.prev x.symm) :=
    ((isAlternating_iff hc hN hp).1 hpalt _ hxp).resolve_left (fun h => hd ((dbl_symm N x).1 h))
  have hpn' : Dbl N (P.prev x.symm).symm := (dbl_symm _ _).2 hpn
  -- in `M'` it uses the dart of `t` after `x`
  have htn : Dbl (flip N S) (P.next x) := (h1 x hx).1 |> fun _ => by
    by_contra h2; exact hd' ((h1 x hx).2 h2)
  have hw1 : (P.prev x.symm).symm.fst = x.snd := by rw [prev_symm_fst]; rfl
  have hw2 : (P.next x).fst = x.snd := P.next_fst x
  have hne : (P.prev x.symm).symm ≠ P.next x := by
    intro h
    -- then `rot⁻¹ (x.symm) = rot (x.symm)`, against the sector property for `t` and `p`
    have e1 : (P.prev x.symm).symm = P.rot.symm x.symm := by simp [prev]
    have e2 : P.next x = P.rot x.symm := rfl
    rw [e1, e2] at h
    have hrr : P.rot (P.rot x.symm) = x.symm := by
      have := congrArg P.rot h
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    have hnx := next_mem hc.faces htr hx
    rw [e2] at hnx
    rcases hc.sectors p hp t htr hne'.symm x.symm hxp (P.rot x.symm) hnx (P.rot_fst _).symm
      with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact h' hrr.symm
    · exact h' rfl
  have hb1 : OnBoundary S (P.prev x.symm).symm.fst (P.prev x.symm).symm.snd := by
    by_contra hb
    have := (dbl_flip N S _).2 ⟨fun _ => hb, fun _ => hpn'⟩
    exact hne (eq_of_dbl hM' (by rw [hw1, hw2]) this htn)
  have hb2 : OnBoundary S (P.next x).fst (P.next x).snd := by
    by_contra hb
    have := ((dbl_flip N S _).1 htn).2 hb
    exact hne (eq_of_dbl hN (by rw [hw1, hw2]) hpn' this)
  obtain ⟨r, hr, hr1⟩ := (onBoundary_iff hc S _).1 hb1
  obtain ⟨r', hr', hr2⟩ := (onBoundary_iff hc S _).1 hb2
  have hvr : x.snd ∈ atoms r := by
    rcases hr1 with h | h
    · exact mem_atoms.2 ⟨_, h, hw1⟩
    · rw [← hw1]; exact atoms_of_symm_mem hc (hS hr) h
  have hvr' : x.snd ∈ atoms r' := by
    rcases hr2 with h | h
    · exact mem_atoms.2 ⟨_, h, hw2⟩
    · rw [← hw2]; exact atoms_of_symm_mem hc (hS hr') h
  have hrr' : r' = r := by
    by_contra h
    exact Finset.disjoint_left.1 (hdisj r' hr' r hr h) hvr' hvr
  have hpr : (P.prev x.symm).symm ∈ r := by
    rcases hr1 with h | h
    · exact h
    · exfalso
      rw [SimpleGraph.Dart.symm_symm] at h
      exact hpS (hex_eq_of_mem hc.faces hp (hS hr) (prev_mem hc.faces hp hxp) h ▸ hr)
  subst hrr'
  rcases hr2 with h | h
  · exfalso
    have := hex_eq_of_mem hc.faces htr (hS hr') (next_mem hc.faces htr hx) h
    exact htS (this ▸ hr')
  · exact ⟨r', hr', h, hpr⟩

end HexSystem

end ClarFries
