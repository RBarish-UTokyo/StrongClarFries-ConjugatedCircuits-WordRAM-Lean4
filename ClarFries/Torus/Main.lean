module

public import ClarFries.Torus.A10

/-!
# The nanotorus theorems

* `card_friesSet_le`: every Kekulé structure has at most `2|Y|` benzene-like hexagons, `Y` a maximum
  Clar set (its hexagons of type A and of type B form Clar sets).
* `key`: for a maximum Clar set `Y` shown by `N`, flipping the hexagons of `Y` of type A gives
  `M_B`, in which every hexagon of `Y` is of type B and which has at least `|Y|` hexagons of type A
  (the monotone walk, from `M_B` up to `M_A = flip M_B Y`). So `M_B` has `2|Y|` benzene-like
  hexagons.
* `nanotorus_A'`, `nanotorus_B'`, `nanotorus_fries_eq_two_clar'`: the three statements.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset HexSystem

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Nanotorus

variable (T : Nanotorus G)

theorem card_friesSet_le {M : G.Subgraph} (hM : M.IsPerfectMatching) {Y : Finset (Finset G.Dart)}
    (hY : T.IsMaximumClarSet Y) : (T.friesSet M).card ≤ 2 * Y.card := by
  rw [T.card_friesSet]
  have h1 := hY.2 _ (T.isClarSet_typeASet hM)
  have h2 := hY.2 _ (T.isClarSet_typeBSet hM)
  omega

/-- A flipped hexagon of type B becomes a hexagon of type A. -/
theorem typeA_flip_of_mem_B {U : G.Subgraph} {S : Finset (Finset G.Dart)} {s : Finset G.Dart}
    (hs : s ∈ S) (hB : T.TypeB U s) : T.TypeA (flip U S) s := by
  rw [typeA_iff]
  rw [typeB_iff] at hB
  intro x hx
  have hb : OnBoundary S x.fst x.snd := (onBoundary_iff T.coreHyp S x).2 ⟨s, hs, Or.inl hx⟩
  have := dbl_flip U S x
  rw [this, hB x hx]
  tauto

theorem mem_friesSet_iff {M : G.Subgraph} {H : Finset G.Dart} :
    H ∈ T.friesSet M ↔ H ∈ T.hexes ∧ T.IsAlternating M H := by
  classical
  simp [HexSystem.friesSet]

open Classical in
/-- **The key construction.** -/
theorem key {Y : Finset (Finset G.Dart)} (hY : T.IsMaximumClarSet Y) {N : G.Subgraph}
    (hN : N.IsPerfectMatching) (hYN : Y ⊆ T.friesSet N) :
    let MB := flip N (Y.filter (T.TypeA N))
    MB.IsPerfectMatching ∧ Y ⊆ T.typeBSet MB ∧ Y.card ≤ (T.typeASet MB).card := by
  intro MB
  have hc := T.coreHyp
  have hYr : Y ⊆ T.hexes := hY.1.1
  have hYdisj : PairwiseDisjoint Y := hY.1.2.1
  set SA := Y.filter (T.TypeA N)
  have hSAY : SA ⊆ Y := filter_subset _ _
  have hYalt : ∀ H ∈ Y, T.IsAlternating N H := fun H hH => (T.mem_friesSet_iff.1 (hYN hH)).2
  have hSAA : SA ⊆ T.typeASet N := fun s hs =>
    T.mem_typeASet.2 ⟨hYr (hSAY hs), (mem_filter.1 hs).2⟩
  have hMB : MB.IsPerfectMatching :=
    flip_isPerfectMatching hc hN (hSAY.trans hYr) (hYdisj.subset hSAY)
      (fun s hs => hYalt s (hSAY hs))
  -- every hexagon of `Y` is of type B in `M_B`
  have hYB : Y ⊆ T.typeBSet MB := by
    intro r hr
    refine T.mem_typeBSet.2 ⟨hYr hr, ?_⟩
    by_cases hrS : r ∈ SA
    · exact T.typeB_flip_of_mem hrS (mem_filter.1 hrS).2
    · have hB : T.TypeB N r := by
        rcases (T.alt_iff_typeA_or_typeB N (hYr hr)).1 (hYalt r hr) with hA | hB
        · exact absurd (mem_filter.2 ⟨hr, hA⟩) hrS
        · exact hB
      rw [typeB_iff] at hB ⊢
      intro x hx
      have hb : ¬ OnBoundary SA x.fst x.snd := by
        rw [onBoundary_iff hc]
        rintro ⟨s, hs, h | h⟩
        · exact hrS (hex_eq_of_mem hc.faces (hYr hr) (hYr (hSAY hs)) hx h ▸ hs)
        · have hne : r ≠ s := fun e => hrS (e ▸ hs)
          have := touch_meet hc (hYr (hSAY hs)) hx h
          exact Finset.disjoint_left.1 (hYdisj r hr s (hSAY hs) hne) (mem_inter.1 this).1
            (mem_inter.1 this).2
      rw [dbl_flip, ← hB x hx]
      tauto
  refine ⟨hMB, hYB, ?_⟩
  rcases Y.eq_empty_or_nonempty with hYe | ⟨y₀, hy₀⟩
  · rw [hYe]; simp
  -- `Y` is exactly the set of hexagons of type B of `M_B`
  have hYeq : T.typeBSet MB = Y :=
    (Finset.eq_of_subset_of_card_le hYB (hY.2 _ (T.isClarSet_typeBSet hMB))).symm
  -- the counts are positive
  have hl0 := T.isLift_flipSet hN hSAA
  have hpos : ∀ t, 0 < T.count MB t := fun t => by
    rw [← T.count_eq_of_lift hl0]
    exact T.count_pos_of_alt (hYr hy₀) (hYalt y₀ hy₀) t
  -- `M_A = flip M_B Y`, with lift `1 - 1_Y ≥ 0`
  set MA := flip MB Y
  have hl := T.isLift_add_const (T.isLift_flipSet_B hMB (hYeq ▸ subset_refl _ : Y ⊆ T.typeBSet MB)) 1
  set Δ : T.cmap.faces → ℚ := fun F => (if F.1 ∈ Y then -1 else 0) + 1
  let n : T.cmap.faces → ℕ := fun F => if F.1 ∈ Y then 0 else 1
  have hn : ∀ F, Δ F = n F := fun F => by
    simp only [Δ, n]; split_ifs <;> norm_num
  -- the hexagons to flip upward: type A of `M_B` outside `Y`; they have a Hall pairing into `Y`
  have hup : T.upSet MB Δ = T.typeASet MB := by
    ext r
    rw [mem_upSet]
    constructor
    · exact fun h => h.1
    · intro hr
      refine ⟨hr, T.hexes_sub_faces (T.mem_typeASet.1 hr).1, ?_⟩
      have hrY : r ∉ Y := fun h => T.not_typeA_and_typeB MB (T.mem_typeASet.1 hr).1
        (T.mem_typeASet.1 hr).2 (T.mem_typeBSet.1 (hYB h)).2
      simp [Δ, hrY]
  have hAalt : ∀ s ∈ T.typeASet MB, T.IsAlternating MB s := fun s hs =>
    (T.alt_iff_typeA_or_typeB MB (T.mem_typeASet.1 hs).1).2 (Or.inl (T.mem_typeASet.1 hs).2)
  have hBalt : ∀ s ∈ Y, T.IsAlternating MB s := fun s hs =>
    (T.alt_iff_typeA_or_typeB MB (hYr hs)).2 (Or.inr (T.mem_typeBSet.1 (hYB hs)).2)
  obtain ⟨π, hπ, -⟩ := exists_pairing (fun s hs => (T.mem_typeASet.1 hs).1)
    (T.typeASet_disjoint hMB) hAalt hYr hYdisj hBalt (by
      intro Z hZ
      -- `(Y \ N(Z)) ∪ Z` is a Clar set shown by `M_B`
      set NZ := Y.filter fun q => ∃ z ∈ Z, Touch z q
      have hZY : Disjoint Z Y := by
        rw [Finset.disjoint_left]
        intro r hrZ hrY
        exact T.not_typeA_and_typeB MB (hYr hrY) (T.mem_typeASet.1 (hZ hrZ)).2
          (T.mem_typeBSet.1 (hYB hrY)).2
      have hclar : T.IsClarSet ((Y \ NZ) ∪ Z) := by
        refine ⟨fun r hr => ?_, fun r hr r' hr' hne => ?_, MB, hMB, fun r hr => ?_⟩
        · rcases mem_union.1 hr with h | h
          · exact hYr (mem_sdiff.1 h).1
          · exact (T.mem_typeASet.1 (hZ h)).1
        · rcases mem_union.1 hr with h | h <;> rcases mem_union.1 hr' with h' | h'
          · exact hYdisj r (mem_sdiff.1 h).1 r' (mem_sdiff.1 h').1 hne
          · -- `r ∈ Y \ N(Z)`, `r' ∈ Z`
            rw [Finset.disjoint_left]
            intro v hv hv'
            obtain ⟨x, hx, rfl⟩ := mem_atoms.1 hv
            obtain ⟨x', hx', hx'v⟩ := mem_atoms.1 hv'
            have hrr := hYr (mem_sdiff.1 h).1
            have hrr' := (T.mem_typeASet.1 (hZ h')).1
            rcases meet_touch hc hrr hrr' hne hx hx' hx'v.symm with ⟨-, ht⟩ | ⟨-, ht⟩
            · exact (mem_sdiff.1 h).2 (mem_filter.2 ⟨(mem_sdiff.1 h).1, r', h', x.symm, ht,
                by rwa [SimpleGraph.Dart.symm_symm]⟩)
            · exact (mem_sdiff.1 h).2 (mem_filter.2 ⟨(mem_sdiff.1 h).1, r', h', x', hx', ht⟩)
          · rw [Finset.disjoint_left]
            intro v hv hv'
            obtain ⟨x, hx, rfl⟩ := mem_atoms.1 hv
            obtain ⟨x', hx', hx'v⟩ := mem_atoms.1 hv'
            have hrr := (T.mem_typeASet.1 (hZ h)).1
            have hrr' := hYr (mem_sdiff.1 h').1
            rcases meet_touch hc hrr hrr' hne hx hx' hx'v.symm with ⟨-, ht⟩ | ⟨-, ht⟩
            · exact (mem_sdiff.1 h').2 (mem_filter.2 ⟨(mem_sdiff.1 h').1, r, h, x, hx, ht⟩)
            · exact (mem_sdiff.1 h').2 (mem_filter.2 ⟨(mem_sdiff.1 h').1, r, h, x'.symm, ht,
                by rwa [SimpleGraph.Dart.symm_symm]⟩)
          · exact T.typeASet_disjoint hMB r (hZ h) r' (hZ h') hne
        · rcases mem_union.1 hr with h | h
          · exact hBalt r (mem_sdiff.1 h).1
          · exact hAalt r (hZ h)
      have hcard := hY.2 _ hclar
      have hNZY : NZ ⊆ Y := filter_subset _ _
      rw [card_union_of_disjoint (by
        rw [Finset.disjoint_left]
        intro r h1 h2
        exact Finset.disjoint_left.1 hZY h2 (mem_sdiff.1 h1).1),
        card_sdiff_of_subset hNZY] at hcard
      have := card_le_card hNZY
      have hfinal : Z.card ≤ NZ.card := by omega
      convert hfinal using 2)
  have hwalk := T.walk MA _ MB Δ π n hMB hpos hl hn rfl (hup ▸ hπ)
  have hYA : Y ⊆ T.typeASet MA := fun r hr =>
    T.mem_typeASet.2 ⟨hYr hr, T.typeA_flip_of_mem_B hr (T.mem_typeBSet.1 (hYB hr)).2⟩
  exact (card_le_card hYA).trans hwalk

open Classical in
theorem two_le_card_friesSet {Y : Finset (Finset G.Dart)} (hY : T.IsMaximumClarSet Y)
    {N : G.Subgraph} (hN : N.IsPerfectMatching) (hYN : Y ⊆ T.friesSet N) :
    2 * Y.card ≤ (T.friesSet (flip N (Y.filter (T.TypeA N)))).card := by
  classical
  obtain ⟨-, hYB, hA⟩ := T.key hY hN hYN
  rw [T.card_friesSet]
  have := card_le_card hYB
  have h := Nat.add_le_add hA this
  omega

theorem showing {Y : Finset (Finset G.Dart)} (hY : T.IsClarSet Y) :
    ∃ N : G.Subgraph, N.IsPerfectMatching ∧ Y ⊆ T.friesSet N := by
  obtain ⟨N, hN, hall⟩ := hY.2.2
  exact ⟨N, hN, fun H hH => T.mem_friesSet_iff.2 ⟨hY.1 hH, hall H hH⟩⟩

/-- **`F = 2C` on nanotori.** -/
theorem nanotorus_fries_eq_two_clar' (M : G.Subgraph) (hM : T.IsFriesOptimal M)
    (Y : Finset (Finset G.Dart)) (hY : T.IsMaximumClarSet Y) :
    (T.friesSet M).card = 2 * Y.card := by
  classical
  apply le_antisymm (T.card_friesSet_le hM.1 hY)
  obtain ⟨N, hN, hYN⟩ := T.showing hY.1
  have hMB := (T.key hY hN hYN).1
  exact (T.two_le_card_friesSet hY hN hYN).trans (hM.2 _ hMB)

/-- **Theorem A on nanotori.** -/
theorem nanotorus_A' (Y : Finset (Finset G.Dart)) (hY : T.IsMaximumClarSet Y) (N : G.Subgraph)
    (hN : N.IsPerfectMatching) (hYN : Y ⊆ T.friesSet N) :
    ∃ S ⊆ Y, T.IsFriesOptimal (flip N S) ∧ Y ⊆ T.friesSet (flip N S) := by
  classical
  obtain ⟨hMB, hYB, -⟩ := T.key hY hN hYN
  refine ⟨Y.filter (T.TypeA N), filter_subset _ _, ⟨hMB, fun M' hM' => ?_⟩, fun r hr => ?_⟩
  · exact (T.card_friesSet_le hM' hY).trans (T.two_le_card_friesSet hY hN hYN)
  · have := T.mem_typeBSet.1 (hYB hr)
    exact T.mem_friesSet_iff.2 ⟨this.1, (T.alt_iff_typeA_or_typeB _ this.1).2 (Or.inr this.2)⟩

/-- **Theorem B on nanotori.** -/
theorem nanotorus_B' (M : G.Subgraph) (hM : T.IsFriesOptimal M) :
    ∃ Y ⊆ T.friesSet M, T.IsMaximumClarSet Y := by
  classical
  -- a maximum Clar set exists
  have hne : ((T.hexes.powerset).filter T.IsClarSet).Nonempty :=
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by
      refine ⟨empty_subset _, fun H hH => absurd hH (notMem_empty _), M, hM.1, ?_⟩
      intro H hH; exact absurd hH (notMem_empty _)⟩⟩
  obtain ⟨Y, hYmem, hYmax⟩ := Finset.exists_max_image _ Finset.card hne
  have hY : T.IsMaximumClarSet Y := ⟨(mem_filter.1 hYmem).2, fun Y' hY' =>
    hYmax Y' (mem_filter.2 ⟨mem_powerset.2 hY'.1, hY'⟩)⟩
  have heq := T.nanotorus_fries_eq_two_clar' M hM Y hY
  rw [T.card_friesSet] at heq
  have h1 := hY.2 _ (T.isClarSet_typeASet hM.1)
  have h2 := hY.2 _ (T.isClarSet_typeBSet hM.1)
  refine ⟨T.typeBSet M, fun r hr => ?_, T.isClarSet_typeBSet hM.1, fun Y' hY' => ?_⟩
  · have := T.mem_typeBSet.1 hr
    exact T.mem_friesSet_iff.2 ⟨this.1, (T.alt_iff_typeA_or_typeB _ this.1).2 (Or.inr this.2)⟩
  · have := hY.2 Y' hY'
    omega

end Nanotorus

end ClarFries
