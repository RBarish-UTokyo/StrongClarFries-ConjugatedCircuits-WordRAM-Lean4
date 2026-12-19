module

public import ClarFries.Core.Heights

/-!
# Theorems A and B from lift systems

Let `C` be a set of perfect matchings closed under flips (a class). For a hexagon system with the
core hypotheses and `AltProper`, and a lift system on `C` towards every `F ∈ C` (`LiftSystem`:
every matching of `C` has a lift relative to `F`, and every nonzero lift has an upward step),
Theorems A and B hold within `C` (`theoremA_of_lifts`, `theoremB_of_lifts`): Fries structures,
Clar sets and their maxima are taken among the matchings of `C`. With `C` the set of all perfect
matchings and a height system towards every `F`, these are Theorems A and B
(`theoremA_of_heights`, `theoremB_of_heights`). This is
the argument of "The argument" in the written proof: walk from the corner `U` of the cube
`{flip N S : S ⊆ Y}` with the least potential towards a Fries structure `F`, flipping at each step
the hexagons brought nearer to `F`; the Hall pairing propagates (`propagate`), and the configuration
lemma shows that the number of benzene-like hexagons does not increase (`card_friesSet_flip_le`).
For Theorem B a maximum Clar set is carried along the walk.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace HexSystem

variable {P : HexSystem G}

theorem mem_friesSet_iff {M : G.Subgraph} {H : Finset G.Dart} :
    H ∈ P.friesSet M ↔ H ∈ P.hexes ∧ P.IsAlternating M H := by
  classical
  simp [HexSystem.friesSet]

/-- A Fries structure exists as soon as a Kekulé structure does. -/
theorem exists_friesOptimal {N : G.Subgraph} (hN : N.IsPerfectMatching) :
    ∃ F, P.IsFriesOptimal F := by
  classical
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image
    (univ.filter fun M : G.Subgraph => M.IsPerfectMatching) (fun M => (P.friesSet M).card)
    ⟨N, mem_filter.2 ⟨mem_univ _, hN⟩⟩
  exact ⟨F, (mem_filter.1 hF).2, fun M' hM' => hmax M' (mem_filter.2 ⟨mem_univ _, hM'⟩)⟩

/-- A maximum Clar set exists as soon as a Kekulé structure does. -/
theorem exists_maximumClarSet {N : G.Subgraph} (hN : N.IsPerfectMatching) :
    ∃ Y, P.IsMaximumClarSet Y := by
  classical
  have hne : ((P.hexes.powerset).filter P.IsClarSet).Nonempty :=
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, empty_subset _,
      fun H hH => absurd hH (notMem_empty _), N, hN, fun H hH => absurd hH (notMem_empty _)⟩⟩
  obtain ⟨Y, hYmem, hYmax⟩ := Finset.exists_max_image _ Finset.card hne
  exact ⟨Y, (mem_filter.1 hYmem).2, fun Y' hY' =>
    hYmax Y' (mem_filter.2 ⟨mem_powerset.2 hY'.1, hY'⟩)⟩

/-! ### Fries structures and Clar sets within a class -/

/-- A Clar set shown by a matching of `C`. -/
def IsClarSetIn (C : G.Subgraph → Prop) (Y : Finset (Finset G.Dart)) : Prop :=
  Y ⊆ P.hexes ∧
    (∀ H ∈ Y, ∀ H' ∈ Y, H ≠ H' →
      Disjoint (H.image (fun d : G.Dart => d.fst)) (H'.image (fun d : G.Dart => d.fst))) ∧
    ∃ M : G.Subgraph, C M ∧ ∀ H ∈ Y, P.IsAlternating M H

/-- A Clar set of `C` of the largest size among the Clar sets of `C` (size `C_c`). -/
def IsMaximumClarSetIn (C : G.Subgraph → Prop) (Y : Finset (Finset G.Dart)) : Prop :=
  P.IsClarSetIn C Y ∧ ∀ Y' : Finset (Finset G.Dart), P.IsClarSetIn C Y' → Y'.card ≤ Y.card

/-- A matching of `C` with the most benzene-like hexagons among the matchings of `C` (`F_c`). -/
def IsFriesOptimalIn (C : G.Subgraph → Prop) (M : G.Subgraph) : Prop :=
  C M ∧ ∀ M' : G.Subgraph, C M' → (P.friesSet M').card ≤ (P.friesSet M).card

theorem isClarSetIn_perfect {Y : Finset (Finset G.Dart)} :
    P.IsClarSetIn (fun M => M.IsPerfectMatching) Y ↔ P.IsClarSet Y := Iff.rfl

theorem isMaximumClarSetIn_perfect {Y : Finset (Finset G.Dart)} :
    P.IsMaximumClarSetIn (fun M => M.IsPerfectMatching) Y ↔ P.IsMaximumClarSet Y := Iff.rfl

theorem isFriesOptimalIn_perfect {M : G.Subgraph} :
    P.IsFriesOptimalIn (fun M => M.IsPerfectMatching) M ↔ P.IsFriesOptimal M := Iff.rfl

/-- A Fries structure of `C` exists as soon as `C` is nonempty. -/
theorem exists_friesOptimalIn {C : G.Subgraph → Prop} {N : G.Subgraph} (hN : C N) :
    ∃ F, P.IsFriesOptimalIn C F := by
  classical
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image (univ.filter C) (fun M => (P.friesSet M).card)
    ⟨N, mem_filter.2 ⟨mem_univ _, hN⟩⟩
  exact ⟨F, (mem_filter.1 hF).2, fun M' hM' => hmax M' (mem_filter.2 ⟨mem_univ _, hM'⟩)⟩

/-- A maximum Clar set of `C` exists as soon as `C` is nonempty. -/
theorem exists_maximumClarSetIn {C : G.Subgraph → Prop} {N : G.Subgraph} (hN : C N) :
    ∃ Y, P.IsMaximumClarSetIn C Y := by
  classical
  have hne : ((P.hexes.powerset).filter (P.IsClarSetIn C)).Nonempty :=
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, empty_subset _,
      fun H hH => absurd hH (notMem_empty _), N, hN, fun H hH => absurd hH (notMem_empty _)⟩⟩
  obtain ⟨Y, hYmem, hYmax⟩ := Finset.exists_max_image _ Finset.card hne
  exact ⟨Y, (mem_filter.1 hYmem).2, fun Y' hY' =>
    hYmax Y' (mem_filter.2 ⟨mem_powerset.2 hY'.1, hY'⟩)⟩

/-- A *lift system* on a set `C` of matchings towards `F ∈ C`: `C` consists of perfect matchings
and is closed under flips, every matching of `C` has a lift relative to `F`, and the upward step
holds for every nonzero lift. -/
structure LiftSystem (P : HexSystem G) (C : G.Subgraph → Prop) (F : G.Subgraph) : Prop where
  perfect : ∀ M, C M → M.IsPerfectMatching
  mem : C F
  flip_mem : ∀ (M : G.Subgraph) (S : Finset (Finset G.Dart)), C M → S ⊆ P.hexes →
    PairwiseDisjoint S → (∀ s ∈ S, P.IsAlternating M s) → C (flip M S)
  exists_lift : ∀ M, C M → ∃ Δ, P.IsLift F M Δ
  upward : ∀ (M : G.Subgraph) (Δ : G.Dart → ℤ), C M → P.IsLift F M Δ → (∃ x, Δ x ≠ 0) →
    ∃ H ∈ P.hexes, P.IsAlternating M H ∧ ∀ x ∈ H, 0 < Δ x * (2 * ind M x - 1)

variable (hc : P.CoreHyp)
include hc

/-- A bond does not lie on two distinct hexagons of a disjoint family. -/
theorem bond_on_two {S : Finset (Finset G.Dart)} (hS : S ⊆ P.hexes) (hdisj : PairwiseDisjoint S)
    {H H' : Finset G.Dart} (hH : H ∈ S) (hH' : H' ∈ S) (hne : H ≠ H') {u v : V}
    (h1 : OnBoundary {H} u v) (h2 : OnBoundary {H'} u v) : False := by
  obtain ⟨K, hK, d, hd, hduv⟩ := h1
  obtain ⟨K', hK', d', hd', hd'uv⟩ := h2
  rw [mem_singleton] at hK hK'
  subst hK; subst hK'
  have ha : u ∈ atoms K := by
    rcases hduv with ⟨h, -⟩ | ⟨-, h⟩
    · exact mem_atoms.2 ⟨d, hd, h⟩
    · rw [← h]; exact atoms_snd_mem hc (hS hH) hd
  have ha' : u ∈ atoms K' := by
    rcases hd'uv with ⟨h, -⟩ | ⟨-, h⟩
    · exact mem_atoms.2 ⟨d', hd', h⟩
    · rw [← h]; exact atoms_snd_mem hc (hS hH') hd'
  exact Finset.disjoint_left.1 (hdisj K hH K' hH' hne) ha ha'

omit hc in
theorem onBoundary_mono {S S' : Finset (Finset G.Dart)} (h : S ⊆ S') {u v : V}
    (hb : OnBoundary S u v) : OnBoundary S' u v := by
  obtain ⟨H, hH, d⟩ := hb
  exact ⟨H, h hH, d⟩

omit hc in
theorem onBoundary_single {S : Finset (Finset G.Dart)} {u v : V} :
    OnBoundary S u v ↔ ∃ H ∈ S, OnBoundary {H} u v := by
  constructor
  · rintro ⟨H, hH, d⟩; exact ⟨H, hH, H, mem_singleton_self _, d⟩
  · rintro ⟨H, hH, K, hK, d⟩; rw [mem_singleton] at hK; subst hK; exact ⟨K, hH, d⟩

/-- Corners of the cube: flipping one more hexagon of `Y`. -/
theorem flip_flip_symmDiff {N : G.Subgraph} {Y S : Finset (Finset G.Dart)} (hY : Y ⊆ P.hexes)
    (hdisj : PairwiseDisjoint Y) (hSY : S ⊆ Y) {y : Finset G.Dart} (hy : y ∈ Y) :
    flip (flip N S) {y} = flip N (symmDiff S {y}) := by
  classical
  apply SimpleGraph.Subgraph.ext
  · rfl
  · funext u v
    apply propext
    simp only [flip]
    -- `y`'s bonds lie on no other hexagon of `Y`
    have hb : OnBoundary (symmDiff S {y}) u v ↔ (OnBoundary S u v ↔ ¬ OnBoundary {y} u v) := by
      rw [onBoundary_single, onBoundary_single (S := S)]
      constructor
      · rintro ⟨H, hH, hb⟩
        rcases Finset.mem_symmDiff.1 hH with ⟨hHS, hHy⟩ | ⟨hHy, hHS⟩
        · have hne : H ≠ y := fun e => hHy (mem_singleton.2 e)
          refine ⟨fun _ hy' => bond_on_two hc hY hdisj (hSY hHS) hy hne hb hy', fun _ => ⟨H, hHS, hb⟩⟩
        · rw [mem_singleton] at hHy; subst hHy
          refine ⟨fun ⟨H', hH', hb'⟩ => ?_, fun h => absurd hb h⟩
          exfalso
          have hne : H' ≠ H := fun e => hHS (e ▸ hH')
          exact bond_on_two hc hY hdisj (hSY hH') hy hne hb' hb
      · intro h
        by_cases hby : OnBoundary {y} u v
        · by_cases hyS : y ∈ S
          · exfalso
            exact (h.1 ⟨y, hyS, hby⟩) hby
          · exact ⟨y, Finset.mem_symmDiff.2 (Or.inr ⟨mem_singleton_self _, hyS⟩), hby⟩
        · obtain ⟨H, hH, hb'⟩ := h.2 hby
          have hne : H ≠ y := by rintro rfl; exact hby hb'
          exact ⟨H, Finset.mem_symmDiff.2 (Or.inl ⟨hH, fun e => hne (mem_singleton.1 e)⟩), hb'⟩
    rw [hb]
    tauto

/-- **No gain along a round of flips.** -/
theorem card_friesSet_flip_le (hp : P.AltProper) {M : G.Subgraph} (hM : M.IsPerfectMatching)
    {S : Finset (Finset G.Dart)} {π : Finset G.Dart → Finset G.Dart} (h : P.IsPairing M S π) :
    (P.friesSet (flip M S)).card ≤ (P.friesSet M).card := by
  classical
  have hsub : P.friesSet (flip M S) ⊆ (P.friesSet M \ S.image π) ∪ P.newHexes M S := by
    intro r hr
    obtain ⟨hrr, hra⟩ := mem_friesSet_iff.1 hr
    by_cases halt : P.IsAlternating M r
    · refine mem_union_left _ (mem_sdiff.2 ⟨mem_friesSet_iff.2 ⟨hrr, halt⟩, ?_⟩)
      intro hπ
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hπ
      exact paired_destroyed hc hM h hs hra
    · exact mem_union_right _ (mem_newHexes.2 ⟨hrr, hra, halt⟩)
  have himg : S.image π ⊆ P.friesSet M := by
    intro q hq
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hq
    exact mem_friesSet_iff.2 ⟨h.mem s hs, h.palt s hs⟩
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_sdiff_of_subset himg, card_image_of_injOn h.inj] at h1
  have h2 := config hc hp _ rfl hM h
  have h3 := card_le_card himg
  rw [card_image_of_injOn h.inj] at h3
  omega

variable {C : G.Subgraph → Prop} {F : G.Subgraph}

/-- **The walk (fact III).** If the hexagons brought nearer to `F` have a Hall pairing at `M`, then
`F` has at most as many benzene-like hexagons as `M`. -/
theorem walk_le (ls : LiftSystem P C F) (hp : P.AltProper) (m : ℕ) :
    ∀ (M : G.Subgraph) (Δ : G.Dart → ℤ) (π : Finset G.Dart → Finset G.Dart),
      P.potential Δ = m → C M → P.IsLift F M Δ → P.IsPairing M (P.towards M Δ) π →
      (P.friesSet F).card ≤ (P.friesSet M).card := by
  classical
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro M Δ π hm hMC hΔ hπ
  have hM := ls.perfect M hMC
  by_cases h0 : ∀ x, Δ x = 0
  · rw [eq_F_of_lift_zero hM (ls.perfect F ls.mem) hΔ h0]
  push Not at h0
  obtain ⟨H, hH, hHalt, hHpos⟩ := ls.upward M Δ hMC hΔ h0
  have hHS : H ∈ P.towards M Δ := mem_towards.2 ⟨hH, hHalt, hHpos⟩
  set S := P.towards M Δ
  have hM' := flip_isPerfectMatching hc hM hπ.subset hπ.disj hπ.alt
  have hMC' := ls.flip_mem M S hMC hπ.subset hπ.disj hπ.alt
  have hΔ' := isLift_flip hc hΔ hπ.subset hπ.disj hπ.alt
  have hpot := potential_flip hc (subset_refl S)
  have hcard : 0 < S.card := Finset.card_pos.2 ⟨H, hHS⟩
  have hsub := towards_flip_subset hc hM hΔ
  obtain ⟨π', hπ', -⟩ := propagate hc hp hM hπ hsub (towards_disjoint hc hM' hΔ')
  have := ih _ (by omega) (flip M S) _ π' rfl hMC' hΔ' hπ'
  exact this.trans (card_friesSet_flip_le hc hp hM hπ)

/-- In the corner whose lift has the least potential, no hexagon of `Y` is brought nearer to `F`. -/
theorem corner_towards_disjoint {N : G.Subgraph} (hN : N.IsPerfectMatching)
    {Y : Finset (Finset G.Dart)} (hY : Y ⊆ P.hexes) (hYdisj : PairwiseDisjoint Y)
    (hYN : ∀ H ∈ Y, P.IsAlternating N H) {S₀ : Finset (Finset G.Dart)} (hS₀ : S₀ ⊆ Y)
    {Δ : G.Dart → ℤ} (hΔ : P.IsLift F (flip N S₀) Δ)
    (hmin : ∀ S ⊆ Y, ∀ Δ' : G.Dart → ℤ, P.IsLift F (flip N S) Δ' →
      P.potential Δ ≤ P.potential Δ') :
    ∀ y ∈ Y, y ∉ P.towards (flip N S₀) Δ := by
  classical
  intro y hy hyT
  have hU := flip_isPerfectMatching hc hN (hS₀.trans hY) (hYdisj.subset hS₀)
    (fun s hs => hYN s (hS₀ hs))
  have hsing : {y} ⊆ P.towards (flip N S₀) Δ := by simpa using hyT
  have hpot := potential_flip hc hsing
  have hlift := isLift_flip hc hΔ (fun H h => (mem_towards.1 (hsing h)).1)
    ((towards_disjoint hc hU hΔ).subset hsing) (fun H h => (mem_towards.1 (hsing h)).2.1)
  rw [flip_flip_symmDiff hc hY hYdisj hS₀ hy] at hlift
  have hsub : symmDiff S₀ {y} ⊆ Y := by
    intro H hH
    rcases Finset.mem_symmDiff.1 hH with ⟨h, -⟩ | ⟨h, -⟩
    · exact hS₀ h
    · rw [mem_singleton] at h; subst h; exact hy
  have := hmin _ hsub _ hlift
  simp at hpot
  omega

/-- The hexagons of `Y` stay alternating at every corner of the cube. -/
theorem corner_alt {N : G.Subgraph} {Y : Finset (Finset G.Dart)} (hY : Y ⊆ P.hexes)
    (hYdisj : PairwiseDisjoint Y) (hYN : ∀ H ∈ Y, P.IsAlternating N H)
    {S : Finset (Finset G.Dart)} (hS : S ⊆ Y) : ∀ H ∈ Y, P.IsAlternating (flip N S) H := by
  intro H hH
  by_cases hHS : H ∈ S
  · exact flip_alt_of_mem hc (hY hH) hHS (hYN H hH)
  · refine (flip_alt_iff_of_not_bdry hc (hY hH) fun z hz hb => ?_).2 (hYN H hH)
    obtain ⟨s, hs', h⟩ := (onBoundary_iff hc S z).1 hb
    have hne : H ≠ s := fun e => hHS (e ▸ hs')
    rcases h with h | h
    · exact hne (hex_eq_of_mem hc.faces (hY hH) (hY (hS hs')) hz h)
    · have := touch_meet hc (hY (hS hs')) hz h
      exact Finset.disjoint_left.1 (hYdisj H hH s (hS hs') hne) (mem_inter.1 this).1
        (mem_inter.1 this).2

open Classical in
/-- The exchange argument: hexagons brought nearer, outside a maximum Clar set `Y` shown by `M`,
satisfy Hall's condition into `Y`. -/
theorem hall_into_clar {M : G.Subgraph} (hMC : C M) {Y : Finset (Finset G.Dart)}
    (hYmax : P.IsMaximumClarSetIn C Y) (hYM : ∀ H ∈ Y, P.IsAlternating M H)
    {Z : Finset (Finset G.Dart)} (hZr : Z ⊆ P.hexes) (hZdisj : PairwiseDisjoint Z)
    (hZalt : ∀ H ∈ Z, P.IsAlternating M H) (hZY : Disjoint Z Y) :
    Z.card ≤ (Y.filter fun q => ∃ z ∈ Z, Touch z q).card := by
  set NZ := Y.filter fun q => ∃ z ∈ Z, Touch z q
  have hYr := hYmax.1.1
  have hYdisj : PairwiseDisjoint Y := hYmax.1.2.1
  have hclar : P.IsClarSetIn C ((Y \ NZ) ∪ Z) := by
    refine ⟨fun r hr => ?_, fun r hr r' hr' hne => ?_, M, hMC, fun r hr => ?_⟩
    · rcases mem_union.1 hr with h | h
      · exact hYr (mem_sdiff.1 h).1
      · exact hZr h
    · -- a hexagon of `Y \ N(Z)` and a hexagon of `Z` share no atom
      have cross : ∀ a ∈ Y \ NZ, ∀ b ∈ Z, a ≠ b → Disjoint (atoms a) (atoms b) := by
        intro a ha b hb hab
        rw [Finset.disjoint_left]
        intro v hv hv'
        obtain ⟨x, hx, rfl⟩ := mem_atoms.1 hv
        obtain ⟨x', hx', hx'v⟩ := mem_atoms.1 hv'
        rcases meet_touch hc (hYr (mem_sdiff.1 ha).1) (hZr hb) hab hx hx' hx'v.symm with
          ⟨-, ht⟩ | ⟨-, ht⟩
        · exact (mem_sdiff.1 ha).2 (mem_filter.2 ⟨(mem_sdiff.1 ha).1, b, hb, x.symm, ht,
            by rwa [SimpleGraph.Dart.symm_symm]⟩)
        · exact (mem_sdiff.1 ha).2 (mem_filter.2 ⟨(mem_sdiff.1 ha).1, b, hb, x', hx', ht⟩)
      rcases mem_union.1 hr with h | h <;> rcases mem_union.1 hr' with h' | h'
      · exact hYdisj r (mem_sdiff.1 h).1 r' (mem_sdiff.1 h').1 hne
      · exact cross r h r' h' hne
      · exact (cross r' h' r h hne.symm).symm
      · exact hZdisj r h r' h' hne
    · rcases mem_union.1 hr with h | h
      · exact hYM r (mem_sdiff.1 h).1
      · exact hZalt r h
  have hcard := hYmax.2 _ hclar
  have hNZY : NZ ⊆ Y := filter_subset _ _
  rw [card_union_of_disjoint (by
    rw [Finset.disjoint_left]
    intro r h1 h2
    exact Finset.disjoint_left.1 hZY h2 (mem_sdiff.1 h1).1),
    card_sdiff_of_subset hNZY] at hcard
  have := card_le_card hNZY
  omega

omit hc in
/-- A corner of the cube `{flip N S : S ⊆ Y}` with a lift of least potential. -/
theorem corner_min (ls : LiftSystem P C F) {N : G.Subgraph} (hNC : C N)
    {Y : Finset (Finset G.Dart)} (hYr : Y ⊆ P.hexes) (hYdisj : PairwiseDisjoint Y)
    (hYN : ∀ H ∈ Y, P.IsAlternating N H) :
    ∃ U, ∃ S₀ ⊆ Y, ∃ Δ, U = flip N S₀ ∧ C U ∧ P.IsLift F U Δ ∧
      ∀ S ⊆ Y, ∀ Δ' : G.Dart → ℤ, P.IsLift F (flip N S) Δ' → P.potential Δ ≤ P.potential Δ' := by
  classical
  have hex : ∃ n, ∃ S ⊆ Y, ∃ Δ, P.IsLift F (flip N S) Δ ∧ P.potential Δ = n := by
    obtain ⟨Δ, hΔ⟩ := ls.exists_lift _ (ls.flip_mem N ∅ hNC (empty_subset _)
      (fun H h => absurd h (notMem_empty _)) (fun H h => absurd h (notMem_empty _)))
    exact ⟨_, ∅, empty_subset _, Δ, hΔ, rfl⟩
  obtain ⟨S₀, hS₀, Δ, hΔ, hn⟩ := Nat.find_spec hex
  refine ⟨_, S₀, hS₀, Δ, rfl, ls.flip_mem N S₀ hNC (hS₀.trans hYr) (hYdisj.subset hS₀)
    (fun s h => hYN s (hS₀ h)), hΔ, fun S hS Δ' hΔ' => ?_⟩
  rw [hn]; exact Nat.find_min' hex ⟨S, hS, Δ', hΔ', rfl⟩

/-- **Theorem A within a class** (`A_c`, strengthened): a Clar set of the maximum size of `C`,
shown by a matching `N` of `C`, is shown by a Fries structure of `C` obtained from `N` by
flipping some hexagons of the set. -/
theorem theoremA_of_lifts (hp : P.AltProper) (hL : ∀ F, C F → LiftSystem P C F)
    {Y : Finset (Finset G.Dart)} (hY : P.IsMaximumClarSetIn C Y) {N : G.Subgraph}
    (hNC : C N) (hYN : Y ⊆ P.friesSet N) :
    ∃ S ⊆ Y, P.IsFriesOptimalIn C (flip N S) ∧ Y ⊆ P.friesSet (flip N S) := by
  classical
  obtain ⟨F, hF⟩ := exists_friesOptimalIn (P := P) hNC
  have ls := hL F hF.1
  have hN := ls.perfect N hNC
  have hYr := hY.1.1
  have hYdisj : PairwiseDisjoint Y := hY.1.2.1
  have hYN' : ∀ H ∈ Y, P.IsAlternating N H := fun H h => (mem_friesSet_iff.1 (hYN h)).2
  obtain ⟨U, S₀, hS₀, Δ, rfl, hUC, hΔ, hmin⟩ := corner_min ls hNC hYr hYdisj hYN'
  have hU := ls.perfect _ hUC
  have hYU := corner_alt hc hYr hYdisj hYN' hS₀
  have hTY := corner_towards_disjoint hc hN hYr hYdisj hYN' hS₀ hΔ hmin
  have hTr : P.towards (flip N S₀) Δ ⊆ P.hexes := fun H h => (mem_towards.1 h).1
  obtain ⟨π, hπ, -⟩ := exists_pairing hTr (towards_disjoint hc hU hΔ)
    (fun H h => (mem_towards.1 h).2.1) hYr hYdisj hYU (fun Z hZ => by
      convert hall_into_clar hc hUC hY hYU (hZ.trans hTr) ((towards_disjoint hc hU hΔ).subset hZ)
        (fun H h => (mem_towards.1 (hZ h)).2.1) (by
          rw [Finset.disjoint_left]; intro H h1 h2; exact hTY H h2 (hZ h1)) using 2)
  have hwalk := walk_le hc ls hp _ _ Δ π rfl hUC hΔ hπ
  refine ⟨S₀, hS₀, ⟨hUC, fun M' hM' => (hF.2 M' hM').trans hwalk⟩, fun H hH' =>
    mem_friesSet_iff.2 ⟨hYr hH', hYU H hH'⟩⟩

/-- **Theorem B within a class** (`B_c`): a Fries structure of `C` shows a maximum Clar set of
`C`. -/
theorem theoremB_of_lifts (hp : P.AltProper) (hL : ∀ F, C F → LiftSystem P C F)
    {M : G.Subgraph} (hM : P.IsFriesOptimalIn C M) :
    ∃ Y ⊆ P.friesSet M, P.IsMaximumClarSetIn C Y := by
  classical
  have ls := hL M hM.1
  -- the walk, carrying a maximum Clar set
  have walkB : ∀ (m : ℕ) (M' : G.Subgraph) (Δ : G.Dart → ℤ) (π : Finset G.Dart → Finset G.Dart)
      (Y' : Finset (Finset G.Dart)), P.potential Δ = m → C M' → P.IsLift M M' Δ →
      P.IsPairing M' (P.towards M' Δ) π → (P.friesSet M').card = (P.friesSet M).card →
      P.IsMaximumClarSetIn C Y' → Y' ⊆ P.friesSet M' → Disjoint Y' (P.towards M' Δ) →
      ∃ Y ⊆ P.friesSet M, P.IsMaximumClarSetIn C Y := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro M' Δ π Y' hm hM'C hΔ hπ hcard hY' hY'M' hdisjY
    have hM' := ls.perfect M' hM'C
    by_cases h0 : ∀ x, Δ x = 0
    · rw [eq_F_of_lift_zero hM' (ls.perfect M ls.mem) hΔ h0] at hY'M'
      exact ⟨Y', hY'M', hY'⟩
    push Not at h0
    obtain ⟨H, hHr, hHalt, hHpos⟩ := ls.upward M' Δ hM'C hΔ h0
    have hHS : H ∈ P.towards M' Δ := mem_towards.2 ⟨hHr, hHalt, hHpos⟩
    set S := P.towards M' Δ
    have hSr : S ⊆ P.hexes := fun H h => (mem_towards.1 h).1
    have hSdisj := towards_disjoint hc hM' hΔ
    have hSalt : ∀ s ∈ S, P.IsAlternating M' s := fun H h => (mem_towards.1 h).2.1
    have hM'' := flip_isPerfectMatching hc hM' hSr hSdisj hSalt
    have hM''C := ls.flip_mem M' S hM'C hSr hSdisj hSalt
    have hΔ' := isLift_flip hc hΔ hSr hSdisj hSalt
    have hpot := potential_flip hc (subset_refl S)
    have hcardS : 0 < S.card := Finset.card_pos.2 ⟨H, hHS⟩
    obtain ⟨π', hπ', -⟩ := propagate hc hp hM' hπ (towards_flip_subset hc hM' hΔ)
      (towards_disjoint hc hM'' hΔ')
    have hle1 := walk_le hc ls hp _ (flip M' S) _ π' rfl hM''C hΔ' hπ'
    have hle2 := card_friesSet_flip_le hc hp hM' hπ
    have hcard' : (P.friesSet (flip M' S)).card = (P.friesSet M).card := by omega
    -- exchange the hexagons of `Y'` touched by `S` for `S`
    set NY := Y'.filter fun q => ∃ z ∈ S, Touch z q
    have hY'r := hY'.1.1
    have hY'disj : PairwiseDisjoint Y' := hY'.1.2.1
    have hY'alt : ∀ q ∈ Y', P.IsAlternating M' q := fun q h => (mem_friesSet_iff.1 (hY'M' h)).2
    have hSY : Disjoint S Y' := hdisjY.symm
    have hge : S.card ≤ NY.card := by
      convert hall_into_clar hc hM'C hY' hY'alt hSr hSdisj hSalt hSY using 2
    -- the touched hexagons are destroyed, and at most `|S|` hexagons are destroyed
    have hND : NY ⊆ (P.friesSet M' \ P.friesSet (flip M' S)) := by
      intro q hq
      obtain ⟨hqY, z, hz, y, hy, hyq⟩ := mem_filter.1 hq
      refine mem_sdiff.2 ⟨hY'M' hqY, fun hq'' => ?_⟩
      exact touched_destroyed hc hM' hSr hSdisj hSalt hz (hY'r hqY) (hY'alt q hqY) hy hyq
        (mem_friesSet_iff.1 hq'').2
    have hDle : (P.friesSet M' \ P.friesSet (flip M' S)).card ≤ S.card := by
      have hsub : P.friesSet (flip M' S) ⊆ (P.friesSet M' \ (P.friesSet M' \ P.friesSet (flip M' S))) ∪ P.newHexes M' S := by
        intro r hr
        obtain ⟨hrr, hra⟩ := mem_friesSet_iff.1 hr
        by_cases halt : P.IsAlternating M' r
        · refine mem_union_left _ (mem_sdiff.2 ⟨mem_friesSet_iff.2 ⟨hrr, halt⟩, ?_⟩)
          intro hD; exact (mem_sdiff.1 hD).2 hr
        · exact mem_union_right _ (mem_newHexes.2 ⟨hrr, hra, halt⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_sdiff_of_subset (sdiff_subset)] at h1
      have h2 := config hc hp _ rfl hM' hπ
      have h3 := card_le_card (sdiff_subset : (P.friesSet M' \ P.friesSet (flip M' S)) ⊆ P.friesSet M')
      omega
    have hNYS : NY.card = S.card := le_antisymm ((card_le_card hND).trans hDle) hge
    set Y'' := (Y' \ NY) ∪ S
    have hNYY : NY ⊆ Y' := filter_subset _ _
    have hY''card : Y''.card = Y'.card := by
      rw [card_union_of_disjoint (by
        rw [Finset.disjoint_left]
        intro r h1 h2
        exact Finset.disjoint_left.1 hSY h2 (mem_sdiff.1 h1).1),
        card_sdiff_of_subset hNYY]
      have := card_le_card hNYY
      omega
    -- the retained hexagons are untouched
    have untouched : ∀ a ∈ Y' \ NY, ∀ y ∈ a, ∀ s ∈ S, y.symm ∉ s := by
      intro a ha y hy s hs' hys
      exact (mem_sdiff.1 ha).2 (mem_filter.2 ⟨(mem_sdiff.1 ha).1, s, hs', y.symm, hys,
        by rwa [SimpleGraph.Dart.symm_symm]⟩)
    have hY''alt : ∀ r ∈ Y'', P.IsAlternating (flip M' S) r := by
      intro r hr
      rcases mem_union.1 hr with h | h
      · have hrS : r ∉ S := fun e => Finset.disjoint_left.1 hSY e (mem_sdiff.1 h).1
        refine (flip_alt_iff_of_not_bdry hc (hY'r (mem_sdiff.1 h).1) fun y hy hb => ?_).2
          (hY'alt r (mem_sdiff.1 h).1)
        obtain ⟨s, hs', hys⟩ := (bdry_iff hc hSr (hY'r (mem_sdiff.1 h).1) hrS hy).1 hb
        exact untouched r h y hy s hs' hys
      · exact flip_alt_of_mem hc (hSr h) h (hSalt r h)
    have hY''clar : P.IsClarSetIn C Y'' := by
      refine ⟨fun r hr => ?_, fun r hr r' hr' hne => ?_, (flip M' S), hM''C, hY''alt⟩
      · rcases mem_union.1 hr with h | h
        · exact hY'r (mem_sdiff.1 h).1
        · exact hSr h
      · have cross : ∀ a ∈ Y' \ NY, ∀ b ∈ S, a ≠ b → Disjoint (atoms a) (atoms b) := by
          intro a ha b hb hab
          rw [Finset.disjoint_left]
          intro v hv hv'
          obtain ⟨x, hx, rfl⟩ := mem_atoms.1 hv
          obtain ⟨x', hx', hx'v⟩ := mem_atoms.1 hv'
          rcases meet_touch hc (hY'r (mem_sdiff.1 ha).1) (hSr hb) hab hx hx' hx'v.symm with
            ⟨-, ht⟩ | ⟨-, ht⟩
          · exact untouched a ha x hx b hb ht
          · exact (mem_sdiff.1 ha).2 (mem_filter.2 ⟨(mem_sdiff.1 ha).1, b, hb, x', hx', ht⟩)
        rcases mem_union.1 hr with h | h <;> rcases mem_union.1 hr' with h' | h'
        · exact hY'disj r (mem_sdiff.1 h).1 r' (mem_sdiff.1 h').1 hne
        · exact cross r h r' h' hne
        · exact (cross r' h' r h hne.symm).symm
        · exact hSdisj r h r' h' hne
    have hY''max : P.IsMaximumClarSetIn C Y'' :=
      ⟨hY''clar, fun Y3 h3 => hY''card ▸ hY'.2 Y3 h3⟩
    have hY''M'' : Y'' ⊆ P.friesSet (flip M' S) := fun r hr =>
      mem_friesSet_iff.2 ⟨hY''clar.1 hr, hY''alt r hr⟩
    have hdisj'' : Disjoint Y'' (P.towards (flip M' S) (flipLift Δ M' S)) := by
      rw [Finset.disjoint_left]
      intro r hr hrT
      have hnew := mem_newHexes.1 (towards_flip_subset hc hM' hΔ hrT)
      rcases mem_union.1 hr with h | h
      · exact hnew.2.2 (hY'alt r (mem_sdiff.1 h).1)
      · exact hnew.2.2 (hSalt r h)
    exact ih _ (by omega) (flip M' S) _ π' Y'' rfl hM''C hΔ' hπ' hcard' hY''max hY''M'' hdisj''
  -- the start: the corner of the cube of a maximum Clar set with a lift of least potential
  obtain ⟨Y, hY⟩ := exists_maximumClarSetIn (P := P) hM.1
  obtain ⟨N, hNC, hYNalt⟩ := hY.1.2.2
  have hN := ls.perfect N hNC
  have hYr := hY.1.1
  have hYdisj : PairwiseDisjoint Y := hY.1.2.1
  obtain ⟨U, S₀, hS₀, Δ, rfl, hUC, hΔ, hmin⟩ := corner_min ls hNC hYr hYdisj hYNalt
  have hU := ls.perfect _ hUC
  have hYU := corner_alt hc hYr hYdisj hYNalt hS₀
  have hTY := corner_towards_disjoint hc hN hYr hYdisj hYNalt hS₀ hΔ hmin
  have hTr : P.towards (flip N S₀) Δ ⊆ P.hexes := fun H h => (mem_towards.1 h).1
  obtain ⟨π, hπ, -⟩ := exists_pairing hTr (towards_disjoint hc hU hΔ)
    (fun H h => (mem_towards.1 h).2.1) hYr hYdisj hYU (fun Z hZ => by
      convert hall_into_clar hc hUC hY hYU (hZ.trans hTr) ((towards_disjoint hc hU hΔ).subset hZ)
        (fun H h => (mem_towards.1 (hZ h)).2.1) (by
          rw [Finset.disjoint_left]; intro H h1 h2; exact hTY H h2 (hZ h1)) using 2)
  have hwalk := walk_le hc ls hp _ _ Δ π rfl hUC hΔ hπ
  have hcardU : (P.friesSet (flip N S₀)).card = (P.friesSet M).card :=
    le_antisymm (hM.2 _ hUC) hwalk
  refine walkB _ _ Δ π Y rfl hUC hΔ hπ hcardU hY
    (fun H hH' => mem_friesSet_iff.2 ⟨hYr hH', hYU H hH'⟩) ?_
  rw [Finset.disjoint_left]
  intro H h1 h2
  exact hTY H h1 h2

/-- A height system towards `F` is a lift system on all perfect matchings. -/
theorem liftSystem_of_heights {F : G.Subgraph} (hs : HeightSystem P F) (hF : F.IsPerfectMatching) :
    LiftSystem P (fun M => M.IsPerfectMatching) F where
  perfect _ h := h
  mem := hF
  flip_mem _ _ hM hS hd ha := flip_isPerfectMatching hc hM hS hd ha
  exists_lift _ hM := ⟨hs.Δ _, hs.isLift hM⟩
  upward M Δ hM hΔ h0 := by
    rw [hs.eq_of_isLift hM hΔ] at h0 ⊢
    exact hs.upward M hM h0

/-- **Theorem A from height systems.** -/
theorem theoremA_of_heights (hp : P.AltProper)
    (hH : ∀ F : G.Subgraph, F.IsPerfectMatching → HeightSystem P F)
    {Y : Finset (Finset G.Dart)} (hY : P.IsMaximumClarSet Y) {N : G.Subgraph}
    (hN : N.IsPerfectMatching) (hYN : Y ⊆ P.friesSet N) :
    ∃ S ⊆ Y, P.IsFriesOptimal (flip N S) ∧ Y ⊆ P.friesSet (flip N S) :=
  theoremA_of_lifts hc hp (fun F hF => liftSystem_of_heights hc (hH F hF) hF) hY hN hYN

/-- **Theorem B from height systems.** -/
theorem theoremB_of_heights (hp : P.AltProper)
    (hH : ∀ F : G.Subgraph, F.IsPerfectMatching → HeightSystem P F) {M : G.Subgraph}
    (hM : P.IsFriesOptimal M) : ∃ Y ⊆ P.friesSet M, P.IsMaximumClarSet Y :=
  theoremB_of_lifts hc hp (fun F hF => liftSystem_of_heights hc (hH F hF) hF) hM

end HexSystem

end ClarFries
