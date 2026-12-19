module

public import ClarFries.Core.Opposite

/-!
# Reductions in the configuration lemma

A *pairing* of `S` at `N` (`IsPairing`): `S` is a set of pairwise disjoint hexagons alternating in
`N`, and `π` maps `S` injectively to pairwise disjoint hexagons alternating in `N`, each `π s`
sharing a bond with `s`.

* `filter_not_touch_subset` (Step 1): the new hexagons that do not touch `s ∈ S` are new for
  `S.erase s`.
* Step 2: if `s` touches no `π s'` with `s' ≠ s`, flipping `s` first gives a pairing of `S.erase s`
  at `flip N {s}` (`isPairing_flip_erase`) with the same flip (`flip_flip_erase`); the new hexagons
  that touch `S.erase s` stay new (`step2_subset`), and at most one new hexagon touches `s` only
  (`card_only_s_le_one`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace HexSystem

variable {P : HexSystem G}

/-- Benzene-like hexagons of one Kekulé structure share at most one bond. -/
def AltProper (P : HexSystem G) : Prop :=
  ∀ N : G.Subgraph, N.IsPerfectMatching → ∀ H ∈ P.hexes, ∀ H' ∈ P.hexes,
    P.IsAlternating N H → P.IsAlternating N H' →
      ∀ x ∈ H, ∀ y ∈ H, x.symm ∈ H' → y.symm ∈ H' → x = y

/-- A Hall pairing of `S` at `N`. -/
structure IsPairing (P : HexSystem G) (N : G.Subgraph) (S : Finset (Finset G.Dart))
    (π : Finset G.Dart → Finset G.Dart) : Prop where
  subset : S ⊆ P.hexes
  disj : PairwiseDisjoint S
  alt : ∀ s ∈ S, P.IsAlternating N s
  mem : ∀ s ∈ S, π s ∈ P.hexes
  palt : ∀ s ∈ S, P.IsAlternating N (π s)
  touch : ∀ s ∈ S, Touch s (π s)
  inj : Set.InjOn π S
  pdisj : PairwiseDisjoint (S.image π)

variable (hc : P.CoreHyp)
include hc

theorem atoms_snd_mem {H : Finset G.Dart} (hH : H ∈ P.hexes) {x : G.Dart} (hx : x ∈ H) :
    x.snd ∈ atoms H :=
  mem_atoms.2 ⟨P.next x, next_mem hc.faces hH hx, P.next_fst x⟩

/-- Hexagons that share a bond meet. -/
theorem touch_meet {H H' : Finset G.Dart} (hH' : H' ∈ P.hexes) {x : G.Dart} (hx : x ∈ H)
    (hx' : x.symm ∈ H') : x.fst ∈ atoms H ∩ atoms H' :=
  mem_inter.2 ⟨mem_atoms.2 ⟨x, hx, rfl⟩, atoms_of_symm_mem hc hH' hx'⟩

theorem IsPairing.not_mem {N : G.Subgraph} {S : Finset (Finset G.Dart)}
    {π : Finset G.Dart → Finset G.Dart} (h : P.IsPairing N S π) {s : Finset G.Dart}
    (hs : s ∈ S) : π s ∉ S := by
  intro hπ
  obtain ⟨x, hx, hx'⟩ := h.touch s hs
  have hne : s ≠ π s := touch_ne hc (h.subset hs) ⟨x, hx, hx'⟩
  exact Finset.disjoint_left.1 (h.disj s hs (π s) hπ hne)
    (mem_inter.1 (touch_meet hc (h.mem s hs) hx hx')).1
    (mem_inter.1 (touch_meet hc (h.mem s hs) hx hx')).2

theorem IsPairing.erase {N : G.Subgraph} {S : Finset (Finset G.Dart)}
    {π : Finset G.Dart → Finset G.Dart} (h : P.IsPairing N S π) (s : Finset G.Dart) :
    P.IsPairing N (S.erase s) π where
  subset := (erase_subset _ _).trans h.subset
  disj H hH H' hH' := h.disj H (mem_of_mem_erase hH) H' (mem_of_mem_erase hH')
  alt H hH := h.alt H (mem_of_mem_erase hH)
  mem H hH := h.mem H (mem_of_mem_erase hH)
  palt H hH := h.palt H (mem_of_mem_erase hH)
  touch H hH := h.touch H (mem_of_mem_erase hH)
  inj := h.inj.mono (by intro x hx; exact mem_of_mem_erase hx)
  pdisj H hH H' hH' := h.pdisj H (image_subset_image (erase_subset _ _) hH) H'
    (image_subset_image (erase_subset _ _) hH')

/-- Flips agree on a hexagon whose bonds lie on the same boundaries. -/
theorem flip_alt_congr {N : G.Subgraph} {S S' : Finset (Finset G.Dart)} {H : Finset G.Dart}
    (hH : H ∈ P.hexes) (h : ∀ y ∈ H, OnBoundary S y.fst y.snd ↔ OnBoundary S' y.fst y.snd) :
    P.IsAlternating (flip N S) H ↔ P.IsAlternating (flip N S') H := by
  have e : ∀ y ∈ H, ((flip N S).Adj y.fst y.snd ↔ (flip N S').Adj y.fst y.snd) := by
    intro y hy
    rw [show (flip N S).Adj y.fst y.snd ↔ _ from dbl_flip N S y,
      show (flip N S').Adj y.fst y.snd ↔ _ from dbl_flip N S' y, h y hy]
  constructor
  · intro ha x hx
    rw [← e x hx, ← e _ (next_mem hc.faces hH hx)]
    exact ha x hx
  · intro ha x hx
    rw [e x hx, e _ (next_mem hc.faces hH hx)]
    exact ha x hx

open Classical in
/-- **Step 1.** The new hexagons that do not touch `s` are new for `S.erase s`. -/
theorem filter_not_touch_subset {N : G.Subgraph} (hN : N.IsPerfectMatching)
    {S : Finset (Finset G.Dart)} (hS : S ⊆ P.hexes) (halt : ∀ s ∈ S, P.IsAlternating N s)
    (s : Finset G.Dart) :
    (P.newHexes N S).filter (fun t => ¬ Touch t s) ⊆ P.newHexes N (S.erase s) := by
  intro t ht
  rw [mem_filter] at ht
  obtain ⟨htn, hts⟩ := ht
  obtain ⟨htr, h1, h2⟩ := mem_newHexes.1 htn
  have htS := new_not_mem hc hN hS halt htn
  refine mem_newHexes.2 ⟨htr, (flip_alt_congr hc htr fun y hy => ?_).1 h1, h2⟩
  rw [bdry_iff hc hS htr htS hy, bdry_iff hc ((erase_subset _ _).trans hS) htr
    (fun h => htS (mem_of_mem_erase h)) hy]
  constructor
  · rintro ⟨r, hr, hyr⟩
    refine ⟨r, mem_erase.2 ⟨?_, hr⟩, hyr⟩
    rintro rfl
    exact hts ⟨y, hy, hyr⟩
  · rintro ⟨r, hr, hyr⟩
    exact ⟨r, mem_of_mem_erase hr, hyr⟩

/-! ### Step 2 -/

omit hc in
theorem onBoundary_insert (s : Finset G.Dart) (S : Finset (Finset G.Dart)) (u v : V) :
    OnBoundary (insert s S) u v ↔ OnBoundary {s} u v ∨ OnBoundary S u v := by
  simp only [OnBoundary, mem_insert, mem_singleton]
  constructor
  · rintro ⟨H, rfl | hH, h⟩
    · exact Or.inl ⟨H, rfl, h⟩
    · exact Or.inr ⟨H, hH, h⟩
  · rintro (⟨H, rfl, h⟩ | ⟨H, hH, h⟩)
    · exact ⟨H, Or.inl rfl, h⟩
    · exact ⟨H, Or.inr hH, h⟩

/-- Flipping `s` and then the rest of `S` is flipping `S`. -/
theorem flip_flip_erase {N : G.Subgraph} {S : Finset (Finset G.Dart)} (hS : S ⊆ P.hexes)
    (hdisj : PairwiseDisjoint S) {s : Finset G.Dart} (hs : s ∈ S) :
    flip (flip N {s}) (S.erase s) = flip N S := by
  have hnot : ∀ u v, OnBoundary {s} u v → ¬ OnBoundary (S.erase s) u v := by
    rintro u v ⟨H, hH, d, hd, hduv⟩ ⟨H', hH', d', hd', hd'uv⟩
    rw [mem_singleton] at hH
    subst hH
    have hHs : H' ≠ H := (mem_erase.1 hH').1
    have hH'S : H' ∈ S := mem_of_mem_erase hH'
    have ha : u ∈ atoms H := by
      rcases hduv with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact mem_atoms.2 ⟨d, hd, h1⟩
      · rw [← h2]; exact atoms_snd_mem hc (hS hs) hd
    have ha' : u ∈ atoms H' := by
      rcases hd'uv with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact mem_atoms.2 ⟨d', hd', h1⟩
      · rw [← h2]; exact atoms_snd_mem hc (hS hH'S) hd'
    exact Finset.disjoint_left.1 (hdisj H' hH'S H hs hHs) ha' ha
  have hS' : insert s (S.erase s) = S := insert_erase hs
  apply SimpleGraph.Subgraph.ext
  · rfl
  · funext u v
    apply propext
    simp only [flip]
    have hb := onBoundary_insert s (S.erase s) u v
    rw [hS'] at hb
    rw [hb]
    have := hnot u v
    tauto

/-- A hexagon that is not `s` and does not share a bond with `s` keeps its alternation when `s` is
flipped. -/
theorem alt_flip_single_iff {N : G.Subgraph} {s H : Finset G.Dart} (hs : s ∈ P.hexes)
    (hH : H ∈ P.hexes) (hne : H ≠ s) (hy : ∀ y ∈ H, y.symm ∉ s) :
    P.IsAlternating (flip N {s}) H ↔ P.IsAlternating N H := by
  refine flip_alt_iff_of_not_bdry hc hH fun y hyH hb => ?_
  obtain ⟨r, hr, h⟩ := (onBoundary_iff hc {s} y).1 hb
  rw [mem_singleton] at hr
  subst hr
  rcases h with h | h
  · exact hne (hex_eq_of_mem hc.faces hH hs hyH h)
  · exact hy y hyH h

theorem isPairing_flip_erase {N : G.Subgraph} {S : Finset (Finset G.Dart)}
    {π : Finset G.Dart → Finset G.Dart} (h : P.IsPairing N S π) {s : Finset G.Dart}
    (hs : s ∈ S) (hπ : ∀ s' ∈ S, s' ≠ s → ¬ Touch s (π s')) :
    P.IsPairing (flip N {s}) (S.erase s) π := by
  have he := h.erase hc s
  refine { he with alt := fun r hr => ?_, palt := fun r hr => ?_ }
  · have hrS := mem_of_mem_erase hr
    have hne := (mem_erase.1 hr).1
    refine (alt_flip_single_iff hc (h.subset hs) (h.subset hrS) hne fun y hy hys => ?_).2 (h.alt r hrS)
    have := touch_meet hc (h.subset hs) hy hys
    exact Finset.disjoint_left.1 (h.disj r hrS s hs hne) (mem_inter.1 this).1 (mem_inter.1 this).2
  · have hrS := mem_of_mem_erase hr
    have hne := (mem_erase.1 hr).1
    have hπs : π r ≠ s := fun e => h.not_mem hc hrS (e ▸ hs)
    refine (alt_flip_single_iff hc (h.subset hs) (h.mem r hrS) hπs fun y hy hys => ?_).2 (h.palt r hrS)
    exact hπ r hrS hne ⟨y.symm, hys, by rwa [SimpleGraph.Dart.symm_symm]⟩

open Classical in
/-- **Step 2**, first half: the new hexagons that touch `S.erase s` are new for `flip N {s}` and
`S.erase s`. -/
theorem step2_subset {N : G.Subgraph} (hN : N.IsPerfectMatching) {S : Finset (Finset G.Dart)}
    {π : Finset G.Dart → Finset G.Dart} (h : P.IsPairing N S π) {s : Finset G.Dart}
    (hs : s ∈ S) (hπ : ∀ s' ∈ S, s' ≠ s → ¬ Touch s (π s')) :
    (P.newHexes N S).filter (fun t => ∃ r ∈ S.erase s, Touch t r) ⊆
      P.newHexes (flip N {s}) (S.erase s) := by
  intro t ht
  rw [mem_filter] at ht
  obtain ⟨htn, r, hr, y, hy, hyr⟩ := ht
  obtain ⟨htr, h1, -⟩ := mem_newHexes.1 htn
  have hp2 := isPairing_flip_erase hc h hs hπ
  have hN2 : (flip N {s}).IsPerfectMatching :=
    flip_isPerfectMatching hc hN (by simpa using h.subset hs)
      (by intro H hH H' hH' hne; simp at hH hH'; subst hH; subst hH'; exact absurd rfl hne)
      (by intro H hH; simp at hH; subst hH; exact h.alt H hs)
  have heq := flip_flip_erase hc (N := N) h.subset h.disj hs
  refine mem_newHexes.2 ⟨htr, heq ▸ h1, fun h2 => ?_⟩
  have hd := alt_touch_dbl hc hN2 htr (hp2.subset hr) h2 (hp2.alt r hr) hy hyr
  have hc1 := (new_contact hc hN h.subset h.alt h.disj htn hy (mem_of_mem_erase hr) hyr).1
  rw [← heq, dbl_flip] at hc1
  exact (hc1.1 hd) ((onBoundary_iff hc _ y).2 ⟨r, hr, Or.inr hyr⟩)

open Classical in
/-- **Step 2**, second half: at most one new hexagon touches no hexagon of `S` other than `s`. -/
theorem card_only_s_le_one (hp : P.AltProper) {N : G.Subgraph} (hN : N.IsPerfectMatching)
    {S : Finset (Finset G.Dart)} {π : Finset G.Dart → Finset G.Dart} (h : P.IsPairing N S π)
    {s : Finset G.Dart} (hs : s ∈ S) :
    ((P.newHexes N S).filter (fun t => ∀ r ∈ S.erase s, ¬ Touch t r)).card ≤ 1 := by
  obtain ⟨z, hz, hzp⟩ := h.touch s hs
  have hM' := flip_isPerfectMatching hc hN h.subset h.disj h.alt
  have hsalt := flip_alt_of_mem hc (h.subset hs) hs (h.alt s hs)
  -- every such hexagon contains the reverse of `next³ z`
  have key : ∀ t ∈ (P.newHexes N S).filter (fun t => ∀ r ∈ S.erase s, ¬ Touch t r),
      ((faceNext P.rot ^ 3) z).symm ∈ t := by
    intro t ht
    rw [mem_filter] at ht
    obtain ⟨htn, honly⟩ := ht
    obtain ⟨htr, h1, -⟩ := mem_newHexes.1 htn
    obtain ⟨y, hy, r, hr, hyr⟩ := new_touch hc hN h.subset h.alt htn
    have hrs : r = s := by
      by_contra hne
      exact honly r (mem_erase.2 ⟨hne, hr⟩) ⟨y, hy, hyr⟩
    subst hrs
    have honly' : ∀ y' ∈ t, (∃ r ∈ S, y'.symm ∈ r) → y' = y := by
      rintro y' hy' ⟨r', hr', hy'r'⟩
      have hr's : r' = r := by
        by_contra hne
        exact honly r' (mem_erase.2 ⟨hne, hr'⟩) ⟨y', hy', hy'r'⟩
      subst hr's
      exact hp _ hM' t htr r' (h.subset hs) h1 hsalt y' hy' y hy hy'r' hyr
    have e := opposite_contact hc hN h.subset h.alt h.disj htn hy hs hyr honly' (h.mem r hs)
      (h.not_mem hc hs) (h.palt r hs) hz hzp
    -- `next³ (next³ y.symm) = y.symm`
    have h6 := next_pow_six hc (h.subset hs) hyr
    have : (faceNext P.rot ^ 3) z = y.symm := by
      rw [e, ← Equiv.Perm.mul_apply, ← pow_add]; exact h6
    rw [this, SimpleGraph.Dart.symm_symm]
    exact hy
  refine Finset.card_le_one.2 fun t ht t' ht' => ?_
  have h1 := key t ht
  have h2 := key t' ht'
  rw [mem_filter] at ht ht'
  exact hex_eq_of_mem hc.faces (mem_newHexes.1 ht.1).1 (mem_newHexes.1 ht'.1).1 h1 h2

end HexSystem

end ClarFries
