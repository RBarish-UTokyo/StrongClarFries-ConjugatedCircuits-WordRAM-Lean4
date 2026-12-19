module

public import ClarFries.Core.Config
public import Mathlib.Combinatorics.Hall.Basic

/-!
# Hall pairings

`exists_pairing`: if `S` is a set of disjoint hexagons alternating in `N` and `Q` a set of disjoint
hexagons alternating in `N`, and every `Z ⊆ S` touches at least `|Z|` hexagons of `Q`, then `S` has
a Hall pairing into `Q` (Hall's theorem).

`IsPairing.restrict`: a Hall pairing of `S` restricts to subsets of `S`. `propagate`: if `S` has
a Hall pairing at `N` and `S'` is a set of disjoint hexagons that become benzene-like when `S` is
flipped, then `S'` has a Hall pairing into `S` at `flip N S`. `touched_destroyed`: a benzene-like
hexagon outside `S` that shares a bond with a hexagon of `S` is destroyed by the flip;
`paired_destroyed`: so is each paired hexagon.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace HexSystem

variable {P : HexSystem G}

theorem PairwiseDisjoint.subset {S S' : Finset (Finset G.Dart)} (h : PairwiseDisjoint S)
    (hS : S' ⊆ S) : PairwiseDisjoint S' :=
  fun H hH H' hH' hne => h H (hS hH) H' (hS hH') hne

open Classical in
/-- **Hall pairings.** -/
theorem exists_pairing {N : G.Subgraph} {S Q : Finset (Finset G.Dart)} (hS : S ⊆ P.hexes)
    (hdisj : PairwiseDisjoint S) (halt : ∀ s ∈ S, P.IsAlternating N s) (hQ : Q ⊆ P.hexes)
    (hQdisj : PairwiseDisjoint Q) (hQalt : ∀ q ∈ Q, P.IsAlternating N q)
    (hall : ∀ Z ⊆ S, Z.card ≤ (Q.filter fun q => ∃ z ∈ Z, Touch z q).card) :
    ∃ π : Finset G.Dart → Finset G.Dart, P.IsPairing N S π ∧ ∀ s ∈ S, π s ∈ Q := by
  let t : {r // r ∈ S} → Finset (Finset G.Dart) := fun s => Q.filter fun q => Touch s.1 q
  have hcond : ∀ Z : Finset {r // r ∈ S}, Z.card ≤ (Z.biUnion t).card := by
    intro Z
    have e1 : (Z.map (Function.Embedding.subtype _)).card = Z.card := card_map _
    have e2 : Z.biUnion t = Q.filter fun q => ∃ z ∈ Z.map (Function.Embedding.subtype _),
        Touch z q := by
      ext q
      simp only [mem_biUnion, mem_filter, t, mem_map, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨z, hz, hq, ht⟩; exact ⟨hq, z.1, ⟨z, hz, rfl⟩, ht⟩
      · rintro ⟨hq, _, ⟨z, hz, rfl⟩, ht⟩; exact ⟨z, hz, hq, ht⟩
    rw [e2, ← e1]
    refine hall _ fun r hr => ?_
    obtain ⟨z, -, rfl⟩ := mem_map.1 hr
    exact z.2
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hcond
  let π : Finset G.Dart → Finset G.Dart := fun r => if h : r ∈ S then f ⟨r, h⟩ else ∅
  have hπ : ∀ s (hs : s ∈ S), π s = f ⟨s, hs⟩ := fun s hs => by simp [π, hs]
  have hπQ : ∀ s ∈ S, π s ∈ Q := fun s hs => by
    rw [hπ s hs]; exact (mem_filter.1 (hft ⟨s, hs⟩)).1
  refine ⟨π, ⟨hS, hdisj, halt, fun s hs => hQ (hπQ s hs), fun s hs => hQalt _ (hπQ s hs),
    fun s hs => ?_, ?_, ?_⟩, hπQ⟩
  · rw [hπ s hs]; exact (mem_filter.1 (hft ⟨s, hs⟩)).2
  · intro s hs s' hs' e
    rw [hπ s hs, hπ s' hs'] at e
    exact congrArg Subtype.val (hf e)
  · refine hQdisj.subset fun q hq => ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hq
    exact hπQ s hs

theorem IsPairing.restrict {N : G.Subgraph} {S C : Finset (Finset G.Dart)}
    {π : Finset G.Dart → Finset G.Dart} (h : P.IsPairing N S π) (hC : C ⊆ S) :
    P.IsPairing N C π where
  subset := hC.trans h.subset
  disj := h.disj.subset hC
  alt s hs := h.alt s (hC hs)
  mem s hs := h.mem s (hC hs)
  palt s hs := h.palt s (hC hs)
  touch s hs := h.touch s (hC hs)
  inj := h.inj.mono hC
  pdisj := h.pdisj.subset (image_subset_image hC)

variable (hc : P.CoreHyp)
include hc

open Classical in
/-- **Propagation of Hall pairings.** If `S` has a Hall pairing at `N` and `S'` is a set of
disjoint hexagons that become benzene-like when `S` is flipped, then `S'` has a Hall pairing into
`S` at `flip N S`. -/
theorem propagate (hp : P.AltProper) {N : G.Subgraph} (hN : N.IsPerfectMatching)
    {S : Finset (Finset G.Dart)} {π : Finset G.Dart → Finset G.Dart} (h : P.IsPairing N S π)
    {S' : Finset (Finset G.Dart)} (hS' : S' ⊆ P.newHexes N S) (hS'disj : PairwiseDisjoint S') :
    ∃ π', P.IsPairing (flip N S) S' π' ∧ ∀ s ∈ S', π' s ∈ S := by
  refine exists_pairing (fun t ht => (mem_newHexes.1 (hS' ht)).1) hS'disj
    (fun t ht => (mem_newHexes.1 (hS' ht)).2.1) h.subset h.disj
    (fun s hs => flip_alt_of_mem hc (h.subset hs) hs (h.alt s hs)) fun Z hZ => ?_
  set C := S.filter fun s => ∃ z ∈ Z, Touch z s
  have hCS : C ⊆ S := filter_subset _ _
  have hZC : Z ⊆ P.newHexes N C := by
    intro z hz
    obtain ⟨hzr, h1, h2⟩ := mem_newHexes.1 (hS' (hZ hz))
    have hzS := new_not_mem hc hN h.subset h.alt (hS' (hZ hz))
    refine mem_newHexes.2 ⟨hzr, (flip_alt_congr hc hzr fun y hy => ?_).1 h1, h2⟩
    rw [bdry_iff hc h.subset hzr hzS hy, bdry_iff hc (hCS.trans h.subset) hzr
      (fun hh => hzS (hCS hh)) hy]
    constructor
    · rintro ⟨s, hs, hys⟩
      exact ⟨s, mem_filter.2 ⟨hs, z, hz, y, hy, hys⟩, hys⟩
    · rintro ⟨s, hs, hys⟩
      exact ⟨s, hCS hs, hys⟩
  have := config hc hp _ rfl hN (h.restrict hCS)
  exact (card_le_card hZC).trans this

/-- A benzene-like hexagon outside `S` that shares a bond with a hexagon of `S` is destroyed by the
flip. -/
theorem touched_destroyed {N : G.Subgraph} (hN : N.IsPerfectMatching)
    {S : Finset (Finset G.Dart)} (hS : S ⊆ P.hexes) (hdisj : PairwiseDisjoint S)
    (halts : ∀ s ∈ S, P.IsAlternating N s) {s r : Finset G.Dart} (hs : s ∈ S)
    (hpr : r ∈ P.hexes) (hralt : P.IsAlternating N r) {z : G.Dart} (hz : z ∈ s)
    (hzp : z.symm ∈ r) : ¬ P.IsAlternating (flip N S) r := by
  intro halt
  have hsr := hS hs
  have hzd : Dbl N z := alt_touch_dbl hc hN hsr hpr (halts s hs) hralt hz hzp
  -- after the flip `z` is single
  have hzb : OnBoundary S z.symm.fst z.symm.snd :=
    (onBoundary_iff hc S _).2 ⟨s, hs, Or.inr (by rwa [SimpleGraph.Dart.symm_symm])⟩
  have h1 : ¬ Dbl (flip N S) z.symm := by
    rw [dbl_flip]; intro hh; exact (hh.1 ((dbl_symm N z).2 hzd)) hzb
  -- the next dart of `π s`, `rot z`, is single and unchanged
  have e1 : P.next z.symm = P.rot z := by rw [next_eq, SimpleGraph.Dart.symm_symm]
  have hrz : P.rot z ∈ r := by rw [← e1]; exact next_mem hc.faces hpr hzp
  have hne : s ≠ r := touch_ne hc hsr ⟨z, hz, hzp⟩
  have hn1 : ¬ Dbl N (P.rot z) := by
    intro hd
    have := eq_of_dbl hN (P.rot_fst z) hd hzd
    exact hc.rot_ne z this
  have hnb : ¬ OnBoundary S (P.rot z).fst (P.rot z).snd := by
    intro hb
    obtain ⟨s', hs', hh⟩ := (onBoundary_iff hc S _).1 hb
    have hv : z.fst ∈ atoms s' := by
      rcases hh with hh | hh
      · exact mem_atoms.2 ⟨_, hh, P.rot_fst z⟩
      · rw [← P.rot_fst z]; exact atoms_of_symm_mem hc (hS hs') hh
    have hss : s' = s := by
      by_contra hne'
      exact Finset.disjoint_left.1 (hdisj s' hs' s hs hne') hv (mem_atoms.2 ⟨z, hz, rfl⟩)
    subst hss
    rcases hh with hh | hh
    · exact hc.rot_ne z (eq_of_fst_eq hsr hh hz (P.rot_fst z))
    · have e := (dart_at_hex hc hsr hz (P.rot_fst z)).2 hh
      have : P.rot (P.rot z) = z := by rw [e, rot_prev_symm]
      rcases hc.sectors s' hsr r hpr hne z hz (P.rot z) hrz (P.rot_fst z).symm with
        ⟨-, h'⟩ | ⟨-, h'⟩
      · exact h' this.symm
      · exact h' rfl
  have h2 : ¬ Dbl (flip N S) (P.rot z) := by
    rw [dbl_flip]; intro hh; exact hn1 (hh.2 hnb)
  have := halt _ hzp
  rw [e1] at this
  exact h1 (this.2 h2)

/-- Each paired hexagon is destroyed by the flip. -/
theorem paired_destroyed {N : G.Subgraph} (hN : N.IsPerfectMatching) {S : Finset (Finset G.Dart)}
    {π : Finset G.Dart → Finset G.Dart} (h : P.IsPairing N S π) {s : Finset G.Dart}
    (hs : s ∈ S) : ¬ P.IsAlternating (flip N S) (π s) := by
  obtain ⟨z, hz, hzp⟩ := h.touch s hs
  exact touched_destroyed hc hN h.subset h.disj h.alt hs (h.mem s hs) (h.palt s hs) hz hzp

end HexSystem

end ClarFries
