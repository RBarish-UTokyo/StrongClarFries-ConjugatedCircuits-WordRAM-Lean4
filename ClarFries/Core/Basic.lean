module

public import ClarFries.Local

/-!
# The combinatorial core: hexagons, alternation and flips

Hypotheses `HexSystem.CoreHyp`: hexagons are faces, the sector property, no fixed dart of `rot`,
and degree at most three. Under them:

* `prev x = (rot⁻¹ x).symm` is the dart of the hexagon before `x`;
* a hexagon is alternating in a perfect matching `N` iff at each of its atoms one of its two bonds
  is double (`isAlternating_iff`), and then it contains the double dart at each of its atoms or
  its reverse (`alt_contains`);
* two alternating hexagons that share a bond share a double bond (`alt_touch_dbl`), and at most two
  alternating hexagons pass through an atom (`no_three_alt`);
* flipping pairwise disjoint alternating hexagons gives a perfect matching in which they are again
  alternating (`flip_isPerfectMatching`, `flip_alt_of_mem`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace HexSystem

variable (P : HexSystem G)

/-- The hypotheses on hexagons used by the combinatorial core. -/
structure CoreHyp : Prop where
  faces : P.HexesAreFaces
  sectors : P.Sectors
  rot_ne : ∀ d, P.rot d ≠ d
  deg3 : ∀ d, P.rot (P.rot (P.rot d)) = d ∨ P.rot (P.rot d) = d

/-- The atoms of a hexagon. -/
def atoms (H : Finset G.Dart) : Finset V := H.image fun d => d.fst

/-- Two hexagons share a bond. -/
def Touch (H H' : Finset G.Dart) : Prop := ∃ x ∈ H, x.symm ∈ H'

/-- The bond of `x` is double in `N`. -/
abbrev Dbl (N : G.Subgraph) (x : G.Dart) : Prop := N.Adj x.fst x.snd

/-- The dart before `x` along its face. -/
def prev (x : G.Dart) : G.Dart := (P.rot.symm x).symm

variable {P}

theorem dbl_symm (N : G.Subgraph) (x : G.Dart) : Dbl N x.symm ↔ Dbl N x := N.adj_comm _ _

theorem eq_of_dbl {N : G.Subgraph} (hN : N.IsPerfectMatching) {x y : G.Dart} (h : x.fst = y.fst)
    (hx : Dbl N x) (hy : Dbl N y) : x = y := by
  obtain ⟨w, -, hw⟩ := hN.1 (hN.2 x.fst)
  have e1 := hw _ hx
  have e2 := hw y.snd (h ▸ hy)
  exact SimpleGraph.Dart.ext _ _ (Prod.ext h (e1.trans e2.symm))

theorem exists_dbl {N : G.Subgraph} (hN : N.IsPerfectMatching) (v : V) :
    ∃ x : G.Dart, x.fst = v ∧ Dbl N x := by
  obtain ⟨w, hw, -⟩ := hN.1 (hN.2 v)
  exact ⟨⟨(v, w), N.adj_sub hw⟩, rfl, hw⟩

theorem next_prev (x : G.Dart) : P.next (P.prev x) = x := by
  simp [next_eq, prev]

theorem prev_next (x : G.Dart) : P.prev (P.next x) = x := by
  simp [next_eq, prev]

theorem prev_snd (x : G.Dart) : (P.prev x).snd = x.fst := by
  simp only [prev, SimpleGraph.Dart.symm_toProd, Prod.snd_swap]
  have := P.rot_fst (P.rot.symm x)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

theorem prev_symm_fst (x : G.Dart) : (P.prev x).symm.fst = x.fst := by
  rw [SimpleGraph.Dart.symm_toProd, Prod.fst_swap, prev_snd]

theorem rot_prev_symm (x : G.Dart) : P.rot (P.prev x).symm = x := by
  simp [prev]

theorem prev_mem (hf : P.HexesAreFaces) {H : Finset G.Dart} (hH : H ∈ P.hexes) {x : G.Dart}
    (hx : x ∈ H) : P.prev x ∈ H := by
  rw [← hf H hH x hx, faceOf_eq_orbitOf, mem_orbitOf]
  refine ⟨-1, ?_⟩
  rw [zpow_neg, zpow_one]
  apply (faceNext P.rot).injective
  rw [show (faceNext P.rot) ((faceNext P.rot)⁻¹ x) = x by simp]
  exact (next_prev x).symm

theorem hex_eq_of_mem (hf : P.HexesAreFaces) {H H' : Finset G.Dart} (hH : H ∈ P.hexes)
    (hH' : H' ∈ P.hexes) {x : G.Dart} (hx : x ∈ H) (hx' : x ∈ H') : H = H' :=
  (hf H hH x hx).symm.trans (hf H' hH' x hx')

variable (hc : P.CoreHyp)
include hc

theorem touch_ne {H H' : Finset G.Dart} (hH : H ∈ P.hexes) (h : Touch H H') : H ≠ H' := by
  rintro rfl
  obtain ⟨x, hx, hx'⟩ := h
  exact symm_not_mem hc.faces hc.rot_ne hH hx hx'

/-- **Alternation, atom by atom.** -/
theorem isAlternating_iff {N : G.Subgraph} (hN : N.IsPerfectMatching) {H : Finset G.Dart}
    (hH : H ∈ P.hexes) : P.IsAlternating N H ↔ ∀ x ∈ H, Dbl N x ∨ Dbl N (P.prev x) := by
  constructor
  · intro h x hx
    have := h _ (prev_mem hc.faces hH hx)
    rw [next_prev] at this
    by_cases hd : Dbl N x
    · exact Or.inl hd
    · exact Or.inr (this.2 hd)
  · intro h x hx
    have h1 := h _ (next_mem hc.faces hH hx)
    rw [prev_next] at h1
    constructor
    · intro hd hd'
      -- `x.symm` and `next x` both leave the head of `x`
      have e := eq_of_dbl hN (by rw [P.next_fst]; rfl) ((dbl_symm N x).2 hd) hd'
      exact hc.rot_ne x.symm (by rw [← P.next_eq]; exact e.symm)
    · intro hd
      rcases h1 with h1 | h1
      · exact absurd h1 hd
      · exact h1

/-- An alternating hexagon contains the double dart at each of its atoms, or its reverse. -/
theorem alt_contains {N : G.Subgraph} (hN : N.IsPerfectMatching) {H : Finset G.Dart}
    (hH : H ∈ P.hexes) (halt : P.IsAlternating N H) {x n : G.Dart} (hx : x ∈ H)
    (hn : n.fst = x.fst) (hd : Dbl N n) : n = x ∨ n.symm ∈ H := by
  rcases (isAlternating_iff hc hN hH).1 halt x hx with h | h
  · exact Or.inl (eq_of_dbl hN hn hd h)
  · right
    have : n = (P.prev x).symm :=
      eq_of_dbl hN (by rw [hn, prev_symm_fst]) hd ((dbl_symm N _).2 h)
    rw [this, SimpleGraph.Dart.symm_symm]
    exact prev_mem hc.faces hH hx

/-- Two distinct hexagons through an atom share a bond there. -/
theorem meet_touch {H H' : Finset G.Dart} (hH : H ∈ P.hexes) (hH' : H' ∈ P.hexes) (hne : H ≠ H')
    {x x' : G.Dart} (hx : x ∈ H) (hx' : x' ∈ H') (h : x.fst = x'.fst) :
    (x' = P.rot x ∧ x.symm ∈ H') ∨ (x = P.rot x' ∧ x'.symm ∈ H) := by
  rcases hc.sectors H hH H' hH' hne x hx x' hx' h with ⟨e, -⟩ | ⟨e, -⟩
  · left
    refine ⟨e, ?_⟩
    have := prev_mem hc.faces hH' hx'
    rwa [e, prev, Equiv.symm_apply_apply] at this
  · right
    refine ⟨e, ?_⟩
    have := prev_mem hc.faces hH hx
    rwa [e, prev, Equiv.symm_apply_apply] at this

/-- Two alternating hexagons that share a bond share a double bond. -/
theorem alt_touch_dbl {N : G.Subgraph} (hN : N.IsPerfectMatching) {H H' : Finset G.Dart}
    (hH : H ∈ P.hexes) (hH' : H' ∈ P.hexes) (ha : P.IsAlternating N H)
    (ha' : P.IsAlternating N H') {x : G.Dart} (hx : x ∈ H) (hx' : x.symm ∈ H') : Dbl N x := by
  by_contra hd
  have hne : H ≠ H' := touch_ne hc hH ⟨x, hx, hx'⟩
  have h1 : Dbl N (P.prev x) := ((isAlternating_iff hc hN hH).1 ha x hx).resolve_left hd
  have hnx : P.next x.symm ∈ H' := next_mem hc.faces hH' hx'
  have h2 : Dbl N (P.next x.symm) := by
    by_contra h2
    exact hd ((dbl_symm N x).1 ((ha' _ hx').2 h2))
  have e : (P.prev x).symm = P.next x.symm :=
    eq_of_dbl hN (by rw [prev_symm_fst, P.next_fst]; rfl) ((dbl_symm N _).2 h1) h2
  have e' : P.next x.symm = P.rot x := by rw [next_eq, SimpleGraph.Dart.symm_symm]
  rw [e', prev, SimpleGraph.Dart.symm_symm] at e
  -- `rot (rot x) = x`, against the sector property at the tail of `x`
  have hrr : P.rot (P.rot x) = x := by
    have := congrArg P.rot e
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  rcases hc.sectors H hH H' hH' hne x hx (P.rot x) (by rw [← e']; exact hnx) (P.rot_fst x).symm
    with ⟨-, h⟩ | ⟨-, h⟩
  · exact h hrr.symm
  · exact h rfl

/-- At most two alternating hexagons pass through an atom. -/
theorem no_three_alt {N : G.Subgraph} (hN : N.IsPerfectMatching) {H₁ H₂ H₃ : Finset G.Dart}
    (h₁ : H₁ ∈ P.hexes) (h₂ : H₂ ∈ P.hexes) (h₃ : H₃ ∈ P.hexes) (a₁ : P.IsAlternating N H₁)
    (a₂ : P.IsAlternating N H₂) (a₃ : P.IsAlternating N H₃) (n₁₂ : H₁ ≠ H₂) (n₁₃ : H₁ ≠ H₃)
    (n₂₃ : H₂ ≠ H₃) {x₁ x₂ x₃ : G.Dart} (hx₁ : x₁ ∈ H₁) (hx₂ : x₂ ∈ H₂) (hx₃ : x₃ ∈ H₃)
    (e₂ : x₂.fst = x₁.fst) (e₃ : x₃.fst = x₁.fst) : False := by
  obtain ⟨n, hn, hd⟩ := exists_dbl hN x₁.fst
  have m : ∀ {H x}, H ∈ P.hexes → P.IsAlternating N H → x ∈ H → x.fst = x₁.fst →
      n ∈ H ∨ n.symm ∈ H := by
    intro H x hH ha hx ex
    rcases alt_contains hc hN hH ha hx (hn.trans ex.symm) hd with h | h
    · exact Or.inl (h ▸ hx)
    · exact Or.inr h
  have m₁ := m h₁ a₁ hx₁ rfl
  have m₂ := m h₂ a₂ hx₂ e₂
  have m₃ := m h₃ a₃ hx₃ e₃
  have eq := fun {H H'} (hH : H ∈ P.hexes) (hH' : H' ∈ P.hexes) {y} (hy : y ∈ H) (hy' : y ∈ H') =>
    hex_eq_of_mem hc.faces hH hH' hy hy'
  rcases m₁ with i₁ | i₁ <;> rcases m₂ with i₂ | i₂ <;> rcases m₃ with i₃ | i₃
  all_goals first
    | exact n₁₂ (eq h₁ h₂ i₁ i₂)
    | exact n₁₃ (eq h₁ h₃ i₁ i₃)
    | exact n₂₃ (eq h₂ h₃ i₂ i₃)

/-! ### Flips -/

theorem onBoundary_iff (S : Finset (Finset G.Dart)) (x : G.Dart) :
    OnBoundary S x.fst x.snd ↔ ∃ H ∈ S, x ∈ H ∨ x.symm ∈ H := by
  simp only [OnBoundary]
  constructor
  · rintro ⟨H, hH, d, hd, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨H, hH, Or.inl (by rwa [← SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)])⟩
    · exact ⟨H, hH, Or.inr (by
        have : d = x.symm := SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
        rwa [← this])⟩
  · rintro ⟨H, hH, h | h⟩
    · exact ⟨H, hH, x, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨H, hH, x.symm, h, Or.inr ⟨rfl, rfl⟩⟩

omit hc in
theorem dbl_flip (N : G.Subgraph) (S : Finset (Finset G.Dart)) (x : G.Dart) :
    Dbl (flip N S) x ↔ (Dbl N x ↔ ¬ OnBoundary S x.fst x.snd) := by
  simp only [Dbl, flip]
  exact ⟨fun h => h.2, fun h => ⟨x.adj, h⟩⟩

/-- Hexagons are pairwise disjoint: no two share an atom. -/
def PairwiseDisjoint (S : Finset (Finset G.Dart)) : Prop :=
  ∀ H ∈ S, ∀ H' ∈ S, H ≠ H' → Disjoint (atoms H) (atoms H')

omit hc in
theorem mem_atoms {H : Finset G.Dart} {v : V} : v ∈ atoms H ↔ ∃ x ∈ H, x.fst = v := by
  simp [atoms]

/-- The darts at an atom of a hexagon that lie on the hexagon's bonds. -/
theorem dart_at_hex {H : Finset G.Dart} (hH : H ∈ P.hexes) {x z : G.Dart} (hx : x ∈ H)
    (hz : z.fst = x.fst) : (z ∈ H → z = x) ∧ (z.symm ∈ H → z = (P.prev x).symm) := by
  refine ⟨fun h => eq_of_fst_eq hH h hx hz, fun h => ?_⟩
  have h1 := next_mem hc.faces hH h
  have : P.next z.symm = x := eq_of_fst_eq hH h1 hx (by rw [P.next_fst]; exact hz)
  rw [← this, prev_next, SimpleGraph.Dart.symm_symm]

theorem atoms_of_symm_mem {H : Finset G.Dart} (hH : H ∈ P.hexes) {z : G.Dart} (hz : z.symm ∈ H) :
    z.fst ∈ atoms H :=
  mem_atoms.2 ⟨P.next z.symm, next_mem hc.faces hH hz, by rw [P.next_fst]; rfl⟩

/-- **Flips of disjoint alternating hexagons are perfect matchings.** -/
theorem flip_isPerfectMatching {N : G.Subgraph} (hN : N.IsPerfectMatching)
    {S : Finset (Finset G.Dart)} (hS : S ⊆ P.hexes) (hdisj : PairwiseDisjoint S)
    (halt : ∀ H ∈ S, P.IsAlternating N H) : (flip N S).IsPerfectMatching := by
  classical
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro v
  -- a boundary bond at `v` belongs to the unique hexagon of `S` through `v`
  have bd : ∀ z : G.Dart, z.fst = v → OnBoundary S z.fst z.snd →
      ∃ H ∈ S, (z ∈ H ∨ z.symm ∈ H) ∧ v ∈ atoms H := by
    intro z hz hb
    obtain ⟨H, hH, h⟩ := (onBoundary_iff hc S z).1 hb
    refine ⟨H, hH, h, ?_⟩
    rcases h with h | h
    · exact mem_atoms.2 ⟨z, h, hz⟩
    · rw [← hz]; exact atoms_of_symm_mem hc (hS hH) h
  obtain ⟨n, hnv, hnd⟩ := exists_dbl hN v
  by_cases hv : ∃ H ∈ S, v ∈ atoms H
  · obtain ⟨H, hHS, hvH⟩ := hv
    obtain ⟨x, hx, hxv⟩ := mem_atoms.1 hvH
    have hH := hS hHS
    have uniq : ∀ H' ∈ S, v ∈ atoms H' → H' = H := by
      intro H' hH' hv'
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj H' hH' H hHS hne) hv' hvH
    have hxy : x ≠ (P.prev x).symm := by
      intro h
      have := congrArg P.rot h
      rw [rot_prev_symm] at this
      exact hc.rot_ne x this
    -- the double dart of the flip at `v`
    rcases alt_contains hc hN hH (halt H hHS) hx (hnv.trans hxv.symm) hnd with hn | hn
    · -- `N` uses `x`; the flip uses the other bond of `H` at `v`
      refine ⟨(P.prev x).symm.snd, ?_, ?_⟩
      · have e : (P.prev x).symm.fst = v := by rw [prev_symm_fst, hxv]
        rw [← e]
        show Dbl (flip N S) (P.prev x).symm
        rw [dbl_flip, onBoundary_iff hc]
        have hb : ∃ H' ∈ S, (P.prev x).symm ∈ H' ∨ (P.prev x).symm.symm ∈ H' :=
          ⟨H, hHS, Or.inr (by rw [SimpleGraph.Dart.symm_symm]; exact prev_mem hc.faces hH hx)⟩
        simp only [hb, not_true_eq_false, iff_false]
        intro hd
        have e2 := eq_of_dbl hN (show n.fst = (P.prev x).symm.fst by rw [prev_symm_fst, hnv, hxv])
          hnd hd
        exact hxy (hn.symm.trans e2)
      · intro w hw
        let z : G.Dart := ⟨(v, w), (flip N S).adj_sub hw⟩
        have hz : Dbl (flip N S) z := hw
        rw [dbl_flip] at hz
        by_cases hb : OnBoundary S z.fst z.snd
        · obtain ⟨H', hH', hz', hv'⟩ := bd z rfl hb
          rw [uniq H' hH' hv'] at hz'
          have hzd : ¬ Dbl N z := fun h => (hz.1 h) hb
          have hfx : z.fst = x.fst := hxv.symm
          rcases hz' with hz' | hz'
          · have := (dart_at_hex hc hH hx hfx).1 hz'
            exact absurd (this ▸ hn ▸ hnd) hzd
          · have := (dart_at_hex hc hH hx hfx).2 hz'
            have : w = (P.prev x).symm.snd := by rw [← this]
            exact this
        · have hzd : Dbl N z := hz.2 hb
          have := eq_of_dbl hN (show z.fst = n.fst by rw [hnv]) hzd hnd
          exfalso; apply hb
          rw [onBoundary_iff hc]
          exact ⟨H, hHS, Or.inl (by rw [this, hn]; exact hx)⟩
    · -- `N` uses the reverse of a dart of `H`; the flip uses `x`
      have hn' : n = (P.prev x).symm := (dart_at_hex hc hH hx (hnv.trans hxv.symm)).2 hn
      refine ⟨x.snd, ?_, ?_⟩
      · rw [← hxv]
        show Dbl (flip N S) x
        rw [dbl_flip, onBoundary_iff hc]
        have hb : ∃ H' ∈ S, x ∈ H' ∨ x.symm ∈ H' := ⟨H, hHS, Or.inl hx⟩
        simp only [hb, not_true_eq_false, iff_false]
        intro hd
        exact hxy (hn' ▸ eq_of_dbl hN (by rw [hxv, hnv]) hd hnd)
      · intro w hw
        let z : G.Dart := ⟨(v, w), (flip N S).adj_sub hw⟩
        have hz : Dbl (flip N S) z := hw
        rw [dbl_flip] at hz
        by_cases hb : OnBoundary S z.fst z.snd
        · obtain ⟨H', hH', hz', hv'⟩ := bd z rfl hb
          rw [uniq H' hH' hv'] at hz'
          have hzd : ¬ Dbl N z := fun h => (hz.1 h) hb
          have hfx : z.fst = x.fst := hxv.symm
          rcases hz' with hz' | hz'
          · have := (dart_at_hex hc hH hx hfx).1 hz'
            rw [← this]
          · have := (dart_at_hex hc hH hx hfx).2 hz'
            exact absurd (this ▸ hn' ▸ hnd) hzd
        · have hzd : Dbl N z := hz.2 hb
          have := eq_of_dbl hN (show z.fst = n.fst by rw [hnv]) hzd hnd
          exfalso; apply hb
          rw [onBoundary_iff hc]
          refine ⟨H, hHS, Or.inr ?_⟩
          rw [this, hn']
          rw [SimpleGraph.Dart.symm_symm]; exact prev_mem hc.faces hH hx
  · -- no hexagon of `S` through `v`: nothing changes at `v`
    push Not at hv
    have nb : ∀ z : G.Dart, z.fst = v → ¬ OnBoundary S z.fst z.snd := by
      intro z hz hb
      obtain ⟨H, hH, -, hvH⟩ := bd z hz hb
      exact hv H hH hvH
    refine ⟨n.snd, ?_, ?_⟩
    · show (flip N S).Adj v n.snd
      have : Dbl (flip N S) n := by
        rw [dbl_flip]
        exact ⟨fun _ => nb n hnv, fun _ => hnd⟩
      rwa [← hnv]
    · intro w hw
      let z : G.Dart := ⟨(v, w), (flip N S).adj_sub hw⟩
      have hz : Dbl (flip N S) z := hw
      rw [dbl_flip] at hz
      have hzd : Dbl N z := hz.2 (nb z rfl)
      have := eq_of_dbl hN (show z.fst = n.fst by rw [hnv]) hzd hnd
      rw [← this]

/-- A hexagon of `S` is alternating after the flip. -/
theorem flip_alt_of_mem {N : G.Subgraph} {S : Finset (Finset G.Dart)} {H : Finset G.Dart}
    (hH : H ∈ P.hexes) (hHS : H ∈ S) (ha : P.IsAlternating N H) :
    P.IsAlternating (flip N S) H := by
  intro x hx
  have b1 : OnBoundary S x.fst x.snd := (onBoundary_iff hc S x).2 ⟨H, hHS, Or.inl hx⟩
  have b2 : OnBoundary S (P.next x).fst (P.next x).snd :=
    (onBoundary_iff hc S _).2 ⟨H, hHS, Or.inl (next_mem hc.faces hH hx)⟩
  have h1 := dbl_flip N S x
  have h2 := dbl_flip N S (P.next x)
  have := ha x hx
  simp only [Dbl] at h1 h2
  rw [h1, h2]
  simp only [b1, b2, not_true_eq_false, iff_false]
  tauto

/-- A hexagon none of whose bonds lies on a hexagon of `S` keeps its bonds. -/
theorem flip_alt_iff_of_not_bdry {N : G.Subgraph} {S : Finset (Finset G.Dart)}
    {H : Finset G.Dart} (hH : H ∈ P.hexes) (hb : ∀ y ∈ H, ¬ OnBoundary S y.fst y.snd) :
    P.IsAlternating (flip N S) H ↔ P.IsAlternating N H := by
  have e : ∀ y ∈ H, ((flip N S).Adj y.fst y.snd ↔ N.Adj y.fst y.snd) := by
    intro y hy
    rw [show (flip N S).Adj y.fst y.snd ↔ _ from dbl_flip N S y]
    have := hb y hy
    tauto
  constructor
  · intro h x hx
    have := h x hx
    rwa [e x hx, e _ (next_mem hc.faces hH hx)] at this
  · intro h x hx
    rw [show (flip N S).Adj x.fst x.snd ↔ N.Adj x.fst x.snd from e x hx,
      show (flip N S).Adj (P.next x).fst (P.next x).snd ↔ N.Adj (P.next x).fst (P.next x).snd
        from e _ (next_mem hc.faces hH hx)]
    exact h x hx

end HexSystem

end ClarFries
