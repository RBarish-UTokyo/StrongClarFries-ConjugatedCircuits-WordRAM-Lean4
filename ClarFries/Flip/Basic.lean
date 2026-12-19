module

public import ClarFries.Plane.Ray
public import ClarFries.Plane.Heights

/-!
# Hexagon flips and flip connectivity of perfect matchings

For a plane skeleton `X` (hexagons and defects), a *hexagon flip* (`Skeleton.HexFaceFlip M M'`)
takes a hexagon `H` alternating in the perfect matching `M` (every other bond of `H` in `M`, i.e.
three of its six bonds) and exchanges its matched and unmatched bonds: `M' = flip M {H}`. The
skeleton is *flip connected* (`Skeleton.FlipConnected`) if every perfect matching is reached from
every other by finitely many hexagon flips: the flip graph (resonance graph) of the perfect
matchings is connected.

Main results:

* `Skeleton.flipConnected_iff_unenclosed`: flip connectivity holds iff `Skeleton.Unenclosed`,
  i.e. no alternating cycle of a perfect matching encloses a defect.
  * `⇐` (`flipConnected_of_unenclosed`): under `Unenclosed` every perfect matching `F` has a
    height system (`Skeleton.heightSystem`); some hexagon alternating in `M ≠ F` can be flipped to
    lower the potential of the lift of `M` relative to `F` by six (`Skeleton.Pot.upward`,
    `HexSystem.potential_flip`), so `F` is reached by hexagon flips.
  * `⇒` (`unenclosed_of_flipConnected`): a hexagon flip does not change the parity of the number of
    matched bonds crossed by a ray from a defect to the outer face (`crossings_flip_mod`), since a
    ray enters and leaves a hexagon equally often; by `Skeleton.unenclosed_iff_parity`, constant
    parities give `Unenclosed`.
* The invariant form `unenclosed_iff_rayParity_const`: `Unenclosed` iff, for every defect and
  every ray from it, the ray parity `ε` is the same for all perfect matchings. It repackages, for
  every ray at once, `Skeleton.unenclosed_iff_parity` and `Skeleton.unenclosed_iff_parity_fixed`
  (which fix one ray per defect).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset HexSystem

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Skeleton

variable (X : Skeleton G)

/-! ### Faces and hexagons -/

theorem mem_face_iff' {F : Finset G.Dart} (hF : F ∈ faces X.rot) (x : G.Dart) :
    x ∈ F ↔ faceOf X.rot x = F := by
  constructor
  · exact X.faceOf_eq_of_mem_faces hF
  · rintro rfl; simp [faceOf, Equiv.Perm.SameCycle.refl]

theorem hex_mem_faces {H : Finset G.Dart} (hH : H ∈ X.hexes) :
    H ∈ faces X.rot ∧ H ≠ X.outer ∧ H ∉ X.defects := by
  rw [X.hexes_eq, mem_sdiff, mem_erase] at hH
  exact ⟨hH.1.2, hH.1.1, hH.2⟩

theorem hex_ne_defect {H D : Finset G.Dart} (hH : H ∈ X.hexes) (hD : D ∈ X.defects) :
    D ≠ H := by
  rintro rfl; exact (X.hex_mem_faces hH).2.2 hD

theorem ind_zero_or_one (M : G.Subgraph) (x : G.Dart) : ind M x = 0 ∨ ind M x = 1 := by
  classical
  unfold ind; split_ifs <;> simp

theorem crossings_cons_int (N : G.Subgraph) (x : G.Dart) (L : List G.Dart) :
    (crossings N (x :: L) : ℤ) = ind N x + crossings N L := by
  classical
  unfold crossings ind
  by_cases h : N.Adj x.fst x.snd <;> simp [h, add_comm]

/-! ### `Unenclosed ⇒` flip connectivity -/

theorem pairwiseDisjoint_single (H : Finset G.Dart) : PairwiseDisjoint ({H} : Finset _) := by
  intro a ha b hb hab
  rw [mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hab

/-- A hexagon flip turns a perfect matching into a perfect matching. -/
theorem hexFaceFlip_isPerfectMatching {M M' : G.Subgraph} (hM : M.IsPerfectMatching)
    (h : X.HexFaceFlip M M') : M'.IsPerfectMatching := by
  obtain ⟨H, hH, ha, rfl⟩ := h
  exact flip_isPerfectMatching X.coreHyp hM (singleton_subset_iff.2 hH) (pairwiseDisjoint_single H)
    (fun t ht => by rw [mem_singleton] at ht; subst ht; exact ha)

/-- A single flip of a hexagon brought nearer to `F` is a hexagon flip and lowers the potential by
six. -/
theorem hexFaceFlip_step_down {F M : G.Subgraph} {Δ : G.Dart → ℤ}
    (hΔ : X.IsLift F M Δ) {H : Finset G.Dart} (hH : H ∈ X.towards M Δ) :
    X.HexFaceFlip M (flip M {H}) ∧ X.IsLift F (flip M {H}) (flipLift Δ M {H}) ∧
      X.potential (flipLift Δ M {H}) + 6 = X.potential Δ := by
  have hHr := (mem_towards.1 hH).1
  have hHa := (mem_towards.1 hH).2.1
  refine ⟨⟨H, hHr, hHa, rfl⟩, isLift_flip X.coreHyp hΔ (singleton_subset_iff.2 hHr)
    (pairwiseDisjoint_single H) (fun t ht => by rw [mem_singleton] at ht; subst ht; exact hHa),
    ?_⟩
  have := potential_flip X.coreHyp (singleton_subset_iff.2 hH)
  simpa using this

/-- **Walking down to `F`.** Under `Unenclosed`, a perfect matching with a lift relative to the
perfect matching `F` reaches `F` by hexagon flips. -/
theorem reflTransGen_of_isLift (hU : X.Unenclosed) {F : G.Subgraph}
    (hF : F.IsPerfectMatching) :
    ∀ (k : ℕ) (M : G.Subgraph) (Δ : G.Dart → ℤ), X.potential Δ = k →
      M.IsPerfectMatching →
      X.IsLift F M Δ → Relation.ReflTransGen X.HexFaceFlip M F := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro M Δ hk hM hΔ
  by_cases h0 : ∀ x, Δ x = 0
  · rw [eq_F_of_lift_zero hM hF hΔ h0]
  push Not at h0
  let hs := X.heightSystem hU hF
  have hΔeq : Δ = hs.Δ M := hs.eq_of_isLift hM hΔ
  obtain ⟨H, hHr, hHa, hHpos⟩ := hs.upward M hM (by rw [← hΔeq]; exact h0)
  rw [← hΔeq] at hHpos
  have hH : H ∈ X.towards M Δ := mem_towards.2 ⟨hHr, hHa, hHpos⟩
  obtain ⟨hstep, hΔ', hpot⟩ := X.hexFaceFlip_step_down hΔ hH
  have hM' : (flip M {H}).IsPerfectMatching :=
    flip_isPerfectMatching X.coreHyp hM (singleton_subset_iff.2 hHr) (pairwiseDisjoint_single H)
      (fun t ht => by rw [mem_singleton] at ht; subst ht; exact hHa)
  exact Relation.ReflTransGen.head hstep (ih _ (by omega) (flip M {H}) _ rfl hM' hΔ')

/-- **`Unenclosed` implies flip connectivity.** -/
theorem flipConnected_of_unenclosed (hU : X.Unenclosed) : X.FlipConnected := by
  intro M F hM hF
  let hs := X.heightSystem hU hF
  exact X.reflTransGen_of_isLift hU hF _ M (hs.Δ M) rfl hM (hs.isLift hM)

/-! ### Hexagon flips preserve the ray invariants -/

/-- Along a dual path from `f` to `g`, flipping one hexagon `H` changes the number of matched bonds
crossed by `[f = H] - [g = H]`, modulo `2`. -/
theorem crossings_flip_dvd {H : Finset G.Dart} (hH : H ∈ X.hexes) (M : G.Subgraph) :
    ∀ (L : List G.Dart) (f g : Finset G.Dart), X.DualPath f L g →
      (2 : ℤ) ∣ (crossings (flip M {H}) L : ℤ) - crossings M L -
        ((if f = H then 1 else 0) - (if g = H then 1 else 0)) := by
  classical
  have hHf := (X.hex_mem_faces hH).1
  intro L
  induction L with
  | nil => intro f g h; simp only [DualPath] at h; subst h; simp [crossings]
  | cons x L ih =>
    intro f g h
    obtain ⟨h1, h2⟩ := h
    have hk := ih _ _ h2
    rw [crossings_cons_int, crossings_cons_int, ind_flip, onBoundary_iff X.coreHyp]
    have e1 : x ∈ H ↔ f = H := by rw [X.mem_face_iff' hHf, h1]
    have e2 : x.symm ∈ H ↔ faceOf X.rot x.symm = H := X.mem_face_iff' hHf _
    have hn : x ∈ H → x.symm ∉ H := fun a =>
      symm_not_mem X.coreHyp.faces X.coreHyp.rot_ne hH a
    have hi := ind_zero_or_one M x
    have hb : (∃ H' ∈ ({H} : Finset (Finset G.Dart)), x ∈ H' ∨ x.symm ∈ H') ↔
        (x ∈ H ∨ x.symm ∈ H) := by simp
    by_cases a : x ∈ H
    · have b := hn a
      have hfH : f = H := e1.1 a
      have hs : faceOf X.rot x.symm ≠ H := fun h => b (e2.2 h)
      simp only [hb, a, true_or, ↓reduceIte, hfH] at hk ⊢
      simp only [hs, ↓reduceIte] at hk
      rcases hi with hi | hi <;> rw [hi] <;> omega
    · have hfH : f ≠ H := fun h => a (e1.2 h)
      by_cases b : x.symm ∈ H
      · have hs : faceOf X.rot x.symm = H := e2.1 b
        simp only [hb, a, b, or_true, ↓reduceIte, hfH] at hk ⊢
        simp only [hs, ↓reduceIte] at hk
        rcases hi with hi | hi <;> rw [hi] <;> omega
      · have hs : faceOf X.rot x.symm ≠ H := fun h => b (e2.2 h)
        simp only [hb, a, b, or_self, ↓reduceIte, hfH] at hk ⊢
        simp only [hs, ↓reduceIte] at hk
        omega

/-- **A hexagon flip does not change the ray parity `ε`.** -/
theorem crossings_flip_mod {H : Finset G.Dart} (hH : H ∈ X.hexes) (M : G.Subgraph)
    {D : Finset G.Dart} (hD : D ∈ X.defects) {L : List G.Dart}
    (hL : X.DualPath D L X.outer) : crossings (flip M {H}) L % 2 = crossings M L % 2 := by
  classical
  have h := X.crossings_flip_dvd hH M L D X.outer hL
  simp only [X.hex_ne_defect hH hD, (X.hex_mem_faces hH).2.1.symm, ↓reduceIte, sub_zero] at h
  omega

/-- The ray parity `ε` is constant along hexagon flips. -/
theorem crossings_mod_of_reflTransGen {M M' : G.Subgraph}
    (h : Relation.ReflTransGen X.HexFaceFlip M M') {D : Finset G.Dart} (hD : D ∈ X.defects)
    {L : List G.Dart} (hL : X.DualPath D L X.outer) : crossings M' L % 2 = crossings M L % 2 := by
  induction h with
  | refl => rfl
  | tail _ hst ih =>
    obtain ⟨H, hH, -, rfl⟩ := hst
    rw [X.crossings_flip_mod hH _ hD hL, ih]

/-! ### Flip connectivity `⇒ Unenclosed` -/

/-- **Flip connectivity implies `Unenclosed`.** -/
theorem unenclosed_of_flipConnected (h : X.FlipConnected) : X.Unenclosed := by
  classical
  let P : Finset G.Dart → List G.Dart := fun D =>
    if hD : D ∈ X.defects then Classical.choose (X.exists_ray hD) else []
  have hP : ∀ D ∈ X.defects, X.DualPath D (P D) X.outer := fun D hD => by
    simp only [P, hD, ↓reduceDIte]; exact Classical.choose_spec (X.exists_ray hD)
  rw [X.unenclosed_iff_parity P hP]
  intro D hD N N' hN hN'
  exact (X.crossings_mod_of_reflTransGen (h N N' hN hN') hD (hP D hD)).symm

/-- **Flip connectivity.** The perfect matchings of a plane skeleton are connected by hexagon flips
if and only if no alternating cycle of a perfect matching encloses a defect. -/
theorem flipConnected_iff_unenclosed : X.FlipConnected ↔ X.Unenclosed :=
  ⟨X.unenclosed_of_flipConnected, X.flipConnected_of_unenclosed⟩

/-- Flip connectivity in the form of Lemma `unenclosed_iff'`: no alternating cycle (conjugated
circuit) of a perfect matching encloses a defect. -/
theorem flipConnected_iff_no_enclosing_cycle :
    X.FlipConnected ↔ ∀ M : G.Subgraph, M.IsPerfectMatching → ∀ (u : V) (Z : G.Walk u u),
      ConjugatedCircuit M Z → ∀ D ∈ X.defects, ¬ X.Encloses Z D := by
  rw [flipConnected_iff_unenclosed, unenclosed_iff']

/-! ### The invariant forms -/

/-- **`Unenclosed` iff the ray parity `ε_f` is constant**, for every defect and every ray from it to
the outer face. -/
theorem unenclosed_iff_rayParity_const :
    X.Unenclosed ↔ ∀ D ∈ X.defects, ∀ L : List G.Dart, X.DualPath D L X.outer →
      ∀ N N' : G.Subgraph, N.IsPerfectMatching → N'.IsPerfectMatching →
        crossings N L % 2 = crossings N' L % 2 := by
  classical
  constructor
  · intro hU D hD L hL N N' hN hN'
    exact (X.crossings_mod_of_reflTransGen (X.flipConnected_of_unenclosed hU N N' hN hN')
      hD hL).symm
  · intro h
    let P : Finset G.Dart → List G.Dart := fun D =>
      if hD : D ∈ X.defects then Classical.choose (X.exists_ray hD) else []
    have hP : ∀ D ∈ X.defects, X.DualPath D (P D) X.outer := fun D hD => by
      simp only [P, hD, ↓reduceDIte]; exact Classical.choose_spec (X.exists_ray hD)
    rw [X.unenclosed_iff_parity P hP]
    intro D hD N N' hN hN'
    exact h D hD (P D) (hP D hD) N N' hN hN'

/-- Flip connectivity iff the ray parity `ε_f` is constant on perfect matchings. -/
theorem flipConnected_iff_rayParity_const :
    X.FlipConnected ↔ ∀ D ∈ X.defects, ∀ L : List G.Dart, X.DualPath D L X.outer →
      ∀ N N' : G.Subgraph, N.IsPerfectMatching → N'.IsPerfectMatching →
        crossings N L % 2 = crossings N' L % 2 := by
  rw [flipConnected_iff_unenclosed, unenclosed_iff_rayParity_const]

/-- Flip connectivity iff the ray parity is constant, for one fixed ray per defect (the form of
`Skeleton.unenclosed_iff_parity`). -/
theorem flipConnected_iff_parity (P : Finset G.Dart → List G.Dart)
    (hP : ∀ D ∈ X.defects, X.DualPath D (P D) X.outer) :
    X.FlipConnected ↔ ∀ D ∈ X.defects, ∀ N N' : G.Subgraph, N.IsPerfectMatching →
      N'.IsPerfectMatching → crossings N (P D) % 2 = crossings N' (P D) % 2 := by
  rw [flipConnected_iff_unenclosed, X.unenclosed_iff_parity P hP]

/-- Flip connectivity iff every perfect matching has the ray parities of one fixed perfect
matching `M₀`, for one fixed ray per defect (the form of
`Skeleton.unenclosed_iff_parity_fixed`). -/
theorem flipConnected_iff_parity_fixed (P : Finset G.Dart → List G.Dart)
    (hP : ∀ D ∈ X.defects, X.DualPath D (P D) X.outer) {M₀ : G.Subgraph}
    (hM₀ : M₀.IsPerfectMatching) :
    X.FlipConnected ↔ ∀ D ∈ X.defects, ∀ N : G.Subgraph, N.IsPerfectMatching →
      crossings N (P D) % 2 = crossings M₀ (P D) % 2 := by
  rw [flipConnected_iff_unenclosed, X.unenclosed_iff_parity_fixed P hP hM₀]

end Skeleton

end ClarFries
