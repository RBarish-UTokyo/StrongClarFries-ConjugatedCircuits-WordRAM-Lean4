module

public import ClarFries.Core.Hall

/-!
# Lifts and the rounds of flips towards a target

A *lift* of a perfect matching `M` relative to `F` (`IsLift P F M Δ`) is a function
`Δ : G.Dart → ℤ` (the signed height of `F` relative to `M`, carried by the darts) with

* `Δ (next x) = - Δ x`;
* `Δ x + Δ x.symm = [x ∈ M] - [x ∈ F]`;
* `Δ x = 0` for darts on no hexagon.

A *height system* towards `F` (`HeightSystem`) chooses one lift for every perfect matching, proves
it unique, and supplies the upward step: if `Δ M ≠ 0`, some hexagon alternating in `M` has
`Δ M x · (2[x ∈ M] - 1) > 0` on its darts. The plane supplies one under `Skeleton.Unenclosed`
(signed heights and the upward step).

For a lift `Δ` of `M`: `P.towards M Δ`, the hexagons whose flip brings `M` nearer to `F` (`S_F(M)`),
are pairwise disjoint (`towards_disjoint`); flipping a set `S` of disjoint alternating hexagons
turns `Δ` into the lift `flipLift Δ M S` of the flipped matching (`isLift_flip`); flipping
`S ⊆ towards M Δ` lowers the potential `Σ_H Σ_{x ∈ H} |Δ x|` by `6 |S|` (`potential_flip`); and no
hexagon of the next round was benzene-like in `M` (`towards_flip_subset`). This is fact (I) of the
written proof, without the median or the distance formula. Lifts are carried along explicitly, so
that the same statements serve where lifts are not unique (closed surfaces).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace HexSystem

variable {P : HexSystem G}

/-- `1` if the bond of `x` is double in `M`, `0` otherwise. -/
noncomputable def ind (M : G.Subgraph) (x : G.Dart) : ℤ := by
  classical exact if M.Adj x.fst x.snd then 1 else 0

theorem ind_symm (M : G.Subgraph) (x : G.Dart) : ind M x.symm = ind M x := by
  classical
  simp [ind, M.adj_comm]

theorem ind_eq_one {M : G.Subgraph} {x : G.Dart} : ind M x = 1 ↔ Dbl M x := by
  classical
  unfold ind Dbl; split_ifs with h <;> simp [h]

theorem ind_eq_zero {M : G.Subgraph} {x : G.Dart} : ind M x = 0 ↔ ¬ Dbl M x := by
  classical
  unfold ind Dbl; split_ifs with h <;> simp [h]

open Classical in
theorem ind_flip (M : G.Subgraph) (S : Finset (Finset G.Dart)) (x : G.Dart) :
    ind (flip M S) x = if OnBoundary S x.fst x.snd then 1 - ind M x else ind M x := by
  by_cases hb : OnBoundary S x.fst x.snd <;> by_cases hm : M.Adj x.fst x.snd <;>
    simp [ind, flip, hb, hm, x.adj]

/-- `Δ` is a lift of `M` relative to `F`. -/
def IsLift (P : HexSystem G) (F M : G.Subgraph) (Δ : G.Dart → ℤ) : Prop :=
  (∀ x, Δ (P.next x) = - Δ x) ∧ (∀ x, Δ x + Δ x.symm = ind M x - ind F x) ∧
    ∀ x, (∀ H ∈ P.hexes, x ∉ H) → Δ x = 0

open Classical in
/-- The lift after flipping the hexagons of `S`: lowered by `2[x ∈ M] - 1` on their darts. -/
noncomputable def flipLift (Δ : G.Dart → ℤ) (M : G.Subgraph) (S : Finset (Finset G.Dart)) :
    G.Dart → ℤ :=
  fun x => Δ x - (if ∃ H ∈ S, x ∈ H then 2 * ind M x - 1 else 0)

/-- A height system towards `F`. -/
structure HeightSystem (P : HexSystem G) (F : G.Subgraph) where
  Δ : G.Subgraph → G.Dart → ℤ
  next_eq : ∀ M : G.Subgraph, M.IsPerfectMatching → ∀ x, Δ M (P.next x) = - Δ M x
  sum_eq : ∀ M : G.Subgraph, M.IsPerfectMatching → ∀ x, Δ M x + Δ M x.symm = ind M x - ind F x
  zero : ∀ M : G.Subgraph, M.IsPerfectMatching → ∀ x, (∀ H ∈ P.hexes, x ∉ H) → Δ M x = 0
  unique : ∀ M : G.Subgraph, M.IsPerfectMatching → ∀ f : G.Dart → ℤ,
    (∀ x, f (P.next x) = - f x) → (∀ x, f x + f x.symm = ind M x - ind F x) →
    (∀ x, (∀ H ∈ P.hexes, x ∉ H) → f x = 0) → f = Δ M
  upward : ∀ M : G.Subgraph, M.IsPerfectMatching → (∃ x, Δ M x ≠ 0) →
    ∃ H ∈ P.hexes, P.IsAlternating M H ∧ ∀ x ∈ H, 0 < Δ M x * (2 * ind M x - 1)

variable {F : G.Subgraph}

theorem HeightSystem.isLift (hs : HeightSystem P F) {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    P.IsLift F M (hs.Δ M) :=
  ⟨hs.next_eq M hM, hs.sum_eq M hM, hs.zero M hM⟩

theorem HeightSystem.eq_of_isLift (hs : HeightSystem P F) {M : G.Subgraph}
    (hM : M.IsPerfectMatching) {Δ : G.Dart → ℤ} (hΔ : P.IsLift F M Δ) : Δ = hs.Δ M :=
  hs.unique M hM Δ hΔ.1 hΔ.2.1 hΔ.2.2

open Classical in
/-- The hexagons whose flip brings `M` nearer to `F`, for the lift `Δ`. -/
noncomputable def towards (P : HexSystem G) (M : G.Subgraph) (Δ : G.Dart → ℤ) :
    Finset (Finset G.Dart) :=
  P.hexes.filter fun H => P.IsAlternating M H ∧ ∀ x ∈ H, 0 < Δ x * (2 * ind M x - 1)

theorem mem_towards {M : G.Subgraph} {Δ : G.Dart → ℤ} {H : Finset G.Dart} :
    H ∈ P.towards M Δ ↔ H ∈ P.hexes ∧ P.IsAlternating M H ∧
      ∀ x ∈ H, 0 < Δ x * (2 * ind M x - 1) := by
  classical
  simp [towards]

/-- The potential `Σ_H Σ_{x ∈ H} |Δ x|`. -/
noncomputable def potential (P : HexSystem G) (Δ : G.Dart → ℤ) : ℕ :=
  ∑ H ∈ P.hexes, ∑ x ∈ H, (Δ x).natAbs

theorem eq_F_of_lift_zero {M : G.Subgraph} (hM : M.IsPerfectMatching) (hF : F.IsPerfectMatching)
    {Δ : G.Dart → ℤ} (hΔ : P.IsLift F M Δ) (h0 : ∀ x, Δ x = 0) : M = F := by
  have hind : ∀ x : G.Dart, ind M x = ind F x := by
    intro x
    have := hΔ.2.1 x
    rw [h0, h0] at this
    linarith
  apply SimpleGraph.Subgraph.ext
  · rw [hM.2.verts_eq_univ, hF.2.verts_eq_univ]
  · funext u v
    apply propext
    by_cases hadj : G.Adj u v
    · have := hind ⟨(u, v), hadj⟩
      unfold ind at this
      split_ifs at this with h1 h2 h2 <;> simp_all
    · exact ⟨fun h => absurd (M.adj_sub h) hadj, fun h => absurd (F.adj_sub h) hadj⟩

variable (hc : P.CoreHyp)
include hc

/-- Hexagons whose flip brings `M` nearer to `F` share no atom. -/
theorem towards_disjoint {M : G.Subgraph} (hM : M.IsPerfectMatching) {Δ : G.Dart → ℤ}
    (hΔ : P.IsLift F M Δ) : PairwiseDisjoint (P.towards M Δ) := by
  intro a ha b hb hne
  rw [mem_towards] at ha hb
  rw [Finset.disjoint_left]
  intro v hva hvb
  obtain ⟨x, hx, rfl⟩ := mem_atoms.1 hva
  obtain ⟨x', hx', hx'v⟩ := mem_atoms.1 hvb
  have key : ∀ {a b : Finset G.Dart}, a ∈ P.hexes → b ∈ P.hexes → P.IsAlternating M a →
      P.IsAlternating M b → (∀ x ∈ a, 0 < Δ x * (2 * ind M x - 1)) →
      (∀ x ∈ b, 0 < Δ x * (2 * ind M x - 1)) → ∀ y ∈ a, y.symm ∈ b → False := by
    intro a b har hbr haa hba hpa hpb y hy hyb
    have hd := alt_touch_dbl hc hM har hbr haa hba hy hyb
    have h1 : ind M y = 1 := ind_eq_one.2 hd
    have h2 : ind M y.symm = 1 := by rw [ind_symm]; exact h1
    have p1 := hpa y hy
    have p2 := hpb _ hyb
    rw [h1] at p1; rw [h2] at p2
    have hsum := hΔ.2.1 y
    have hF1 : ind F y ≥ 0 := by unfold ind; split_ifs <;> norm_num
    rw [h1] at hsum
    omega
  rcases meet_touch hc ha.1 hb.1 hne hx hx' hx'v.symm with ⟨-, h⟩ | ⟨-, h⟩
  · exact key ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2 x hx h
  · exact key hb.1 ha.1 hb.2.1 ha.2.1 hb.2.2 ha.2.2 x' hx' h

open Classical in
/-- **Lifts after flips.** Flipping a set `S` of disjoint alternating hexagons lowers the lift by
`2[x ∈ M] - 1` on their darts. -/
theorem isLift_flip {M : G.Subgraph} {Δ : G.Dart → ℤ} (hΔ : P.IsLift F M Δ)
    {S : Finset (Finset G.Dart)}
    (hS : S ⊆ P.hexes) (hdisj : PairwiseDisjoint S) (halt : ∀ s ∈ S, P.IsAlternating M s) :
    P.IsLift F (flip M S) (flipLift Δ M S) := by
  have notboth : ∀ {x : G.Dart} {s s' : Finset G.Dart}, s ∈ S → s' ∈ S → x ∈ s → x.symm ∈ s' →
      False := by
    intro x s s' hs1 hs2 hx hx'
    have hne : s ≠ s' := by
      rintro rfl; exact symm_not_mem hc.faces hc.rot_ne (hS hs1) hx hx'
    exact Finset.disjoint_left.1 (hdisj s hs1 s' hs2 hne) (mem_atoms.2 ⟨x, hx, rfl⟩)
      (atoms_of_symm_mem hc (hS hs2) hx')
  refine ⟨?_, ?_, ?_⟩
  · -- `next`
    intro x
    simp only [flipLift]
    have hn := hΔ.1 x
    by_cases hx : ∃ H ∈ S, x ∈ H
    · obtain ⟨H, hH, hxH⟩ := hx
      have hx' : ∃ H ∈ S, x ∈ H := ⟨H, hH, hxH⟩
      have hnx : ∃ H ∈ S, P.next x ∈ H := ⟨H, hH, next_mem hc.faces (hS hH) hxH⟩
      simp only [hnx, hx', ite_true, hn]
      have ha := halt H hH x hxH
      have : ind M (P.next x) = 1 - ind M x := by
        by_cases hd : Dbl M x
        · rw [ind_eq_one.2 hd, ind_eq_zero.2 (ha.1 hd)]; norm_num
        · rw [ind_eq_zero.2 hd, ind_eq_one.2 (by by_contra h; exact hd (ha.2 h))]; norm_num
      rw [this]; ring
    · have hnx : ¬ ∃ H ∈ S, P.next x ∈ H := by
        rintro ⟨H, hH, h⟩
        exact hx ⟨H, hH, by have := prev_mem hc.faces (hS hH) h; rwa [prev_next] at this⟩
      simp only [hnx, hx, ite_false, sub_zero, hn]
  · -- sums across bonds
    intro x
    simp only [flipLift]
    have hsum := hΔ.2.1 x
    rw [ind_flip, onBoundary_iff hc]
    by_cases h1 : ∃ H ∈ S, x ∈ H
    · have h2 : ¬ ∃ H ∈ S, x.symm ∈ H := by
        rintro ⟨s', hs', hx'⟩
        obtain ⟨s, hs1, hx⟩ := h1
        exact notboth hs1 hs' hx hx'
      have hb : ∃ H ∈ S, x ∈ H ∨ x.symm ∈ H := by
        obtain ⟨H, hH, h⟩ := h1; exact ⟨H, hH, Or.inl h⟩
      simp only [h1, h2, hb, ite_true, ite_false, sub_zero]
      linarith
    · by_cases h2 : ∃ H ∈ S, x.symm ∈ H
      · have hb : ∃ H ∈ S, x ∈ H ∨ x.symm ∈ H := by
          obtain ⟨H, hH, h⟩ := h2; exact ⟨H, hH, Or.inr h⟩
        simp only [h1, h2, hb, ite_true, ite_false, sub_zero, ind_symm]
        linarith
      · have hb : ¬ ∃ H ∈ S, x ∈ H ∨ x.symm ∈ H := by
          rintro ⟨H, hH, h | h⟩
          · exact h1 ⟨H, hH, h⟩
          · exact h2 ⟨H, hH, h⟩
        simp only [h1, h2, hb, ite_false, sub_zero]
        exact hsum
  · intro x hx
    have h1 : ¬ ∃ H ∈ S, x ∈ H := fun ⟨H, hH, h⟩ => hx H (hS hH) h
    simp only [flipLift, h1, ite_false, sub_zero]
    exact hΔ.2.2 x hx

/-- **Flipping `S ⊆ towards M` lowers the potential by `6 |S|`.** -/
theorem potential_flip {M : G.Subgraph} {Δ : G.Dart → ℤ} {S : Finset (Finset G.Dart)}
    (hS : S ⊆ P.towards M Δ) :
    P.potential (flipLift Δ M S) + 6 * S.card = P.potential Δ := by
  classical
  have hSr : S ⊆ P.hexes := fun H h => (mem_towards |>.1 (hS h)).1
  rw [potential, potential]
  simp only [flipLift]
  -- hexagon by hexagon
  have hhex : ∀ H ∈ P.hexes, ∑ x ∈ H, (Δ x -
      (if ∃ H' ∈ S, x ∈ H' then 2 * ind M x - 1 else 0)).natAbs +
      (if H ∈ S then 6 else 0) = ∑ x ∈ H, (Δ x).natAbs := by
    intro H hH
    by_cases hHS : H ∈ S
    · have hpos := (mem_towards |>.1 (hS hHS)).2.2
      have e : ∀ x ∈ H, (Δ x - (if ∃ H' ∈ S, x ∈ H' then 2 * ind M x - 1 else 0)).natAbs + 1
          = (Δ x).natAbs := by
        intro x hx
        simp only [show ∃ H' ∈ S, x ∈ H' from ⟨H, hHS, hx⟩, ite_true]
        have hp := hpos x hx
        have hi : ind M x = 0 ∨ ind M x = 1 := by unfold ind; split_ifs <;> simp
        rcases hi with hi | hi <;> rw [hi] at hp ⊢ <;> omega
      simp only [hHS, ite_true]
      rw [← Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const,
        (P.hexagon H hH).1]
      rfl
    · have e : ∀ x ∈ H, ¬ ∃ H' ∈ S, x ∈ H' := by
        rintro x hx ⟨H', hH', hx'⟩
        exact hHS (hex_eq_of_mem hc.faces hH (hSr hH') hx hx' ▸ hH')
      simp only [hHS, ite_false, add_zero]
      exact Finset.sum_congr rfl fun x hx => by simp [e x hx]
  rw [← Finset.sum_congr rfl hhex, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hSr]

/-- No hexagon brought nearer by the next round was benzene-like before. -/
theorem towards_flip_subset {M : G.Subgraph} (hM : M.IsPerfectMatching) {Δ : G.Dart → ℤ}
    (hΔ0 : P.IsLift F M Δ) :
    P.towards (flip M (P.towards M Δ)) (flipLift Δ M (P.towards M Δ)) ⊆
      P.newHexes M (P.towards M Δ) := by
  classical
  set S := P.towards M Δ
  have hSr : S ⊆ P.hexes := fun H h => (mem_towards |>.1 h).1
  have hdisj := towards_disjoint hc hM hΔ0
  have halt : ∀ s ∈ S, P.IsAlternating M s := fun H h => (mem_towards |>.1 h).2.1
  have hΔ : flipLift Δ M S = fun x =>
      Δ x - (if ∃ H ∈ S, x ∈ H then 2 * ind M x - 1 else 0) := rfl
  intro r hr
  obtain ⟨hrr, hralt', hrpos⟩ := mem_towards.1 hr
  refine mem_newHexes.2 ⟨hrr, hralt', fun hralt => ?_⟩
  by_cases hrS : r ∈ S
  · -- a flipped hexagon moves away from `F` if flipped back
    obtain ⟨x, hx⟩ : r.Nonempty := by
      rw [← Finset.card_pos, (P.hexagon r hrr).1]; norm_num
    have hp := (mem_towards |>.1 hrS).2.2 x hx
    have hp' := hrpos x hx
    rw [hΔ, ind_flip] at hp'
    have hb : OnBoundary S x.fst x.snd := (onBoundary_iff hc S x).2 ⟨r, hrS, Or.inl hx⟩
    simp only [show ∃ H ∈ S, x ∈ H from ⟨r, hrS, hx⟩, ite_true, hb] at hp'
    have hi : ind M x = 0 ∨ ind M x = 1 := by unfold ind; split_ifs <;> simp
    rcases hi with hi | hi <;> rw [hi] at hp hp' <;> nlinarith
  · by_cases htouch : ∃ y ∈ r, ∃ s ∈ S, y.symm ∈ s
    · obtain ⟨y, hy, s, hs', hys⟩ := htouch
      exact touched_destroyed hc hM hSr hdisj halt hs' hrr hralt hys
        (by rwa [SimpleGraph.Dart.symm_symm]) hralt'
    · push Not at htouch
      -- untouched: same bonds and same heights, so `r` was already brought nearer
      apply hrS
      refine mem_towards.2 ⟨hrr, hralt, fun x hx => ?_⟩
      have hp := hrpos x hx
      have hnb : ¬ OnBoundary S x.fst x.snd := by
        rw [bdry_iff hc hSr hrr hrS hx]
        rintro ⟨s, hs', h⟩; exact htouch x hx s hs' h
      have hnS : ¬ ∃ H ∈ S, x ∈ H := by
        rintro ⟨H, hH, h⟩
        exact hrS (hex_eq_of_mem hc.faces hrr (hSr hH) hx h ▸ hH)
      rw [hΔ, ind_flip] at hp
      simp only [hnS, hnb, ite_false, sub_zero] at hp
      exact hp

end HexSystem

end ClarFries
