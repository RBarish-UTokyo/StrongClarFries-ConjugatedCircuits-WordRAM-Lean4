module

public import ClarFries.Decide.Parity
public import ClarFries.Plane.Ray
public import NestedDissection.RandomPrime

/-!
# The Pfaffian parity test for skeletons

The perfect matchings of a skeleton correspond to the elements of `Parity.pms`
(involutions, `Skeleton.pmPerm`, `Skeleton.pmOf`), and the number of matched edges a ray
crosses is the crossing weight of the matching (`Skeleton.cr_crossCount`). With the parity
criterion `Skeleton.unenclosed_iff_parity` this gives the parity test: for an orientation with
a Kasteleyn sign, `Unenclosed` holds iff `det K_D(1) = det K_D(-1)` for every defect `D`, where
`K_D(z)` is the signed adjacency matrix with the edges crossed by the ray of `D` weighted `z`
(`Skeleton.unenclosed_iff_det`).
-/

@[expose] public section

namespace ClarFries

open Finset Equiv Kasteleyn Parity

universe u

variable {V : Type u} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Skeleton

/-! ### Perfect matchings as involutions -/

/-- The partner of a vertex in a perfect matching. -/
noncomputable def partner {N : G.Subgraph} (hN : N.IsPerfectMatching) (v : V) : V :=
  (SimpleGraph.Subgraph.isPerfectMatching_iff.1 hN v).exists.choose

theorem partner_adj {N : G.Subgraph} (hN : N.IsPerfectMatching) (v : V) :
    N.Adj v (partner hN v) :=
  (SimpleGraph.Subgraph.isPerfectMatching_iff.1 hN v).exists.choose_spec

theorem eq_partner {N : G.Subgraph} (hN : N.IsPerfectMatching) {v w : V} (h : N.Adj v w) :
    w = partner hN v :=
  (SimpleGraph.Subgraph.isPerfectMatching_iff.1 hN v).unique h (partner_adj hN v)

theorem partner_partner {N : G.Subgraph} (hN : N.IsPerfectMatching) (v : V) :
    partner hN (partner hN v) = v :=
  (eq_partner hN (partner_adj hN v).symm).symm

/-- A perfect matching as an involution. -/
noncomputable def pmPerm {N : G.Subgraph} (hN : N.IsPerfectMatching) : Perm V :=
  ⟨partner hN, partner hN, partner_partner hN, partner_partner hN⟩

theorem pmPerm_mem {N : G.Subgraph} (hN : N.IsPerfectMatching) : pmPerm hN ∈ pms G := by
  refine mem_filter.2 ⟨mem_perfectMatchingsOn.2 ⟨fun x => partner_partner hN x, fun x => ?_⟩,
    fun x => N.adj_sub (partner_adj hN x)⟩
  simp only [mem_univ, not_true_eq_false, iff_false]
  intro h
  have := partner_adj hN x
  change N.Adj x (partner hN x) at this
  rw [show partner hN x = x from h] at this
  exact G.ne_of_adj (N.adj_sub this) rfl

/-- The perfect matching of an involution of `pms G`. -/
def pmOf {μ : Perm V} (hμ : μ ∈ pms G) : G.Subgraph where
  verts := Set.univ
  Adj x y := y = μ x
  adj_sub {x y} h := by subst h; exact (mem_filter.1 hμ).2 x
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun x y h => by
    have := ((mem_perfectMatchingsOn.1 (mem_filter.1 hμ).1).1 x)
    change x = μ y; rw [h, this]⟩

theorem pmOf_isPerfectMatching {μ : Perm V} (hμ : μ ∈ pms G) : (pmOf hμ).IsPerfectMatching :=
  SimpleGraph.Subgraph.isPerfectMatching_iff.2 fun v =>
    ⟨μ v, (rfl : μ v = μ v), fun w (h : w = μ v) => h⟩

theorem pmPerm_pmOf {μ : Perm V} (hμ : μ ∈ pms G) : pmPerm (pmOf_isPerfectMatching hμ) = μ := by
  ext v
  exact (eq_partner (pmOf_isPerfectMatching hμ) (v := v) (w := μ v) rfl).symm

/-! ### Crossings -/

/-- The number of darts of `L` on the edge `{x, y}`. -/
noncomputable def crossCount (L : List G.Dart) (x y : V) : ℕ := by
  classical exact L.countP fun e => s(e.fst, e.snd) = s(x, y)

theorem crossCount_symm (L : List G.Dart) (x y : V) : crossCount L y x = crossCount L x y := by
  unfold crossCount; simp only [Sym2.eq_swap]

open Classical in
theorem card_dart_matched {N : G.Subgraph} (hN : N.IsPerfectMatching) (e : G.Dart) :
    (univ.filter fun x => x < pmPerm hN x ∧ s(e.fst, e.snd) = s(x, pmPerm hN x)).card =
      if N.Adj e.fst e.snd then 1 else 0 := by
  have hne : e.fst ≠ e.snd := G.ne_of_adj e.adj
  have hμ : ∀ x, pmPerm hN x = partner hN x := fun _ => rfl
  split_ifs with h
  · rw [card_eq_one]
    have h1 : pmPerm hN e.fst = e.snd := (eq_partner hN h).symm
    have h2 : pmPerm hN e.snd = e.fst := (eq_partner hN h.symm).symm
    rcases lt_or_gt_of_ne hne with hl | hl
    · refine ⟨e.fst, ?_⟩
      ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hx, hs⟩
        rcases Sym2.eq_iff.1 hs with ⟨a, -⟩ | ⟨a, b⟩
        · exact a.symm
        · exfalso; rw [← b, h2] at hx; exact absurd hl (not_lt.2 hx.le)
      · rintro rfl; exact ⟨by rw [h1]; exact hl, by rw [h1]⟩
    · refine ⟨e.snd, ?_⟩
      ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hx, hs⟩
        rcases Sym2.eq_iff.1 hs with ⟨a, -⟩ | ⟨-, b⟩
        · exfalso; rw [← a, h1] at hx; exact absurd hl (not_lt.2 hx.le)
        · exact b.symm
      · rintro rfl; exact ⟨by rw [h2]; exact hl, by rw [h2, Sym2.eq_swap]⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨-, hs⟩
    rcases Sym2.eq_iff.1 hs with ⟨a, b⟩ | ⟨a, b⟩
    · apply h; rw [a, b]; exact partner_adj hN x
    · apply h; rw [a, b]; exact (partner_adj hN x).symm

/-- **The crossing weight of a perfect matching is the number of its matched edges crossed.** -/
theorem cr_crossCount {N : G.Subgraph} (hN : N.IsPerfectMatching) (L : List G.Dart) :
    cr (crossCount L) (pmPerm hN) = Skeleton.crossings N L := by
  classical
  unfold cr crossCount Skeleton.crossings
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.countP_cons, sum_add_distrib, ih]
    congr 1
    simp only [decide_eq_true_eq]
    rw [← card_dart_matched hN e, card_filter, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp_all

/-- **The parity test**: for an orientation with a Kasteleyn sign, `Unenclosed` holds
iff, for every defect `D`, the determinants of the signed adjacency matrix with the edges crossed
by the ray of `D` weighted `1` and `-1` agree. -/
theorem unenclosed_iff_det (X : Skeleton G) (P : Finset G.Dart → List G.Dart)
    (hP : ∀ D ∈ X.defects, X.DualPath D (P D) X.outer) {o : V → V → ℤ}
    (ho : ∀ x y, G.Adj x y → o y x = - o x y) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hK : KSign G o ε) :
    X.Unenclosed ↔ ∀ D ∈ X.defects,
      (kmat G o (crossCount (P D)) 1).det = (kmat G o (crossCount (P D)) (-1)).det := by
  rw [X.unenclosed_iff_parity P hP]
  refine forall₂_congr fun D _ => ?_
  rw [det_eq_iff hε hK ho (crossCount_symm (P D))]
  constructor
  · intro h μ hμ ν hν
    have := h _ _ (pmOf_isPerfectMatching hμ) (pmOf_isPerfectMatching hν)
    rwa [← cr_crossCount (pmOf_isPerfectMatching hμ), ← cr_crossCount (pmOf_isPerfectMatching hν),
      pmPerm_pmOf, pmPerm_pmOf] at this
  · intro h N N' hN hN'
    have := h _ (pmPerm_mem hN) _ (pmPerm_mem hN')
    rwa [cr_crossCount, cr_crossCount] at this

/-- **The parity test modulo a random prime** (Monte Carlo, with an explicit probability
space: the primes up to `N`, uniformly). If `Unenclosed` holds the test passes modulo every prime;
if it fails, at most `2 #E + 2` of the primes up to `N` let it pass, so the error probability is
at most `(2 #E + 2) / π(N)` (and `2^N ≤ (N + 1) N^π(N)` by
`NestedDissection.RandomPrime.two_pow_le`). -/
theorem parity_test_mod (X : Skeleton G) (P : Finset G.Dart → List G.Dart)
    (hP : ∀ D ∈ X.defects, X.DualPath D (P D) X.outer) {o : V → V → ℤ}
    (ho : ∀ x y, G.Adj x y → o y x = - o x y) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hK : KSign G o ε) (N : ℕ) :
    (X.Unenclosed → ∀ p : ℕ, ∀ D ∈ X.defects, ((kmat G o (crossCount (P D)) 1).det : ZMod p) =
      (kmat G o (crossCount (P D)) (-1)).det) ∧
    (¬ X.Unenclosed → ((Nat.primesLE N).filter fun p => ∀ D ∈ X.defects,
      ((kmat G o (crossCount (P D)) 1).det : ZMod p) = (kmat G o (crossCount (P D)) (-1)).det).card
        ≤ 2 * G.edgeFinset.card + 2) := by
  classical
  have hiff := X.unenclosed_iff_det P hP ho hε hK
  refine ⟨fun hU p D hD => by rw [hiff.1 hU D hD], fun hU => ?_⟩
  rw [hiff] at hU
  push Not at hU
  obtain ⟨D, hD, hne⟩ := hU
  refine (card_le_card fun p hp => ?_).trans (NestedDissection.RandomPrime.error_le hne ?_ N)
  · rw [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2 D hD⟩
  · have h1 := natAbs_det_le (c := crossCount (P D)) hε hK ho (crossCount_symm (P D))
      (z := 1) (Or.inl rfl)
    have h2 := natAbs_det_le (c := crossCount (P D)) hε hK ho (crossCount_symm (P D))
      (z := -1) (Or.inr rfl)
    have h3 := Int.natAbs_sub_le (kmat G o (crossCount (P D)) 1).det
      (kmat G o (crossCount (P D)) (-1)).det
    have h4 : (2 : ℕ) ^ (2 * G.edgeFinset.card + 2) = 4 * 4 ^ G.edgeFinset.card := by
      rw [pow_add, pow_mul]; norm_num; ring
    have h5 := Nat.one_le_two_pow (n := 2 * G.edgeFinset.card)
    rw [h4]
    have : 0 < 4 ^ G.edgeFinset.card := by positivity
    omega

end Skeleton

end ClarFries
