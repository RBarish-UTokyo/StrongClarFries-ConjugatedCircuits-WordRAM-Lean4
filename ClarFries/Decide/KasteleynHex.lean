module

public import ClarFries.Decide.ParityTest
public import Kasteleyn.Plane.Matching
public import Kasteleyn.Plane.Orientation

/-!
# The Pfaffian parity test with a Kasteleyn orientation

A skeleton is a plane rotation system in the sense of the `Kasteleyn` library
(`Skeleton.toRot`, `Skeleton.toRot_isPlane`), so it has a Kasteleyn orientation, given by
an explicit construction (`Kasteleyn.RotationSystem.kasteleynOrientation`), and for any Kasteleyn
orientation the parity test holds without further hypotheses (`Skeleton.unenclosed_iff_det_K`):
`Unenclosed` iff, for every defect `D`, the determinants of the signed adjacency matrix with the
edges crossed by the ray of `D` weighted `1` and `-1` agree. Modulo a random prime the test errs
only when `Unenclosed` fails, and then for at most `2 #E + 2` of the primes up to `N`
(`Skeleton.parity_test_mod_K`).
-/

@[expose] public section

namespace ClarFries

open Finset Equiv Kasteleyn Parity

universe u

variable {V : Type u} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Skeleton

/-- The rotation system of a skeleton. -/
def toRot (X : Skeleton G) : RotationSystem G := ⟨X.rot, X.rot_fst, X.rot_sameCycle⟩

theorem card_face (X : Skeleton G) : Fintype.card X.toRot.Face = (faces X.rot).card := by
  classical
  let g : X.toRot.Face → Finset G.Dart :=
    Quotient.lift (faceOf X.rot) fun a b (h : (faceNext X.rot).SameCycle a b) => by
      ext x; simp only [faceOf, mem_filter, mem_univ, true_and]
      exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩
  have hg : Function.Injective g := by
    intro f f' hff
    obtain ⟨a, rfl⟩ := X.toRot.face_surjective f
    obtain ⟨b, rfl⟩ := X.toRot.face_surjective f'
    change faceOf X.rot a = faceOf X.rot b at hff
    rw [RotationSystem.face_eq_face_iff]
    have : b ∈ faceOf X.rot a := by
      rw [hff]; simp [faceOf, Equiv.Perm.SameCycle.refl]
    simp only [faceOf, mem_filter, mem_univ, true_and] at this
    exact this
  have himg : faces X.rot = univ.image g := by
    ext F; simp only [faces, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨X.toRot.face a, rfl⟩
    · rintro ⟨f, rfl⟩
      obtain ⟨a, rfl⟩ := X.toRot.face_surjective f
      exact ⟨a, rfl⟩
  rw [himg, card_image_of_injective _ hg, card_univ]

/-- **A skeleton is plane.** -/
theorem toRot_isPlane (X : Skeleton G) : X.toRot.IsPlane :=
  ⟨X.twoConnected.2.1, by rw [card_face]; exact X.euler⟩

/-- The number of darts of `L` on an edge. -/
noncomputable def edgeCrossings (L : List G.Dart) (e : Sym2 V) : ℕ := by
  classical exact L.countP fun d => s(d.fst, d.snd) = e

/-- The signed adjacency matrix of the orientation `o` with the edges crossed by `L` weighted
`z` (once per crossing). -/
noncomputable def kmatK (o : G.Dart → Bool) (L : List G.Dart) (z : ℤ) : Matrix V V ℤ :=
  signedAdj o fun e => z ^ edgeCrossings L e

omit [DecidableRel G.Adj] in
theorem prod_edgeCrossings (L : List G.Dart) (z : ℤ) (μ : Perm V) :
    ∏ x ∈ univ with x < μ x, z ^ edgeCrossings L s(x, μ x) = z ^ cr (crossCount L) μ := by
  rw [cr, ← prod_pow_eq_pow_sum]
  rfl

/-- **The parity test with a Kasteleyn orientation**. -/
theorem unenclosed_iff_det_K (X : Skeleton G) (P : Finset G.Dart → List G.Dart)
    (hP : ∀ D ∈ X.defects, X.DualPath D (P D) X.outer) {o : G.Dart → Bool}
    {f₀ : X.toRot.Face} (ho : X.toRot.IsKasteleyn o f₀) :
    X.Unenclosed ↔ ∀ D ∈ X.defects, (kmatK o (P D) 1).det = (kmatK o (P D) (-1)).det := by
  have hsq : ∀ (L : List G.Dart) (z : ℤ), (kmatK o L z).det =
      (∑ μ ∈ pms G, z ^ cr (crossCount L) μ) ^ 2 := fun L z => by
    unfold kmatK
    rw [← pf_sq (signedAdj_diag o _) (fun i j => signedAdj_antisymm ho.1 _ i j)]
    obtain ⟨ε, hε, h⟩ :=
      pf_signedAdj_eq (R := ℤ) X.toRot_isPlane ho (fun e => z ^ edgeCrossings L e)
    rw [h, mul_pow]
    simp only [prod_edgeCrossings]
    rcases hε with rfl | rfl <;> simp [pms, graphPerfectMatchings]
  rw [X.unenclosed_iff_parity P hP]
  refine forall₂_congr fun D _ => ?_
  rw [hsq, hsq, sq_sum_eq_iff]
  constructor
  · intro h μ hμ ν hν
    have := h _ _ (pmOf_isPerfectMatching hμ) (pmOf_isPerfectMatching hν)
    rwa [← cr_crossCount (pmOf_isPerfectMatching hμ), ← cr_crossCount (pmOf_isPerfectMatching hν),
      pmPerm_pmOf, pmPerm_pmOf] at this
  · intro h N N' hN hN'
    have := h _ (pmPerm_mem hN) _ (pmPerm_mem hN')
    rwa [cr_crossCount, cr_crossCount] at this

/-- **The test with the explicit Kasteleyn orientation.** -/
theorem unenclosed_iff_det_kasteleyn (X : Skeleton G) (P : Finset G.Dart → List G.Dart)
    (hP : ∀ D ∈ X.defects, X.DualPath D (P D) X.outer) (f₀ : X.toRot.Face) :
    X.Unenclosed ↔ ∀ D ∈ X.defects,
      (kmatK (X.toRot.kasteleynOrientation X.twoConnected.2.1 f₀) (P D) 1).det =
        (kmatK (X.toRot.kasteleynOrientation X.twoConnected.2.1 f₀) (P D) (-1)).det :=
  X.unenclosed_iff_det_K P hP (X.toRot.isKasteleyn_kasteleynOrientation X.twoConnected.2.1 f₀)

theorem natAbs_det_K (X : Skeleton G) {o : G.Dart → Bool} {f₀ : X.toRot.Face}
    (ho : X.toRot.IsKasteleyn o f₀) (L : List G.Dart) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    (kmatK o L z).det.natAbs ≤ 4 ^ G.edgeFinset.card := by
  unfold kmatK
  rw [← pf_sq (signedAdj_diag o _) (fun i j => signedAdj_antisymm ho.1 _ i j)]
  obtain ⟨ε, hε, h⟩ := pf_signedAdj_eq (R := ℤ) X.toRot_isPlane ho (fun e => z ^ edgeCrossings L e)
  rw [h, Int.natAbs_pow, Int.natAbs_mul]
  simp only [prod_edgeCrossings]
  have hS : (∑ μ ∈ graphPerfectMatchings G, z ^ cr (crossCount L) μ).natAbs ≤ (pms G).card := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    rw [card_eq_sum_ones]
    exact sum_le_sum fun μ _ => by rcases hz with rfl | rfl <;> simp [Int.natAbs_pow]
  have hε1 : ε.natAbs = 1 := by rcases hε with rfl | rfl <;> rfl
  have e4 : (4 : ℕ) ^ G.edgeFinset.card = (2 ^ G.edgeFinset.card) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hε1, one_mul, e4]
  exact Nat.pow_le_pow_left (hS.trans card_pms_le) 2

/-- **The parity test modulo a random prime, with a Kasteleyn orientation** (Monte Carlo; the
probability space is the primes up to `N`, uniformly). -/
theorem parity_test_mod_K (X : Skeleton G) (P : Finset G.Dart → List G.Dart)
    (hP : ∀ D ∈ X.defects, X.DualPath D (P D) X.outer) {o : G.Dart → Bool}
    {f₀ : X.toRot.Face} (ho : X.toRot.IsKasteleyn o f₀) (N : ℕ) :
    (X.Unenclosed → ∀ p : ℕ, ∀ D ∈ X.defects,
      ((kmatK o (P D) 1).det : ZMod p) = (kmatK o (P D) (-1)).det) ∧
    (¬ X.Unenclosed → ((Nat.primesLE N).filter fun p => ∀ D ∈ X.defects,
      ((kmatK o (P D) 1).det : ZMod p) = (kmatK o (P D) (-1)).det).card
        ≤ 2 * G.edgeFinset.card + 2) := by
  classical
  have hiff := X.unenclosed_iff_det_K P hP ho
  refine ⟨fun hU p D hD => by rw [hiff.1 hU D hD], fun hU => ?_⟩
  rw [hiff] at hU
  push Not at hU
  obtain ⟨D, hD, hne⟩ := hU
  refine (card_le_card fun p hp => ?_).trans (NestedDissection.RandomPrime.error_le hne ?_ N)
  · rw [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2 D hD⟩
  · have h1 := X.natAbs_det_K ho (P D) (z := 1) (Or.inl rfl)
    have h2 := X.natAbs_det_K ho (P D) (z := -1) (Or.inr rfl)
    have h3 := Int.natAbs_sub_le (kmatK o (P D) 1).det (kmatK o (P D) (-1)).det
    have h4 : (2 : ℕ) ^ (2 * G.edgeFinset.card + 2) = 4 * 4 ^ G.edgeFinset.card := by
      rw [pow_add, pow_mul]; norm_num; ring
    rw [h4]
    have : 0 < 4 ^ G.edgeFinset.card := by positivity
    omega

end Skeleton

end ClarFries
