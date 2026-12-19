module

public import ClarFries.Decide.Runs
public import ClarFries.Decide.PfaffianRun
public import ClarFries.Decide.Primality
public import NestedDissection.RandomPrime

/-!
# The Pfaffian test modulo the first `2|E| + 3` primes

The Pfaffian test (`Spec.PfaffianTest`, proved as `PfaffianRun.pfaffian_test`) compares, for a prime
`p` and each defect, two determinants modulo `p`. It is one-sided: under the hypothesis they agree
for every prime; otherwise they agree, for all defects at once, for at most `2|E| + 2` primes.
Running the comparison for the first `2|E| + 3` primes therefore decides the hypothesis exactly:
some prime among them separates the two determinants whenever they differ. The primes are found on
the machine by trial division (`Primality.isPrime`), and the `(k + 1)`-th prime is at most
`16 (k + 1)²` (`nth_prime_le`, from Chebyshev's bound `2 ^ N ≤ (N + 1) N ^ π(N)` of
`NestedDissection.RandomPrime.two_pow_le`).

* `nth_prime_le`: `Nat.nth Nat.Prime k ≤ 16 (k + 1)²`;
* **`Spec.DeterministicPfaffianTest`**: the statement; **`deterministic_pfaffian_test`**: its proof.

With `n` vertices, `|E| ≤ 3n/2` edges and `d` defects, the runs stated below take at most
`(16 (2|E| + 3)² + 1)(32 (2|E| + 3) + 16)` steps of primality tests (`O(n³)`), `225 n + 99` for
the orientation, `189 n + 86` per defect for the rays, and per prime and defect two chains of
`signs`, `build`, `detMod` (`O(n³ + n log p)` each, with `p ≤ 16 (2|E| + 3)²`): in all
`O((d + 1) n⁴)` steps.
-/

@[expose] public section

namespace ClarFries

open WordRAM

/-- **The `(k + 1)`-th prime is at most `16 (k + 1)²`.** From `2 ^ N ≤ (N + 1) N ^ π(N)` with
`N = 16 (k + 1)²`: if `π(N) ≤ k` then `2 ^ N ≤ (N + 1) N ^ k < 2 ^ N`. -/
theorem nth_prime_le (k : ℕ) : Nat.nth Nat.Prime k ≤ 16 * (k + 1) ^ 2 := by
  set m := k + 1 with hm
  set N := 16 * m ^ 2 with hN
  have hm1 : 1 ≤ m := by omega
  have hN1 : 1 ≤ N := by rw [hN]; nlinarith
  -- `m² ≤ 4 ^ m`, hence `N ≤ 2 ^ (2 m + 4)`
  have h2m : m < 2 ^ m := Nat.lt_two_pow_self
  have hNle : N ≤ 2 ^ (2 * m + 4) := by
    have : m ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left h2m.le 2
    calc N = 16 * m ^ 2 := rfl
      _ ≤ 2 ^ 4 * (2 ^ m) ^ 2 := by norm_num; exact this
      _ = 2 ^ (2 * m + 4) := by rw [← pow_mul, ← pow_add]; ring_nf
  -- `(N + 1) N ^ k < 2 ^ N`
  have hkey : (N + 1) * N ^ k < 2 ^ N := by
    calc (N + 1) * N ^ k ≤ 2 * N * N ^ k := by
          apply Nat.mul_le_mul_right; omega
      _ = 2 * N ^ m := by rw [hm, pow_succ]; ring
      _ ≤ 2 * (2 ^ (2 * m + 4)) ^ m := by
          apply Nat.mul_le_mul_left; exact Nat.pow_le_pow_left hNle m
      _ = 2 ^ ((2 * m + 4) * m + 1) := by rw [← pow_mul, pow_succ]; ring
      _ < 2 ^ N := by
          apply Nat.pow_lt_pow_right (by norm_num)
          rw [hN]; nlinarith
  -- so `π(N) ≥ k + 1`
  have hπ : k < Nat.primeCounting N := by
    by_contra h
    replace h := Nat.le_of_not_lt h
    have h2 := NestedDissection.RandomPrime.two_pow_le N
    have : (N + 1) * N ^ Nat.primeCounting N ≤ (N + 1) * N ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 h)
    omega
  have := Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := N + 1) (k := k)
    (by rw [← Nat.primeCounting', ← Nat.primeCounting_eq_primeCounting'_succ]; exact hπ)
  omega

/-- **The Pfaffian test modulo the first `2|E| + 3` primes** (`Spec.DeterministicPfaffianTest`). -/
theorem deterministic_pfaffian_test : Spec.DeterministicPfaffianTest := by
  obtain ⟨orient, ray, signs, build, detMod, hw, h⟩ := PfaffianRun.pfaffian_test
  refine ⟨orient, ray, signs, build, detMod, Primality.isPrime,
    ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2,
      Machine.Stmt.isWord_compile_halt (by kernel_rfl)⟩,
    fun q W hW => Primality.isPrime_runsWithin q hW, ?_⟩
  intro V _ _ G _ X eF eD eV
  obtain ⟨a, r, val, h1, h2, h3, hfc, hnfc⟩ := h V G X eF eD eV
  set K := 2 * G.edgeFinset.card + 2 with hK
  have hnth : ∀ i ≤ K, Nat.nth Nat.Prime i ≤ 16 * (2 * G.edgeFinset.card + 3) ^ 2 := by
    intro i hi
    have hmono : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime K :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime hi
    have := nth_prime_le K
    rw [show K + 1 = 2 * G.edgeFinset.card + 3 by omega] at this
    omega
  refine ⟨a, r, val, h1, h2, h3, hnth, fun hc i _ D hD => hfc hc _ (Nat.prime_nth_prime i) D hD,
    fun hall => ?_⟩
  by_contra hnc
  set N := 16 * (2 * G.edgeFinset.card + 3) ^ 2
  have hbound := hnfc hnc N
  have hsub : (Finset.range (K + 1)).image (Nat.nth Nat.Prime) ⊆
      (Nat.primesLE N).filter fun p => ∀ D ∈ X.defects, val p D 1 = val p D (-1) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    have hiK : i ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact Finset.mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨hnth i hiK, Nat.prime_nth_prime i⟩,
      hall i hiK⟩
  have hcard : ((Finset.range (K + 1)).image (Nat.nth Nat.Prime)).card = K + 1 := by
    rw [Finset.card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime),
      Finset.card_range]
  have := Finset.card_le_card hsub
  omega

/-- **A skeleton has at most `3n/2` edges**: every vertex has degree at most three. -/
theorem Spec.Skeleton.two_mul_card_edges_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (X : Spec.Skeleton G) :
    2 * G.edgeFinset.card ≤ 3 * Fintype.card V := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc ∑ v, G.degree v ≤ ∑ _v : V, 3 :=
        Finset.sum_le_sum fun v _ => by rcases X.degree_two_or_three v with h | h <;> omega
    _ = 3 * Fintype.card V := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- **The total number of steps of the test is `O((d + 1) n⁴)`.** With `n` vertices, `|E| ≤ 3n/2`
edges, `d` defects and `N = 16 (2|E| + 3)²` (a bound on the first `2|E| + 3` primes), the sum of the
step bounds of `Spec.DeterministicPfaffianTest` is at most the left-hand side below: primality tests
of `q = 0, …, N` (each `8 ⌊√q⌋ + 16 ≤ 8 N + 16`), the orientation, `d` rays, and for each of the
`2|E| + 3` primes and each defect two chains `signs`, `build`, `detMod` (with `log₂ p ≤ p ≤ N`). It
is at most `200000 (d + 1)(n + 1)⁴`. -/
theorem deterministic_steps_le (n E d : ℕ) (hE : 2 * E ≤ 3 * n) :
    (16 * (2 * E + 3) ^ 2 + 1) * (8 * (16 * (2 * E + 3) ^ 2) + 16) + (225 * n + 99) +
        d * (189 * n + 86) +
      (2 * E + 3) * (d * (2 * ((84 * n + 18) + (9 * (n * n) + 66 * n + 21) +
        (11 * n ^ 3 + 37 * n ^ 2 + 12 * n * (16 * (2 * E + 3) ^ 2) + 62 * n + 17)))) ≤
      200000 * (d + 1) * (n + 1) ^ 4 := by
  set m := n + 1 with hm
  set N := 16 * (2 * E + 3) ^ 2 with hN
  have h1 : 1 ≤ m := by omega
  have hnm : n ≤ m := by omega
  have hK : 2 * E + 3 ≤ 3 * m := by omega
  have hNm : N ≤ 144 * m ^ 2 := by
    have : (2 * E + 3) ^ 2 ≤ (3 * m) ^ 2 := Nat.pow_le_pow_left hK 2
    rw [hN]; nlinarith
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have hm3 : m ^ 2 ≤ m ^ 3 := by nlinarith
  have hm4 : m ^ 3 ≤ m ^ 4 := by nlinarith
  have t1 : (N + 1) * (8 * N + 16) ≤ 169360 * m ^ 4 := by
    have a : N + 1 ≤ 145 * m ^ 2 := by nlinarith
    have b : 8 * N + 16 ≤ 1168 * m ^ 2 := by nlinarith
    calc (N + 1) * (8 * N + 16) ≤ (145 * m ^ 2) * (1168 * m ^ 2) := Nat.mul_le_mul a b
      _ = 169360 * m ^ 4 := by ring
  have t2 : 225 * n + 99 ≤ 324 * m ^ 4 := by nlinarith
  have t3 : d * (189 * n + 86) ≤ d * (275 * m ^ 4) := Nat.mul_le_mul_left _ (by nlinarith)
  have chain : (84 * n + 18) + (9 * (n * n) + 66 * n + 21) +
      (11 * n ^ 3 + 37 * n ^ 2 + 12 * n * N + 62 * n + 17) ≤ 2053 * m ^ 3 := by
    have e1 : n * n ≤ m ^ 2 := by nlinarith
    have e2 : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm 2
    have e3 : n ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hnm 3
    have e4 : n * N ≤ m * (144 * m ^ 2) := Nat.mul_le_mul hnm hNm
    nlinarith
  have t4 : (2 * E + 3) * (d * (2 * ((84 * n + 18) + (9 * (n * n) + 66 * n + 21) +
      (11 * n ^ 3 + 37 * n ^ 2 + 12 * n * N + 62 * n + 17)))) ≤ (3 * m) * (d * (2 *
          (2053 * m ^ 3))) :=
    Nat.mul_le_mul hK (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ chain))
  have t4' : (3 * m) * (d * (2 * (2053 * m ^ 3))) = d * (12318 * m ^ 4) := by ring
  have hd : d * (275 * m ^ 4) + d * (12318 * m ^ 4) + (169360 + 324) * m ^ 4 ≤
      200000 * (d + 1) * m ^ 4 := by nlinarith
  omega

end ClarFries
