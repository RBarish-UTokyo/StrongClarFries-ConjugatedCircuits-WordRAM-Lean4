module

public import Kasteleyn.Pfaffian.Lemmas
public import Kasteleyn.Pfaffian.Det
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The parity test by two determinants (algebra)

Let `K z` be a signed adjacency matrix in which the entries of some edges ("crossing" edges) are
multiplied by `z`. If all perfect matchings contribute the same sign to the Pfaffian (a
Kasteleyn sign, `KSign`), then `pf (K z) = ε Σ_μ z ^ cr μ`, and so `det (K 1) = det (K (-1))`
iff all perfect matchings have crossing numbers of one parity (`Parity.det_eq_iff`): with `E`
and `O` the numbers of perfect matchings of even and odd crossing number, `det (K 1) = (E + O)²`
and `det (K (-1)) = (E - O)²`.
-/

@[expose] public section

namespace ClarFries

namespace Parity

open Finset Kasteleyn Equiv

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The perfect matchings of a graph, as involutions. -/
def pms (G : SimpleGraph ι) [DecidableRel G.Adj] : Finset (Perm ι) :=
  (perfectMatchingsOn (univ : Finset ι)).filter fun μ => ∀ x, G.Adj x (μ x)

/-- The crossing weight of a matching: the number of its crossing edges. -/
def cr (c : ι → ι → ℕ) (μ : Perm ι) : ℕ := ∑ x ∈ univ with x < μ x, c x (μ x)

/-- The weighted signed adjacency matrix: `o x y · z ^ c x y` on edges. -/
def kmat (G : SimpleGraph ι) [DecidableRel G.Adj] (o : ι → ι → ℤ) (c : ι → ι → ℕ) (z : ℤ) :
    Matrix ι ι ℤ := fun x y => if G.Adj x y then o x y * z ^ c x y else 0

/-- **Kasteleyn sign**: every perfect matching contributes the same sign `ε`. -/
def KSign (G : SimpleGraph ι) [DecidableRel G.Adj] (o : ι → ι → ℤ) (ε : ℤ) : Prop :=
  ∀ μ ∈ pms G, (-1) ^ crossingNumber univ μ * ∏ x ∈ univ with x < μ x, o x (μ x) = ε

variable {G : SimpleGraph ι} [DecidableRel G.Adj] {o : ι → ι → ℤ} {c : ι → ι → ℕ}

theorem matchingWeight_kmat (z : ℤ) (μ : Perm ι) (hμ : ∀ x, G.Adj x (μ x)) :
    matchingWeight (kmat G o c z) univ μ =
      (∏ x ∈ univ with x < μ x, o x (μ x)) * z ^ cr c μ := by
  unfold matchingWeight kmat cr
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun x _ => by simp [hμ x]

/-- **The Pfaffian counts the matchings by their crossing weight.** -/
theorem pf_kmat {ε : ℤ} (hK : KSign G o ε) (z : ℤ) :
    pf (kmat G o c z) = ε * ∑ μ ∈ pms G, z ^ cr c μ := by
  rw [pf_eq_sum_of_adj G _ fun x y h => by simp [kmat, h], mul_sum]
  refine sum_congr rfl fun μ hμ => ?_
  rw [matchingWeight_kmat z μ (mem_filter.1 hμ).2, ← mul_assoc, ← hK μ hμ]

theorem kmat_diag (z : ℤ) (x : ι) : kmat G o c z x x = 0 := by simp [kmat]

theorem kmat_skew (ho : ∀ x y, G.Adj x y → o y x = - o x y) (hc : ∀ x y, c y x = c x y) (z : ℤ)
    (x y : ι) : kmat G o c z y x = - kmat G o c z x y := by
  unfold kmat
  by_cases h : G.Adj x y
  · simp [h, h.symm, ho x y h, hc x y]
  · have h' : ¬ G.Adj y x := fun h' => h h'.symm
    simp [h, h']

/-- Signed counts by parity: `(Σ 1)² = (Σ (-1)^f)²` iff `f` has one parity on `S`. -/
theorem sq_sum_eq_iff {α : Type*} (S : Finset α) (f : α → ℕ) :
    (∑ μ ∈ S, (1 : ℤ) ^ f μ) ^ 2 = (∑ μ ∈ S, (-1 : ℤ) ^ f μ) ^ 2 ↔
      ∀ μ ∈ S, ∀ ν ∈ S, f μ % 2 = f ν % 2 := by
  classical
  set E := (S.filter fun μ => f μ % 2 = 0).card
  set O := (S.filter fun μ => f μ % 2 = 1).card
  have h1 : ∑ μ ∈ S, (1 : ℤ) ^ f μ = E + O := by
    simp only [one_pow, sum_const, nsmul_eq_mul, mul_one]
    rw [← Nat.cast_add, ← card_union_of_disjoint]
    · congr 2; ext μ; simp only [mem_union, mem_filter]
      constructor
      · intro h; rcases Nat.mod_two_eq_zero_or_one (f μ) with e | e
        · exact Or.inl ⟨h, e⟩
        · exact Or.inr ⟨h, e⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · exact disjoint_filter.2 fun μ _ h1 h2 => by omega
  have h2 : ∑ μ ∈ S, (-1 : ℤ) ^ f μ = E - O := by
    rw [← sum_filter_add_sum_filter_not S fun μ => f μ % 2 = 0]
    have a : ∑ μ ∈ S.filter (fun μ => f μ % 2 = 0), (-1 : ℤ) ^ f μ = E := by
      rw [sum_congr rfl fun μ hμ => by
        rw [(Nat.even_iff.2 (mem_filter.1 hμ).2).neg_one_pow]]; simp [E]
    have b : ∑ μ ∈ S.filter (fun μ => ¬ f μ % 2 = 0), (-1 : ℤ) ^ f μ = -O := by
      rw [sum_congr rfl fun μ hμ => by
        rw [(Nat.odd_iff.2 (by have := (mem_filter.1 hμ).2; omega)).neg_one_pow]]
      simp only [sum_const, smul_neg, nsmul_eq_mul, mul_one, O]
      congr 3; ext μ; simp only [mem_filter]; exact and_congr_right fun _ => by omega
    rw [a, b]; ring
  rw [h1, h2]
  constructor
  · intro h μ hμ ν hν
    have hEO : (E : ℤ) * O = 0 := by
      have : 4 * ((E : ℤ) * O) = 0 := by linear_combination h
      omega
    rcases mul_eq_zero.1 hEO with h0 | h0
    · have hE : E = 0 := by exact_mod_cast h0
      have hμ' : f μ % 2 = 1 := by
        by_contra h'
        have : μ ∈ S.filter fun μ => f μ % 2 = 0 := mem_filter.2 ⟨hμ, by omega⟩
        rw [card_eq_zero.1 hE] at this; simp at this
      have hν' : f ν % 2 = 1 := by
        by_contra h'
        have : ν ∈ S.filter fun μ => f μ % 2 = 0 := mem_filter.2 ⟨hν, by omega⟩
        rw [card_eq_zero.1 hE] at this; simp at this
      omega
    · have hO : O = 0 := by exact_mod_cast h0
      have hμ' : f μ % 2 = 0 := by
        by_contra h'
        have : μ ∈ S.filter fun μ => f μ % 2 = 1 := mem_filter.2 ⟨hμ, by omega⟩
        rw [card_eq_zero.1 hO] at this; simp at this
      have hν' : f ν % 2 = 0 := by
        by_contra h'
        have : ν ∈ S.filter fun μ => f μ % 2 = 1 := mem_filter.2 ⟨hν, by omega⟩
        rw [card_eq_zero.1 hO] at this; simp at this
      omega
  · intro h
    have hEO : E = 0 ∨ O = 0 := by
      by_contra hne
      push Not at hne
      obtain ⟨μ, hμ⟩ := card_pos.1 (Nat.pos_of_ne_zero hne.1)
      obtain ⟨ν, hν⟩ := card_pos.1 (Nat.pos_of_ne_zero hne.2)
      have := h μ (mem_filter.1 hμ).1 ν (mem_filter.1 hν).1
      have := (mem_filter.1 hμ).2; have := (mem_filter.1 hν).2; omega
    rcases hEO with h0 | h0 <;> rw [h0] <;> push_cast <;> ring

/-- **The parity test.** With a Kasteleyn sign, `det (K 1) = det (K (-1))` iff all perfect
matchings have crossing weights of one parity. -/
theorem det_eq_iff {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hK : KSign G o ε)
    (ho : ∀ x y, G.Adj x y → o y x = - o x y) (hc : ∀ x y, c y x = c x y) :
    (kmat G o c 1).det = (kmat G o c (-1)).det ↔
      ∀ μ ∈ pms G, ∀ ν ∈ pms G, cr c μ % 2 = cr c ν % 2 := by
  have hsq : ∀ z, (kmat G o c z).det = (∑ μ ∈ pms G, z ^ cr c μ) ^ 2 := fun z => by
    rw [← pf_sq (kmat_diag z) (kmat_skew ho hc z), pf_kmat hK, mul_pow]
    rcases hε with rfl | rfl <;> simp
  rw [hsq, hsq]
  exact sq_sum_eq_iff (pms G) (cr c)

/-- There are at most `2 ^ #E` perfect matchings. -/
theorem card_pms_le : (pms G).card ≤ 2 ^ G.edgeFinset.card := by
  classical
  let f : Perm ι → Finset (Sym2 ι) := fun μ => (univ.filter fun x => x < μ x).image fun x => s(x, μ x)
  have hf : ∀ μ ∈ pms G, f μ ∈ G.edgeFinset.powerset := fun μ hμ => by
    rw [mem_powerset]
    intro e he
    obtain ⟨x, -, rfl⟩ := mem_image.1 he
    rw [SimpleGraph.mem_edgeFinset]; exact (mem_filter.1 hμ).2 x
  have hinv : ∀ μ ∈ pms G, ∀ x, μ (μ x) = x := fun μ hμ =>
    (mem_perfectMatchingsOn.1 (mem_filter.1 hμ).1).1
  have hfix : ∀ μ ∈ pms G, ∀ x, μ x ≠ x := fun μ hμ x h =>
    ((mem_perfectMatchingsOn.1 (mem_filter.1 hμ).1).2 x).1 h (mem_univ x)
  have hmem : ∀ μ ∈ pms G, ∀ x, s(x, μ x) ∈ f μ := fun μ hμ x => by
    rcases lt_or_gt_of_ne (hfix μ hμ x).symm with h | h
    · exact mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩
    · exact mem_image.2 ⟨μ x, mem_filter.2 ⟨mem_univ _, by rw [hinv μ hμ]; exact h⟩, by
        rw [hinv μ hμ, Sym2.eq_swap]⟩
  have hinj : Set.InjOn f (pms G) := by
    intro μ hμ ν hν h
    ext x
    have := hmem μ hμ x
    rw [show f μ = f ν from h] at this
    obtain ⟨y, -, hy⟩ := mem_image.1 this
    rcases Sym2.eq_iff.1 hy with ⟨a, b⟩ | ⟨a, b⟩
    · subst a; exact b.symm
    · have e : ν x = y := by rw [← b, hinv ν hν]
      rw [e, a]
  calc (pms G).card ≤ (G.edgeFinset.powerset).card := card_le_card_of_injOn f hf hinj
    _ = 2 ^ G.edgeFinset.card := card_powerset _

/-- The determinants are squares of signed counts, at most `4 ^ #E`. -/
theorem natAbs_det_le {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hK : KSign G o ε)
    (ho : ∀ x y, G.Adj x y → o y x = - o x y) (hc : ∀ x y, c y x = c x y) {z : ℤ}
    (hz : z = 1 ∨ z = -1) : (kmat G o c z).det.natAbs ≤ 4 ^ G.edgeFinset.card := by
  rw [← pf_sq (kmat_diag z) (kmat_skew ho hc z), pf_kmat hK, Int.natAbs_pow, Int.natAbs_mul]
  have hS : (∑ μ ∈ pms G, z ^ cr c μ).natAbs ≤ (pms G).card := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    rw [card_eq_sum_ones]
    exact sum_le_sum fun μ _ => by rcases hz with rfl | rfl <;> simp [Int.natAbs_pow]
  have hε1 : ε.natAbs = 1 := by rcases hε with rfl | rfl <;> rfl
  have e4 : (4 : ℕ) ^ G.edgeFinset.card = (2 ^ G.edgeFinset.card) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hε1, one_mul, e4]
  exact Nat.pow_le_pow_left (hS.trans card_pms_le) 2

end Parity

end ClarFries
