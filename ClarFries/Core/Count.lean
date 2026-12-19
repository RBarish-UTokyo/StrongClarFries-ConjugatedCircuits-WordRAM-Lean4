module

public import ClarFries.Core.Steps

/-!
# The weight count of the configuration lemma

`atomsOf S` is the set of atoms of the hexagons of `S`; `T' = newHexes N S ∪ S.image π`. A hexagon
`t ∈ T'` gets, at each of its atoms on `S`, weight 2 if no other hexagon of `T'` passes there and
weight 1 otherwise. Each atom of `S` receives total weight at most 2 (`sum_weight_at_le`), and,
once Steps 1–4 hold, each hexagon of `T'` receives at least 6 (`six_le_weight`). Hence
`6 (|T| + |S|) ≤ 12 |S|`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace HexSystem

variable {P : HexSystem G}

/-- The atoms of the hexagons of `S`. -/
def atomsOf (S : Finset (Finset G.Dart)) : Finset V := S.biUnion atoms

theorem mem_atomsOf {S : Finset (Finset G.Dart)} {v : V} : v ∈ atomsOf S ↔ ∃ r ∈ S, v ∈ atoms r := by
  simp [atomsOf]

variable (hc : P.CoreHyp)
include hc

theorem card_atoms {H : Finset G.Dart} (hH : H ∈ P.hexes) : (atoms H).card = 6 :=
  (P.hexagon H hH).2

theorem card_atomsOf {S : Finset (Finset G.Dart)} (hS : S ⊆ P.hexes) (hdisj : PairwiseDisjoint S) :
    (atomsOf S).card = 6 * S.card := by
  rw [atomsOf, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun H hH => card_atoms hc (hS hH)), Finset.sum_const, smul_eq_mul,
      mul_comm]
  · intro H hH H' hH' hne
    exact hdisj H hH H' hH' hne

/-- Two distinct hexagons cannot share two consecutive bonds. -/
theorem no_two_consecutive {t r : Finset G.Dart} (ht : t ∈ P.hexes) (hr : r ∈ P.hexes)
    (hne : t ≠ r) {x : G.Dart} (hx : x ∈ t) (hxr : x.symm ∈ r) (hnr : (P.next x).symm ∈ r) :
    False := by
  -- in `r`, the dart after `(next x).symm` is `x.symm`
  have h1 := next_mem hc.faces hr hnr
  have e : P.next (P.next x).symm = x.symm :=
    eq_of_fst_eq hr h1 hxr (by rw [P.next_fst]; simp [P.next_fst])
  have hnx : P.next x ∈ t := next_mem hc.faces ht hx
  have e1 : P.next x = P.rot x.symm := rfl
  rw [next_eq, SimpleGraph.Dart.symm_symm, e1] at e
  rcases hc.sectors r hr t ht hne.symm x.symm hxr (P.rot x.symm) (e1 ▸ hnx) (P.rot_fst _).symm
    with ⟨-, h⟩ | ⟨-, h⟩
  · exact h e.symm
  · exact h rfl

variable {N : G.Subgraph} (hN : N.IsPerfectMatching) {S : Finset (Finset G.Dart)}
  {π : Finset G.Dart → Finset G.Dart} (h : P.IsPairing N S π)
include hN h

theorem image_mem {p : Finset G.Dart} (hp : p ∈ S.image π) :
    p ∈ P.hexes ∧ p ∉ S ∧ P.IsAlternating N p := by
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hp
  exact ⟨h.mem s hs, h.not_mem hc hs, h.palt s hs⟩

/-- A bond shared by a new hexagon and a paired hexagon has both ends on `S` or neither. -/
theorem mixed_ends {t p : Finset G.Dart} (ht : t ∈ P.newHexes N S) (hp : p ∈ S.image π)
    {y : G.Dart} (hy : y ∈ t) (hyp : y.symm ∈ p) :
    (y.fst ∈ atomsOf S ↔ y.snd ∈ atomsOf S) := by
  obtain ⟨hpr, hpS, hpalt⟩ := image_mem hc hN h hp
  have htr := (mem_newHexes.1 ht).1
  have htS := new_not_mem hc hN h.subset h.alt ht
  by_cases hd : Dbl N y
  · have n1 := mixed_double hc hN h.subset h.alt ht hpr hpS hy hyp hd
    have n2 : ∀ r ∈ S, y.snd ∉ atoms r := by
      intro r hr hv
      obtain ⟨z, hz, hzv⟩ := mem_atoms.1 hv
      rcases alt_contains hc hN (h.subset hr) (h.alt r hr) hz (show y.symm.fst = z.fst from hzv.symm)
          ((dbl_symm N y).2 hd) with e | e
      · exact hpS (hex_eq_of_mem hc.faces (h.subset hr) hpr (e ▸ hz) hyp ▸ hr)
      · rw [SimpleGraph.Dart.symm_symm] at e
        exact htS (hex_eq_of_mem hc.faces (h.subset hr) htr e hy ▸ hr)
    constructor
    · intro hv; obtain ⟨r, hr, hv⟩ := mem_atomsOf.1 hv; exact absurd hv (n1 r hr)
    · intro hv; obtain ⟨r, hr, hv⟩ := mem_atomsOf.1 hv; exact absurd hv (n2 r hr)
  · obtain ⟨r, hr, h1, -⟩ := mixed_single hc hN h.subset h.alt h.disj ht hpr hpS hpalt hy hyp hd
    obtain ⟨r', hr', h2, -⟩ :=
      mixed_single' hc hN h.subset h.alt h.disj ht hpr hpS hpalt hy hyp hd
    have a1 : y.fst ∈ atomsOf S :=
      mem_atomsOf.2 ⟨r, hr, mem_atoms.2 ⟨_, h1, prev_symm_fst y⟩⟩
    have a2 : y.snd ∈ atomsOf S :=
      mem_atomsOf.2 ⟨r', hr', by
        have := atoms_snd_mem hc (h.subset hr') h2
        rwa [SimpleGraph.Dart.symm_toProd, Prod.snd_swap, P.next_fst] at this⟩
    exact ⟨fun _ => a2, fun _ => a1⟩

/-- A bond shared by two distinct hexagons of `T'` with one end on `S` has both ends on `S`. -/
theorem shared_ends {t q : Finset G.Dart} (ht : t ∈ P.newHexes N S ∪ S.image π)
    (hq : q ∈ P.newHexes N S ∪ S.image π) (hne : t ≠ q) {y : G.Dart} (hy : y ∈ t)
    (hyq : y.symm ∈ q) (hv : y.fst ∈ atomsOf S ∨ y.snd ∈ atomsOf S) :
    y.fst ∈ atomsOf S ∧ y.snd ∈ atomsOf S := by
  have hM' := flip_isPerfectMatching hc hN h.subset h.disj h.alt
  rcases mem_union.1 ht with ht | ht <;> rcases mem_union.1 hq with hq | hq
  · -- two new hexagons and the hexagon of `S` at an end: three alternating hexagons in `M'`
    exfalso
    have htr := (mem_newHexes.1 ht).1
    have hqr := (mem_newHexes.1 hq).1
    obtain ⟨w, hw, hwS⟩ : ∃ w, (w = y.fst ∨ w = y.snd) ∧ w ∈ atomsOf S := by
      rcases hv with hv | hv
      · exact ⟨_, Or.inl rfl, hv⟩
      · exact ⟨_, Or.inr rfl, hv⟩
    obtain ⟨r, hr, hwr⟩ := mem_atomsOf.1 hwS
    obtain ⟨x₃, hx₃, hx₃w⟩ := mem_atoms.1 hwr
    -- darts of `t` and `q` at `w`
    obtain ⟨x₁, hx₁, hx₁w⟩ : ∃ x ∈ t, x.fst = w := by
      rcases hw with rfl | rfl
      · exact ⟨y, hy, rfl⟩
      · exact ⟨P.next y, next_mem hc.faces htr hy, P.next_fst y⟩
    obtain ⟨x₂, hx₂, hx₂w⟩ : ∃ x ∈ q, x.fst = w := by
      rcases hw with rfl | rfl
      · exact ⟨P.next y.symm, next_mem hc.faces hqr hyq, by rw [P.next_fst]; rfl⟩
      · exact ⟨y.symm, hyq, rfl⟩
    have htS := new_not_mem hc hN h.subset h.alt ht
    have hqS := new_not_mem hc hN h.subset h.alt hq
    exact no_three_alt hc hM' htr hqr (h.subset hr) (mem_newHexes.1 ht).2.1
      (mem_newHexes.1 hq).2.1 (flip_alt_of_mem hc (h.subset hr) hr (h.alt r hr)) hne
      (fun e => htS (e ▸ hr)) (fun e => hqS (e ▸ hr)) hx₁ hx₂ hx₃ (hx₂w.trans hx₁w.symm)
      (hx₃w.trans hx₁w.symm)
  · have := mixed_ends hc hN h ht hq hy hyq
    tauto
  · have := mixed_ends hc hN h hq ht hyq (by rw [SimpleGraph.Dart.symm_symm]; exact hy)
    simp only [SimpleGraph.Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap] at this
    tauto
  · -- two paired hexagons meet: impossible
    exfalso
    have hqr := (image_mem hc hN h hq).1
    have := touch_meet hc hqr hy hyq
    exact Finset.disjoint_left.1 (h.pdisj t ht q hq hne) (mem_inter.1 this).1
      (mem_inter.1 this).2

omit hN h in
/-- Alternation along a hexagon, by position, from any base dart. -/
theorem dbl_pow_par {K : G.Subgraph} {H : Finset G.Dart} (hH : H ∈ P.hexes)
    (ha : P.IsAlternating K H) {b : G.Dart} (hb : b ∈ H) (i : ℕ) :
    (faceNext P.rot ^ i) b ∈ H ∧ (Dbl K ((faceNext P.rot ^ i) b) ↔ (Dbl K b ↔ i % 2 = 0)) := by
  induction i with
  | zero => simpa using hb
  | succ i ih =>
    obtain ⟨hm, hd⟩ := ih
    rw [pow_succ', Equiv.Perm.mul_apply]
    refine ⟨next_mem hc.faces hH hm, ?_⟩
    show Dbl K (P.next ((faceNext P.rot ^ i) b)) ↔ _
    have e : Dbl K (P.next ((faceNext P.rot ^ i) b)) ↔ ¬ Dbl K ((faceNext P.rot ^ i) b) := by
      have := ha _ hm
      constructor
      · intro h1 h2; exact (this.1 h2) h1
      · intro h1; by_contra h2; exact h1 (this.2 h2)
    rw [e, hd]
    have : i % 2 = 0 ∨ i % 2 = 1 := Nat.mod_two_eq_zero_or_one i
    rcases this with h0 | h0 <;> simp [h0, Nat.add_mod]

open Classical in
/-- The weight of the atom `v` of the hexagon `t`: 1 if another hexagon of `T'` passes through `v`,
2 otherwise. -/
noncomputable def weight (T' : Finset (Finset G.Dart)) (t : Finset G.Dart) (v : V) : ℕ :=
  if ∃ q ∈ T', q ≠ t ∧ v ∈ atoms q then 1 else 2

omit hc hN h in
theorem weight_pos (T' : Finset (Finset G.Dart)) (t : Finset G.Dart) (v : V) :
    1 ≤ weight T' t v := by
  unfold weight; split_ifs <;> norm_num

/-- Each atom of `S` receives total weight at most 2. -/
theorem sum_weight_at_le {v : V} (hv : v ∈ atomsOf S) :
    ∑ t ∈ (P.newHexes N S ∪ S.image π).filter (fun t => v ∈ atoms t),
      weight (P.newHexes N S ∪ S.image π) t v ≤ 2 := by
  classical
  set T' := P.newHexes N S ∪ S.image π
  set R := T'.filter fun t => v ∈ atoms t
  have hM' := flip_isPerfectMatching hc hN h.subset h.disj h.alt
  obtain ⟨r, hr, hvr⟩ := mem_atomsOf.1 hv
  obtain ⟨x₃, hx₃, hx₃v⟩ := mem_atoms.1 hvr
  have hRT : (R.filter fun t => t ∈ P.newHexes N S).card ≤ 1 := by
    refine Finset.card_le_one.2 fun t₁ h₁ t₂ h₂ => ?_
    simp only [R, mem_filter] at h₁ h₂
    by_contra hne
    obtain ⟨x₁, hx₁, hx₁v⟩ := mem_atoms.1 h₁.1.2
    obtain ⟨x₂, hx₂, hx₂v⟩ := mem_atoms.1 h₂.1.2
    have hS₁ := new_not_mem hc hN h.subset h.alt h₁.2
    have hS₂ := new_not_mem hc hN h.subset h.alt h₂.2
    exact no_three_alt hc hM' (mem_newHexes.1 h₁.2).1 (mem_newHexes.1 h₂.2).1 (h.subset hr)
      (mem_newHexes.1 h₁.2).2.1 (mem_newHexes.1 h₂.2).2.1
      (flip_alt_of_mem hc (h.subset hr) hr (h.alt r hr)) hne (fun e => hS₁ (e ▸ hr))
      (fun e => hS₂ (e ▸ hr)) hx₁ hx₂ hx₃ (hx₂v.trans hx₁v.symm) (hx₃v.trans hx₁v.symm)
  have hRP : (R.filter fun t => t ∉ P.newHexes N S).card ≤ 1 := by
    refine Finset.card_le_one.2 fun t₁ h₁ t₂ h₂ => ?_
    simp only [R, T', mem_filter, mem_union] at h₁ h₂
    have i₁ : t₁ ∈ S.image π := h₁.1.1.resolve_left h₁.2
    have i₂ : t₂ ∈ S.image π := h₂.1.1.resolve_left h₂.2
    by_contra hne
    exact Finset.disjoint_left.1 (h.pdisj t₁ i₁ t₂ i₂ hne) h₁.1.2 h₂.1.2
  have hR : R.card ≤ 2 := by
    have := Finset.card_filter_add_card_filter_not (s := R) (fun t => t ∈ P.newHexes N S)
    omega
  by_cases h1 : R.card ≤ 1
  · calc ∑ t ∈ R, weight T' t v ≤ ∑ _t ∈ R, 2 := Finset.sum_le_sum fun t _ => by
          unfold weight; split_ifs <;> norm_num
      _ = 2 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 := by omega
  · push Not at h1
    have hw : ∀ t ∈ R, weight T' t v = 1 := by
      intro t ht
      obtain ⟨q, hq, hne⟩ := Finset.exists_mem_ne h1 t
      simp only [R, mem_filter] at hq
      have hex : ∃ q ∈ T', q ≠ t ∧ v ∈ atoms q := ⟨q, hq.1, hne, hq.2⟩
      unfold weight
      simp [hex]
    rw [Finset.sum_congr rfl hw, Finset.sum_const, smul_eq_mul, mul_one]
    exact hR

omit hc hN h in
/-- A dart `x'` with `rot x' = next y` is the reverse of `y`. -/
theorem symm_eq_of_rot_eq_next {y x' : G.Dart} (h' : P.rot x' = P.next y) :
    x'.symm = y := by
  have : P.next x'.symm = P.next y := by rw [next_eq, SimpleGraph.Dart.symm_symm, h']
  exact (faceNext P.rot).injective this

/-- **Each hexagon of `T'` with at least two contacts receives weight at least 6.** -/
theorem six_le_weight {t : Finset G.Dart} (ht : t ∈ P.newHexes N S ∪ S.image π)
    {K : G.Subgraph} (hK : K.IsPerfectMatching) (htK : P.IsAlternating K t)
    (hcd : ∀ y ∈ contacts S t, Dbl K y) (h2 : 2 ≤ (contacts S t).card) :
    6 ≤ ∑ v ∈ (atoms t).filter (· ∈ atomsOf S), weight (P.newHexes N S ∪ S.image π) t v := by
  classical
  set T' := P.newHexes N S ∪ S.image π
  set A := atomsOf S
  have htr : t ∈ P.hexes := by
    rcases mem_union.1 ht with h' | h'
    · exact (mem_newHexes.1 h').1
    · exact (image_mem hc hN h h').1
  have htS : t ∉ S := by
    rcases mem_union.1 ht with h' | h'
    · exact new_not_mem hc hN h.subset h.alt h'
    · exact (image_mem hc hN h h').2.1
  -- contacts lie on hexagons of `S`
  have cA : ∀ y ∈ contacts S t, y.fst ∈ A ∧ y.snd ∈ A := by
    intro y hy
    obtain ⟨-, r, hr, hyr⟩ := mem_contacts.1 hy
    exact ⟨mem_atomsOf.2 ⟨r, hr, atoms_of_symm_mem hc (h.subset hr) hyr⟩,
      mem_atomsOf.2 ⟨r, hr, mem_atoms.2 ⟨_, hyr, rfl⟩⟩⟩
  by_cases hall : ∀ x ∈ t, Dbl K x → x ∈ contacts S t
  · -- every atom of `t` lies on `S`
    have hsub : atoms t ⊆ (atoms t).filter (· ∈ A) := by
      intro v hv
      refine mem_filter.2 ⟨hv, ?_⟩
      obtain ⟨x, hx, rfl⟩ := mem_atoms.1 hv
      rcases (isAlternating_iff hc hK htr).1 htK x hx with hd | hd
      · exact (cA x (hall x hx hd)).1
      · have := (cA _ (hall _ (prev_mem hc.faces htr hx) hd)).2
        rwa [prev_snd] at this
    have heq : (atoms t).filter (· ∈ A) = atoms t := (Finset.filter_subset _ _).antisymm hsub
    rw [heq]
    calc 6 = ∑ _v ∈ atoms t, 1 := by rw [Finset.sum_const, card_atoms hc htr]; rfl
      _ ≤ _ := Finset.sum_le_sum fun v _ => weight_pos _ _ _
  push Not at hall
  obtain ⟨b, hb, hbd, hbc⟩ := hall
  set nb : ℕ → G.Dart := fun i => (faceNext P.rot ^ i) b with hnb
  have nmem : ∀ i, nb i ∈ t := fun i => (dbl_pow_par hc htr htK hb i).1
  have npar : ∀ i, Dbl K (nb i) ↔ i % 2 = 0 := fun i => by
    rw [(dbl_pow_par hc htr htK hb i).2]; simp [hbd]
  have nsucc : ∀ i, nb (i + 1) = P.next (nb i) := fun i => by
    simp only [hnb, pow_succ', Equiv.Perm.mul_apply]; rfl
  have nsnd : ∀ i, (nb i).snd = (nb (i + 1)).fst := fun i => by rw [nsucc, P.next_fst]
  have n6 : nb 6 = b := next_pow_six hc htr hb
  -- the contacts are `nb 2` and `nb 4`
  have csub : ∀ y ∈ contacts S t, y = nb 2 ∨ y = nb 4 := by
    intro y hy
    have hyt := (mem_contacts.1 hy).1
    rw [hex_eq_image hc htr hb, mem_image] at hyt
    obtain ⟨j, hj, rfl⟩ := hyt
    rw [mem_range] at hj
    have hd := (npar j).1 (hcd _ hy)
    interval_cases j
    · exact absurd hy hbc
    · simp at hd
    · exact Or.inl rfl
    · simp at hd
    · exact Or.inr rfl
    · simp at hd
  have c2 : nb 2 ∈ contacts S t ∧ nb 4 ∈ contacts S t := by
    by_contra hno
    rw [not_and_or] at hno
    rcases hno with hno | hno
    · have hs : contacts S t ⊆ {nb 4} := fun y hy => by
        rcases csub y hy with rfl | rfl
        · exact absurd hy hno
        · simp
      have := Finset.card_le_card hs
      simp at this
      omega
    · have hs : contacts S t ⊆ {nb 2} := fun y hy => by
        rcases csub y hy with rfl | rfl
        · simp
        · exact absurd hy hno
      have := Finset.card_le_card hs
      simp at this
      omega
  obtain ⟨-, r₂, hr₂, h2r⟩ := mem_contacts.1 c2.1
  obtain ⟨-, r₄, hr₄, h4r⟩ := mem_contacts.1 c2.2
  have a2 : (nb 2).fst ∈ atoms r₂ := by
    have := atoms_snd_mem hc (h.subset hr₂) h2r
    rwa [SimpleGraph.Dart.symm_toProd, Prod.snd_swap] at this
  have a5 : (nb 5).fst ∈ atoms r₄ := by
    rw [← nsnd 4]; exact mem_atoms.2 ⟨_, h4r, rfl⟩
  have hne_t : ∀ r ∈ S, r ≠ t := fun r hr e => htS (e ▸ hr)
  -- the ends of `b` are not on `S`
  have a1n : (nb 1).fst ∉ A := by
    intro hv
    obtain ⟨r, hr, hvr⟩ := mem_atomsOf.1 hv
    obtain ⟨x', hx', hx'v⟩ := mem_atoms.1 hvr
    rcases meet_touch hc htr (h.subset hr) (hne_t r hr).symm (nmem 1) hx' hx'v.symm with
      ⟨-, h1⟩ | ⟨h1, -⟩
    · -- `r` shares the bond `nb 1`; it is also the hexagon through the head of it
      have hv2 : (nb 2).fst ∈ atoms r := by
        rw [← nsnd 1]; exact mem_atoms.2 ⟨_, h1, rfl⟩
      have hrr : r = r₂ := by
        by_contra hne
        exact Finset.disjoint_left.1 (h.disj r hr r₂ hr₂ hne) hv2 a2
      subst hrr
      exact no_two_consecutive hc htr (h.subset hr) (hne_t r hr).symm (nmem 1) h1
        (by rw [← nsucc]; exact h2r)
    · have := symm_eq_of_rot_eq_next (show P.rot x' = P.next (nb 0) by
        rw [← h1]; rfl)
      apply hbc
      refine mem_contacts.2 ⟨hb, r, hr, ?_⟩
      have e : b.symm = x' := by rw [← SimpleGraph.Dart.symm_symm x', this]; rfl
      rw [e]; exact hx'
  have a0n : b.fst ∉ A := by
    intro hv
    obtain ⟨r, hr, hvr⟩ := mem_atomsOf.1 hv
    obtain ⟨x', hx', hx'v⟩ := mem_atoms.1 hvr
    rcases meet_touch hc htr (h.subset hr) (hne_t r hr).symm hb hx' hx'v.symm with
      ⟨-, h1⟩ | ⟨h1, -⟩
    · exact hbc (mem_contacts.2 ⟨hb, r, hr, h1⟩)
    · have e5 : x'.symm = nb 5 := by
        apply symm_eq_of_rot_eq_next
        rw [← h1, ← nsucc, n6]
      have h5r : (nb 5).symm ∈ r := by rw [← e5, SimpleGraph.Dart.symm_symm]; exact hx'
      have hv5 : (nb 5).fst ∈ atoms r := by
        have := atoms_snd_mem hc (h.subset hr) h5r
        rwa [SimpleGraph.Dart.symm_toProd, Prod.snd_swap] at this
      have hrr : r = r₄ := by
        by_contra hne
        exact Finset.disjoint_left.1 (h.disj r hr r₄ hr₄ hne) hv5 a5
      subst hrr
      exact no_two_consecutive hc htr (h.subset hr) (hne_t r hr).symm (nmem 4) h4r
        (by rw [← nsucc]; exact h5r)
  -- a hexagon of `T'` other than `t` through `nb 2`'s tail or `nb 5`'s tail is impossible
  have notS : ∀ q ∈ T', q ∉ S := by
    intro q hq
    rcases mem_union.1 hq with h' | h'
    · exact new_not_mem hc hN h.subset h.alt h'
    · exact (image_mem hc hN h h').2.1
  have qhex : ∀ q ∈ T', q ∈ P.hexes := by
    intro q hq
    rcases mem_union.1 hq with h' | h'
    · exact (mem_newHexes.1 h').1
    · exact (image_mem hc hN h h').1
  have w2 : weight T' t (nb 2).fst = 2 := by
    unfold weight
    rw [ite_eq_right_iff]
    rintro ⟨q, hq, hqt, hvq⟩
    exfalso
    obtain ⟨x', hx', hx'v⟩ := mem_atoms.1 hvq
    rcases meet_touch hc htr (qhex q hq) hqt.symm (nmem 2) hx' hx'v.symm with
      ⟨-, h1⟩ | ⟨h1, -⟩
    · exact notS q hq (hex_eq_of_mem hc.faces (qhex q hq) (h.subset hr₂) h1 h2r ▸ hr₂)
    · have e1 : x'.symm = nb 1 := symm_eq_of_rot_eq_next (by rw [← h1, ← nsucc])
      have h1q : (nb 1).symm ∈ q := by rw [← e1, SimpleGraph.Dart.symm_symm]; exact hx'
      have := shared_ends hc hN h ht hq hqt.symm (nmem 1) h1q
        (Or.inr (by rw [nsnd 1]; exact mem_atomsOf.2 ⟨r₂, hr₂, a2⟩))
      exact a1n this.1
  have w5 : weight T' t (nb 5).fst = 2 := by
    unfold weight
    rw [ite_eq_right_iff]
    rintro ⟨q, hq, hqt, hvq⟩
    exfalso
    obtain ⟨x', hx', hx'v⟩ := mem_atoms.1 hvq
    rcases meet_touch hc htr (qhex q hq) hqt.symm (nmem 5) hx' hx'v.symm with
      ⟨-, h1⟩ | ⟨h1, -⟩
    · have := shared_ends hc hN h ht hq hqt.symm (nmem 5) h1
        (Or.inl (mem_atomsOf.2 ⟨r₄, hr₄, a5⟩))
      apply a0n
      have e : (nb 5).snd = b.fst := by rw [nsnd 5, n6]
      rw [← e]; exact this.2
    · have e1 : x'.symm = nb 4 := symm_eq_of_rot_eq_next (by rw [← h1, ← nsucc])
      have h4q : (nb 4).symm ∈ q := by rw [← e1, SimpleGraph.Dart.symm_symm]; exact hx'
      exact notS q hq (hex_eq_of_mem hc.faces (qhex q hq) (h.subset hr₄) h4q h4r ▸ hr₄)
  -- the four atoms `nb 2, …, nb 5` are distinct atoms of `t` on `S`
  have tails : ∀ i j, i < 6 → j < 6 → (nb i).fst = (nb j).fst → i = j := by
    intro i j hi hj e
    have e' := eq_of_fst_eq htr (nmem i) (nmem j) e
    have h6 : period (faceNext P.rot) b = 6 := by
      rw [← card_orbitOf, ← faceOf_eq_orbitOf, hc.faces t htr b hb]
      exact (P.hexagon t htr).1
    exact pow_injOn (faceNext P.rot) b (by rw [h6]; exact hi) (by rw [h6]; exact hj) e'
  have inA : ∀ i, (i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) →
      (nb i).fst ∈ (atoms t).filter (· ∈ A) := by
    intro i hi
    refine mem_filter.2 ⟨mem_atoms.2 ⟨_, nmem i, rfl⟩, ?_⟩
    rcases hi with rfl | rfl | rfl | rfl
    · exact (cA _ c2.1).1
    · rw [← nsnd 2]; exact (cA _ c2.1).2
    · exact (cA _ c2.2).1
    · rw [← nsnd 4]; exact (cA _ c2.2).2
  have hsub : ({(nb 2).fst, (nb 3).fst, (nb 4).fst, (nb 5).fst} : Finset V) ⊆
      (atoms t).filter (· ∈ A) := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact inA 2 (by norm_num)
    · exact inA 3 (by norm_num)
    · exact inA 4 (by norm_num)
    · exact inA 5 (by norm_num)
  calc 6 ≤ weight T' t (nb 2).fst + weight T' t (nb 3).fst + weight T' t (nb 4).fst +
        weight T' t (nb 5).fst := by
        rw [w2, w5]
        have := weight_pos T' t (nb 3).fst
        have := weight_pos T' t (nb 4).fst
        omega
    _ = ∑ v ∈ ({(nb 2).fst, (nb 3).fst, (nb 4).fst, (nb 5).fst} : Finset V), weight T' t v := by
        rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · ring
        · intro e; simp only [mem_singleton] at e; exact absurd (tails 4 5 (by norm_num)
            (by norm_num) e) (by norm_num)
        · intro e; simp only [mem_insert, mem_singleton] at e
          rcases e with e | e
          · exact absurd (tails 3 4 (by norm_num) (by norm_num) e) (by norm_num)
          · exact absurd (tails 3 5 (by norm_num) (by norm_num) e) (by norm_num)
        · intro e; simp only [mem_insert, mem_singleton] at e
          rcases e with e | e | e
          · exact absurd (tails 2 3 (by norm_num) (by norm_num) e) (by norm_num)
          · exact absurd (tails 2 4 (by norm_num) (by norm_num) e) (by norm_num)
          · exact absurd (tails 2 5 (by norm_num) (by norm_num) e) (by norm_num)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

end HexSystem

end ClarFries
