module

public import ClarFries.Decide.Words

/-!
# Codes of block digraphs

A *block digraph* has as vertices the blocks of a partition of a finite type `D` (`blk x` is the
block of `x`), with a slot at every `x`, pointing to the block of `nxt x`. Its *code* (`code`) is
the list of words read by the machine programs: the number of blocks, the number of slots, a flag
word per block, the offsets of the blocks (the elements of each block occupy consecutive slots,
`bslot`), then for each slot the number of the block it points to and a weight word. The lemmas
of this file read the words of the code back (`nv_code`, `ns_code`, `flag_code`, `off_code`,
`tgt_code`, `wt_code`) and bound them (`word_code_le`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

namespace Code

open Finset

theorem ite_pos' {p : Prop} [Decidable p] {α : Sort*} {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

theorem ite_neg' {p : Prop} [Decidable p] {α : Sort*} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

section block

variable {D : Type*} [Fintype D] [DecidableEq D]

variable {blk : D → Finset D} {nxt : D → D} {good : Finset D → Prop} {arc : D → Prop}
  {d : List ℕ}

/-! ### Every block digraph has a code -/

theorem word_ofFn {N : ℕ} (w : ℕ → ℕ) (i : ℕ) :
    word (List.ofFn (n := N) fun j => w j) i = if i < N then w i else 0 := by
  unfold word
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; rfl

/-- The rank of `x` in a finset `s` under a numbering `e` of `D`. -/
noncomputable def rank (e : D ≃ Fin (Fintype.card D)) (s : Finset D) (x : D) : ℕ :=
  (s.filter fun y => e y < e x).card

theorem rank_lt (e : D ≃ Fin (Fintype.card D)) {s : Finset D} {x : D} (hx : x ∈ s) :
    rank e s x < s.card :=
  card_lt_card (filter_ssubset.2 ⟨x, hx, lt_irrefl _⟩)

theorem rank_injOn (e : D ≃ Fin (Fintype.card D)) (s : Finset D) :
    Set.InjOn (rank e s) s := by
  intro x hx y hy h
  by_contra hne
  have hlt : ∀ {a b}, a ∈ s → e a < e b → rank e s a < rank e s b := by
    intro a b ha hab
    refine card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
    · simp only [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hab⟩
    · have := hsub (mem_filter.2 ⟨ha, hab⟩); simp at this
  rcases lt_or_gt_of_ne (fun h' : e x = e y => hne (e.injective h')) with h' | h'
  · exact absurd h (hlt hx h').ne
  · exact absurd h.symm (hlt hy h').ne

theorem exists_rank_eq (e : D ≃ Fin (Fintype.card D)) {s : Finset D} {k : ℕ} (hk : k < s.card) :
    ∃ x ∈ s, rank e s x = k := by
  have himg : s.image (rank e s) = range s.card := by
    refine eq_of_subset_of_card_le (fun r hr => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hr; exact mem_range.2 (rank_lt e hx)
    · rw [card_image_of_injOn (rank_injOn e s), card_range]
  have : k ∈ s.image (rank e s) := himg ▸ mem_range.2 hk
  simpa using this

section codeExists

variable (blk : D → Finset D) (nxt : D → D) (fv : Finset D → ℕ) (wv : D → ℕ)

open Classical in
/-- The blocks. -/
noncomputable def blocks : Finset (Finset D) := univ.image blk

/-- The number of a block. -/
noncomputable def bnum (f : Finset D) : ℕ :=
  if h : f ∈ blocks blk then ((blocks blk).equivFin ⟨f, h⟩ : ℕ) else 0

/-- The block with a given number. -/
noncomputable def bat (v : ℕ) : Finset D :=
  if h : v < (blocks blk).card then ((blocks blk).equivFin.symm ⟨v, h⟩).1 else ∅

/-- The offset of a block. -/
noncomputable def boff (v : ℕ) : ℕ := ∑ u ∈ range v, (bat blk u).card

/-- The slot of a dart. -/
noncomputable def bslot (x : D) : ℕ :=
  boff blk (bnum blk (blk x)) + rank (Fintype.equivFin D) (blk x) x

open Classical in
/-- The words of the code, with flag words `fv` on the blocks and weight words `wv` on the
darts. -/
noncomputable def cw (i : ℕ) : ℕ :=
  if i = 0 then (blocks blk).card
  else if i = 1 then Fintype.card D
  else if i < 2 + (blocks blk).card then fv (bat blk (i - 2))
  else if i < 3 + 2 * (blocks blk).card then boff blk (i - 2 - (blocks blk).card)
  else if (i - (3 + 2 * (blocks blk).card)) % 2 = 0 then
    (if h : ∃ x, bslot blk x = (i - (3 + 2 * (blocks blk).card)) / 2
      then bnum blk (blk (nxt h.choose)) else 0)
  else
    (if h : ∃ x, bslot blk x = (i - (3 + 2 * (blocks blk).card)) / 2 then wv h.choose else 0)

/-- The code of a block digraph. -/
noncomputable def code : List ℕ :=
  List.ofFn (n := 3 + 2 * (blocks blk).card + 2 * Fintype.card D) fun i => cw blk nxt fv wv i

variable {blk nxt fv wv}

theorem mem_blocks (x : D) : blk x ∈ blocks blk := by classical simp [blocks]

theorem bnum_lt {f : Finset D} (hf : f ∈ blocks blk) : bnum blk f < (blocks blk).card := by
  simp [bnum, hf]

theorem bat_bnum {f : Finset D} (hf : f ∈ blocks blk) : bat blk (bnum blk f) = f := by
  simp [bat, bnum, hf]

theorem bat_mem {v : ℕ} (hv : v < (blocks blk).card) : bat blk v ∈ blocks blk := by
  simp only [bat, hv, ↓reduceDIte]; exact Subtype.property _

theorem bnum_bat {v : ℕ} (hv : v < (blocks blk).card) : bnum blk (bat blk v) = v := by
  simp only [bnum, bat_mem hv, ↓reduceDIte]
  simp [bat, hv]

theorem bnum_inj {f g : Finset D} (hf : f ∈ blocks blk) (hg : g ∈ blocks blk)
    (h : bnum blk f = bnum blk g) : f = g := by
  rw [← bat_bnum hf, ← bat_bnum hg, h]

variable (hmem : ∀ x, x ∈ blk x) (hblk : ∀ x y, y ∈ blk x → blk y = blk x)
include hmem hblk

theorem sum_card_blocks : ∑ f ∈ blocks blk, f.card = Fintype.card D := by
  classical
  rw [← card_biUnion]
  · congr 1
    ext x; simp only [mem_biUnion, mem_univ, iff_true]
    exact ⟨blk x, mem_blocks x, hmem x⟩
  · intro f hf g hg hne
    obtain ⟨x, -, rfl⟩ := mem_image.1 hf
    obtain ⟨y, -, rfl⟩ := mem_image.1 hg
    refine disjoint_left.2 fun z hz hz' => hne ?_
    rw [← hblk x z hz, hblk y z hz']

theorem boff_last : boff blk (blocks blk).card = Fintype.card D := by
  rw [boff, ← sum_card_blocks hmem hblk]
  refine Finset.sum_nbij' (bat blk) (bnum blk) (fun v hv => bat_mem (mem_range.1 hv))
    (fun f hf => mem_range.2 (bnum_lt hf)) (fun v hv => bnum_bat (mem_range.1 hv))
    (fun f hf => bat_bnum hf) (fun _ _ => rfl)

omit hmem hblk in
theorem boff_succ (v : ℕ) : boff blk (v + 1) = boff blk v + (bat blk v).card := by
  simp [boff, sum_range_succ]

omit hmem hblk in
theorem boff_mono {u v : ℕ} (huv : u ≤ v) : boff blk u ≤ boff blk v :=
  sum_le_sum_of_subset (range_subset_range.2 huv)

theorem bslot_lt_succ (x : D) :
    bslot blk x < boff blk (bnum blk (blk x) + 1) := by
  rw [boff_succ, bat_bnum (mem_blocks (blk := blk) x), bslot]
  have := rank_lt (Fintype.equivFin D) (hmem x); omega

theorem bslot_lt (x : D) : bslot blk x < Fintype.card D := by
  have h1 := bslot_lt_succ hmem hblk x
  have h2 := boff_mono (blk := blk) (u := bnum blk (blk x) + 1) (v := (blocks blk).card) (bnum_lt (mem_blocks (blk := blk) x))
  rw [boff_last hmem hblk] at h2; omega

/-- Slot ranges of distinct blocks are disjoint. -/
theorem bnum_eq_of_slot {x y : D} (h : bslot blk x = bslot blk y) :
    bnum blk (blk x) = bnum blk (blk y) := by
  have hx := bslot_lt_succ hmem hblk x
  have hy := bslot_lt_succ hmem hblk y
  have hx' : boff blk (bnum blk (blk x)) ≤ bslot blk x := Nat.le_add_right _ _
  have hy' : boff blk (bnum blk (blk y)) ≤ bslot blk y := Nat.le_add_right _ _
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := boff_mono (blk := blk) (u := bnum blk (blk x) + 1) (v := bnum blk (blk y)) hlt
    omega
  · have := boff_mono (blk := blk) (u := bnum blk (blk y) + 1) (v := bnum blk (blk x)) hlt
    omega

theorem bslot_inj {x y : D} (h : bslot blk x = bslot blk y) : x = y := by
  have hb := bnum_eq_of_slot hmem hblk h
  have hbb : blk x = blk y := bnum_inj (mem_blocks (blk := blk) x) (mem_blocks (blk := blk) y) hb
  unfold bslot at h
  rw [hb, hbb] at h
  have hr : rank (Fintype.equivFin D) (blk y) x = rank (Fintype.equivFin D) (blk y) y := by omega
  exact rank_injOn _ _ (hbb ▸ hmem x) (hmem y) hr

theorem bslot_surj {i : ℕ} (hi : i < Fintype.card D) : ∃ x, bslot blk x = i := by
  classical
  have hex : ∃ u, i < boff blk (u + 1) :=
    ⟨(blocks blk).card, by have := boff_mono (blk := blk) (u := (blocks blk).card) (v := (blocks blk).card + 1) (by omega)
                           rw [boff_last hmem hblk] at this; omega⟩
  set u := Nat.find hex with hu
  have hu1 : i < boff blk (u + 1) := Nat.find_spec hex
  have hu0 : boff blk u ≤ i := by
    rcases Nat.eq_zero_or_pos u with h0 | hpos
    · rw [h0]; simp [boff]
    · have := Nat.find_min hex (show u - 1 < u by omega)
      rw [Nat.sub_add_cancel hpos] at this; omega
  have hun : u < (blocks blk).card := by
    by_contra hge
    have := boff_mono (blk := blk) (not_lt.1 hge)
    rw [boff_last hmem hblk] at this; omega
  have hcard : i - boff blk u < (bat blk u).card := by rw [boff_succ] at hu1; omega
  obtain ⟨x, hx, hr⟩ := exists_rank_eq (Fintype.equivFin D) hcard
  obtain ⟨y, -, hy⟩ := mem_image.1 (bat_mem (blk := blk) hun)
  have hbx : blk x = bat blk u := by rw [← hy] at hx ⊢; exact hblk y x hx
  refine ⟨x, ?_⟩
  rw [bslot, hbx, bnum_bat hun, hr]; omega

omit hmem hblk in
theorem word_code (i : ℕ) : word (code blk nxt fv wv) i =
    if i < 3 + 2 * (blocks blk).card + 2 * Fintype.card D then cw blk nxt fv wv i else 0 :=
  word_ofFn _ i

omit hmem hblk in
theorem nv_code : nv (code blk nxt fv wv) = (blocks blk).card := by
  rw [nv, word_code, ite_pos' (by omega)]; simp [cw]

omit hmem hblk in
theorem ns_code : ns (code blk nxt fv wv) = Fintype.card D := by
  rw [ns, word_code, ite_pos' (by omega)]; simp [cw]

omit hmem hblk in
theorem flag_code {v : ℕ} (hv : v < (blocks blk).card) :
    flag (code blk nxt fv wv) v = fv (bat blk v) := by
  rw [flag, word_code, ite_pos' (by omega)]
  simp only [cw]
  rw [ite_neg' (by omega), ite_neg' (by omega), ite_pos' (by omega)]
  congr 3; omega

omit hmem hblk in
theorem off_code {v : ℕ} (hv : v ≤ (blocks blk).card) :
    off (code blk nxt fv wv) v = boff blk v := by
  rw [off, nv_code, word_code, ite_pos' (by omega)]
  simp only [cw]
  rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), ite_pos' (by omega)]
  congr 1; omega

theorem tgt_code (x : D) :
    tgt (code blk nxt fv wv) (bslot blk x) = bnum blk (blk (nxt x)) := by
  have hx := bslot_lt hmem hblk x
  rw [tgt, nv_code, word_code, ite_pos' (by omega)]
  simp only [cw]
  rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega),
    ite_pos' (by omega)]
  have he : (3 + 2 * (blocks blk).card + 2 * bslot blk x - (3 + 2 * (blocks blk).card)) / 2 =
      bslot blk x := by omega
  have hex : ∃ y, bslot blk y = bslot blk x := ⟨x, rfl⟩
  simp only [he, hex, ↓reduceDIte]
  rw [bslot_inj hmem hblk hex.choose_spec]

theorem wt_code (x : D) : wt (code blk nxt fv wv) (bslot blk x) = wv x := by
  have hx := bslot_lt hmem hblk x
  rw [wt, nv_code, word_code, ite_pos' (by omega)]
  simp only [cw]
  rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega),
    ite_neg' (by omega)]
  have he : (4 + 2 * (blocks blk).card + 2 * bslot blk x - (3 + 2 * (blocks blk).card)) / 2 =
      bslot blk x := by omega
  have hex : ∃ y, bslot blk y = bslot blk x := ⟨x, rfl⟩
  simp only [he, hex, ↓reduceDIte]
  rw [bslot_inj hmem hblk hex.choose_spec]

theorem word_code_le (hfv : ∀ f, fv f ≤ 4) (hwv : ∀ x, wv x ≤ 4) (i : ℕ) :
    word (code blk nxt fv wv) i ≤ 4 + 2 * (blocks blk).card + 2 * Fintype.card D := by
  classical
  rw [word_code]
  split_ifs with hi
  · simp only [cw]
    split_ifs with h0 h1 h2 h3 h4 h5 h6
    all_goals try omega
    · have := hfv (bat blk (i - 2)); omega
    · have := boff_mono (blk := blk) (u := i - 2 - (blocks blk).card) (v := (blocks blk).card)
        (by omega)
      rw [boff_last hmem hblk] at this; omega
    · have := bnum_lt (mem_blocks (blk := blk) (nxt h5.choose)); omega
    · have := hwv h6.choose; omega
  · omega

end codeExists

end block

end Code

end ClarFries

