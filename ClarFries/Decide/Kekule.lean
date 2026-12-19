module

public import ClarFries.Decide.Unenclosed
public import ClarFries.Decide.Match

/-!
# The code of the graph of a skeleton

The graph of a skeleton, with a 2-colouring `col`, is encoded for the matching programs as the
code (`ClarFries/Decide/Code.lean`) of the block digraph whose blocks are the sets of darts at an
atom (`Code.gcode`), flagged `3` (black) or `4` (white); its slots are the darts, pointing to the
atom at their head. Perfect matchings of the code are Kekulé structures and conversely
(`Code.hasPM_gcode_iff`, `Code.perfectMatching_of_code`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

namespace Code

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The darts at an atom. -/
def fib (a : V) : Finset G.Dart := univ.filter fun x => x.fst = a

/-- The block of a dart: the darts at its tail. -/
def gblk (x : G.Dart) : Finset G.Dart := fib x.fst

open Classical in
/-- The flag of a block: `3` if its atom is black, `4` otherwise. -/
noncomputable def gFlag (col : V → ZMod 2) (f : Finset G.Dart) : ℕ :=
  if ∃ x ∈ f, col x.fst = 0 then 3 else 4

/-- The code of the graph `G` with the colouring `col`. -/
noncomputable abbrev gcode (G : SimpleGraph V) [DecidableRel G.Adj] (col : V → ZMod 2) : List ℕ :=
  code (gblk (G := G)) (fun x : G.Dart => x.symm) (gFlag col) (fun _ => 0)

theorem gblk_mem (x : G.Dart) : x ∈ gblk x := by simp [gblk, fib]

theorem gblk_eq {x y : G.Dart} (h : y ∈ gblk x) : gblk y = gblk x := by
  simp only [gblk, fib, mem_filter, mem_univ, true_and] at h ⊢; rw [h]

theorem gFlag_gblk (col : V → ZMod 2) (x : G.Dart) :
    gFlag col (gblk x) = if col x.fst = 0 then 3 else 4 := by
  classical
  unfold gFlag
  congr 1
  apply propext
  constructor
  · rintro ⟨y, hy, h⟩; simp only [gblk, fib, mem_filter, mem_univ, true_and] at hy; rwa [← hy]
  · intro h; exact ⟨x, gblk_mem x, h⟩

theorem gFlag_le (col : V → ZMod 2) (f : Finset G.Dart) : gFlag col f ≤ 4 := by
  classical
  unfold gFlag; split_ifs <;> omega

section
variable (col : V → ZMod 2)

theorem bnum_gblk_lt (x : G.Dart) : bnum gblk (gblk x) < nv (gcode G col) := by
  rw [nv_code]; exact bnum_lt (mem_blocks x)

theorem flag_gcode (x : G.Dart) :
    flag (gcode G col) (bnum gblk (gblk x)) = if col x.fst = 0 then 3 else 4 := by
  rw [flag_code (bnum_lt (mem_blocks x)), bat_bnum (mem_blocks x), gFlag_gblk]

/-- Every vertex of the code is the block of a dart. -/
theorem exists_dart_of_lt {v : ℕ} (hv : v < nv (gcode G col)) : ∃ x : G.Dart, bnum gblk (gblk x) = v := by
  rw [nv_code] at hv
  obtain ⟨x, -, hx⟩ := mem_image.1 (bat_mem (blk := gblk (G := G)) hv)
  exact ⟨x, by rw [hx, bnum_bat hv]⟩

theorem isAtom_gcode {v : ℕ} (hv : v < nv (gcode G col)) : IsAtom (gcode G col) v := by
  obtain ⟨x, rfl⟩ := exists_dart_of_lt col hv
  exact ⟨hv, by rw [flag_gcode]; split_ifs <;> omega⟩

/-- Adjacency in the code. -/
theorem gadj_gcode_iff {u w : ℕ} :
    GAdj (gcode G col) u w ↔ ∃ x : G.Dart, bnum gblk (gblk x) = u ∧ bnum gblk (gblk x.symm) = w := by
  classical
  have hmem : ∀ x : G.Dart, x ∈ gblk x := gblk_mem
  have hblk : ∀ x y : G.Dart, y ∈ gblk x → gblk y = gblk x := fun _ _ h => gblk_eq h
  constructor
  · rintro ⟨⟨hu, -⟩, i, h1, h2, rfl⟩
    rw [nv_code] at hu
    rw [off_code hu.le] at h1
    rw [off_code (show u + 1 ≤ (blocks gblk).card by omega)] at h2
    have hi : i < Fintype.card G.Dart := by
      have := boff_mono (blk := gblk (G := G)) (u := u + 1) (v := (blocks gblk).card)
        (show u + 1 ≤ (blocks gblk).card by omega)
      rw [boff_last hmem hblk] at this; omega
    obtain ⟨x, rfl⟩ := bslot_surj hmem hblk hi
    exact ⟨x, bnum_of_slot hmem hblk h1 h2, (tgt_code hmem hblk x).symm⟩
  · rintro ⟨x, rfl, rfl⟩
    refine ⟨isAtom_gcode col (bnum_gblk_lt col x), bslot gblk x, ?_, ?_, tgt_code hmem hblk x⟩
    · rw [off_code (bnum_lt (mem_blocks x)).le]; exact Nat.le_add_right _ _
    · rw [off_code (bnum_lt (mem_blocks x))]; exact bslot_lt_succ hmem hblk x

theorem bnum_gblk_inj {x y : G.Dart} (h : bnum gblk (gblk x) = bnum gblk (gblk y)) :
    x.fst = y.fst := by
  have := bnum_inj (mem_blocks x) (mem_blocks y) h
  have hx : x ∈ gblk y := this ▸ gblk_mem x
  simpa [gblk, fib] using hx

variable {col}
variable (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
include hcol

theorem col_ne' (x : G.Dart) : col x.fst = 0 ↔ col x.snd ≠ 0 := by
  have h := hcol _ _ x.adj
  generalize col x.fst = a at h ⊢
  generalize col x.snd = b at h ⊢
  revert a b; decide

theorem black_iff (x : G.Dart) : IsBlack (gcode G col) (bnum gblk (gblk x)) ↔ col x.fst = 0 := by
  unfold IsBlack; rw [flag_gcode]
  constructor
  · rintro ⟨-, h⟩; by_contra h'; simp [h'] at h
  · intro h; exact ⟨bnum_gblk_lt col x, by simp [h]⟩

theorem white_iff (x : G.Dart) : IsWhite (gcode G col) (bnum gblk (gblk x)) ↔ col x.fst ≠ 0 := by
  unfold IsWhite; rw [flag_gcode]
  constructor
  · rintro ⟨-, h⟩ h'; simp [h'] at h
  · intro h; exact ⟨bnum_gblk_lt col x, by simp [h]⟩

theorem graphOK_gcode : GraphOK (gcode G col) where
  symm u w h := by
    obtain ⟨x, rfl, rfl⟩ := (gadj_gcode_iff col).1 h
    exact (gadj_gcode_iff col).2 ⟨x.symm, rfl, by rw [SimpleGraph.Dart.symm_symm]⟩
  bip u w h hb := by
    obtain ⟨x, rfl, rfl⟩ := (gadj_gcode_iff col).1 h
    rw [black_iff hcol] at hb
    rw [white_iff hcol]; exact (col_ne' hcol x).1 hb
  bip' u w h hw := by
    obtain ⟨x, rfl, rfl⟩ := (gadj_gcode_iff col).1 h
    rw [white_iff hcol] at hw
    rw [black_iff hcol]
    by_contra h'
    exact hw ((col_ne' hcol x).2 h')

omit hcol in
/-- The number of an atom. -/
noncomputable def anum (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) : ℕ :=
  bnum gblk (fib (G := G) a)

omit hcol in
theorem anum_fst (x : G.Dart) : anum G x.fst = bnum gblk (gblk x) := rfl

variable (hdart : ∀ a : V, ∃ x : G.Dart, x.fst = a)
include hdart

theorem anum_inj {a b : V} (h : anum G a = anum G b) : a = b := by
  obtain ⟨x, rfl⟩ := hdart a
  obtain ⟨y, rfl⟩ := hdart b
  exact bnum_gblk_inj h

/-- **A perfect matching of the code is a Kekulé structure.** -/
theorem perfectMatching_of_code {ν : ℕ → ℕ} (hν : IsMat (gcode G col) ν)
    (hp : IsPerfect (gcode G col) ν) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      ∀ x : G.Dart, M.Adj x.fst x.snd ↔ ν (anum G x.fst) = anum G x.snd + 1 := by
  classical
  let M : G.Subgraph :=
    { verts := Set.univ
      Adj := fun a b => G.Adj a b ∧ ν (anum G a) = anum G b + 1
      adj_sub := fun h => h.1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun a b ⟨h, h'⟩ => ⟨h.symm, by
        have := (hν.2 _ (by rw [h']; omega)).2; rw [h', Nat.add_sub_cancel] at this
        exact this⟩⟩ }
  refine ⟨M, ?_, fun x => ⟨fun h => h.2, fun h => ⟨x.adj, h⟩⟩⟩
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro a
  obtain ⟨x, rfl⟩ := hdart a
  have hat := isAtom_gcode col (bnum_gblk_lt col x)
  have hne := hp _ hat
  obtain ⟨hadj, -⟩ := hν.2 _ hne
  obtain ⟨y, hy1, hy2⟩ := (gadj_gcode_iff col).1 hadj
  have hyx : y.fst = x.fst := bnum_gblk_inj hy1
  refine ⟨y.snd, ⟨by rw [← hyx]; exact y.adj, ?_⟩, fun b hb => ?_⟩
  · show ν (anum G x.fst) = anum G y.snd + 1
    rw [anum_fst, show anum G y.snd = bnum gblk (gblk y.symm) from rfl, hy2]; omega
  · obtain ⟨-, hb⟩ := hb
    apply anum_inj hcol hdart
    show anum G b = bnum gblk (gblk y.symm)
    rw [hy2]
    have : ν (anum G x.fst) = anum G b + 1 := hb
    rw [anum_fst] at this; omega

/-- **A Kekulé structure gives a perfect matching of the code.** -/
theorem hasPM_gcode_iff : Matching.HasPM (gcode G col) ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  constructor
  · rintro ⟨ν, hν, hp⟩
    obtain ⟨M, hM, -⟩ := perfectMatching_of_code hcol hdart hν hp
    exact ⟨M, hM⟩
  · rintro ⟨M, hM⟩
    have hpar : ∀ a, ∃ b, M.Adj a b := fun a =>
      (SimpleGraph.Subgraph.isPerfectMatching_iff.1 hM a).exists
    choose p hp using hpar
    have hpu : ∀ a b, M.Adj a b → b = p a := fun a b h =>
      (SimpleGraph.Subgraph.isPerfectMatching_iff.1 hM a).unique h (hp a)
    -- the atom of a vertex of the code
    have hat : ∀ v, v < nv (gcode G col) → ∃ a : V, anum G a = v := fun v hv => by
      obtain ⟨x, hx⟩ := exists_dart_of_lt col hv; exact ⟨x.fst, hx⟩
    choose at_ hat_ using hat
    let ν : ℕ → ℕ := fun v => if h : v < nv (gcode G col) then anum G (p (at_ v h)) + 1 else 0
    have hlt : ∀ a : V, anum G a < nv (gcode G col) := fun a => by
      obtain ⟨x, rfl⟩ := hdart a; exact bnum_gblk_lt col x
    have hν_a : ∀ a : V, ν (anum G a) = anum G (p a) + 1 := fun a => by
      simp only [ν, hlt a, ↓reduceDIte]
      rw [anum_inj hcol hdart (hat_ _ (hlt a))]
    refine ⟨ν, ⟨fun v hv => ?_, fun v hv => ?_⟩, fun v hv => ?_⟩
    · have : v < nv (gcode G col) := by by_contra h; simp [ν, h] at hv
      exact isAtom_gcode col this
    · have hv' : v < nv (gcode G col) := by by_contra h; simp [ν, h] at hv
      set a := at_ v hv'
      have ha : anum G a = v := hat_ v hv'
      rw [← ha, hν_a, Nat.add_sub_cancel]
      refine ⟨?_, ?_⟩
      · rw [gadj_gcode_iff]
        exact ⟨⟨(a, p a), M.adj_sub (hp a)⟩, rfl, rfl⟩
      · rw [hν_a, ← hpu _ _ (M.adj_symm (hp a))]
    · simp [ν, hv.1]

omit hdart in
theorem menc_gcode : Matching.MEnc (gcode G col)
    (4 * nv (gcode G col) + 2 * ns (gcode G col) + 4) where
  word_le i := by
    have hmem : ∀ x : G.Dart, x ∈ gblk x := gblk_mem
    have hblk : ∀ x y : G.Dart, y ∈ gblk x → gblk y = gblk x := fun _ _ h => gblk_eq h
    have := word_code_le (nxt := fun x : G.Dart => x.symm) (fv := gFlag col)
      (wv := fun _ => 0) hmem hblk (gFlag_le col) (fun _ => by omega) i
    change word (gcode G col) i ≤ _ at this
    rw [nv_code, ns_code]; omega
  size := le_rfl
  off_zero := by rw [off_code (Nat.zero_le _)]; simp [boff]
  off_last := by
    rw [nv_code, off_code le_rfl, ns_code, boff_last gblk_mem fun _ _ h => gblk_eq h]
  off_mono v hv := by
    rw [nv_code] at hv
    rw [off_code hv.le, off_code hv]; exact boff_mono (Nat.le_succ v)
  tgt_lt i hi := by
    rw [ns_code] at hi
    obtain ⟨x, rfl⟩ := bslot_surj gblk_mem (fun _ _ h => gblk_eq h) hi
    rw [tgt_code gblk_mem (fun _ _ h => gblk_eq h), nv_code]; exact bnum_lt (mem_blocks _)
  graph := graphOK_gcode hcol

theorem nv_gcode_le : nv (gcode G col) ≤ Fintype.card V := by
  rw [nv_code]
  classical
  have : blocks (gblk (G := G)) ⊆ univ.image (fib (G := G)) := fun f hf => by
    obtain ⟨x, -, rfl⟩ := mem_image.1 hf; exact mem_image.2 ⟨x.fst, mem_univ _, rfl⟩
  exact (card_le_card this).trans card_image_le |>.trans (by simp)

end

end Code

end ClarFries
