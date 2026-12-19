module

public import ClarFries.Decide.KekuleHK
public import ClarFries.Decide.DiscWeights

/-!
# The bipartite decision on the machine: the pipeline

For a bipartite plane skeleton `X` (2-colouring `col`), `Skeleton.Unenclosed` is decided by three
verified machine programs, each reading the output of the previous one (as for the parity test,
`ClarFries/Decide/ParityPipeline.lean`):

1. `HK.hk` (Hopcroft–Karp) on the code of the graph (`Code.gcode`) prints `[b] ++ μ`, where
   `b = 1` iff a Kekulé structure exists, and then `μ` encodes one (`μ a = a' + 1` iff atom `a`
   is matched to atom `a'`), in `O(n^{3/2})` steps;
2. `DW.dw` reads the code of the faces with a colour bit per dart slot, the tail and head atom of
   every slot (`Skeleton.dwIn`) and the output of step 1, and prints the code of the discordance
   digraph of the Kekulé structure (`neg = 0`) or of its reverse (`neg = 1`), in `O(n)` steps;
3. `Search.search` on each of the two codes, in `O(n)` steps.

`Unenclosed` holds iff `b = 0` (no Kekulé structure: it holds vacuously) or both searches print
`[1]` (`Skeleton.unenclosed_iff_reach`).

## Main results

* `ClarFries.Skeleton.dout_dwIn`: the output of step 2 is the code of the digraph whose arcs are
  the slots of weight `1`.
* `ClarFries.Skeleton.bipartite_pipeline`: **the bipartite decision on the machine**, within
  `(640 n + 100)(2 ⌊√n⌋ + 3) + 521 n + 144` steps in all.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset Code WordRAM WordRAM.Machine HexSystem

universe u

/-! ### Lists given word by word -/

namespace DW

theorem list_eq_of_word {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (h : ∀ i < l₁.length, word l₁ i = word l₂ i) : l₁ = l₂ := by
  refine List.ext_getElem hlen fun i h₁ h₂ => ?_
  have := h i h₁
  simp only [word, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁,
    List.getElem?_eq_getElem h₂, Option.getD_some] at this
  exact this

theorem word_append_left {l₁ l₂ : List ℕ} {i : ℕ} (hi : i < l₁.length) :
    word (l₁ ++ l₂) i = word l₁ i := by
  simp only [word, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem word_append_right {l₁ l₂ : List ℕ} {i : ℕ} (hi : l₁.length ≤ i) :
    word (l₁ ++ l₂) i = word l₂ (i - l₁.length) := by
  simp only [word, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

theorem word_map_range (f : ℕ → ℕ) {N i : ℕ} :
    word ((List.range N).map f) i = if i < N then f i else 0 := by
  unfold word
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; rfl

theorem word_cons_succ (b : ℕ) (l : List ℕ) (i : ℕ) : word (b :: l) (i + 1) = word l i := by
  simp [word]

theorem word_dout (d : List ℕ) (j : ℕ) :
    word (DW.dout d) j =
      if j < DW.hd d then word d j else if j < DW.hd d + 2 * ns d then DW.sw d (j - DW.hd d)
      else 0 := by
  unfold DW.dout
  by_cases h1 : j < DW.hd d
  · rw [word_append_left (by simpa using h1), word_map_range, ite_pos' h1, ite_pos' h1]
  · rw [word_append_right (by simpa using not_lt.1 h1), word_map_range, ite_neg' h1]
    simp only [List.length_map, List.length_range]
    split_ifs <;> first | rfl | omega

theorem length_dout (d : List ℕ) : (DW.dout d).length = DW.hd d + 2 * ns d := by
  simp [DW.dout]

end DW

open DW (list_eq_of_word word_append_left word_append_right word_map_range word_cons_succ
  word_dout length_dout)

namespace Code

variable {D : Type*} [Fintype D] [DecidableEq D] {blk : D → Finset D} {nxt : D → D}

/-- The words of a code other than the weights do not depend on the weights. -/
theorem cw_congr_wt {fv : Finset D → ℕ} {wv wv' : D → ℕ} {i : ℕ}
    (h : ¬ (3 + 2 * (blocks blk).card ≤ i ∧ (i - (3 + 2 * (blocks blk).card)) % 2 = 1)) :
    cw blk nxt fv wv i = cw blk nxt fv wv' i := by
  unfold cw
  split_ifs <;> first | rfl | omega

theorem length_code (fv : Finset D → ℕ) (wv : D → ℕ) :
    (code blk nxt fv wv).length = 3 + 2 * (blocks blk).card + 2 * Fintype.card D := by
  simp [code]

end Code

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Skeleton

variable (X : Skeleton G) (col : V → ZMod 2)

/-! ### The input of the glue program -/

/-- The colour bit of a dart: `0` if its tail is black. -/
def gbit (x : G.Dart) : ℕ := if col x.fst = 0 then 0 else 1

/-- The code of the faces, with the colour bit (plus `neg`) as the weight of every dart slot. -/
noncomputable abbrev dwHead (neg : ℕ) : List ℕ :=
  code (faceOf X.rot) (fun x : G.Dart => x.symm) (rFlag X.outer X.defects)
    (fun x => (gbit col x + neg) % 2)

/-- Word `j` of the atom part: the tail (`j` even) or head (`j` odd) atom of slot `j / 2`. -/
noncomputable def atW (j : ℕ) : ℕ :=
  if h : ∃ x : G.Dart, bslot (faceOf X.rot) x = j / 2 then
    (if j % 2 = 0 then anum G h.choose.fst else anum G h.choose.snd)
  else 0

/-- **The input of the glue program**: the code of the faces with colour bits, the atoms of
the slots, and the output `hk` of Hopcroft–Karp. -/
noncomputable def dwIn (neg : ℕ) (hk : List ℕ) : List ℕ :=
  X.dwHead col neg ++ List.ofFn (n := 2 * Fintype.card G.Dart) (fun j => X.atW j) ++ hk

/-- The weight printed for a dart, from the mate array `μ`. -/
noncomputable def owBit (μ : ℕ → ℕ) (neg : ℕ) (x : G.Dart) : ℕ :=
  ((if μ (anum G x.fst) = anum G x.snd + 1 then 1 else 0) + gbit col x + neg) % 2

/-- The arcs of the printed code. -/
def arcμ (μ : ℕ → ℕ) (neg : ℕ) (x : G.Dart) : Prop := owBit col μ neg x = 1

/-! ### The words of the input -/

section words

variable {X col} {neg : ℕ} {hk : List ℕ}

theorem hmem_face (X : Skeleton G) : ∀ x : G.Dart, x ∈ faceOf X.rot x := fun x => by
  simp [faceOf, Equiv.Perm.SameCycle.refl]

theorem hblk_face (X : Skeleton G) :
    ∀ x y : G.Dart, y ∈ faceOf X.rot x → faceOf X.rot y = faceOf X.rot x :=
  fun _ _ hy => X.faceOf_eq_of_mem_faces (by simp [faces]) hy

/-- The length of the head. -/
noncomputable abbrev L0 (X : Skeleton G) : ℕ :=
  3 + 2 * (blocks (faceOf X.rot)).card + 2 * Fintype.card G.Dart

theorem length_dwHead : (X.dwHead col neg).length = X.L0 := length_code _ _

theorem word_dwIn_head {i : ℕ} (hi : i < X.L0) :
    word (X.dwIn col neg hk) i = word (X.dwHead col neg) i := by
  unfold dwIn
  rw [List.append_assoc, word_append_left (by rw [length_dwHead]; exact hi)]

theorem word_dwIn_at {j : ℕ} (hj : j < 2 * Fintype.card G.Dart) :
    word (X.dwIn col neg hk) (X.L0 + j) = X.atW j := by
  unfold dwIn
  rw [List.append_assoc, word_append_right (by rw [length_dwHead]; omega), length_dwHead,
    word_append_left (by simp; omega), word_ofFn]
  simp [hj]

theorem word_dwIn_hk (k : ℕ) :
    word (X.dwIn col neg hk) (X.L0 + 2 * Fintype.card G.Dart + k) = word hk k := by
  unfold dwIn
  rw [word_append_right (by simp [length_dwHead])]
  simp [length_dwHead]

theorem nv_dwIn : nv (X.dwIn col neg hk) = (blocks (faceOf X.rot)).card := by
  rw [nv, word_dwIn_head (by unfold L0; omega), ← nv, nv_code]

theorem ns_dwIn : ns (X.dwIn col neg hk) = Fintype.card G.Dart := by
  rw [ns, word_dwIn_head (by unfold L0; omega), ← ns, ns_code]

theorem hd_dwIn : DW.hd (X.dwIn col neg hk) = 3 + 2 * (blocks (faceOf X.rot)).card := by
  rw [DW.hd, nv_dwIn]

theorem la_dwIn : DW.la (X.dwIn col neg hk) = X.L0 := by
  rw [DW.la, hd_dwIn, ns_dwIn]

theorem mb_dwIn : DW.mb (X.dwIn col neg hk) = X.L0 + 2 * Fintype.card G.Dart + 1 := by
  rw [DW.mb, la_dwIn, ns_dwIn]

theorem atW_eq {j : ℕ} {x : G.Dart} (hx : bslot (faceOf X.rot) x = j / 2) :
    X.atW j = if j % 2 = 0 then anum G x.fst else anum G x.snd := by
  unfold atW
  split
  · next h => rw [bslot_inj X.hmem_face X.hblk_face (h.choose_spec.trans hx.symm)]
  · next h => exact absurd ⟨x, hx⟩ h

theorem atW_bslot_tl (x : G.Dart) : X.atW (2 * bslot (faceOf X.rot) x) = anum G x.fst := by
  rw [atW_eq (x := x) (by omega), ite_pos' (by omega)]

theorem atW_bslot_hh (x : G.Dart) : X.atW (2 * bslot (faceOf X.rot) x + 1) = anum G x.snd := by
  rw [atW_eq (x := x) (by omega), ite_neg' (by omega)]

theorem tl_dwIn (x : G.Dart) :
    DW.tl (X.dwIn col neg hk) (bslot (faceOf X.rot) x) = anum G x.fst := by
  have := bslot_lt X.hmem_face X.hblk_face x
  rw [DW.tl, la_dwIn, word_dwIn_at (by omega), atW_bslot_tl]

theorem hh_dwIn (x : G.Dart) :
    DW.hh (X.dwIn col neg hk) (bslot (faceOf X.rot) x) = anum G x.snd := by
  have := bslot_lt X.hmem_face X.hblk_face x
  rw [DW.hh, la_dwIn, add_assoc, word_dwIn_at (by omega), atW_bslot_hh]

theorem cb_dwIn (x : G.Dart) :
    DW.cb (X.dwIn col neg hk) (bslot (faceOf X.rot) x) = (gbit col x + neg) % 2 := by
  have := bslot_lt X.hmem_face X.hblk_face x
  rw [DW.cb, hd_dwIn, word_dwIn_head (by unfold L0; omega)]
  have h := wt_code (fv := rFlag X.outer X.defects) (wv := fun x => (gbit col x + neg) % 2)
    (nxt := fun x : G.Dart => x.symm) X.hmem_face X.hblk_face x
  rw [wt, nv_code] at h
  rw [← h]; congr 1; omega

end words

/-! ### The output of the glue program -/

section output

variable {X col} {neg : ℕ} {μ : ℕ → ℕ} {b : ℕ}

theorem anum_lt (a : V) (hdart : ∀ a : V, ∃ x : G.Dart, x.fst = a) :
    anum G a < nv (gcode G col) := by
  obtain ⟨x, rfl⟩ := hdart a
  exact bnum_gblk_lt col x

variable (hdart : ∀ a : V, ∃ x : G.Dart, x.fst = a)
include hdart

theorem word_dwIn_mate (a : V) :
    word (X.dwIn col neg (b :: (List.range (nv (gcode G col))).map μ))
      (DW.mb (X.dwIn col neg (b :: (List.range (nv (gcode G col))).map μ)) + anum G a) =
      μ (anum G a) := by
  rw [mb_dwIn, show X.L0 + 2 * Fintype.card G.Dart + 1 + anum G a =
    X.L0 + 2 * Fintype.card G.Dart + (anum G a + 1) by omega, word_dwIn_hk, word_cons_succ,
    word_map_range, ite_pos' (anum_lt a hdart)]

/-- **The output of the glue program is the code of the digraph of the printed arcs.** -/
theorem dout_dwIn :
    DW.dout (X.dwIn col neg (b :: (List.range (nv (gcode G col))).map μ)) =
      rcode (faceOf X.rot) (fun x : G.Dart => x.symm) X.outer X.defects (arcμ col μ neg) := by
  set d := X.dwIn col neg (b :: (List.range (nv (gcode G col))).map μ) with hd_def
  have hF := hd_dwIn (X := X) (col := col) (neg := neg)
    (hk := b :: (List.range (nv (gcode G col))).map μ)
  have hS := ns_dwIn (X := X) (col := col) (neg := neg)
    (hk := b :: (List.range (nv (gcode G col))).map μ)
  rw [← hd_def] at hF hS
  refine list_eq_of_word (by rw [length_dout, length_code, hF, hS]) fun j hj => ?_
  rw [length_dout, hF, hS] at hj
  rw [word_code, ite_pos' hj, word_dout, hF, hS]
  by_cases h1 : j < 3 + 2 * (blocks (faceOf X.rot)).card
  · rw [ite_pos' h1, hd_def, word_dwIn_head (by unfold L0; omega), word_code, ite_pos' (by omega)]
    exact cw_congr_wt (by omega)
  rw [ite_neg' h1, ite_pos' (by omega)]
  unfold DW.sw
  by_cases h2 : (j - (3 + 2 * (blocks (faceOf X.rot)).card)) % 2 = 0
  · rw [ite_pos' h2, ← hF, show DW.hd d + (j - DW.hd d) = j by omega, hd_def,
      word_dwIn_head (by unfold L0; omega), word_code, ite_pos' (by omega)]
    exact cw_congr_wt (by omega)
  rw [ite_neg' h2]
  -- a weight word
  obtain ⟨x, hx⟩ := bslot_surj X.hmem_face X.hblk_face
    (show (j - (3 + 2 * (blocks (faceOf X.rot)).card)) / 2 < Fintype.card G.Dart by omega)
  have hw := wt_code (fv := rFlag X.outer X.defects) (wv := rWt (arcμ col μ neg))
    (nxt := fun x : G.Dart => x.symm) X.hmem_face X.hblk_face x
  rw [wt, nv_code, word_code, ite_pos' (by have := bslot_lt X.hmem_face X.hblk_face x; omega),
    show 4 + 2 * (blocks (faceOf X.rot)).card + 2 * bslot (faceOf X.rot) x = j by omega] at hw
  rw [hw, ← hF, show (j - DW.hd d) / 2 = bslot (faceOf X.rot) x by rw [hF]; omega]
  unfold DW.ow DW.ind
  rw [hd_def, tl_dwIn, hh_dwIn, cb_dwIn, ← hd_def, word_dwIn_mate hdart]
  unfold rWt arcμ owBit
  split_ifs <;> omega

end output

/-! ### The pipeline -/

section pipeline

variable {X col}

theorem runsWithin_mono {prog : Program} {P : Input} {W W' s s' : ℕ} {out : List ℕ}
    (h : RunsWithin prog P W s out) (hW : W ≤ W') (hs : s ≤ s') : RunsWithin prog P W' s' out := by
  obtain ⟨k, hk, h1, h2⟩ := h
  refine ⟨k, by omega, fun i hi => ?_, h2⟩
  obtain ⟨c', hc', hw⟩ := h1 i hi
  exact ⟨c', hc', ⟨fun r => (hw.1 r).trans hW, fun a => (hw.2 a).trans hW⟩⟩

theorem card_dart_le_three (X : Skeleton G) : Fintype.card G.Dart ≤ 3 * Fintype.card V := by
  rw [G.dart_card_eq_sum_degrees]
  calc ∑ v, G.degree v ≤ ∑ _v : V, 3 :=
        sum_le_sum fun v _ => by rcases X.degree_two_or_three v with h | h <;> omega
    _ = 3 * Fintype.card V := by simp [mul_comm]

theorem card_blocks_le (X : Skeleton G) :
    (blocks (faceOf X.rot)).card ≤ Fintype.card G.Dart := by
  classical
  unfold blocks; exact card_image_le.trans (by simp)

variable (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
include hcol

theorem mate_le {μ : ℕ → ℕ} (hμ : IsMat (gcode G col) μ) (v : ℕ) : μ v ≤ nv (gcode G col) := by
  by_cases h0 : μ v = 0
  · omega
  obtain ⟨hadj, -⟩ := hμ.2 v h0
  have := ((graphOK_gcode hcol).symm _ _ hadj).1.1
  omega

/-- The input of the glue program is well formed. -/
theorem dEnc_dwIn {neg : ℕ} {μ : ℕ → ℕ} {b : ℕ} (hb : b ≤ 1)
    (hμ : ∀ v, μ v ≤ nv (gcode G col)) :
    DW.DEnc (X.dwIn col neg (b :: (List.range (nv (gcode G col))).map μ))
      (6 * Fintype.card G.Dart + Fintype.card V + 6) := by
  have hdart := X.exists_dart
  have hF := X.card_blocks_le
  have hN : nv (gcode G col) ≤ Fintype.card V := nv_gcode_le hcol hdart
  have hat : ∀ j, X.atW j < nv (gcode G col) + 1 := fun j => by
    unfold atW; split_ifs <;> first | omega | exact Nat.lt_succ_of_lt (anum_lt (col := col) _ hdart)
  set hk := b :: (List.range (nv (gcode G col))).map μ
  refine ⟨fun i => ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · by_cases h1 : i < X.L0
    · rw [word_dwIn_head h1]
      have := word_code_le (nxt := fun x : G.Dart => x.symm) (fv := rFlag X.outer X.defects)
        (wv := fun x => (gbit col x + neg) % 2) X.hmem_face X.hblk_face
        (fun f => by unfold rFlag; split_ifs <;> omega) (fun x => by omega) i
      exact le_trans this (by omega)
    by_cases h2 : i < X.L0 + 2 * Fintype.card G.Dart
    · rw [show i = X.L0 + (i - X.L0) by omega, word_dwIn_at (by omega)]
      have := hat (i - X.L0); omega
    rw [show i = X.L0 + 2 * Fintype.card G.Dart + (i - X.L0 - 2 * Fintype.card G.Dart) by omega,
      word_dwIn_hk]
    rcases Nat.eq_zero_or_pos (i - X.L0 - 2 * Fintype.card G.Dart) with h0 | hpos
    · rw [h0]; simp [hk, word]; omega
    · rw [show i - X.L0 - 2 * Fintype.card G.Dart = (i - X.L0 - 2 * Fintype.card G.Dart - 1) + 1
        by omega, word_cons_succ, word_map_range]
      split_ifs
      · have := hμ (i - X.L0 - 2 * Fintype.card G.Dart - 1); omega
      · omega
  · rw [mb_dwIn]; unfold L0; omega
  · rw [ns_dwIn] at hi
    obtain ⟨x, rfl⟩ := bslot_surj X.hmem_face X.hblk_face hi
    rw [tl_dwIn, mb_dwIn]
    have := anum_lt (col := col) x.fst hdart
    unfold L0; omega
  · rw [ns_dwIn] at hi
    obtain ⟨x, rfl⟩ := bslot_surj X.hmem_face X.hblk_face hi
    rw [hh_dwIn]
    have := anum_lt (col := col) x.snd hdart
    omega
  · rw [ns_dwIn] at hi
    obtain ⟨x, rfl⟩ := bslot_surj X.hmem_face X.hblk_face hi
    rw [cb_dwIn]; omega

/-- The printed arcs are the discordant darts (`neg = 0`) or the concordant ones (`neg = 1`) of
the Kekulé structure encoded by `μ`. -/
theorem arcμ_eq {μ : ℕ → ℕ} {M : G.Subgraph}
    (hM : ∀ x : G.Dart, M.Adj x.fst x.snd ↔ μ (anum G x.fst) = anum G x.snd + 1) :
    arcμ col μ 0 = Disc col M ∧ arcμ col μ 1 = fun x => ¬ Disc col M x := by
  classical
  have key : ∀ x : G.Dart, arcμ col μ 0 x ↔ Disc col M x := by
    intro x
    unfold arcμ owBit Disc HexSystem.ind gamc gbit
    by_cases h1 : M.Adj x.fst x.snd
    · have h1' := (hM x).1 h1
      by_cases h2 : col x.fst = 0 <;> simp [h1, h1', h2]
    · have h1' : ¬ μ (anum G x.fst) = anum G x.snd + 1 := fun h => h1 ((hM x).2 h)
      by_cases h2 : col x.fst = 0 <;> simp [h1, h1', h2]
  refine ⟨funext fun x => propext (key x), funext fun x => propext ?_⟩
  rw [← key x]
  unfold arcμ owBit
  constructor <;> intro h <;> omega

/-- **The bipartite decision on the machine**: three verified programs, each reading the
output of the previous one.

1. Hopcroft–Karp on the code of the graph prints `Matching.answer ++ μ`;
2. for `neg ∈ {0, 1}`, the glue program `DW.dw` on `X.dwIn col neg (Matching.answer ++ μ)`
   prints the code of the digraph of the darts `arcμ col μ neg`, within `35 D + 34` steps;
3. `Search.search` on each code, within `49 D + 22` steps.

`Unenclosed` holds iff Hopcroft–Karp finds no Kekulé structure (then it holds vacuously) or both
searches print `[1]`. All runs together take at most `(640 n + 100)(2 ⌊√n⌋ + 3) + 521 n + 144` steps
(`n` atoms, `D ≤ 3 n` darts): `O(n^{3/2})`, for all defects at once. -/
theorem bipartite_pipeline :
    ∃ μ : ℕ → ℕ,
      RunsWithin (Stmt.compile HK.hk 0 ++ [Instr.halt]) (inp (gcode G col))
          (9 * nv (gcode G col) + 2 * ns (gcode G col) + 4)
          (HK.hkCost (gcode G col) * (2 * Nat.sqrt (nv (gcode G col)) + 3) +
            17 * nv (gcode G col) + 32)
          (Matching.answer (gcode G col) ++ (List.range (nv (gcode G col))).map μ) ∧
      (Matching.answer (gcode G col) = [1] ↔ ∃ M : G.Subgraph, M.IsPerfectMatching) ∧
      (∀ neg ≤ 1,
        RunsWithin (Stmt.compile DW.dw 0 ++ [Instr.halt])
            (inp (X.dwIn col neg
              (Matching.answer (gcode G col) ++ (List.range (nv (gcode G col))).map μ)))
            (6 * Fintype.card G.Dart + Fintype.card V + 6) (35 * Fintype.card G.Dart + 34)
            (rcode (faceOf X.rot) (fun x : G.Dart => x.symm) X.outer X.defects
              (arcμ col μ neg)) ∧
          RunsWithin (Stmt.compile Search.search 0 ++ [Instr.halt])
            (inp (rcode (faceOf X.rot) (fun x : G.Dart => x.symm) X.outer X.defects
              (arcμ col μ neg)))
            (4 * Fintype.card G.Dart + 4) (49 * Fintype.card G.Dart + 22)
            (Search.answer (rcode (faceOf X.rot) (fun x : G.Dart => x.symm) X.outer X.defects
              (arcμ col μ neg)))) ∧
      (X.Unenclosed ↔ Matching.answer (gcode G col) = [0] ∨
        (Search.answer (rcode (faceOf X.rot) (fun x : G.Dart => x.symm) X.outer X.defects
            (arcμ col μ 0)) = [1] ∧
          Search.answer (rcode (faceOf X.rot) (fun x : G.Dart => x.symm) X.outer X.defects
            (arcμ col μ 1)) = [1])) ∧
      (HK.hkCost (gcode G col) * (2 * Nat.sqrt (nv (gcode G col)) + 3) +
          17 * nv (gcode G col) + 32) + 2 * (35 * Fintype.card G.Dart + 34) +
          2 * (49 * Fintype.card G.Dart + 22) ≤
        (640 * Fintype.card V + 100) * (2 * Nat.sqrt (Fintype.card V) + 3) +
          521 * Fintype.card V + 144 := by
  classical
  have hdart := X.exists_dart
  have hF := X.card_blocks_le
  have hD := X.card_dart_le_three
  have hN : nv (gcode G col) ≤ Fintype.card V := nv_gcode_le hcol hdart
  obtain ⟨μ, hμ, hp, hrun⟩ := HK.hk_runsWithin (henc_gcode hcol)
  have hμle := mate_le hcol hμ
  have hans : Matching.answer (gcode G col) = [1] ∨ Matching.answer (gcode G col) = [0] := by
    unfold Matching.answer; split_ifs <;> simp
  obtain ⟨b, hb, hbl⟩ : ∃ b, Matching.answer (gcode G col) = [b] ∧ b ≤ 1 := by
    rcases hans with h | h
    · exact ⟨1, h, le_rfl⟩
    · exact ⟨0, h, by omega⟩
  have hiff : Matching.answer (gcode G col) = [1] ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
    rw [← hasPM_gcode_iff hcol hdart]
    unfold Matching.answer; split_ifs with h <;> simp [h]
  -- the searches
  have hsearch : ∀ arc : G.Dart → Prop,
      RunsWithin (Stmt.compile Search.search 0 ++ [Instr.halt])
        (inp (rcode (faceOf X.rot) (fun x : G.Dart => x.symm) X.outer X.defects arc))
        (4 * Fintype.card G.Dart + 4) (49 * Fintype.card G.Dart + 22)
        (Search.answer (rcode (faceOf X.rot) (fun x : G.Dart => x.symm) X.outer X.defects
          arc)) := by
    intro arc
    have h := Search.search_runsWithin (rcode_renc X.hmem_face X.hblk_face (src := X.outer)
      (T := X.defects) (arc := arc) (nxt := fun x : G.Dart => x.symm))
    rw [nv_code, ns_code] at h
    exact runsWithin_mono h (by omega) (by omega)
  refine ⟨μ, hrun, hiff, fun neg _ => ⟨?_, hsearch _⟩, ?_, ?_⟩
  · -- the glue
    have h := DW.dw_runsWithin (dEnc_dwIn (X := X) hcol (neg := neg) hbl hμle)
    rw [dout_dwIn hdart, hd_dwIn, ns_dwIn] at h
    rw [hb]
    exact runsWithin_mono h le_rfl (by omega)
  · -- the decision
    by_cases hex : ∃ M : G.Subgraph, M.IsPerfectMatching
    · have hpm : Matching.HasPM (gcode G col) := (hasPM_gcode_iff hcol hdart).2 hex
      obtain ⟨M, hM, hMμ⟩ := perfectMatching_of_code hcol hdart hμ (hp hpm)
      obtain ⟨h0, h1⟩ := arcμ_eq hcol hMμ
      obtain ⟨-, -, hdec, -⟩ := X.decideUnenclosed_runsWithin hcol hM
      rw [h0, h1, hdec, (hiff.2 hex)]
      simp
    · have hU : X.Unenclosed := fun M _ hM => absurd ⟨M, hM⟩ hex
      have h0 : Matching.answer (gcode G col) = [0] := by
        rcases hans with h | h
        · exact absurd (hiff.1 h) hex
        · exact h
      exact ⟨fun _ => Or.inl h0, fun _ => hU⟩
  · -- the cost
    have hns : ns (gcode G col) = Fintype.card G.Dart := ns_code
    have hsq : Nat.sqrt (nv (gcode G col)) ≤ Nat.sqrt (Fintype.card V) := Nat.sqrt_le_sqrt hN
    have h1 : HK.hkCost (gcode G col) ≤ 640 * Fintype.card V + 100 := by
      unfold HK.hkCost; rw [hns]; omega
    have h2 := Nat.mul_le_mul h1 (show 2 * Nat.sqrt (nv (gcode G col)) + 3 ≤
      2 * Nat.sqrt (Fintype.card V) + 3 by omega)
    omega

end pipeline

end Skeleton

end ClarFries
