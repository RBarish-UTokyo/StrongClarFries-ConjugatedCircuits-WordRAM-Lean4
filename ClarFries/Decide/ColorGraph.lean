module

public import ClarFries.Decide.Color
public import ClarFries.Decide.BipartitePipeline

/-!
# 2-colouring the graph of a skeleton on the machine

The graph of a skeleton without a colouring is encoded as the code of `ClarFries/Decide/Kekule.lean`
with all flags and weights `0` (`Code.ucode`). If the graph has a proper 2-colouring, the program
`Color.color` on `ucode G` prints `gcode G col` for a proper 2-colouring `col`
(`Code.color_gcode`), the input of the matching programs.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

namespace Code

open Finset WordRAM WordRAM.Machine

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The code of the graph `G` without a colouring: all flags and weights `0`. -/
noncomputable abbrev ucode (G : SimpleGraph V) [DecidableRel G.Adj] : List ℕ :=
  code (gblk (G := G)) (fun x : G.Dart => x.symm) (fun _ => 0) (fun _ => 0)

section
variable (fv : Finset G.Dart → ℕ) (wv : G.Dart → ℕ)

/-- Adjacency in a code of the graph. -/
theorem adj_code_iff {u w : ℕ} :
    Color.Adj (code (gblk (G := G)) (fun x : G.Dart => x.symm) fv wv) u w ↔
      ∃ x : G.Dart, bnum gblk (gblk x) = u ∧ bnum gblk (gblk x.symm) = w := by
  classical
  have hmem : ∀ x : G.Dart, x ∈ gblk x := gblk_mem
  have hblk : ∀ x y : G.Dart, y ∈ gblk x → gblk y = gblk x := fun _ _ h => gblk_eq h
  constructor
  · rintro ⟨hu, i, h1, h2, rfl⟩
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
    refine ⟨by rw [nv_code]; exact bnum_lt (mem_blocks x), bslot gblk x, ?_, ?_,
      tgt_code hmem hblk x⟩
    · rw [off_code (bnum_lt (mem_blocks x)).le]; exact Nat.le_add_right _ _
    · rw [off_code (bnum_lt (mem_blocks x))]; exact bslot_lt_succ hmem hblk x

/-- The words of a code of the graph off the flags do not depend on the flags. -/
theorem cw_flag {fv' : Finset G.Dart → ℕ} {i : ℕ}
    (hi : ¬ (2 ≤ i ∧ i < 2 + (blocks (gblk (G := G))).card)) :
    cw (gblk (G := G)) (fun x : G.Dart => x.symm) fv wv i =
      cw (gblk (G := G)) (fun x : G.Dart => x.symm) fv' wv i := by
  unfold cw
  split_ifs <;> first | rfl | omega

end

/-- **The uncoloured code is a well-formed input of the colouring program.** -/
theorem cEnc_ucode {W : ℕ} (hW : 4 * nv (ucode G) + 2 * ns (ucode G) + 4 ≤ W) :
    Color.CEnc (ucode G) W where
  word_le i := by
    have hmem : ∀ x : G.Dart, x ∈ gblk x := gblk_mem
    have hblk : ∀ x y : G.Dart, y ∈ gblk x → gblk y = gblk x := fun _ _ h => gblk_eq h
    have := word_code_le (nxt := fun x : G.Dart => x.symm) (fv := fun _ => 0)
      (wv := fun _ => 0) hmem hblk (fun _ => by omega) (fun _ => by omega) i
    exact this.trans (by rw [nv_code, ns_code] at hW; omega)
  size := by omega
  len := by rw [length_code, nv_code, ns_code]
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
  symm u w h := by
    obtain ⟨x, rfl, rfl⟩ := (adj_code_iff _ _).1 h
    exact (adj_code_iff _ _).2 ⟨x.symm, rfl, by rw [SimpleGraph.Dart.symm_symm]⟩

/-- The parity of a 2-colouring of the atoms, on the vertices of the code. -/
noncomputable def cpar (G : SimpleGraph V) [DecidableRel G.Adj] (col0 : V → ZMod 2) (u : ℕ) :
    ℕ := by
  classical exact if h : ∃ x : G.Dart, bnum gblk (gblk x) = u then (col0 h.choose.fst).val else 0

theorem cpar_eq (col0 : V → ZMod 2) (x : G.Dart) :
    cpar G col0 (bnum gblk (gblk x)) = (col0 x.fst).val := by
  classical
  have h : ∃ y : G.Dart, bnum gblk (gblk y) = bnum gblk (gblk x) := ⟨x, rfl⟩
  unfold cpar
  split_ifs
  rw [bnum_gblk_inj h.choose_spec]

/-- **A proper 2-colouring of the atoms is a 2-colouring of the code.** -/
theorem bip_ucode {col0 : V → ZMod 2} (hcol0 : ∀ u v, G.Adj u v → col0 u ≠ col0 v) :
    Color.Bip (ucode G) (cpar G col0) := by
  intro u w h
  obtain ⟨x, rfl, rfl⟩ := (adj_code_iff _ _).1 h
  rw [cpar_eq, cpar_eq]
  show ((col0 x.fst).val + (col0 x.snd).val) % 2 = 1
  have := hcol0 _ _ x.adj
  generalize col0 x.fst = p at this
  generalize col0 x.snd = q at this
  revert p q; decide

/-- The colouring of the atoms read from colours `1` and `2` of the vertices of the code. -/
noncomputable def colOf (G : SimpleGraph V) [DecidableRel G.Adj] (col : ℕ → ℕ) (a : V) : ZMod 2 :=
  if col (anum G a) = 1 then 0 else 1

variable (hdart : ∀ a : V, ∃ x : G.Dart, x.fst = a)
include hdart

theorem anum_lt_ucode (a : V) : anum G a < nv (ucode G) := by
  obtain ⟨x, rfl⟩ := hdart a
  rw [nv_code]; exact bnum_lt (mem_blocks x)

/-- **The output of the colouring program is the code of the graph with a 2-colouring.** -/
theorem colOut_ucode {col : ℕ → ℕ} (h12 : ∀ g < nv (ucode G), col g = 1 ∨ col g = 2) :
    Color.colOut (ucode G) col = gcode G (colOf G col) := by
  classical
  apply List.ext_getElem
  · simp only [Color.colOut, List.length_map, List.length_range, length_code, nv_code, ns_code]
  · intro i h₁ h₂
    simp only [Color.colOut, List.length_map, List.length_range] at h₁
    have hR : (gcode G (colOf G col))[i] =
        cw gblk (fun x : G.Dart => x.symm) (gFlag (colOf G col)) (fun _ => 0) i := by
      simp only [code, List.getElem_ofFn]
    have hn : nv (ucode G) = (blocks (gblk (G := G))).card := nv_code
    have hs : ns (ucode G) = Fintype.card G.Dart := ns_code
    simp only [Color.colOut, List.getElem_map, List.getElem_range, Color.outW, hR, hn]
    rw [hn, hs] at h₁
    split_ifs with hi
    · have hv : i - 2 < nv (gcode G (colOf G col)) := by rw [nv_code]; omega
      obtain ⟨x, hx⟩ := exists_dart_of_lt (colOf G col) hv
      have hc := h12 (i - 2) (by rw [nv_code]; omega)
      have hcw : cw (gblk (G := G)) (fun x : G.Dart => x.symm) (gFlag (colOf G col))
          (fun _ => 0) i = gFlag (colOf G col) (bat (gblk (G := G)) (i - 2)) := by
        unfold cw; rw [ite_neg' (by omega), ite_neg' (by omega), ite_pos' (by omega)]
      rw [hcw, ← hx, bat_bnum (mem_blocks x), gFlag_gblk]
      unfold colOf
      rw [anum_fst, hx]
      rcases hc with hc | hc
      · simp [hc]
      · simp only [hc, OfNat.ofNat_ne_one, ↓reduceIte, one_ne_zero]
    · rw [word_code, ite_pos' h₁]
      exact cw_flag _ _ hi

/-- The colouring read from a proper colouring of the code is proper. -/
theorem colOf_proper {col : ℕ → ℕ} (h12 : ∀ g < nv (ucode G), col g = 1 ∨ col g = 2)
    (hp : ∀ u w, Color.Adj (ucode G) u w → col u ≠ col w) :
    ∀ a b, G.Adj a b → colOf G col a ≠ colOf G col b := by
  intro a b hab
  have hne := hp (anum G a) (anum G b) ((adj_code_iff _ _).2 ⟨⟨(a, b), hab⟩, rfl, rfl⟩)
  have ha := h12 _ (anum_lt_ucode hdart a)
  have hb := h12 _ (anum_lt_ucode hdart b)
  unfold colOf
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all

/-- **2-colouring the graph on the machine**: if the graph has a proper 2-colouring, the
colouring program on the uncoloured code prints the code `gcode G col` of the graph with a proper
2-colouring `col`, within `37 n + 26 m + 30` steps (`n` vertices and `m` slots of the code). -/
theorem color_gcode {col0 : V → ZMod 2} (hcol0 : ∀ u v, G.Adj u v → col0 u ≠ col0 v) {W : ℕ}
    (hW : 4 * nv (ucode G) + 2 * ns (ucode G) + 4 ≤ W) :
    ∃ col : V → ZMod 2, (∀ u v, G.Adj u v → col u ≠ col v) ∧
      RunsWithin (Stmt.compile Color.color 0 ++ [Instr.halt]) (inp (ucode G)) W
        (37 * nv (ucode G) + 26 * ns (ucode G) + 30) (gcode G col) := by
  obtain ⟨col, h12, hp, hrun⟩ := Color.color_runsWithin (cEnc_ucode hW) (bip_ucode hcol0)
  refine ⟨colOf G col, colOf_proper hdart h12 hp, ?_⟩
  rw [← colOut_ucode hdart h12]
  exact hrun

end Code

end ClarFries
