module

public import ClarFries.Decide.BkmnwIn

/-!
# The bipartite decision in `O(n log³ n)` by maximum flow: the pipeline

The decision of `ClarFries.Skeleton.bipartite_pipeline` with the maximum-flow algorithm of
Borradaile, Klein, Mozes, Nussbaum and Wulff-Nilsen in place of Hopcroft–Karp. Five fixed
programs (six runs), each reading the output of the previous one:

1. the encoder `PlanarFlow.BKMNW.PmP.encP` on the drawing `X.bkIn col` prints the matching
   network (a pendant edge at every atom, unit capacities from white to black, the pendant
   neighbours of the white atoms the sources, those of the black atoms the sinks);
2. **the maximum-flow program** `prog` of `MaxFlowMachine'` prints a maximum flow `out`;
3. the decoder `PlanarFlow.BKMNW.PmP.decP` on `X.bkIn col ++ out` prints
   `Matching.answer ++ μ`, the same words as Hopcroft–Karp prints: `b = 1` iff a Kekulé
   structure exists, and then `μ` encodes one;
4. the glue `DW.dw` and 5. the two searches `Search.search`, as after Hopcroft–Karp.

The theorem is **conditional on the maximum-flow specification** with named program and constants
(`PlanarFlow.BKMNW.PmP.MaxFlowMachineTW prog cT cW k`, the body of `MaxFlowMachine'` with a time
constant `cT` and a word constant `cW`); `ClarFries/Decide/BipartiteFlow.lean` applies it to the
program of `PlanarFlow.BKMNW.Pp.maxFlowMachine_holds`.

## Main results

* `ClarFries.Skeleton.bipartite_pipeline_bkmnw`: **the pipeline**; for `n` atoms and `D ≤ 3n`
  darts, every word size `W ≥ 28 n + 8` with `cW (84 n + 14)^k ≤ W` (`W + 6D + 4n + 6` for the
  decoder), all six runs take at most `(448 cT + 770)(n + 1)(⌊log₂ n⌋ + 1)³` steps:
  `O(n log³ n)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset Code WordRAM WordRAM.Machine HexSystem
open PlanarFlow.BKMNW.PmP (MaxFlowMachineTW encP decP penc dmu dbit pm_pipeline hdW)

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Skeleton

/-- `log₂ (5 n) ≤ log₂ n + 3`. -/
theorem log_five_le (n : ℕ) : Nat.log 2 (5 * n) ≤ Nat.log 2 n + 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  have h2 : 5 * n < 2 ^ (Nat.log 2 n + 4) := by
    rw [pow_add]; simp only [Nat.succ_eq_add_one] at h1; rw [pow_succ] at h1
    have : 2 ^ 4 = 16 := by norm_num
    rw [this]; omega
  have := Nat.log_lt_of_lt_pow (by omega) h2
  omega

/-- The cost of the six runs is `O(n log³ n)`. -/
theorem bkmnw_cost_le (c D n : ℕ) (hD : D ≤ 3 * n) :
    (40 * D + 42 * n + 30) + c * (D + 4 * n + 1) * (Nat.log 2 (D + 2 * n) + 1) ^ 3 +
        (30 * D + 14 * n + 29) + 2 * (35 * D + 34) + 2 * (49 * D + 22) ≤
      (448 * c + 770) * (n + 1) * (Nat.log 2 n + 1) ^ 3 := by
  set L := Nat.log 2 n + 1 with hL
  have hL1 : 1 ≤ L := by omega
  have hL3 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ hL1
  have hlog : Nat.log 2 (D + 2 * n) + 1 ≤ 4 * L := by
    have := Nat.log_mono_right (b := 2) (show D + 2 * n ≤ 5 * n by omega)
    have := log_five_le n
    omega
  have hcube : (Nat.log 2 (D + 2 * n) + 1) ^ 3 ≤ 64 * L ^ 3 := by
    calc (Nat.log 2 (D + 2 * n) + 1) ^ 3 ≤ (4 * L) ^ 3 := Nat.pow_le_pow_left hlog 3
      _ = 64 * L ^ 3 := by ring
  have hmf : c * (D + 4 * n + 1) * (Nat.log 2 (D + 2 * n) + 1) ^ 3 ≤
      448 * c * (n + 1) * L ^ 3 := by
    calc c * (D + 4 * n + 1) * (Nat.log 2 (D + 2 * n) + 1) ^ 3
        ≤ c * (7 * (n + 1)) * (64 * L ^ 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hcube
      _ = 448 * c * (n + 1) * L ^ 3 := by ring
  have hlin : 238 * D + 56 * n + 171 ≤ 770 * (n + 1) * L ^ 3 := by
    have : 238 * D + 56 * n + 171 ≤ 770 * (n + 1) := by omega
    calc 238 * D + 56 * n + 171 ≤ 770 * (n + 1) := this
      _ = 770 * (n + 1) * 1 := by ring
      _ ≤ 770 * (n + 1) * L ^ 3 := Nat.mul_le_mul_left _ hL3
  have e : (448 * c + 770) * (n + 1) * L ^ 3 = 448 * c * (n + 1) * L ^ 3 +
      770 * (n + 1) * L ^ 3 := by ring
  rw [e]
  omega

variable (X : Skeleton G) {col : V → ZMod 2} (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
include hcol

/-- **The bipartite decision in `O(n log³ n)` on the machine, by maximum flow**, conditional on the
maximum-flow specification `MaxFlowMachineTW prog cT cW k` (the body of `MaxFlowMachine'` with time
constant `cT` and word constant `cW`). Six runs of five fixed programs, each reading the output of
the previous one:

1. the encoder on the drawing `X.bkIn col` prints the matching network
   `penc (X.bkIn col)`, within `40 D + 42 n + 30` steps;
2. the maximum-flow program `prog` prints a maximum flow `out`, within
   `cT (D + 4 n + 1)(⌊log₂ (D + 2n)⌋ + 1)³` steps;
3. the decoder on `X.bkIn col ++ out` prints `Matching.answer ++ μ` (the words Hopcroft–Karp
   prints), within `30 D + 14 n + 29` steps;
4. for `neg ∈ {0, 1}`, the glue `DW.dw` on `X.dwIn col neg (Matching.answer ++ μ)` prints the
   code of the digraph of the darts `arcμ col μ neg`, within `35 D + 34` steps;
5. `Search.search` on each code, within `49 D + 22` steps.

`Unenclosed` holds iff no Kekulé structure exists or both searches print `[1]`. The word size is any
`W ≥ 28 n + 8` with `cW (84 n + 14)^k ≤ W` for the first two runs, `W + 6 D + 4 n + 6` for the
decoder, and as after Hopcroft–Karp for the last runs. All six runs together take at most
`(448 cT + 770)(n + 1)(⌊log₂ n⌋ + 1)³` steps (`n` atoms, `D ≤ 3 n` darts): `O(n log³ n)`. -/
theorem bipartite_pipeline_bkmnw {prog : Program} {cT cW k : ℕ}
    (hMF : MaxFlowMachineTW prog cT cW k)
    {W : ℕ} (hW : 28 * Fintype.card V + 8 ≤ W) (hWc : cW * (84 * Fintype.card V + 14) ^ k ≤ W) :
    ∃ (out : List ℕ) (μ : ℕ → ℕ),
      RunsWithin encP (PlanarFlow.Feas.inp (X.bkIn col)) W
          (40 * Fintype.card G.Dart + 42 * Fintype.card V + 30) (penc (X.bkIn col)) ∧
      RunsWithin prog (PlanarFlow.Feas.inp (penc (X.bkIn col))) W
          (cT * (Fintype.card G.Dart + 4 * Fintype.card V + 1) *
            (Nat.log 2 (Fintype.card G.Dart + 2 * Fintype.card V) + 1) ^ 3) out ∧
      RunsWithin decP (PlanarFlow.Feas.inp (X.bkIn col ++ out))
          (W + 6 * Fintype.card G.Dart + 4 * Fintype.card V + 6)
          (30 * Fintype.card G.Dart + 14 * Fintype.card V + 29)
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
      (40 * Fintype.card G.Dart + 42 * Fintype.card V + 30) +
          cT * (Fintype.card G.Dart + 4 * Fintype.card V + 1) *
            (Nat.log 2 (Fintype.card G.Dart + 2 * Fintype.card V) + 1) ^ 3 +
          (30 * Fintype.card G.Dart + 14 * Fintype.card V + 29) +
          2 * (35 * Fintype.card G.Dart + 34) + 2 * (49 * Fintype.card G.Dart + 22) ≤
        (448 * cT + 770) * (Fintype.card V + 1) * (Nat.log 2 (Fintype.card V) + 1) ^ 3 := by
  classical
  have hdart := X.exists_dart
  have hD := X.card_dart_le_three
  have hF := X.card_blocks_le
  have hnB := X.nB_eq
  have hnv : nv (gcode G col) = nB G := nv_code
  have hpm := X.bkIn_pmIn col hcol
  have hnd0 : PlanarFlow.Feas.nd (X.bkIn col) = Fintype.card G.Dart := nd_bkIn
  have hnv0 : PlanarFlow.Feas.nv (X.bkIn col) = Fintype.card V := by rw [nv_bkIn, hnB]
  have hnf0 : PlanarFlow.Feas.nf (X.bkIn col) ≤ Fintype.card G.Dart := by
    rw [nf_bkIn]; exact Fintype.card_le_of_surjective _ X.bkRot.face_surjective
  have hwd : ∀ i, PlanarFlow.Feas.word (X.bkIn col) i ≤ W := fun i =>
    (X.bkIn_word_le col i).trans (by omega)
  have hW1 : 5 * PlanarFlow.BKMNW.PmP.pnd (X.bkIn col) + PlanarFlow.Feas.nf (X.bkIn col) + 8 ≤ W := by
    unfold PlanarFlow.BKMNW.PmP.pnd; omega
  have hW2 : cW * (7 * (2 * PlanarFlow.Feas.nd (X.bkIn col) + 6 * PlanarFlow.Feas.nv (X.bkIn col) +
      2)) ^ k ≤ W :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hWc
  obtain ⟨out, h1, h2, h3, hle, hspec, hb1, hball, hbperf⟩ := pm_pipeline hMF hpm hwd hW1 hW2
  rw [hnd0, hnv0] at h1 h2 h3
  set μ := dmu (X.bkIn col) out with hμ
  -- the answer bit
  have hperf : dbit (X.bkIn col) out = 1 ↔ ∃ M : G.Subgraph, M.IsPerfectMatching :=
    hbperf.trans (X.bkIn_perfect_iff col hcol)
  have hans : Matching.answer (gcode G col) = [dbit (X.bkIn col) out] := by
    unfold Matching.answer
    rw [← hasPM_gcode_iff hcol hdart] at hperf
    split_ifs with h
    · rw [hperf.2 h]
    · have : dbit (X.bkIn col) out ≠ 1 := fun h' => h (hperf.1 h')
      congr 1; omega
  have hiff : Matching.answer (gcode G col) = [1] ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
    rw [hans]; simpa using hperf
  -- the mates
  have htl : ∀ x : G.Dart, PlanarFlow.Feas.tl (X.bkIn col) (dNum x) = anum G x.fst := tl_bkIn
  have hhd : ∀ x : G.Dart, hdW (X.bkIn col) (dNum x) = anum G x.snd := fun x => by
    unfold hdW; rw [rv_bkIn, tl_bkIn]; rfl
  have hmate : ∀ a w, μ (anum G a) = w + 1 →
      ∃ b, w = anum G b ∧ G.Adj a b ∧ μ (anum G b) = anum G a + 1 := by
    intro a w haw
    obtain ⟨hwa, j, hj, hj'⟩ := hspec _ _ haw
    rw [hnd0] at hj
    obtain ⟨x, rfl⟩ : ∃ x : G.Dart, (dNum x : ℕ) = j := ⟨dNum.symm ⟨j, hj⟩, by simp⟩
    rw [htl, hhd] at hj'
    rcases hj' with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have := X.anum_injective e1; subst this
      exact ⟨x.snd, e2.symm, x.adj, by rw [e2]; exact hwa⟩
    · have := X.anum_injective e2; subst this
      exact ⟨x.fst, e1.symm, x.adj.symm, by rw [e1]; exact hwa⟩
  have hμle : ∀ v, μ v ≤ nv (gcode G col) := fun v => by
    have := hle v; rw [hnv, hnB]; rwa [hnv0] at this
  have hbl : dbit (X.bkIn col) out ≤ 1 := hb1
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
  have hdec : Matching.answer (gcode G col) ++ (List.range (nv (gcode G col))).map μ =
      PlanarFlow.BKMNW.PmP.dout (X.bkIn col) out := by
    rw [hans, PlanarFlow.BKMNW.PmP.dout, hnv, nv_bkIn]; rfl
  refine ⟨out, μ, h1, h2, by rw [hdec]; exact h3, hiff, fun neg _ => ⟨?_, hsearch _⟩, ?_,
    bkmnw_cost_le cT _ _ hD⟩
  · -- the glue
    have h := DW.dw_runsWithin (dEnc_dwIn (X := X) hcol (neg := neg) hbl hμle)
    rw [dout_dwIn hdart, hd_dwIn, ns_dwIn] at h
    rw [hans]
    exact runsWithin_mono h le_rfl (by omega)
  · -- the decision
    by_cases hex : ∃ M : G.Subgraph, M.IsPerfectMatching
    · have hall : ∀ a, ∃ b, G.Adj a b ∧ μ (anum G a) = anum G b + 1 := by
        intro a
        have hb : dbit (X.bkIn col) out = 1 := hperf.2 hex
        have hne := hball.1 hb (anum G a) (by rw [hnv0, ← hnB]; exact X.anum_lt_nB a)
        obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero hne
        obtain ⟨b, rfl, hab, -⟩ := hmate a w hw
        exact ⟨b, hab, hw⟩
      let M : G.Subgraph :=
        { verts := Set.univ
          Adj := fun a b => G.Adj a b ∧ μ (anum G a) = anum G b + 1
          adj_sub := fun h => h.1
          edge_vert := fun _ => Set.mem_univ _
          symm := ⟨fun a b ⟨h, h'⟩ => ⟨h.symm, by
            obtain ⟨b', e, -, h''⟩ := hmate a _ h'
            rw [X.anum_injective e]; exact h''⟩⟩ }
      have hM : M.IsPerfectMatching := by
        rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
        intro a
        obtain ⟨b, hab, hb⟩ := hall a
        refine ⟨b, ⟨hab, hb⟩, fun b' hb' => X.anum_injective ?_⟩
        have := hb'.2; rw [hb] at this; omega
      have hMμ : ∀ x : G.Dart, M.Adj x.fst x.snd ↔ μ (anum G x.fst) = anum G x.snd + 1 :=
        fun x => ⟨fun h => h.2, fun h => ⟨x.adj, h⟩⟩
      obtain ⟨h0, h1⟩ := arcμ_eq hcol hMμ
      obtain ⟨-, -, hdec', -⟩ := X.decideUnenclosed_runsWithin hcol hM
      rw [h0, h1, hdec', hiff.2 hex]
      simp
    · have hU : X.Unenclosed := fun M _ hM => absurd ⟨M, hM⟩ hex
      have h0 : Matching.answer (gcode G col) = [0] := by
        rw [hans]
        have : dbit (X.bkIn col) out ≠ 1 := fun h' => hex (hperf.1 h')
        congr 1; omega
      exact ⟨fun _ => Or.inl h0, fun _ => hU⟩

end Skeleton

end ClarFries
