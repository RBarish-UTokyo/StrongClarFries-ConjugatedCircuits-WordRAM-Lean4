module

public import PlanarFlow.BKMNW.PmDec
public import PlanarFlow.BKMNW.PrFinal

/-!
# Maximum bipartite matching in plane graphs by the BKMNW program: the pipeline

Three fixed programs, each reading the output of the previous one, compute a maximum matching of
a plane bipartite graph `d` (`PmP.PmIn d`) and decide whether it has a perfect matching:

1. the encoder `PmP.encP` on `d` prints the matching network `PmP.penc d` (`40 N + 42 K + 30`
   steps);
2. **any** program meeting the maximum-flow specification `MaxFlowMachine'`
   (`PmP.MaxFlowMachineTW prog cT cW k`, the body of `MaxFlowMachine'` with its program named and
   separate constants for the time and the word size) on `penc d` prints a maximum flow
   `p ++ Z :: q` (`cT (N + 4K + 1)(⌊log₂ (N + 2K)⌋ + 1)³` steps);
3. the decoder `PmP.decP` on `d ++ p ++ Z :: q` prints `[b] ++ μ` (`30 N + 14 K + 29` steps):
   `μ v = w + 1` iff `v` is matched to `w`, `b = 1` iff a perfect matching exists.

Here `N` is the number of darts and `K` the number of vertices of `d`.

* `PmP.word_le_of_runsWithin`: the words a run prints are at most its word bound.
* `PmP.penc_mEnc`, `PmP.size'_penc_le`: `penc d` is a maximum-flow input, of size at most
  `2N + 6K + 2`.
* `PmP.pm_pipeline`: **the pipeline**.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PlanarFlow

namespace BKMNW

namespace PmP

open WordRAM WordRAM.Machine Finset Feas CombMap

/-! ### The maximum-flow specification with a named program and constants -/

/-- **The body of `MaxFlowMachine'` with separate constants**: `cT` in the step bound
`cT (n + K + 1)(⌊log₂ n⌋ + 1)³`, `cW` in the word-size hypothesis `cW (7 · size)^k ≤ W`. -/
def MaxFlowMachineTW (prog : Program) (cT cW k : ℕ) : Prop :=
  ∀ (d : List ℕ) (W : ℕ) (he : Feas.MEnc' d W),
    cW * (7 * Feas.size' d) ^ k ≤ W →
    ∃ (p : List ℕ) (Z : ℕ) (q : List ℕ), p.length = Feas.nd d ∧
      Feas.IsSTFlow' he.wf (fun x => ((q.getD (p.getD x 0) 0 : ℕ) : ℤ) - Z) ∧
      (∀ g, Feas.IsSTFlow' he.wf g →
        Feas.stValue' he.wf g ≤
          Feas.stValue' he.wf (fun x => ((q.getD (p.getD x 0) 0 : ℕ) : ℤ) - Z)) ∧
      RunsWithin prog (Feas.inp d) W
        (cT * (Feas.nd d + Feas.nv d + 1) * (Nat.log 2 (Feas.nd d) + 1) ^ 3) (p ++ Z :: q)

/-! ### The words of the output of a run -/

theorem run_succ' (prog : Program) (P : Input) (i : ℕ) (c : Config) :
    run prog P (i + 1) c = (run prog P i c).bind (step prog P) := by
  induction i generalizing c with
  | zero => simp [run]
  | succ i ih =>
    rw [run]
    cases hs : step prog P c with
    | none => simp [run, hs]
    | some c' => simp only [Option.bind_some]; rw [ih, run, hs, Option.bind_some]

theorem step_output {prog : Program} {P : Input} {c c' : Config}
    (h : step prog P c = some c') : c'.output = c.output ∨ ∃ a, c'.output = c.output ++ [c.nreg a] := by
  unfold step at h
  split at h
  · simp at h
  · rename_i ins _
    cases ins <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
      first
      | (subst h; left; rfl)
      | (subst h; right; exact ⟨_, rfl⟩)
      | (split at h
         · simp at h
         · simp only [Option.some.injEq] at h; subst h; left; rfl)

/-- **The words printed by a run are at most its word bound.** -/
theorem word_le_of_runsWithin {prog : Program} {P : Input} {W s : ℕ} {out : List ℕ}
    (h : RunsWithin prog P W s out) (i : ℕ) : Feas.word out i ≤ W := by
  obtain ⟨k, -, hw, c, hc, -, hout⟩ := h
  have key : ∀ j ≤ k, ∀ c, run prog P j initConfig = some c → ∀ x ∈ c.output, x ≤ W := by
    intro j
    induction j with
    | zero => intro _ c hc x hx; simp [run, initConfig] at hc; subst hc; simp at hx
    | succ j ih =>
      intro hj c hc x hx
      rw [run_succ'] at hc
      obtain ⟨c₀, hc₀, hw₀⟩ := hw j (by omega)
      rw [hc₀] at hc
      simp only [Option.bind_some] at hc
      rcases step_output hc with e | ⟨a, e⟩
      · rw [e] at hx; exact ih (by omega) c₀ hc₀ x hx
      · rw [e] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact ih (by omega) c₀ hc₀ x hx
        · simp only [List.mem_singleton] at hx; rw [hx]; exact hw₀.1 a
  unfold Feas.word
  rw [List.getD_eq_getElem?_getD]
  cases hi : out[i]? with
  | none => simp
  | some x =>
    simp only [Option.getD_some]
    exact key k le_rfl c hc x (by rw [hout]; exact List.mem_of_getElem? hi)

/-! ### The network is a maximum-flow input -/

section net

variable {d : List ℕ} (h : PmIn d)
include h

/-- **`penc d` is a maximum-flow input.** -/
theorem penc_mEnc {W : ℕ} (hW : pnd d + nf d ≤ W) : Feas.MEnc' (penc d) W :=
  ⟨penc_wf h, penc_isPlane h, penc_rotT h, penc_faceT h, penc_disj h,
    fun i => (penc_word_le h i).trans hW⟩

/-- **The size of `penc d`** is at most `2N + 6K + 2`. -/
theorem size'_penc_le : Feas.size' (penc d) ≤ 2 * nd d + 6 * nv d + 2 := by
  unfold Feas.size'
  rw [nd_penc, nv_penc]
  have : ∑ i ∈ Finset.range (pnd d), cp (penc d) i ≤ ∑ _i ∈ Finset.range (pnd d), 1 :=
    Finset.sum_le_sum fun i hi => cp_penc_le h (by rw [nd_penc]; exact Finset.mem_range.1 hi)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at this
  unfold pnd at *; omega

end net

/-! ### The pipeline -/

/-- **Maximum bipartite matching in plane graphs by three fixed programs** (the encoder, any
maximum-flow program meeting `MaxFlowMachineTW prog cT cW k`, the decoder), each reading the
output of the previous one. For a plane bipartite graph `d` with `N` darts, `K` vertices and `F`
faces and a word size `W` at least the words of `d`, `5(N + 2K) + F + 8` and
`cW (7 (2N + 6K + 2))^k`:

* the encoder prints `penc d` within `40 N + 42 K + 30` steps;
* the maximum-flow program on `penc d` prints some `out` within
  `cT (N + 4K + 1)(⌊log₂ (N + 2K)⌋ + 1)³` steps;
* the decoder on `d ++ out` prints `dout d out = [b] ++ μ` within `30 N + 14 K + 29` steps, at
  the word size `W + 6N + 4K + 6`;
* `μ v ≤ K`; `μ v = w + 1` implies `μ w = v + 1` and a dart joins `v` and `w`; `b ≤ 1`, and
  `b = 1` iff the graph has a perfect matching (`BKMNW.IsPerfect`), iff every `μ v ≠ 0`. -/
theorem pm_pipeline {prog : Program} {cT cW k : ℕ} (hMF : MaxFlowMachineTW prog cT cW k)
    {d : List ℕ} (h : PmIn d) {W : ℕ} (hwd : ∀ i, word d i ≤ W) (hW1 : 5 * pnd d + nf d + 8 ≤ W)
    (hW2 : cW * (7 * (2 * nd d + 6 * nv d + 2)) ^ k ≤ W) :
    ∃ out : List ℕ,
      RunsWithin encP (inp d) W (40 * nd d + 42 * nv d + 30) (penc d) ∧
      RunsWithin prog (Feas.inp (penc d)) W
        (cT * (nd d + 4 * nv d + 1) * (Nat.log 2 (nd d + 2 * nv d) + 1) ^ 3) out ∧
      RunsWithin decP (inp (d ++ out)) (W + 6 * nd d + 4 * nv d + 6)
        (30 * nd d + 14 * nv d + 29) (dout d out) ∧
      (∀ v, dmu d out v ≤ nv d) ∧
      (∀ v w, dmu d out v = w + 1 → dmu d out w = v + 1 ∧
        ∃ j < nd d, (tl d j = v ∧ hdW d j = w) ∨ (tl d j = w ∧ hdW d j = v)) ∧
      dbit d out ≤ 1 ∧
      (dbit d out = 1 ↔ ∀ v < nv d, dmu d out v ≠ 0) ∧
      (dbit d out = 1 ↔ ∃ Mt, IsPerfect (map h.wf) (wht d) Mt) := by
  classical
  have hp : pnd d = nd d + 2 * nv d := rfl
  have he := penc_mEnc h (W := W) (by omega)
  have hsz : cW * (7 * Feas.size' (penc d)) ^ k ≤ W :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
      have := size'_penc_le h; omega) _)) hW2
  obtain ⟨p, Z, q, hpl, hflow, hmax, hrun⟩ := hMF (penc d) W he hsz
  rw [nd_penc] at hpl
  set out := p ++ Z :: q with hout
  set f : Fin (nd (penc d)) → ℤ := fun x => ((q.getD (p.getD x 0) 0 : ℕ) : ℤ) - Z with hf
  -- the flow is a maximum flow
  have hF : IsFlow (map (penc_wf h)) (ucap (penc d)) (srcP d) (snkP d) f :=
    ⟨⟨hflow.antisymm, hflow.le_cap⟩, hflow.conserve⟩
  have hM : ∀ g, IsFlow (map (penc_wf h)) (ucap (penc d)) (srcP d) (snkP d) g →
      val (map (penc_wf h)) (srcP d) g ≤ val (map (penc_wf h)) (srcP d) f := fun g hg =>
    hmax g ⟨hg.antisymm, hg.le_cap, hg.conserve⟩
  obtain ⟨hmt, -, hperf⟩ := penc_match h hF hM
  -- the darts carrying one unit
  have hmem : ∀ j (hj : j < nd d), dC d out j ↔ (⟨j, hj⟩ : Fin (nd d)) ∈ mt h f := by
    intro j hj
    rw [hout, dC_iff (q := q) (Z := Z) hpl j (by omega)]
    unfold mt
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and]
    rfl
  have hC : ∀ j < nd d, ∀ i < nd d, dC d out j → dC d out i →
      (tl d j = tl d i ∨ hdW d j = hdW d i) → j = i := by
    intro j hj i hi hcj hci e
    have h1 := (hmem j hj).1 hcj
    have h2 := (hmem i hi).1 hci
    rcases e with e | e
    · exact congrArg Fin.val (hmt.2.1 _ h1 _ h2 (Fin.ext e))
    · exact congrArg Fin.val (hmt.2.2 _ h1 _ h2 (Fin.ext e))
  -- the words of the flow
  have hwo : ∀ i, word out i ≤ W := word_le_of_runsWithin hrun
  have hD : DIn d out (W + 6 * nd d + 4 * nv d + 6) :=
    ⟨h, fun i => (hwd i).trans (by omega), fun i => by have := hwo i; omega⟩
  have hall := dmu_all_iff h hC
  have hbit : dbit d out = 1 ↔ ∀ v < nv d, dmu d out v ≠ 0 := by
    unfold dbit; split_ifs with hb
    · exact ⟨fun _ => hb, fun _ => rfl⟩
    · exact ⟨fun h' => absurd h' (by norm_num), fun h' => absurd h' hb⟩
  refine ⟨out, encP_runsWithin ⟨h, hwd, by omega⟩, ?_, decP_runsWithin hD,
    fun v => mK_le d out h.wf _ le_rfl v, fun v w hvw => dmu_spec h hC hvw,
    by unfold dbit; split_ifs <;> omega, hbit, ?_⟩
  · rw [nd_penc, nv_penc] at hrun
    unfold pnd at hrun
    convert hrun using 3; ring
  · rw [hbit, hall, hperf]
    constructor
    · intro H
      refine ⟨hmt, fun v hv => ?_, fun v hv => ?_⟩
      · obtain ⟨j, hj, hcj, e⟩ := (H v v.2).1 hv
        exact ⟨⟨j, hj⟩, (hmem j hj).1 hcj, Fin.ext e⟩
      · obtain ⟨j, hj, hcj, e⟩ := (H v v.2).2 hv
        exact ⟨⟨j, hj⟩, (hmem j hj).1 hcj, Fin.ext e⟩
    · rintro ⟨-, H1, H2⟩ v hv
      refine ⟨fun hb => ?_, fun hb => ?_⟩
      · obtain ⟨i, hi, e⟩ := H1 ⟨v, hv⟩ hb
        exact ⟨i, i.2, (hmem i i.2).2 hi, congrArg Fin.val e⟩
      · obtain ⟨i, hi, e⟩ := H2 ⟨v, hv⟩ hb
        exact ⟨i, i.2, (hmem i i.2).2 hi, congrArg Fin.val e⟩

end PmP

end BKMNW

end PlanarFlow
