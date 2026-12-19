module

public import ClarFries.Decide.Common
public import ClarFries.Decide.MatchSpec

/-!
# Bipartite matching on the random-access machine: shared blocks

Blocks of the Hopcroft–Karp program `HK.hk` for the machine of `WordRAM`, on a graph in the
compressed form of `ClarFries/Decide/MatchSpec.lean` (atoms flagged `3` (black) and `4` (white)):
clearing the visit marks (`clearV`), putting the free black atoms in the queue (`seedV`),
dequeuing a black atom (`deq`), the start (`matchStart`), and the end (`matchTail`): the check
whether every atom is matched (`checkV`) and the output of the mates (`outV`). The printed
answer is `answer d`: `[1]` if the graph has a perfect matching (`HasPM`) and `[0]` otherwise.

## Memory

`nmem v` (`v < n`) holds the mate of `v` plus one (`0`: free); `nmem (n + w)` the visit mark of
`w`; `nmem (3n + k)` the `k`-th entry of the queue (`nmem (2n + b)` holds the levels of
Hopcroft–Karp, `ClarFries/Decide/HK.lean`).

## Registers

As in `ClarFries/Decide/Common.lean` (`r0`–`r4`, `r14`, `r16` constants); `r17 = 3`, `r18 = 4`,
`r19 = 2n`, `r20 = 3n`, `r21` whether to run another phase; `r5` the current vertex, `r6`, `r7`
the slot range, `r9`, `r10` scratch, `r11`, `r12` the tail and head of the queue, `r24` the
answer.
-/

@[expose] public section

namespace ClarFries

namespace Matching

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs Finset Code

/-! ### The program -/

/-- Phase, step 1: clear the visit marks. -/
def clearV : Stmt := block [.addN 10 2 5, .storeN 10 0, .addN 5 5 1]

/-- Phase, step 2, one vertex: enqueue it if it is a free black atom. -/
def seedV : Stmt :=
  .seq (block [.addN 10 5 14, .readIn 9 10])
    (.seq (.ifLtN 9 17 .skip (.ifLtN 9 18 (.seq (.instr (.loadN 9 5))
      (.ifLtN 0 9 .skip (block [.addN 10 20 11, .storeN 10 5, .addN 11 11 1]))) .skip))
      (.instr (.addN 5 5 1)))

/-- Phase, step 3, dequeue a black atom and read its slot range. -/
def deq : Stmt := block [.addN 10 20 12, .loadN 5 10, .addN 12 12 1, .addN 10 5 3, .readIn 6 10,
  .addN 10 10 1, .readIn 7 10]

/-- The final check, one vertex: clear the answer if it is a free atom. -/
def checkV : Stmt :=
  .seq (block [.addN 10 5 14, .readIn 9 10])
    (.seq (.ifLtN 9 17 .skip (.seq (.instr (.loadN 9 5)) (.ifLtN 0 9 .skip (.instr (.copyN 24 0)))))
      (.instr (.addN 5 5 1)))

/-- The output of the matching, one vertex: its mate plus one, or `0`. -/
def outV : Stmt := block [.loadN 9 5, .outN 9, .addN 5 5 1]

/-! ### Well-formed inputs and the state -/

/-- Well-formed inputs. -/
structure MEnc (d : List ℕ) (W : ℕ) : Prop where
  word_le : ∀ i, word d i ≤ W
  size : 4 * nv d + 2 * ns d + 4 ≤ W
  off_zero : off d 0 = 0
  off_last : off d (nv d) = ns d
  off_mono : ∀ v < nv d, off d v ≤ off d (v + 1)
  tgt_lt : ∀ i < ns d, tgt d i < nv d
  graph : GraphOK d

/-- The mate function stored in memory. -/
def mateOf (d : List ℕ) (c : Config) (v : ℕ) : ℕ := if v < nv d then c.nmem v else 0

/-- Visit mark, parent position, queue entry. -/
def vs (d : List ℕ) (c : Config) (w : ℕ) : ℕ := c.nmem (nv d + w)
def qu (d : List ℕ) (c : Config) (k : ℕ) : ℕ := c.nmem (3 * nv d + k)

/-- The second set of constant registers. -/
def Consts2 (d : List ℕ) (c : Config) : Prop :=
  c.nreg 17 = 3 ∧ c.nreg 18 = 4 ∧ c.nreg 19 = 2 * nv d ∧ c.nreg 20 = 3 * nv d ∧ c.nreg 21 = 1

/-- The constant registers are unchanged (both sets). -/
def Keeps (c c' : Config) : Prop :=
  ∀ r, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 14 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨
    r = 20 ∨ r = 21 → c'.nreg r = c.nreg r

theorem consts_of_keeps {d : List ℕ} {c c' : Config} (hC : Consts d c) (hC2 : Consts2 d c)
    (h : Keeps c c') : Consts d c' ∧ Consts2 d c' := by
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hC
  obtain ⟨h17, h18, h19, h20, h21⟩ := hC2
  exact ⟨⟨(h 0 (by omega)).trans h0, (h 1 (by omega)).trans h1, (h 2 (by omega)).trans h2,
    (h 3 (by omega)).trans h3, (h 4 (by omega)).trans h4, (h 14 (by omega)).trans h14,
    (h 16 (by omega)).trans h16⟩, (h 17 (by omega)).trans h17, (h 18 (by omega)).trans h18,
    (h 19 (by omega)).trans h19, (h 20 (by omega)).trans h20, (h 21 (by omega)).trans h21⟩

section lemmas
variable {d : List ℕ} {W : ℕ} {μ : ℕ → ℕ}

theorem gadj_lt (he : MEnc d W) {u x : ℕ} (h : GAdj d u x) : x < nv d := by
  obtain ⟨hu, i, h1, h2, rfl⟩ := h
  have := off_le_off_of_mono he.off_mono (u := u + 1) (v := nv d) hu.1 le_rfl
  rw [he.off_last] at this
  exact he.tgt_lt i (by omega)

theorem mate_black (he : MEnc d W) (hμ : IsMat d μ) {w : ℕ} (hw : IsWhite d w) (hm : μ w ≠ 0) :
    IsBlack d (μ w - 1) :=
  he.graph.bip' _ _ (hμ.2 w hm).1 hw

/-- The slots of the dequeued atoms. -/
noncomputable def scanned (d : List ℕ) (c : Config) : ℕ :=
  ∑ k ∈ range (c.nreg 12), nslots d (qu d c k)

/-- The state while clearing the visit marks. -/
structure ICl (d : List ℕ) (W : ℕ) (μ : ℕ → ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  consts : Consts d c
  consts2 : Consts2 d c
  mate : ∀ v < nv d, c.nmem v = μ v
  v_le : c.nreg 5 ≤ nv d
  clear : ∀ w < c.nreg 5, vs d c w = 0
  out : c.output = []

theorem ICl.next {c c' : Config} (hI : ICl d W μ c) (hv : c.nreg 5 < nv d)
    (hwb : WordsBounded W c') (hK : Keeps c c') (h5 : c'.nreg 5 = c.nreg 5 + 1)
    (hout : c'.output = c.output) (hmem : c'.nmem = upd c.nmem (nv d + c.nreg 5) 0) :
    ICl d W μ c' := by
  obtain ⟨hC, hC2⟩ := consts_of_keeps hI.consts hI.consts2 hK
  refine ⟨hwb, hC, hC2, fun v hv' => ?_, by omega, fun w hw => ?_, hout.trans hI.out⟩
  · rw [hmem, upd_other _ _ _ (by omega)]; exact hI.mate v hv'
  · simp only [vs, hmem, upd_apply]
    split_ifs with h
    · rfl
    · exact hI.clear w (by omega)

theorem clearV_exec (he : MEnc d W) (c : Config) (hI : ICl d W μ c) (hv : c.nreg 5 < nv d) :
    ∃ c' k, Exec (inp d) W clearV c c' k ∧ ICl d W μ c' ∧
      (nv d - c'.nreg 5) * 5 + k + 2 ≤ (nv d - c.nreg 5) * 5 := by
  have hs := he.size
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI.consts
  obtain ⟨h17, h18, h19, h20, h21⟩ := hI.consts2
  unfold clearV
  exec_block
  · config_simp; omega
  · config_simp; omega
  refine ⟨hI.next hv ‹_› (fun r hr => ?_) ?_ rfl ?_, ?_⟩
  · config_simp
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  all_goals config_simp
  · rw [h1]
  · rw [h2, h0]
  · omega

/-- The state while seeding the queue. -/
structure ISd (d : List ℕ) (W : ℕ) (μ : ℕ → ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  consts : Consts d c
  consts2 : Consts2 d c
  mate : ∀ v < nv d, c.nmem v = μ v
  ismat : IsMat d μ
  v_le : c.nreg 5 ≤ nv d
  clear : ∀ w < nv d, vs d c w = 0
  q_mem : ∀ k < c.nreg 11, IsBlack d (qu d c k) ∧ μ (qu d c k) = 0 ∧ qu d c k < c.nreg 5
  q_inj : ∀ k < c.nreg 11, ∀ l < c.nreg 11, qu d c k = qu d c l → k = l
  seed : ∀ b < c.nreg 5, IsBlack d b → μ b = 0 → ∃ k < c.nreg 11, qu d c k = b
  out : c.output = []

theorem ISd.tail_lt {c : Config} (hI : ISd d W μ c) (hv : c.nreg 5 < nv d) :
    c.nreg 11 < nv d := by
  have := sp_le_card (f := qu d c) (sp := c.nreg 11) (S := (range (nv d)).erase (c.nreg 5))
    (fun k hk => by
      simp only [mem_erase, mem_range]; have := hI.q_mem k hk; exact ⟨by omega, by omega⟩)
    hI.q_inj
  rw [card_erase_of_mem (mem_range.2 hv), card_range] at this
  omega

theorem ISd.next_push {c c' : Config} (hI : ISd d W μ c) (hv : c.nreg 5 < nv d)
    (hbl : IsBlack d (c.nreg 5)) (hz : μ (c.nreg 5) = 0) (hwb : WordsBounded W c')
    (hK : Keeps c c') (h5 : c'.nreg 5 = c.nreg 5 + 1) (h11 : c'.nreg 11 = c.nreg 11 + 1)
    (hout : c'.output = c.output)
    (hmem : c'.nmem = upd c.nmem (3 * nv d + c.nreg 11) (c.nreg 5)) : ISd d W μ c' := by
  obtain ⟨hC, hC2⟩ := consts_of_keeps hI.consts hI.consts2 hK
  have hqu : ∀ k, qu d c' k = if k = c.nreg 11 then c.nreg 5 else qu d c k := fun k => by
    simp only [qu, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hne : ∀ k < c.nreg 11, qu d c k ≠ c.nreg 5 := fun k hk h => by
    have := (hI.q_mem k hk).2.2; omega
  refine ⟨hwb, hC, hC2, fun v hv' => ?_, hI.ismat, by omega, fun w hw => ?_, fun k hk => ?_,
    fun k hk l hl => ?_, fun b hb hbb hb0 => ?_, hout.trans hI.out⟩
  · rw [hmem, upd_other _ _ _ (by omega)]; exact hI.mate v hv'
  · simp only [vs, hmem, upd_apply]
    split_ifs
    · omega
    · exact hI.clear w hw
  · rw [h11] at hk; rw [hqu, h5]
    split_ifs with h
    · exact ⟨hbl, hz, by omega⟩
    · have := hI.q_mem k (by omega); exact ⟨this.1, this.2.1, by omega⟩
  · rw [h11] at hk hl; rw [hqu, hqu]
    split_ifs with h1 h2 h2
    · omega
    · intro h; exact absurd h.symm (hne l (by omega))
    · intro h; exact absurd h (hne k (by omega))
    · exact hI.q_inj k (by omega) l (by omega)
  · rw [h5] at hb
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
    · obtain ⟨k, hk, he'⟩ := hI.seed b hb hbb hb0
      exact ⟨k, by omega, by rw [hqu]; simp only [show k ≠ c.nreg 11 by omega, ↓reduceIte, he']⟩
    · exact ⟨c.nreg 11, by omega, by rw [hqu]; simp⟩

theorem seedV_exec (he : MEnc d W) (c : Config) (hI : ISd d W μ c) (hv : c.nreg 5 < nv d) :
    ∃ c' k, Exec (inp d) W seedV c c' k ∧ ISd d W μ c' ∧
      (nv d - c'.nreg 5) * 14 + k + 2 ≤ (nv d - c.nreg 5) * 14 := by
  have hs := he.size
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI.consts
  obtain ⟨h17, h18, h19, h20, h21⟩ := hI.consts2
  have htl := hI.tail_lt hv
  have hfl : (inp d).data.getD (c.nreg 5 + c.nreg 14) 0 = flag d (c.nreg 5) := by
    simp only [inp, flag, word, h14]; congr 1; omega
  have hK : ∀ c' : Config, (∀ r, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 14 ∨ r = 16 ∨
      r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 → c'.nreg r = c.nreg r) → Keeps c c' := fun _ h => h
  -- the conclusion when nothing is enqueued
  have fin_skip : ∀ c' : Config, WordsBounded W c' → Keeps c c' →
      c'.nreg 5 = c.nreg 5 + 1 → c'.nreg 11 = c.nreg 11 → c'.nmem = c.nmem →
      c'.output = c.output → ¬ (IsBlack d (c.nreg 5) ∧ μ (c.nreg 5) = 0) → ISd d W μ c' := by
    intro c' hw hk h5 h11 hm ho hno
    obtain ⟨hC, hC2⟩ := consts_of_keeps hI.consts hI.consts2 hk
    have hqu : qu d c' = qu d c := by funext k; simp [qu, hm]
    refine ⟨hw, hC, hC2, fun v hv => hm ▸ hI.mate v hv, hI.ismat, by omega,
      fun w hw => by simp only [vs, hm]; exact hI.clear w hw, fun k hk => ?_, fun k hk l hl => ?_,
      fun b hb hbb hb0 => ?_, ho.trans hI.out⟩
    · rw [h11] at hk; rw [hqu, h5]; have := hI.q_mem k hk; exact ⟨this.1, this.2.1, by omega⟩
    · rw [h11] at hk hl; rw [hqu]; exact hI.q_inj k hk l hl
    · rw [h5] at hb
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
      · obtain ⟨k, hk, he'⟩ := hI.seed b hb hbb hb0; exact ⟨k, h11 ▸ hk, hqu ▸ he'⟩
      · exact absurd ⟨hbb, hb0⟩ hno
  unfold seedV
  refine spec_seq ?_
  exec_block
  · omega
  · exact he.word_le _
  refine spec_seq ?_
  config_simp
  simp only [hfl] at *
  by_cases hf3 : flag d (c.nreg 5) < 3
  · refine spec_ifLtN_true (by config_simp; omega) ?_
    refine spec_skip ‹_› ?_
    refine spec_instr (Exec.addN ‹_› _ _ _ (by config_simp; omega)) fun hw => ?_
    refine ⟨fin_skip _ hw (hK _ fun r hr => ?_) ?_ ?_ rfl rfl ?_, ?_⟩
    · config_simp
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals config_simp
    · rw [h1]
    · intro ⟨hb, _⟩; rw [hb.2] at hf3; omega
    · omega
  · refine spec_ifLtN_false (by config_simp; omega) ?_
    by_cases hf4 : flag d (c.nreg 5) < 4
    · have hbl : IsBlack d (c.nreg 5) := ⟨hv, by omega⟩
      refine spec_ifLtN_true (by config_simp; omega) ?_
      refine spec_seq ⟨_, 1, Exec.loadN ‹_› 9 5, ?_⟩
      have hw₂ := (Exec.loadN (P := inp d) ‹WordsBounded W _› 9 5).wb_right
      config_simp at hw₂
      config_simp
      have hmv := hI.mate _ hv
      by_cases hz : μ (c.nreg 5) = 0
      · refine spec_ifLtN_false (by config_simp; rw [hmv]; omega) ?_
        exec_block
        · config_simp; omega
        · config_simp; omega
        refine spec_instr (Exec.addN ‹_› _ _ _ (by config_simp; omega)) fun hw => ?_
        refine ⟨hI.next_push hv hbl hz hw (hK _ fun r hr => ?_) ?_ ?_ rfl ?_, ?_⟩
        · config_simp
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        all_goals config_simp
        · rw [h1]
        · rw [h1]
        · rw [h20]
        · omega
      · refine spec_ifLtN_true (by config_simp; rw [hmv]; omega) ?_
        refine spec_skip hw₂ ?_
        refine spec_instr (Exec.addN hw₂ _ _ _ (by config_simp; omega)) fun hw => ?_
        refine ⟨fin_skip _ hw (hK _ fun r hr => ?_) ?_ ?_ rfl rfl ?_, ?_⟩
        · config_simp
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        all_goals config_simp
        · rw [h1]
        · exact fun h => hz h.2
        · omega
    · refine spec_ifLtN_false (by config_simp; omega) ?_
      refine spec_skip ‹_› ?_
      refine spec_instr (Exec.addN ‹_› _ _ _ (by config_simp; omega)) fun hw => ?_
      refine ⟨fin_skip _ hw (hK _ fun r hr => ?_) ?_ ?_ rfl rfl ?_, ?_⟩
      · config_simp
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      all_goals config_simp
      · rw [h1]
      · intro ⟨hb, _⟩; rw [hb.2] at hf4; omega
      · omega

/-- The visited whites. -/
noncomputable def visited (d : List ℕ) (c : Config) : Finset ℕ := by
  classical exact (range (nv d)).filter fun w => vs d c w = 1

theorem mem_visited {c : Config} {w : ℕ} : w ∈ visited d c ↔ w < nv d ∧ vs d c w = 1 := by
  classical simp [visited]

theorem ICl.ofInit {c c' : Config} (hw : WordsBounded W c) (hC : Consts d c) (hC2 : Consts2 d c)
    (ho : c.output = []) (hwb : WordsBounded W c') (hK : Keeps c c') (h5 : c'.nreg 5 = 0)
    (hmem : c'.nmem = c.nmem) (hout : c'.output = c.output) : ICl d W (mateOf d c) c' := by
  obtain ⟨hC', hC2'⟩ := consts_of_keeps hC hC2 hK
  refine ⟨hwb, hC', hC2', fun v hv => ?_, by omega, fun w hw' => by omega, hout.trans ho⟩
  simp [mateOf, hv, hmem]

theorem ICl.toISd {c c' : Config} (hI : ICl d W μ c) (h5 : c.nreg 5 = nv d) (hμ : IsMat d μ)
    (hwb : WordsBounded W c') (hK : Keeps c c') (h5' : c'.nreg 5 = 0) (h11 : c'.nreg 11 = 0)
    (hmem : c'.nmem = c.nmem) (hout : c'.output = c.output) : ISd d W μ c' := by
  obtain ⟨hC', hC2'⟩ := consts_of_keeps hI.consts hI.consts2 hK
  refine ⟨hwb, hC', hC2', fun v hv => hmem ▸ hI.mate v hv, hμ, by omega, fun w hw => ?_,
    fun k hk => by omega, fun k hk => by omega, fun b hb => by omega, hout.trans hI.out⟩
  simp only [vs, hmem]; exact hI.clear w (by omega)

/-- The state between phases. -/
structure IPh (d : List ℕ) (W : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  consts : Consts d c
  c17 : c.nreg 17 = 3
  c18 : c.nreg 18 = 4
  c19 : c.nreg 19 = 2 * nv d
  c20 : c.nreg 20 = 3 * nv d
  ismat : IsMat d (mateOf d c)
  r21 : c.nreg 21 = 0 ∨ c.nreg 21 = 1
  cert : c.nreg 21 = 0 → ∀ ν, IsMat d ν → IsPerfect d ν → IsPerfect d (mateOf d c)
  out : c.output = []

theorem card_matchedB_le (μ : ℕ → ℕ) : (matchedB d μ).card ≤ nv d := by
  classical
  have : matchedB d μ ⊆ range (nv d) := fun x hx => mem_range.2 (mem_matchedB.1 hx).1.1
  simpa using card_le_card this

open Classical in
/-- The state of the final check; the matching `μ` is fixed. -/
structure ICk (d : List ℕ) (W : ℕ) (μ : ℕ → ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  consts : Consts d c
  c17 : c.nreg 17 = 3
  v_le : c.nreg 5 ≤ nv d
  mate : mateOf d c = μ
  r24 : c.nreg 24 = if ∀ v < c.nreg 5, IsAtom d v → μ v ≠ 0 then 1 else 0
  out : c.output = []

theorem checkV_exec (he : MEnc d W) (c : Config) (hI : ICk d W μ c) (hv : c.nreg 5 < nv d) :
    ∃ c' k, Exec (inp d) W checkV c c' k ∧ ICk d W μ c' ∧
      (nv d - c'.nreg 5) * 12 + k + 2 ≤ (nv d - c.nreg 5) * 12 := by
  classical
  have hs := he.size
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI.consts
  have h17 := hI.c17
  have hfl : (inp d).data.getD (c.nreg 5 + c.nreg 14) 0 = flag d (c.nreg 5) := by
    simp only [inp, flag, word, h14]; congr 1; omega
  have hmv : c.nmem (c.nreg 5) = μ (c.nreg 5) := by
    rw [← hI.mate]; simp [mateOf, hv]
  have hstep : ∀ b : Prop, [Decidable b] → (b ↔ (IsAtom d (c.nreg 5) → μ (c.nreg 5) ≠ 0)) →
      ((∀ v < c.nreg 5 + 1, IsAtom d v → μ v ≠ 0) ↔
        (∀ v < c.nreg 5, IsAtom d v → μ v ≠ 0) ∧ b) := by
    intro b _ hb
    rw [hb]
    constructor
    · intro h; exact ⟨fun v hv => h v (by omega), h _ (by omega)⟩
    · rintro ⟨h, h'⟩ v hv
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · exact h v hv
      · exact h'
  have fin : ∀ (c' : Config) (k : ℕ), WordsBounded W c' →
      (∀ r, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 14 ∨ r = 16 ∨ r = 17 →
        c'.nreg r = c.nreg r) →
      c'.nreg 5 = c.nreg 5 + 1 → c'.nmem = c.nmem → c'.output = c.output →
      ((IsAtom d (c.nreg 5) → μ (c.nreg 5) ≠ 0) → c'.nreg 24 = c.nreg 24) →
      (¬ (IsAtom d (c.nreg 5) → μ (c.nreg 5) ≠ 0) → c'.nreg 24 = 0) → k + 2 ≤ 12 →
      ICk d W μ c' ∧ (nv d - c'.nreg 5) * 12 + k + 2 ≤ (nv d - c.nreg 5) * 12 := by
    intro c' k hw hK h5 hm ho hy hn hk
    refine ⟨⟨hw, consts_of_frame hI.consts fun r hr => hK r (by omega), (hK 17 (by omega)).trans h17,
      by omega, ?_, ?_, ho.trans hI.out⟩, by omega⟩
    · rw [← hI.mate]; funext v; simp [mateOf, hm]
    rw [h5]
    by_cases hb : IsAtom d (c.nreg 5) → μ (c.nreg 5) ≠ 0
    · rw [hy hb, hI.r24]
      exact if_congr ((hstep _ Iff.rfl).trans (and_iff_left hb)).symm rfl rfl
    · rw [hn hb]
      have : ¬ ∀ v < c.nreg 5 + 1, IsAtom d v → μ v ≠ 0 := fun h => hb (h _ (by omega))
      simp [this]
  unfold checkV
  refine spec_seq ?_
  exec_block
  · omega
  · exact he.word_le _
  refine spec_seq ?_
  config_simp
  simp only [hfl] at *
  by_cases hf3 : flag d (c.nreg 5) < 3
  · have hna : ¬ IsAtom d (c.nreg 5) := fun h => by have := h.2; omega
    refine spec_ifLtN_true (by config_simp; omega) ?_
    refine spec_skip ‹_› ?_
    refine spec_instr (Exec.addN ‹_› _ _ _ (by config_simp; omega)) fun hw => ?_
    exact fin _ _ hw (fun r hr => by
      config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (by config_simp; rw [h1]) (by config_simp) (by config_simp) (fun _ => by config_simp)
      (fun h => absurd (fun h' => absurd h' hna) h) (by omega)
  · have ha : IsAtom d (c.nreg 5) := ⟨hv, by omega⟩
    refine spec_ifLtN_false (by config_simp; omega) ?_
    refine spec_seq ⟨_, 1, Exec.loadN ‹_› 9 5, ?_⟩
    have hw₂ := (Exec.loadN (P := inp d) ‹WordsBounded W _› 9 5).wb_right
    config_simp at hw₂
    config_simp
    by_cases hz : μ (c.nreg 5) = 0
    · refine spec_ifLtN_false (by config_simp; rw [hmv]; omega) ?_
      refine spec_instr (Exec.copyN hw₂ 24 0) fun hw₃ => ?_
      refine spec_instr (Exec.addN hw₃ _ _ _ (by config_simp; omega)) fun hw => ?_
      exact fin _ _ hw (fun r hr => by
        config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by config_simp; rw [h1]) (by config_simp) (by config_simp)
        (fun h => absurd hz (h ha)) (fun _ => by config_simp; exact h0) (by omega)
    · refine spec_ifLtN_true (by config_simp; rw [hmv]; omega) ?_
      refine spec_skip hw₂ ?_
      refine spec_instr (Exec.addN hw₂ _ _ _ (by config_simp; omega)) fun hw => ?_
      exact fin _ _ hw (fun r hr => by
        config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by config_simp; rw [h1]) (by config_simp) (by config_simp) (fun _ => by config_simp)
        (fun h => absurd (fun _ => hz) h) (by omega)

end lemmas

/-! ### Correctness and cost -/

section outS
variable {d : List ℕ} {W : ℕ} {μ : ℕ → ℕ}

/-- The state while printing the matching `μ`, after the answer `b`. -/
structure IOut (d : List ℕ) (W : ℕ) (μ : ℕ → ℕ) (b : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  consts : Consts d c
  v_le : c.nreg 5 ≤ nv d
  mate : mateOf d c = μ
  out : c.output = b :: (List.range (c.nreg 5)).map μ

theorem outV_exec (he : MEnc d W) {b : ℕ} (c : Config) (hI : IOut d W μ b c)
    (hv : c.nreg 5 < nv d) :
    ∃ c' k, Exec (inp d) W outV c c' k ∧ IOut d W μ b c' ∧
      (nv d - c'.nreg 5) * 5 + k + 2 ≤ (nv d - c.nreg 5) * 5 := by
  have hs := he.size
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI.consts
  have hmv : c.nmem (c.nreg 5) = μ (c.nreg 5) := by rw [← hI.mate]; simp [mateOf, hv]
  unfold outV
  exec_block
  · config_simp; omega
  refine ⟨⟨‹_›, consts_of_frame hI.consts fun r hr => ?_, ?_, ?_, ?_⟩, ?_⟩
  · config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  all_goals config_simp
  · omega
  · rw [← hI.mate]; rfl
  · rw [hI.out, hmv, h1, List.range_succ, List.map_append]; simp
  · omega

end outS

/-- The graph has a perfect matching. -/
def HasPM (d : List ℕ) : Prop := ∃ ν, IsMat d ν ∧ IsPerfect d ν

/-- The expected output. -/
noncomputable def answer (d : List ℕ) : List ℕ := by
  classical exact [if HasPM d then 1 else 0]

section main
variable {d : List ℕ} {W : ℕ}

/-- The final check and the output of the matching. -/
def matchTail : Stmt := .seq (block [.copyN 5 0, .constN 24 1]) <| .seq (.whileLtN 5 2 checkV) <|
    .seq (.instr (.outN 24)) <| .seq (.instr (.copyN 5 0)) (.whileLtN 5 2 outV)

/-- The constants of the phases. -/
def matchStart : Stmt :=
  block [.constN 17 3, .constN 18 4, .addN 19 2 2, .addN 20 19 2, .constN 21 1]

/-- The start: constants, the empty matching. -/
theorem start_exec (he : MEnc d W) :
    ∃ c₂ k, Exec (inp d) W (.seq init matchStart) initConfig c₂ k ∧ IPh d W c₂ ∧
      c₂.nreg 21 = 1 ∧ (∀ g, c₂.nmem g = 0) ∧ k = 17 := by
  classical
  have hs := he.size
  obtain ⟨c₁, k₁, e₁, hw₁, hC₁, -, -, hm₁, ho₁, rfl⟩ :=
    init_exec_gen (by intro i; exact he.word_le i) (by omega)
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hC₁
  have hblk : ∃ c₂ k₂, Exec (inp d) W matchStart c₁ c₂ k₂ ∧ IPh d W c₂ ∧ c₂.nreg 21 = 1 ∧
      (∀ g, c₂.nmem g = 0) ∧ k₂ = 5 := by
    unfold matchStart
    exec_block
    · omega
    · omega
    · config_simp; omega
    · config_simp; omega
    · omega
    · refine ⟨⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => ?_, ?_⟩, ?_, fun g => ?_, rfl⟩
      all_goals config_simp
      · exact consts_of_frame ⟨h0, h1, h2, h3, h4, h14, h16⟩ fun r hr => by
          config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · rw [h2]; ring
      · rw [h2]; ring
      · refine ⟨fun v hv => ?_, fun v hv => ?_⟩ <;> simp [mateOf, hm₁] at hv
      · simp
      · simp at h
      · exact ho₁
      · exact hm₁ g
  obtain ⟨c₂, k₂, e₂, hI₂, h21₂, hm₂, rfl⟩ := hblk
  exact ⟨c₂, _, .seq e₁ e₂, hI₂, h21₂, hm₂, rfl⟩

/-- The end: the check and the output, from the state after the last phase. -/
theorem tail_exec (he : MEnc d W) {c₃ : Config} (hI₃ : IPh d W c₃) (h21₃ : c₃.nreg 21 = 0) :
    ∃ c' k, Exec (inp d) W matchTail c₃ c' k ∧
      c'.output = answer d ++ (List.range (nv d)).map (mateOf d c₃) ∧ k ≤ 17 * nv d + 12 := by
  classical
  have hs := he.size
  have hcert := hI₃.cert h21₃
  have hw₃ := hI₃.wb
  obtain ⟨g0, g1, g2, g3, g4, g14, g16⟩ := hI₃.consts
  have hchk0 : ∃ c₄ k₄, Exec (inp d) W (block [.copyN 5 0, .constN 24 1]) c₃ c₄ k₄ ∧
      ICk d W (mateOf d c₃) c₄ ∧ k₄ = 2 := by
    exec_block
    · omega
    · refine ⟨⟨‹_›, consts_of_frame hI₃.consts fun r hr => by
          config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
        by config_simp; exact hI₃.c17, by config_simp; omega, ?_, ?_, by config_simp; exact hI₃.out⟩,
        rfl⟩
      · funext v; simp [mateOf]
      · config_simp; rw [g0]; simp
  obtain ⟨c₄, k₄, e₄, hI₄, rfl⟩ := hchk0
  obtain ⟨c₅, k₅, e₅, hI₅, hn₅, hk₅⟩ := Exec.whileLtN_potential (a := 5) (b := 2)
    (ICk d W (mateOf d c₃)) (fun c => (nv d - c.nreg 5) * 12) (fun c h => h.wb)
    (fun c hc hlt => checkV_exec he c hc (by rwa [hc.consts.2.2.1] at hlt)) hI₄
  have h5₅ : c₅.nreg 5 = nv d := by
    have := hI₅.v_le; rw [hI₅.consts.2.2.1] at hn₅; omega
  have hw₅ := hI₅.wb
  have hiff : (∀ v < nv d, IsAtom d v → mateOf d c₃ v ≠ 0) ↔ HasPM d := by
    constructor
    · intro h; exact ⟨mateOf d c₃, hI₃.ismat, fun v hv => h v hv.1 hv⟩
    · rintro ⟨ν, hν, hνp⟩ v _ hv; exact hcert ν hν hνp v hv
  have e₆ := Exec.outN (P := inp d) hw₅ 24
  have hw₆ := e₆.wb_right
  have e₇ := Exec.copyN (P := inp d) hw₆ 5 0
  have hans : c₅.nreg 24 = if HasPM d then 1 else 0 := by
    rw [hI₅.r24, h5₅]; exact if_congr hiff rfl rfl
  have hIO : IOut d W (mateOf d c₃) (if HasPM d then 1 else 0)
      { ({ c₅ with output := c₅.output ++ [c₅.nreg 24] } : Config) with
        nreg := upd c₅.nreg 5 (c₅.nreg 0) } := by
    obtain ⟨f0, f1, f2, f3, f4, f14, f16⟩ := hI₅.consts
    refine ⟨e₇.wb_right, consts_of_frame hI₅.consts fun r hr => ?_, ?_, ?_, ?_⟩
    · config_simp; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals config_simp
    · omega
    · rw [← hI₅.mate]; rfl
    · rw [hI₅.out, hans, f0]; simp
  obtain ⟨c₈, k₈, e₈, hI₈, hn₈, hk₈⟩ := Exec.whileLtN_potential (a := 5) (b := 2)
    (IOut d W (mateOf d c₃) (if HasPM d then 1 else 0)) (fun c => (nv d - c.nreg 5) * 5)
    (fun c h => h.wb) (fun c hc hlt => outV_exec he c hc (by rwa [hc.consts.2.2.1] at hlt)) hIO
  have h5₈ : c₈.nreg 5 = nv d := by
    have := hI₈.v_le; rw [hI₈.consts.2.2.1] at hn₈; omega
  refine ⟨_, _, Exec.seq e₄ (Exec.seq e₅ (Exec.seq e₆ (Exec.seq e₇ e₈))), ?_, ?_⟩
  · rw [hI₈.out, h5₈]; simp [answer]
  · have := Nat.sub_le (nv d) (c₄.nreg 5)
    have := Nat.sub_le (nv d) (({ ({ c₅ with output := c₅.output ++ [c₅.nreg 24] } : Config) with
        nreg := upd c₅.nreg 5 (c₅.nreg 0) } : Config).nreg 5)
    omega

end main

end Matching

end ClarFries
