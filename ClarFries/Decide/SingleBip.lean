module

public import WordRAM.Machine.Copy

/-!
# The bipartite decision as one program: the machine part

The single program of the bipartite decision, for any four word programs `pc` (colouring),
`ph` (maximum matching), `pd` (the glue program) and `ps` (search), run through the
interpreter of `WordRAM/Machine/Interp.lean`, and its correctness for inputs of the form
`U ++ H ++ A` (`oneBip_exec`): `U` is the input of `pc`, `H` a code of faces and `A`
the atoms of its slots. The program

1. loads the four programs;
2. copies `U` to fresh memory and runs `pc` on it, printing `Gc`;
3. runs `ph` on `Gc`, printing `K`;
4. for `neg = 0, 1`: writes `fixH H A Gc neg ++ A ++ K` to fresh memory (`H` with the weight of
   slot `j` replaced by the colour bit of its atom, read from the flags of `Gc`, plus `neg`),
   runs `pd` on it and `ps` on what `pd` prints, keeping the first word `a_neg` printed;
5. prints `[1]` if the first word `b` of `K` and `a₀`, `a₁` are all `1`, and `[0]` otherwise.

Registers: `r0 = 0`, `r1 = 1`, `r2 = 2`; `r3 = N = U[0]`, `r4 = D = U[1]`, `r5 = |U|`,
`r6 = H[0]`, `r7 = |H|`, `r8 = |U| + |H|`, `r9` the word bound `20 D + 8` of the interpreted
runs; `r10`, `r11`, `r12` the address of `Gc`, the address and the length of `K`; `r13` the
first free address; `r14` the word `a_neg`; `r15`, `r16` the words `a₀`, `a₁`; `r29 = neg`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace ClarFries

namespace Single

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs WordRAM.Machine.Copy

/-! ### Lists -/

/-- The face code `H` with the weight of slot `j` (word `4 + 2 H[0] + 2 j`) replaced by
`(Gc[2 + A[2 j]] + neg + 1) % 2`. -/
def fixH (H A Gc : List ℕ) (neg : ℕ) : List ℕ :=
  List.ofFn (n := H.length) fun i =>
    if 4 + 2 * H.getD 0 0 ≤ (i : ℕ) ∧ ((i : ℕ) - (4 + 2 * H.getD 0 0)) % 2 = 0 then
      (Gc.getD (2 + A.getD ((i : ℕ) - (4 + 2 * H.getD 0 0)) 0) 0 + neg + 1) % 2
    else H.getD i 0

/-- The input of `pd`. -/
def dwList (H A Gc K : List ℕ) (neg : ℕ) : List ℕ := fixH H A Gc neg ++ A ++ K

/-! ### The program -/

/-- Fix the weight of slot `r40`. -/
def fixBody : Stmt := block [.addN 45 40 40, .addN 46 42 45, .readIn 47 46, .addN 46 43 47,
  .loadN 48 46, .addN 49 48 44, .modN 49 49 2, .addN 46 41 45, .storeN 46 49, .addN 40 40 1]

/-- Fix the weights of the `r4` slots. -/
def fixW : Stmt := .whileLtN 40 4 fixBody

theorem wordOnly_fixW : fixW.wordOnly = true := by decide

section fix
variable {P : Input} {W : ℕ}

/-- The invariant of `fixW`. -/
structure FInv (e : Config) (c : Config) : Prop where
  wb : WordsBounded W c
  r1 : c.nreg 1 = 1
  r2 : c.nreg 2 = 2
  le : c.nreg 40 ≤ e.nreg 4
  regs : ∀ r, r ≠ 40 → r ≠ 45 → r ≠ 46 → r ≠ 47 → r ≠ 48 → r ≠ 49 → c.nreg r = e.nreg r
  done : ∀ j < c.nreg 40, c.nmem (e.nreg 41 + 2 * j) =
    (e.nmem (e.nreg 43 + P.data.getD (e.nreg 42 + 2 * j) 0) + e.nreg 44) % 2
  frame : ∀ a, (∀ j < c.nreg 40, a ≠ e.nreg 41 + 2 * j) → c.nmem a = e.nmem a
  out : c.output = e.output

theorem fixW_exec {e : Config} (hw : WordsBounded W e) (h1 : e.nreg 1 = 1)
    (h2 : e.nreg 2 = 2) (h40 : e.nreg 40 = 0) (hinW : ∀ i, P.data.getD i 0 ≤ W)
    (hpb : e.nreg 41 + 2 * e.nreg 4 ≤ W) (hab : e.nreg 42 + 2 * e.nreg 4 ≤ W)
    (hat : ∀ j < e.nreg 4, e.nreg 43 + P.data.getD (e.nreg 42 + 2 * j) 0 < e.nreg 41)
    (hfl : ∀ j < e.nreg 4,
      e.nmem (e.nreg 43 + P.data.getD (e.nreg 42 + 2 * j) 0) + e.nreg 44 ≤ W) :
    ∃ e' k, Exec P W fixW e e' k ∧ k ≤ 12 * e.nreg 4 + 2 ∧
      (∀ j < e.nreg 4, e'.nmem (e.nreg 41 + 2 * j) =
        (e.nmem (e.nreg 43 + P.data.getD (e.nreg 42 + 2 * j) 0) + e.nreg 44) % 2) ∧
      (∀ a, (∀ j < e.nreg 4, a ≠ e.nreg 41 + 2 * j) → e'.nmem a = e.nmem a) ∧
      (∀ r, r ≠ 40 → r ≠ 45 → r ≠ 46 → r ≠ 47 → r ≠ 48 → r ≠ 49 → e'.nreg r = e.nreg r) ∧
      e'.output = e.output := by
  have hI0 : FInv (W := W) (P := P) e e :=
    ⟨hw, h1, h2, by omega, fun _ _ _ _ _ _ _ => rfl, fun j hj => by omega,
      fun _ _ => rfl, rfl⟩
  obtain ⟨c', k, ex, hI, hexit, hk⟩ := Exec.whileLtN_potential (P := P) (W := W) (a := 40)
    (b := 4) (body := fixBody) (FInv (W := W) (P := P) e)
    (fun c => 12 * (e.nreg 4 - c.nreg 40)) (fun c h => h.wb) (fun c hI ht => by
      have hw := hI.wb
      have hle := hI.le
      have r4 := hI.regs 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have r41 := hI.regs 41 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have r42 := hI.regs 42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have r43 := hI.regs 43 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have r44 := hI.regs 44 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have r1 := hI.r1
      have r2 := hI.r2
      rw [r4] at ht
      have hat' := hat _ ht
      have hfl' := hfl _ ht
      have hfr : c.nmem (e.nreg 43 + P.data.getD (e.nreg 42 + 2 * c.nreg 40) 0) =
          e.nmem (e.nreg 43 + P.data.getD (e.nreg 42 + 2 * c.nreg 40) 0) :=
        hI.frame _ (fun j _ => by omega)
      have h2j : c.nreg 40 + c.nreg 40 = 2 * c.nreg 40 := by omega
      unfold fixBody
      exec_block
      all_goals first
        | (config_simp; simp only [r41, r42, r43, r44, r1, h2j, hfr]; omega)
        | (config_simp; simp only [r41, r42, r43, r44, r1, h2j, hfr]; exact hinW _)
        | skip
      refine ⟨⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> config_simp
      · exact r1
      · exact r2
      · rw [r1]; omega
      · intro r q1 q2 q3 q4 q5 q6
        simp only [upd_apply, q1, q2, q3, q4, q5, q6, ite_false]
        exact hI.regs r q1 q2 q3 q4 q5 q6
      · intro j hj
        rw [r1] at hj
        simp only [r41, r42, r43, r44, r1, r2, h2j, hfr, upd_apply]
        by_cases hj' : j = c.nreg 40
        · subst hj'; simp
        · rw [Interp.ite_neg' (by omega)]; exact hI.done j (by omega)
      · intro a ha
        simp only [r41, h2j, upd_apply]
        rw [Interp.ite_neg' (ha _ (by rw [r1]; omega))]
        exact hI.frame a (fun j hj => ha j (by rw [r1]; omega))
      · exact hI.out
      · rw [r1]; omega) hI0
  have h40' : c'.nreg 40 = e.nreg 4 := by
    have := hI.le
    rw [hI.regs 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at hexit
    omega
  refine ⟨c', k, ex, by rw [h40] at hk; omega, fun j hj => hI.done j (by omega),
    fun a ha => hI.frame a (fun j hj => ha j (by omega)), hI.regs, hI.out⟩

end fix

/-! ### List lemmas -/

theorem getD_app_mid {U H A : List ℕ} {i : ℕ} (hi : i < H.length) :
    (U ++ H ++ A).getD (U.length + i) 0 = H.getD i 0 := by
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ hi]

theorem getD_app_right {U H A : List ℕ} (i : ℕ) :
    (U ++ H ++ A).getD (U.length + H.length + i) 0 = A.getD i 0 := by
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem length_fixH (H A Gc : List ℕ) (neg : ℕ) : (fixH H A Gc neg).length = H.length := by
  simp [fixH]

theorem getD_fixH {H A Gc : List ℕ} {neg i : ℕ} (hi : i < H.length) :
    (fixH H A Gc neg).getD i 0 =
      if 4 + 2 * H.getD 0 0 ≤ i ∧ (i - (4 + 2 * H.getD 0 0)) % 2 = 0 then
        (Gc.getD (2 + A.getD (i - (4 + 2 * H.getD 0 0)) 0) 0 + neg + 1) % 2
      else H.getD i 0 := by
  simp [fixH, List.getD_eq_getElem?_getD, hi]

theorem getD_dwList {H A Gc K : List ℕ} {neg : ℕ} (i : ℕ) :
    (dwList H A Gc K neg).getD i 0 =
      if i < H.length then (fixH H A Gc neg).getD i 0
      else if i < H.length + A.length then A.getD (i - H.length) 0
      else K.getD (i - H.length - A.length) 0 := by
  have hl := length_fixH H A Gc neg
  unfold dwList
  split_ifs with h1 h2
  · rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)]
  · have h3 : i < (fixH H A Gc neg ++ A).length := by simp; omega
    rw [List.getD_append _ _ _ _ h3, List.getD_append_right _ _ _ _ (by omega), hl]
  · have h3 : (fixH H A Gc neg ++ A).length ≤ i := by simp; omega
    rw [List.getD_append_right _ _ _ _ h3]
    simp only [List.length_append, hl, Nat.sub_sub]

theorem length_dwList (H A Gc K : List ℕ) (neg : ℕ) :
    (dwList H A Gc K neg).length = H.length + A.length + K.length := by
  simp [dwList, length_fixH]; omega

/-! ### One half: the glue program and the search for `neg` -/

/-- Build `dwList H A Gc K neg` at `r13`, run `pd` on it (loaded at `cbD`) and `ps` (loaded at
`cbS`) on what `pd` prints; keep the first printed word in `r14` and the new first free address
in `r13`. -/
def dwPart (cbD LD cbS LS : ℕ) : Stmt :=
  .seq (block [.copyN 20 5, .copyN 21 13, .copyN 22 7]) <|
  .seq copyIn <|
  .seq (block [.copyN 40 0, .addN 41 13 6, .addN 41 41 6, .constN 27 4, .addN 41 41 27,
    .copyN 42 8, .addN 43 10 2, .addN 44 29 1]) <|
  .seq fixW <|
  .seq (block [.copyN 20 8, .addN 21 13 7, .addN 22 4 4]) <|
  .seq copyIn <|
  .seq (block [.copyN 20 11, .addN 21 13 7, .addN 21 21 4, .addN 21 21 4, .copyN 22 12]) <|
  .seq copyMem <|
  .seq (block [.copyN 103 13, .addN 104 7 4, .addN 104 104 4, .addN 104 104 12]) <|
  .seq (callAt cbD LD) <|
  .seq (block [.copyN 103 28, .subN 104 105 28]) <|
  .seq (callAt cbS LS) <|
  block [.loadN 14 28, .copyN 13 105]

theorem wordOnly_dwPart (cbD LD cbS LS : ℕ) : (dwPart cbD LD cbS LS).wordOnly = true := by
  simp [dwPart, Stmt.wordOnly, block, Instr.isReal, wordOnly_callAt, wordOnly_fixW,
    wordOnly_copyIn, wordOnly_copyMem, fixW, fixBody, copyIn, copyMem]

section part
variable {P : Input} {W' : ℕ}

set_option maxHeartbeats 1000000 in
theorem dwPart_exec {pd ps : Program} {U H A Gc K c : List ℕ} {a neg Wc T3 T4 cbD LD cbS LS : ℕ}
    {e : Config} (hpd : pd.IsWord) (hps : ps.IsWord)
    (hEH : ∀ i < H.length, P.data.getD (U.length + i) 0 = H.getD i 0)
    (hEA : ∀ i < A.length, P.data.getD (U.length + H.length + i) 0 = A.getD i 0)
    (hrd : RunsWithin pd ⟨dwList H A Gc K neg, fun _ => 0⟩ Wc T3 c)
    (hrs : RunsWithin ps ⟨c, fun _ => 0⟩ Wc T4 [a])
    (hLD : Interp.progLit pd ≤ LD) (hLS : Interp.progLit ps ≤ LS)
    (hw : WordsBounded W' e) (h0 : e.nreg 0 = 0) (h1 : e.nreg 1 = 1) (h2 : e.nreg 2 = 2)
    (h5 : e.nreg 5 = U.length) (h6 : e.nreg 6 = H.getD 0 0) (h7 : e.nreg 7 = H.length)
    (h8 : e.nreg 8 = U.length + H.length) (h9 : e.nreg 9 = Wc)
    (h12 : e.nreg 12 = K.length) (h29 : e.nreg 29 = neg)
    (hHl : H.length = 3 + 2 * H.getD 0 0 + 2 * e.nreg 4) (hAl : A.length = 2 * e.nreg 4)
    (hGc : ∀ i < Gc.length, e.nmem (e.nreg 10 + i) = Gc.getD i 0)
    (hK : ∀ i < K.length, e.nmem (e.nreg 11 + i) = K.getD i 0)
    (hGcR : e.nreg 10 + Gc.length ≤ e.nreg 13) (hKR : e.nreg 11 + K.length ≤ e.nreg 13)
    (hat : ∀ j < e.nreg 4, 2 + A.getD (2 * j) 0 < Gc.length)
    (hfresh : ∀ x, e.nreg 13 ≤ x → e.nmem x = 0)
    (hcd : ∀ i < 4 * pd.length, e.nmem (cbD + i) = (Interp.progWords pd).getD i 0)
    (hcs : ∀ i < 4 * ps.length, e.nmem (cbS + i) = (Interp.progWords ps).getD i 0)
    (hcdR : cbD + 4 * pd.length ≤ e.nreg 13) (hcsR : cbS + 4 * ps.length ≤ e.nreg 13)
    (hinW : ∀ i, P.data.getD i 0 ≤ W') (hEW : U.length + H.length + A.length ≤ W')
    (hGcW : ∀ i, Gc.getD i 0 + neg + 1 ≤ W')
    (hbig : e.nreg 13 + H.length + 2 * e.nreg 4 + K.length + LD + LS + 4 * Wc + 2 * T3 + T4 +
      10 ≤ W') (k16 : 16 ≤ W') :
    ∃ e' k, Exec P W' (dwPart cbD LD cbS LS) e e' k ∧
      k ≤ 7 * H.length + 26 * e.nreg 4 + 7 * K.length + 60 * (T3 + T4) + 200 ∧
      e'.nreg 14 = a ∧ e.nreg 13 < e'.nreg 13 ∧
      e'.nreg 13 ≤ e.nreg 13 + H.length + 2 * e.nreg 4 + K.length + LD + LS + 4 * Wc +
        2 * T3 + T4 + 10 ∧
      (∀ x, e'.nreg 13 ≤ x → e'.nmem x = 0) ∧
      (∀ x < e.nreg 13, e'.nmem x = e.nmem x) ∧
      (∀ r, r < 100 → r ≠ 13 → r ≠ 14 → (r < 20 ∨ 28 < r) → (r < 40 ∨ 49 < r) →
        e'.nreg r = e.nreg r) ∧
      e'.output = e.output := by
  set R := e.nreg 13 with hR
  set D := e.nreg 4 with hD
  set F := H.getD 0 0 with hF
  -- 1: the face code
  obtain ⟨e1, k1, ex1, hk1, a20, a21, a22, hr1, hm1, ho1⟩ :
      ∃ e1 k1, Exec P W' (block [.copyN 20 5, .copyN 21 13, .copyN 22 7]) e e1 k1 ∧ k1 = 3 ∧
        e1.nreg 20 = U.length ∧ e1.nreg 21 = R ∧ e1.nreg 22 = H.length ∧
        (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → e1.nreg r = e.nreg r) ∧ e1.nmem = e.nmem ∧
        e1.output = e.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · exact h5
    · rfl
    · exact h7
    · intro r q1 q2 q3; simp [upd_apply, q1, q2, q3]
  have hw1 := ex1.wb_right
  obtain ⟨e2, k2, ex2, hk2, hm2, hf2, hr2, ho2⟩ := copyIn_exec (P := P) (W := W') hw1
    (by rw [hr1 0 (by omega) (by omega) (by omega)]; exact h0)
    (by rw [hr1 1 (by omega) (by omega) (by omega)]; exact h1)
    (by rw [a20, a22]; omega) (by rw [a21, a22]; omega) (fun i _ => hinW _)
  simp only [a20, a21, a22] at hm2 hf2
  rw [a22] at hk2
  have hw2 := ex2.wb_right
  have hr12 : ∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 →
      e2.nreg r = e.nreg r := fun r q1 q2 q3 q4 q5 q6 q7 => by
    rw [hr2 r q4 q5 q6 q7, hr1 r q1 q2 q3]
  -- 2: the weights
  obtain ⟨e3, k3, ex3, hk3, b40, b41, b42, b43, b44, hr3, hm3, ho3⟩ :
      ∃ e3 k3, Exec P W' (block [.copyN 40 0, .addN 41 13 6, .addN 41 41 6, .constN 27 4,
        .addN 41 41 27, .copyN 42 8, .addN 43 10 2, .addN 44 29 1]) e2 e3 k3 ∧ k3 = 8 ∧
        e3.nreg 40 = 0 ∧ e3.nreg 41 = R + 2 * F + 4 ∧ e3.nreg 42 = U.length + H.length ∧
        e3.nreg 43 = e.nreg 10 + 2 ∧ e3.nreg 44 = neg + 1 ∧
        (∀ r, r ≠ 27 → r ≠ 40 → r ≠ 41 → r ≠ 42 → r ≠ 43 → r ≠ 44 → e3.nreg r = e2.nreg r) ∧
        e3.nmem = e2.nmem ∧ e3.output = e2.output := by
    have q0 := hr12 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have q1 := hr12 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have q2 := hr12 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have q6 := hr12 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have q8 := hr12 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have q10 := hr12 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have q13 := hr12 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have q29 := hr12 29 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have := hGcW 0
    exec_block
    all_goals first
      | (config_simp; (try simp only [q0, q1, q2, q6, q8, q10, q13, q29, h0, h1, h2, h6, h8, h29]);
         omega)
      | skip
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp <;>
      simp only [q0, q1, q2, q6, q8, q10, q13, q29, h0, h1, h2, h6, h8, h29]
    · omega
    · intro r p1 p2 p3 p4 p5 p6; simp [upd_apply, p1, p2, p3, p4, p5, p6]
  have hw3 := ex3.wb_right
  have hD3 : e3.nreg 4 = D := by
    rw [hr3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hr12 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hflag : ∀ j < D, e3.nmem (e.nreg 10 + 2 + P.data.getD (U.length + H.length + 2 * j) 0) =
      Gc.getD (2 + A.getD (2 * j) 0) 0 := by
    intro j hj
    rw [hEA _ (by omega), hm3, hf2 _ (by have := hat j hj; omega), hm1,
      show e.nreg 10 + 2 + A.getD (2 * j) 0 = e.nreg 10 + (2 + A.getD (2 * j) 0) by omega]
    exact hGc _ (hat j hj)
  obtain ⟨e4, k4, ex4, hk4, hm4, hf4, hr4, ho4⟩ := fixW_exec (P := P) (W := W') hw3
    (by rw [hr3 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)];
        exact (hr12 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)).trans h1)
    (by rw [hr3 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)];
        exact (hr12 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)).trans h2)
    b40 (hinW) (by rw [b41, hD3]; omega) (by rw [b42, hD3]; omega)
    (fun j hj => by
      rw [hD3] at hj; rw [b43, b42, b41, hEA _ (by omega)]; have := hat j hj; omega)
    (fun j hj => by
      rw [hD3] at hj; rw [b43, b42, b44, hflag j hj]; have := hGcW (2 + A.getD (2 * j) 0)
      omega)
  simp only [hD3, b41, b42, b43, b44] at hm4 hf4 hk4
  have hw4 := ex4.wb_right
  have hr14 : ∀ r, r < 100 → (r < 20 ∨ 28 < r) → (r < 40 ∨ 49 < r) → e4.nreg r = e.nreg r := by
    intro r h q1 q2
    rw [hr4 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hr3 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hr12 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have g0 := hr14 0 (by omega) (by omega) (by omega)
  have g1 := hr14 1 (by omega) (by omega) (by omega)
  have g4 := hr14 4 (by omega) (by omega) (by omega)
  have g7 := hr14 7 (by omega) (by omega) (by omega)
  have g8 := hr14 8 (by omega) (by omega) (by omega)
  have g9 := hr14 9 (by omega) (by omega) (by omega)
  have g11 := hr14 11 (by omega) (by omega) (by omega)
  have g12 := hr14 12 (by omega) (by omega) (by omega)
  have g13 := hr14 13 (by omega) (by omega) (by omega)
  -- 3: the atoms
  obtain ⟨e5, k5, ex5, hk5, c20, c21, c22, hr5, hm5, ho5⟩ :
      ∃ e5 k5, Exec P W' (block [.copyN 20 8, .addN 21 13 7, .addN 22 4 4]) e4 e5 k5 ∧ k5 = 3 ∧
        e5.nreg 20 = U.length + H.length ∧ e5.nreg 21 = R + H.length ∧ e5.nreg 22 = 2 * D ∧
        (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → e5.nreg r = e4.nreg r) ∧ e5.nmem = e4.nmem ∧
        e5.output = e4.output := by
    exec_block
    all_goals first | (config_simp; (try simp only [g13, g7, g4]); omega) | skip
    refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · rw [g8, h8]
    · rw [g13, g7, h7]
    · rw [g4]; omega
    · intro r q1 q2 q3; simp [upd_apply, q1, q2, q3]
  have hw5 := ex5.wb_right
  obtain ⟨e6, k6, ex6, hk6, hm6, hf6, hr6, ho6⟩ := copyIn_exec (P := P) (W := W') hw5
    (by rw [hr5 0 (by omega) (by omega) (by omega), g0, h0])
    (by rw [hr5 1 (by omega) (by omega) (by omega), g1, h1])
    (by rw [c20, c22]; omega) (by rw [c21, c22]; omega) (fun i _ => hinW _)
  simp only [c20, c21, c22] at hm6 hf6 hk6
  have hw6 := ex6.wb_right
  have hr56 : ∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 →
      e6.nreg r = e4.nreg r := fun r q1 q2 q3 q4 q5 q6 q7 => by
    rw [hr6 r q4 q5 q6 q7, hr5 r q1 q2 q3]
  -- 4: the output of the matching program
  obtain ⟨e7, k7, ex7, hk7, d20, d21, d22, hr7, hm7, ho7⟩ :
      ∃ e7 k7, Exec P W' (block [.copyN 20 11, .addN 21 13 7, .addN 21 21 4, .addN 21 21 4,
        .copyN 22 12]) e6 e7 k7 ∧ k7 = 5 ∧
        e7.nreg 20 = e.nreg 11 ∧ e7.nreg 21 = R + H.length + 2 * D ∧ e7.nreg 22 = K.length ∧
        (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → e7.nreg r = e6.nreg r) ∧ e7.nmem = e6.nmem ∧
        e7.output = e6.output := by
    have q4 := hr56 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have q7 := hr56 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have q11 := hr56 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have q12 := hr56 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have q13 := hr56 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    exec_block
    all_goals first
      | (config_simp; (try simp only [q13, q7, q4, g13, g7, g4]); omega) | skip
    refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · rw [q11, g11]
    · rw [q13, q7, q4, g13, g7, g4, h7]; omega
    · rw [q12, g12, h12]
    · intro r q1 q2 q3; simp [upd_apply, q1, q2, q3]
  have hw7 := ex7.wb_right
  obtain ⟨e8, k8, ex8, hk8, hm8, hf8, hr8, ho8⟩ := copyMem_exec (P := P) (W := W') hw7
    (by rw [hr7 0 (by omega) (by omega) (by omega), hr56 0 (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega), g0, h0])
    (by rw [hr7 1 (by omega) (by omega) (by omega), hr56 1 (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega), g1, h1])
    (by rw [d20, d22]; omega) (by rw [d21, d22]; omega) (by rw [d20, d21, d22]; omega)
  simp only [d20, d21, d22] at hm8 hf8 hk8
  have hw8 := ex8.wb_right
  -- the memory below `R` is unchanged so far
  have hlow8 : ∀ x < R, e8.nmem x = e.nmem x := by
    intro x hx
    rw [hf8 x (by omega), hm7, hf6 x (by omega), hm5, hf4 x (fun j _ => by omega), hm3,
      hf2 x (by omega), hm1]
  -- the input of the glue program
  have hmem8 : ∀ i, e8.nmem (R + i) = (dwList H A Gc K neg).getD i 0 := by
    intro i
    rw [getD_dwList, hAl]
    split_ifs with q1 q2
    · rw [hf8 _ (by omega), hm7, hf6 _ (by omega), hm5, getD_fixH q1]
      split_ifs with q3
      · obtain ⟨j, hj⟩ : ∃ j, i = 4 + 2 * F + 2 * j := ⟨(i - (4 + 2 * F)) / 2, by omega⟩
        have hjD : j < D := by omega
        rw [show R + i = R + 2 * F + 4 + 2 * j by omega, hm4 j hjD, hflag j hjD,
          show i - (4 + 2 * F) = 2 * j by omega]
        omega
      · rw [hf4 _ (fun j _ => by omega), hm3, hm2 i q1, hEH i q1]
    · rw [hf8 _ (by omega), hm7, show R + i = R + H.length + (i - H.length) by omega,
        hm6 _ (by omega), hEA _ (by omega)]
    · by_cases q3 : i < H.length + 2 * D + K.length
      · rw [show R + i = R + H.length + 2 * D + (i - H.length - 2 * D) by omega,
          hm8 _ (by omega), hm7, hf6 _ (by omega), hm5, hf4 _ (fun j _ => by omega), hm3,
          hf2 _ (by omega), hm1, hK _ (by omega)]
      · rw [hf8 _ (by omega), hm7, hf6 _ (by omega), hm5, hf4 _ (fun j _ => by omega), hm3,
          hf2 _ (by omega), hm1, hfresh _ (by omega), List.getD_eq_default _ _ (by omega)]
  have hr18 : ∀ r, r < 100 → (r < 20 ∨ 28 < r) → (r < 40 ∨ 49 < r) → e8.nreg r = e.nreg r := by
    intro r h q1 q2
    rw [hr8 r (by omega) (by omega) (by omega) (by omega),
      hr7 r (by omega) (by omega) (by omega),
      hr56 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hr14 r h q1 q2]
  -- 5: the glue program
  obtain ⟨e9, k9, ex9, hk9, i103, i104, hr9, hm9, ho9⟩ :
      ∃ e9 k9, Exec P W' (block [.copyN 103 13, .addN 104 7 4, .addN 104 104 4,
        .addN 104 104 12]) e8 e9 k9 ∧ k9 = 4 ∧ e9.nreg 103 = R ∧
        e9.nreg 104 = (dwList H A Gc K neg).length ∧
        (∀ r, r ≠ 103 → r ≠ 104 → e9.nreg r = e8.nreg r) ∧ e9.nmem = e8.nmem ∧
        e9.output = e8.output := by
    have q4 := hr18 4 (by omega) (by omega) (by omega)
    have q7 := hr18 7 (by omega) (by omega) (by omega)
    have q12 := hr18 12 (by omega) (by omega) (by omega)
    have q13 := hr18 13 (by omega) (by omega) (by omega)
    exec_block
    all_goals first | (config_simp; (try simp only [q7, q4, q12, h7, h12]); omega) | skip
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · rw [q13]
    · rw [q7, q4, q12, h7, h12, length_dwList, hAl]; omega
    · intro r q1 q2; simp [upd_apply, q1, q2]
  have hw9 := ex9.wb_right
  have hl3 := length_dwList H A Gc K neg
  rw [hAl] at hl3
  obtain ⟨e10, k10, ex10, hk10, hlt10, j28, j105, jout, jz, jlow, jr, jo⟩ :=
    callAt_exec (P := P) (W' := W') (e := e9) (cb := cbD) (L := LD) hpd
      (by rw [hr9 9 (by omega) (by omega), hr18 9 (by omega) (by omega) (by omega), h9]; exact hrd)
      hLD hw9
      (by rw [hr9 1 (by omega) (by omega), hr18 1 (by omega) (by omega) (by omega), h1]) i104
      (fun i hi => by rw [hm9, hlow8 _ (by omega)]; exact hcd i hi)
      (fun i => by rw [hm9, i103]; exact hmem8 i)
      (fun x hx => by
        rw [hm9, i103] at *
        rw [show x = R + (x - R) by omega, hmem8, List.getD_eq_default _ _ (by omega)])
      (by rw [i103]; omega)
      (by rw [i103, hr9 9 (by omega) (by omega), hr18 9 (by omega) (by omega) (by omega), h9,
            hl3]; omega) k16
  rw [i103, hr9 9 (by omega) (by omega), hr18 9 (by omega) (by omega) (by omega), h9, hl3]
    at j28 jlow
  have hw10 := ex10.wb_right
  -- 6: the search
  obtain ⟨e11, k11, ex11, hk11, l103, l104, hr11, hm11, ho11⟩ :
      ∃ e11 k11, Exec P W' (block [.copyN 103 28, .subN 104 105 28]) e10 e11 k11 ∧ k11 = 2 ∧
        e11.nreg 103 = e10.nreg 28 ∧ e11.nreg 104 = c.length ∧
        (∀ r, r ≠ 103 → r ≠ 104 → e11.nreg r = e10.nreg r) ∧ e11.nmem = e10.nmem ∧
        e11.output = e10.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · rw [j105]; omega
    · intro r q1 q2; simp [upd_apply, q1, q2]
  have hw11 := ex11.wb_right
  obtain ⟨e12, k12, ex12, hk12, hlt12, m28, m105, mout, mz, mlow, mr, mo⟩ :=
    callAt_exec (P := P) (W' := W') (e := e11) (cb := cbS) (L := LS) hps
      (by rw [hr11 9 (by omega) (by omega), jr 9 (by omega), hr9 9 (by omega) (by omega),
            hr18 9 (by omega) (by omega) (by omega), h9]; exact hrs)
      hLS hw11
      (by rw [hr11 1 (by omega) (by omega), jr 1 (by omega), hr9 1 (by omega) (by omega),
            hr18 1 (by omega) (by omega) (by omega), h1]) l104
      (fun i hi => by
        rw [hm11, jlow _ (by omega), hm9, hlow8 _ (by omega)]; exact hcs i hi)
      (fun i => by rw [hm11, l103]; exact jout i)
      (fun x hx => by rw [hm11]; rw [l103] at hx; exact jz x hx)
      (by rw [l103, j28]; omega)
      (by rw [l103, j28, hr11 9 (by omega) (by omega), jr 9 (by omega),
            hr9 9 (by omega) (by omega), hr18 9 (by omega) (by omega) (by omega), h9]; omega) k16
  rw [l103, hr11 9 (by omega) (by omega), jr 9 (by omega), hr9 9 (by omega) (by omega),
    hr18 9 (by omega) (by omega) (by omega), h9, j28] at m28 mlow
  have hw12 := ex12.wb_right
  -- 7: the result
  obtain ⟨e13, k13, ex13, hk13, n14, n13, hr13, hm13, ho13⟩ :
      ∃ e13 k13, Exec P W' (block [.loadN 14 28, .copyN 13 105]) e12 e13 k13 ∧ k13 = 2 ∧
        e13.nreg 14 = a ∧ e13.nreg 13 = e12.nreg 28 + 1 ∧
        (∀ r, r ≠ 13 → r ≠ 14 → e13.nreg r = e12.nreg r) ∧ e13.nmem = e12.nmem ∧
        e13.output = e12.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · have := mout 0; simp at this; exact this
    · rw [m105]; simp
    · intro r q1 q2; simp [upd_apply, q1, q2]
  refine ⟨e13, _, .seq ex1 (.seq ex2 (.seq ex3 (.seq ex4 (.seq ex5 (.seq ex6 (.seq ex7
      (.seq ex8 (.seq ex9 (.seq ex10 (.seq ex11 (.seq ex12 ex13))))))))))), ?_, n14, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · have := hl3; omega
  · rw [n13, m28]; omega
  · rw [n13, m28]; omega
  · intro x hx; rw [hm13]; exact mz x (by simpa using (show e12.nreg 28 + 1 ≤ x by omega))
  · intro x hx
    rw [hm13, mlow x (by omega), hm11, jlow x (by omega), hm9, hlow8 x hx]
  · intro r h q1 q2 q3 q4
    rw [hr13 r q1 q2, mr r (by omega), hr11 r (by omega) (by omega), jr r (by omega),
      hr9 r (by omega) (by omega), hr18 r h q3 q4]
  · rw [ho13, mo, ho11, jo, ho9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1]

end part

/-! ### The whole program -/

/-- Read the sizes: `r3 = N`, `r4 = D`, `r5 = |U| = 2N + 2D + 3`, `r6 = H[0]`,
`r7 = |H| = 2 H[0] + 2D + 3`, `r8 = |U| + |H|`, `r9 = 20 D + 8`. -/
def setupB : Stmt := block [.constN 1 1, .constN 2 2, .readIn 3 0, .readIn 4 1, .addN 5 3 3,
  .addN 5 5 4, .addN 5 5 4, .addN 5 5 1, .addN 5 5 2, .readIn 6 5, .addN 7 6 6, .addN 7 7 4,
  .addN 7 7 4, .addN 7 7 1, .addN 7 7 2, .addN 8 5 7, .constN 27 20, .mulN 9 27 4,
  .constN 27 8, .addN 9 9 27]

/-- Print `[1]` if `r50`, `r15`, `r16` are all `1`, and `[0]` otherwise. -/
def decideB : Stmt :=
  .ifLtN 50 1 (block [.outN 0]) <| .ifLtN 1 50 (block [.outN 0]) <|
  .ifLtN 15 1 (block [.outN 0]) <| .ifLtN 1 15 (block [.outN 0]) <|
  .ifLtN 16 1 (block [.outN 0]) <| .ifLtN 1 16 (block [.outN 0]) (block [.outN 1])

/-- Load four programs one after another from address `0`. -/
def load4 (p₁ p₂ p₃ p₄ : Program) : Stmt :=
  .seq (block [.constN 100 0]) <| .seq (Interp.loadCode p₁) <|
  .seq (block [.constN 100 (4 * p₁.length)]) <| .seq (Interp.loadCode p₂) <|
  .seq (block [.constN 100 (4 * p₁.length + 4 * p₂.length)]) <| .seq (Interp.loadCode p₃) <|
  .seq (block [.constN 100 (4 * p₁.length + 4 * p₂.length + 4 * p₃.length)])
    (Interp.loadCode p₄)

/-- The end of the code of four programs. -/
def codeEnd (p₁ p₂ p₃ p₄ : Program) : ℕ :=
  4 * p₁.length + 4 * p₂.length + 4 * p₃.length + 4 * p₄.length

/-- **The bipartite decision as one program.** -/
def oneBip (pc ph pd ps : Program) : Stmt :=
  .seq setupB <|
  .seq (load4 pc ph pd ps) <|
  .seq (block [.copyN 20 0, .constN 21 (codeEnd pc ph pd ps), .copyN 22 5]) <|
  .seq copyIn <|
  .seq (block [.constN 103 (codeEnd pc ph pd ps), .copyN 104 5]) <|
  .seq (callAt 0 (Interp.progLit pc)) <|
  .seq (block [.copyN 10 28, .subN 17 105 28, .copyN 103 28, .copyN 104 17]) <|
  .seq (callAt (4 * pc.length) (Interp.progLit ph)) <|
  .seq (block [.copyN 11 28, .subN 12 105 28, .copyN 13 105, .constN 29 0]) <|
  .seq (dwPart (4 * pc.length + 4 * ph.length) (Interp.progLit pd)
    (4 * pc.length + 4 * ph.length + 4 * pd.length) (Interp.progLit ps)) <|
  .seq (block [.copyN 15 14, .constN 29 1]) <|
  .seq (dwPart (4 * pc.length + 4 * ph.length) (Interp.progLit pd)
    (4 * pc.length + 4 * ph.length + 4 * pd.length) (Interp.progLit ps)) <|
  .seq (block [.copyN 16 14, .loadN 50 11]) decideB

theorem wordOnly_oneBip (pc ph pd ps : Program) : (oneBip pc ph pd ps).wordOnly = true := by
  simp [oneBip, load4, setupB, decideB, Stmt.wordOnly, block, Instr.isReal, wordOnly_callAt,
    wordOnly_dwPart, Interp.wordOnly_loadCode, wordOnly_copyIn, copyIn]

section whole
variable {P : Input} {W' : ℕ}

theorem decideB_exec {e : Config} (hw : WordsBounded W' e) (h0 : e.nreg 0 = 0)
    (h1 : e.nreg 1 = 1) :
    ∃ e' k, Exec P W' decideB e e' k ∧ k ≤ 14 ∧
      e'.output = e.output ++
        [if e.nreg 50 = 1 ∧ e.nreg 15 = 1 ∧ e.nreg 16 = 1 then 1 else 0] := by
  unfold decideB
  by_cases q1 : e.nreg 50 < 1
  · refine spec_ifLtN_true (by rw [h1]; exact q1) ?_
    exec_block; refine ⟨by omega, ?_⟩; config_simp; rw [h0, if_neg (by omega)]
  refine spec_ifLtN_false (by rw [h1]; exact q1) ?_
  by_cases q2 : 1 < e.nreg 50
  · refine spec_ifLtN_true (by rw [h1]; exact q2) ?_
    exec_block; refine ⟨by omega, ?_⟩; config_simp; rw [h0, if_neg (by omega)]
  refine spec_ifLtN_false (by rw [h1]; exact q2) ?_
  by_cases q3 : e.nreg 15 < 1
  · refine spec_ifLtN_true (by rw [h1]; exact q3) ?_
    exec_block; refine ⟨by omega, ?_⟩; config_simp; rw [h0, if_neg (by omega)]
  refine spec_ifLtN_false (by rw [h1]; exact q3) ?_
  by_cases q4 : 1 < e.nreg 15
  · refine spec_ifLtN_true (by rw [h1]; exact q4) ?_
    exec_block; refine ⟨by omega, ?_⟩; config_simp; rw [h0, if_neg (by omega)]
  refine spec_ifLtN_false (by rw [h1]; exact q4) ?_
  by_cases q5 : e.nreg 16 < 1
  · refine spec_ifLtN_true (by rw [h1]; exact q5) ?_
    exec_block; refine ⟨by omega, ?_⟩; config_simp; rw [h0, if_neg (by omega)]
  refine spec_ifLtN_false (by rw [h1]; exact q5) ?_
  by_cases q6 : 1 < e.nreg 16
  · refine spec_ifLtN_true (by rw [h1]; exact q6) ?_
    exec_block; refine ⟨by omega, ?_⟩; config_simp; rw [h0, if_neg (by omega)]
  refine spec_ifLtN_false (by rw [h1]; exact q6) ?_
  exec_block; refine ⟨by omega, ?_⟩; config_simp; rw [h1, if_pos (by omega)]

theorem load4_exec {p₁ p₂ p₃ p₄ : Program} {e : Config} (hw : WordsBounded W' e)
    (hl₁ : Interp.progLit p₁ ≤ W') (hl₂ : Interp.progLit p₂ ≤ W')
    (hl₃ : Interp.progLit p₃ ≤ W') (hl₄ : Interp.progLit p₄ ≤ W') (h16 : 16 ≤ W')
    (hc : codeEnd p₁ p₂ p₃ p₄ ≤ W') :
    ∃ e' k, Exec P W' (load4 p₁ p₂ p₃ p₄) e e' k ∧ k = 3 * codeEnd p₁ p₂ p₃ p₄ + 12 ∧
      (∀ i < 4 * p₁.length, e'.nmem i = (Interp.progWords p₁).getD i 0) ∧
      (∀ i < 4 * p₂.length, e'.nmem (4 * p₁.length + i) = (Interp.progWords p₂).getD i 0) ∧
      (∀ i < 4 * p₃.length, e'.nmem (4 * p₁.length + 4 * p₂.length + i) =
        (Interp.progWords p₃).getD i 0) ∧
      (∀ i < 4 * p₄.length, e'.nmem (4 * p₁.length + 4 * p₂.length + 4 * p₃.length + i) =
        (Interp.progWords p₄).getD i 0) ∧
      (∀ a, codeEnd p₁ p₂ p₃ p₄ ≤ a → e'.nmem a = e.nmem a) ∧
      (∀ r, r < 100 → e'.nreg r = e.nreg r) ∧ e'.output = e.output := by
  unfold codeEnd at hc ⊢
  unfold load4
  refine spec_seq ?_
  exec_block
  · omega
  obtain ⟨f1, k1, x1, hk1, m1, fr1, r1, o1⟩ := Interp.loadCode_exec (P := P) (prog := p₁) _ ‹_›
    hl₁ h16 (by config_simp; omega)
  config_simp at m1; config_simp at fr1
  refine spec_seq ⟨f1, _, x1, ?_⟩
  refine spec_seq ?_
  have hw1 := x1.wb_right
  exec_block
  · omega
  obtain ⟨f2, k2, x2, hk2, m2, fr2, r2, o2⟩ := Interp.loadCode_exec (P := P) (prog := p₂) _ ‹_›
    hl₂ h16 (by config_simp; omega)
  config_simp at m2; config_simp at fr2
  refine spec_seq ⟨f2, _, x2, ?_⟩
  refine spec_seq ?_
  have hw2 := x2.wb_right
  exec_block
  · omega
  obtain ⟨f3, k3, x3, hk3, m3, fr3, r3, o3⟩ := Interp.loadCode_exec (P := P) (prog := p₃) _ ‹_›
    hl₃ h16 (by config_simp; omega)
  config_simp at m3; config_simp at fr3
  refine spec_seq ⟨f3, _, x3, ?_⟩
  refine spec_seq ?_
  have hw3 := x3.wb_right
  exec_block
  · omega
  obtain ⟨f4, k4, x4, hk4, m4, fr4, r4, o4⟩ := Interp.loadCode_exec (P := P) (prog := p₄) _ ‹_›
    hl₄ h16 (by config_simp; omega)
  config_simp at m4; config_simp at fr4
  refine ⟨f4, _, x4, ?_, ?_, ?_, ?_, m4, ?_, ?_, ?_⟩
  · omega
  · intro i hi
    rw [fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact m1 i hi
  · intro i hi
    rw [fr4 _ (by omega), fr3 _ (by omega)]; exact m2 i hi
  · intro i hi
    rw [fr4 _ (by omega)]; exact m3 i hi
  · intro a ha
    rw [fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ (by omega)]
  · intro r hr
    have q : r ≠ 100 := by omega
    rw [r4 r (by omega) (by omega) (by omega)]; config_simp; rw [upd_other _ _ _ q]
    rw [r3 r (by omega) (by omega) (by omega)]; config_simp; rw [upd_other _ _ _ q]
    rw [r2 r (by omega) (by omega) (by omega)]; config_simp; rw [upd_other _ _ _ q]
    rw [r1 r (by omega) (by omega) (by omega)]; config_simp; rw [upd_other _ _ _ q]
  · rw [o4, o3, o2, o1]

set_option maxHeartbeats 2000000 in
/-- **The bipartite decision as one program, on lists.** -/
theorem oneBip_exec {pc ph pd ps : Program} (hpc : pc.IsWord) (hph : ph.IsWord)
    (hpd : pd.IsWord) (hps : ps.IsWord) {U H A Gc K c₀ c₁ : List ℕ} {a₀ a₁ T1 T2 T3 T4 : ℕ}
    (hE : P.data = U ++ H ++ A)
    (hU : U.length = 3 + 2 * U.getD 0 0 + 2 * U.getD 1 0)
    (hH : H.length = 3 + 2 * H.getD 0 0 + 2 * U.getD 1 0) (hA : A.length = 2 * U.getD 1 0)
    (rc : RunsWithin pc ⟨U, fun _ => 0⟩ (20 * U.getD 1 0 + 8) T1 Gc)
    (rh : RunsWithin ph ⟨Gc, fun _ => 0⟩ (20 * U.getD 1 0 + 8) T2 K)
    (rd₀ : RunsWithin pd ⟨dwList H A Gc K 0, fun _ => 0⟩ (20 * U.getD 1 0 + 8) T3 c₀)
    (rs₀ : RunsWithin ps ⟨c₀, fun _ => 0⟩ (20 * U.getD 1 0 + 8) T4 [a₀])
    (rd₁ : RunsWithin pd ⟨dwList H A Gc K 1, fun _ => 0⟩ (20 * U.getD 1 0 + 8) T3 c₁)
    (rs₁ : RunsWithin ps ⟨c₁, fun _ => 0⟩ (20 * U.getD 1 0 + 8) T4 [a₁])
    (hat : ∀ j < U.getD 1 0, 2 + A.getD (2 * j) 0 < Gc.length) (hKne : 0 < K.length)
    (hinW : ∀ i, P.data.getD i 0 ≤ W') (hGcW : ∀ i, Gc.getD i 0 + 2 ≤ W')
    (hZ : codeEnd pc ph pd ps + U.length + 2 * H.length + 4 * U.getD 1 0 +
      Interp.progLit pc + Interp.progLit ph + 2 * Interp.progLit pd + 2 * Interp.progLit ps +
      12 * (20 * U.getD 1 0 + 8) + 2 * T1 + 4 * T2 + 4 * T3 + 2 * T4 + 60 ≤ W') :
    ∃ e' k, Exec P W' (oneBip pc ph pd ps) initConfig e' k ∧
      k ≤ 3 * codeEnd pc ph pd ps + 7 * U.length + 14 * H.length + 52 * U.getD 1 0 +
        60 * (T1 + 2 * T2 + 2 * T3 + 2 * T4) + 700 ∧
      e'.output = [if K.getD 0 0 = 1 ∧ a₀ = 1 ∧ a₁ = 1 then 1 else 0] := by
  have hw0 : WordsBounded W' initConfig := wordsBounded_initConfig W'
  set N := U.getD 0 0 with hN
  set D := U.getD 1 0 with hD
  set F := H.getD 0 0 with hF
  set Wc := 20 * D + 8 with hWc
  set CS := codeEnd pc ph pd ps with hCS
  have hCS4 : 4 * pc.length + 4 * ph.length + 4 * pd.length + 4 * ps.length = CS := rfl
  have i0 : P.data.getD 0 0 = N := by rw [hE, List.append_assoc,
      List.getD_append _ _ _ _ (by omega)]
  have i1 : P.data.getD 1 0 = D := by rw [hE, List.append_assoc,
      List.getD_append _ _ _ _ (by omega)]
  have hEH : ∀ i < H.length, P.data.getD (U.length + i) 0 = H.getD i 0 := fun i hi => by
    rw [hE]; exact getD_app_mid hi
  have hEA : ∀ i < A.length, P.data.getD (U.length + H.length + i) 0 = A.getD i 0 :=
    fun i _ => by rw [hE]; exact getD_app_right i
  have iLu : P.data.getD U.length 0 = F := by
    have := getD_app_mid (U := U) (H := H) (A := A) (i := 0) (by omega)
    rw [hE]; simpa only [Nat.add_zero] using this
  -- setup
  obtain ⟨e1, k1, ex1, hk1, s0, s1, s2, s4, s5, s6, s7, s8, s9, sm, so⟩ :
      ∃ e1 k1, Exec P W' setupB initConfig e1 k1 ∧ k1 = 20 ∧ e1.nreg 0 = 0 ∧ e1.nreg 1 = 1 ∧
        e1.nreg 2 = 2 ∧ e1.nreg 4 = D ∧ e1.nreg 5 = U.length ∧ e1.nreg 6 = F ∧
        e1.nreg 7 = H.length ∧ e1.nreg 8 = U.length + H.length ∧ e1.nreg 9 = Wc ∧
        e1.nmem = initConfig.nmem ∧ e1.output = [] := by
    have hz : ∀ r, initConfig.nreg r = 0 := fun _ => rfl
    have iLu' : P.data.getD (N + N + D + D + 1 + 2) 0 = F := by
      rw [show N + N + D + D + 1 + 2 = U.length by omega]; exact iLu
    unfold setupB
    exec_block
    all_goals first
      | omega
      | (config_simp; (try simp only [hz, i0, i1, iLu, iLu', upd_apply]); omega)
      | (config_simp; (try simp only [hz, i0, i1, iLu, iLu', upd_apply]); exact hinW _)
      | skip
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp <;>
      simp only [hz, i0, i1, iLu, iLu'] <;> omega
  have hw1 := ex1.wb_right
  have hm0 : ∀ a, e1.nmem a = 0 := fun a => by rw [sm]; rfl
  -- load the programs
  obtain ⟨e2, k2, ex2, hk2, cc1, cc2, cc3, cc4, cf2, cr2, co2⟩ :=
    load4_exec (P := P) (W' := W') (p₁ := pc) (p₂ := ph) (p₃ := pd) (p₄ := ps) hw1
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw2 := ex2.wb_right
  -- copy `U`
  obtain ⟨e3, k3, ex3, hk3, t20, t21, t22, tr3, tm3, to3⟩ :
      ∃ e3 k3, Exec P W' (block [.copyN 20 0, .constN 21 CS, .copyN 22 5]) e2 e3 k3 ∧
        k3 = 3 ∧ e3.nreg 20 = 0 ∧ e3.nreg 21 = CS ∧ e3.nreg 22 = U.length ∧
        (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → e3.nreg r = e2.nreg r) ∧ e3.nmem = e2.nmem ∧
        e3.output = e2.output := by
    exec_block
    · omega
    · refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
      · rw [cr2 0 (by omega), s0]
      · rw [cr2 5 (by omega), s5]
      · intro r q1 q2 q3; simp [upd_apply, q1, q2, q3]
  have hw3 := ex3.wb_right
  obtain ⟨e4, k4, ex4, hk4, um4, uf4, ur4, uo4⟩ := copyIn_exec (P := P) (W := W') hw3
    (by rw [tr3 0 (by omega) (by omega) (by omega), cr2 0 (by omega), s0])
    (by rw [tr3 1 (by omega) (by omega) (by omega), cr2 1 (by omega), s1])
    (by rw [t20, t22]; omega) (by rw [t21, t22]; omega) (fun i _ => hinW _)
  simp only [t20, t21, t22, Nat.zero_add] at um4 uf4 hk4
  have hw4 := ex4.wb_right
  have hU4 : ∀ i, e4.nmem (CS + i) = U.getD i 0 := by
    intro i
    by_cases hi : i < U.length
    · rw [um4 i hi, hE, List.append_assoc, List.getD_append _ _ _ _ hi]
    · rw [uf4 _ (by omega), tm3, cf2 _ (by omega), hm0, List.getD_eq_default _ _ (by omega)]
  have hr4 : ∀ r, r < 100 → r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 →
      e4.nreg r = e1.nreg r := fun r h q1 q2 q3 q4 q5 q6 q7 => by
    rw [ur4 r q4 q5 q6 q7, tr3 r q1 q2 q3, cr2 r h]
  have hcode4 : ∀ a < CS, e4.nmem a = e2.nmem a := fun a ha => by
    rw [uf4 a (by omega), tm3]
  -- the colouring program
  obtain ⟨e5, k5, ex5, hk5, v103, v104, vr5, vm5, vo5⟩ :
      ∃ e5 k5, Exec P W' (block [.constN 103 CS, .copyN 104 5]) e4 e5 k5 ∧ k5 = 2 ∧
        e5.nreg 103 = CS ∧ e5.nreg 104 = U.length ∧
        (∀ r, r ≠ 103 → r ≠ 104 → e5.nreg r = e4.nreg r) ∧ e5.nmem = e4.nmem ∧
        e5.output = e4.output := by
    exec_block
    · omega
    · refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
      · rw [hr4 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), s5]
      · intro r q1 q2; simp [upd_apply, q1, q2]
  have hw5 := ex5.wb_right
  have h5r : ∀ r, r < 100 → r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 →
      e5.nreg r = e1.nreg r := fun r h q1 q2 q3 q4 q5 q6 q7 => by
    rw [vr5 r (by omega) (by omega), hr4 r h q1 q2 q3 q4 q5 q6 q7]
  obtain ⟨e6, k6, ex6, hk6, hlt6, f28, f105, fout, fz, flow, fr6, fo6⟩ :=
    callAt_exec (P := P) (W' := W') (e := e5) (cb := 0) (L := Interp.progLit pc) hpc
      (by rw [h5r 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega), s9]; exact rc)
      le_rfl hw5
      (by rw [h5r 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega), s1]) v104
      (fun i hi => by rw [vm5, hcode4 _ (by omega), Nat.zero_add]; exact cc1 i hi)
      (fun i => by rw [vm5, v103]; exact hU4 i)
      (fun x hx => by
        rw [vm5]; rw [v103] at hx
        rw [show x = CS + (x - CS) by omega, hU4, List.getD_eq_default _ _ (by omega)])
      (by rw [v103]; omega)
      (by rw [v103, h5r 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega), s9]; omega) (by omega)
  rw [v103, h5r 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega), s9] at f28 flow
  have hw6 := ex6.wb_right
  have h6r : ∀ r, r < 100 → r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 →
      r ≠ 27 → r ≠ 28 → e6.nreg r = e1.nreg r := fun r h q1 q2 q3 q4 q5 q6 q7 q8 q9 => by
    rw [fr6 r (by omega), h5r r h q1 q2 q3 q4 q5 q6 q7]
  -- the matching program
  obtain ⟨e7, k7, ex7, hk7, w10, w17, w103, w104, wr7, wm7, wo7⟩ :
      ∃ e7 k7, Exec P W' (block [.copyN 10 28, .subN 17 105 28, .copyN 103 28, .copyN 104 17])
        e6 e7 k7 ∧ k7 = 4 ∧ e7.nreg 10 = e6.nreg 28 ∧ e7.nreg 17 = Gc.length ∧
        e7.nreg 103 = e6.nreg 28 ∧ e7.nreg 104 = Gc.length ∧
        (∀ r, r ≠ 10 → r ≠ 17 → r ≠ 103 → r ≠ 104 → e7.nreg r = e6.nreg r) ∧
        e7.nmem = e6.nmem ∧ e7.output = e6.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · rw [f105]; omega
    · rw [f105]; omega
    · intro r q1 q2 q3 q4; simp [upd_apply, q1, q2, q3, q4]
  have hw7 := ex7.wb_right
  have hcode7 : ∀ a < CS, e7.nmem a = e2.nmem a := fun a ha => by
    rw [wm7, flow a (by omega), vm5, hcode4 a ha]
  obtain ⟨e8, k8, ex8, hk8, hlt8, g28, g105, gout, gz, glow, gr8, go8⟩ :=
    callAt_exec (P := P) (W' := W') (e := e7) (cb := 4 * pc.length) (L := Interp.progLit ph) hph
      (by rw [wr7 9 (by omega) (by omega) (by omega) (by omega),
            h6r 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega), s9]; exact rh)
      le_rfl hw7
      (by rw [wr7 1 (by omega) (by omega) (by omega) (by omega),
            h6r 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega), s1]) w104
      (fun i hi => by rw [hcode7 _ (by omega)]; exact cc2 i hi)
      (fun i => by rw [wm7, w103]; exact fout i)
      (fun x hx => by rw [wm7]; rw [w103] at hx; exact fz x hx)
      (by rw [w103, f28]; omega)
      (by rw [w103, f28, wr7 9 (by omega) (by omega) (by omega) (by omega),
            h6r 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega), s9]; omega) (by omega)
  rw [w103, f28, wr7 9 (by omega) (by omega) (by omega) (by omega),
    h6r 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), s9] at g28 glow
  have hw8 := ex8.wb_right
  set OB1 := CS + U.length + Interp.progLit pc + 2 * Wc + 3 with hOB1
  set OB2 := OB1 + Gc.length + Interp.progLit ph + 2 * Wc + 3 with hOB2
  have hGc8 : ∀ i < Gc.length, e8.nmem (OB1 + i) = Gc.getD i 0 := fun i hi => by
    rw [glow _ (by omega), wm7, ← f28]; exact fout i
  have hcode8 : ∀ a < CS, e8.nmem a = e2.nmem a := fun a ha => by
    rw [glow a (by omega), hcode7 a ha]
  -- the two halves
  obtain ⟨e9, k9, ex9, hk9, x11, x12, x13, x29, xr9, xm9, xo9⟩ :
      ∃ e9 k9, Exec P W' (block [.copyN 11 28, .subN 12 105 28, .copyN 13 105, .constN 29 0])
        e8 e9 k9 ∧ k9 = 4 ∧ e9.nreg 11 = OB2 ∧ e9.nreg 12 = K.length ∧
        e9.nreg 13 = OB2 + K.length ∧ e9.nreg 29 = 0 ∧
        (∀ r, r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 29 → e9.nreg r = e8.nreg r) ∧
        e9.nmem = e8.nmem ∧ e9.output = e8.output := by
    exec_block
    · omega
    · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
      · exact g28
      · rw [g105]; omega
      · rw [g105, g28]
      · intro r q1 q2 q3 q4; simp [upd_apply, q1, q2, q3, q4]
  have hw9 := ex9.wb_right
  have h9r : ∀ r, r < 100 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 17 → (r < 20 ∨ 28 < r) →
      r ≠ 29 → e9.nreg r = e1.nreg r := fun r h q1 q2 q3 q4 q5 q6 q7 => by
    rw [xr9 r q2 q3 q4 q7, gr8 r (by omega), wr7 r q1 q5 (by omega) (by omega),
      h6r r h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)]
  have hw10e : e9.nreg 10 = OB1 := by
    rw [xr9 10 (by omega) (by omega) (by omega) (by omega), gr8 10 (by omega), w10, f28]
  have hK9 : ∀ i < K.length, e9.nmem (OB2 + i) = K.getD i 0 := fun i hi => by
    rw [xm9, ← g28]; exact gout i
  obtain ⟨e10, k10, ex10, hk10, p14, p13a, p13b, pz, plow, pr10, po10⟩ :=
    dwPart_exec (P := P) (W' := W') (e := e9) (U := U) (H := H) (A := A) (Gc := Gc) (K := K)
      (neg := 0) (cbD := 4 * pc.length + 4 * ph.length) (LD := Interp.progLit pd)
      (cbS := 4 * pc.length + 4 * ph.length + 4 * pd.length) (LS := Interp.progLit ps)
      hpd hps hEH hEA rd₀ rs₀ le_rfl le_rfl hw9
      (h9r 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) |>.trans s0)
      (h9r 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) |>.trans s1)
      (h9r 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) |>.trans s2)
      (h9r 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) |>.trans s5)
      (h9r 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) |>.trans s6)
      (h9r 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) |>.trans s7)
      (h9r 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) |>.trans s8)
      (h9r 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) |>.trans s9)
      x12 x29
      (by rw [h9r 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega), s4]; omega)
      (by rw [h9r 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega), s4]; omega)
      (fun i hi => by rw [hw10e, xm9]; exact hGc8 i hi)
      (fun i hi => by rw [x11]; exact hK9 i hi)
      (by rw [hw10e, x13]; omega) (by rw [x11, x13])
      (fun j hj => by
        rw [h9r 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), s4] at hj
        exact hat j hj)
      (fun x hx => by rw [xm9]; rw [x13] at hx; exact gz x (by rw [g28]; exact hx))
      (fun i hi => by rw [xm9, hcode8 _ (by omega)]; exact cc3 i hi)
      (fun i hi => by rw [xm9, hcode8 _ (by omega)]; exact cc4 i hi)
      (by rw [x13]; omega) (by rw [x13]; omega) hinW (by omega)
      (fun i => by have := hGcW i; omega)
      (by rw [x13, h9r 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega), s4]; omega) (by omega)
  have g4 : e9.nreg 4 = D := (h9r 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)).trans s4
  simp only [x13, g4] at p13a p13b plow hk10
  have hw10 := ex10.wb_right
  obtain ⟨e11, k11, ex11, hk11, y15, y29, yr11, ym11, yo11⟩ :
      ∃ e11 k11, Exec P W' (block [.copyN 15 14, .constN 29 1]) e10 e11 k11 ∧ k11 = 2 ∧
        e11.nreg 15 = a₀ ∧ e11.nreg 29 = 1 ∧
        (∀ r, r ≠ 15 → r ≠ 29 → e11.nreg r = e10.nreg r) ∧ e11.nmem = e10.nmem ∧
        e11.output = e10.output := by
    exec_block
    · omega
    · refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
      · exact p14
      · intro r q1 q2; simp [upd_apply, q1, q2]
  have hw11 := ex11.wb_right
  have h11r : ∀ r, r < 100 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 → r ≠ 17 →
      (r < 20 ∨ 28 < r) → r ≠ 29 → (r < 40 ∨ 49 < r) → e11.nreg r = e1.nreg r :=
    fun r h q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 => by
      rw [yr11 r q6 q9, pr10 r h q4 q5 q8 q10,
        h9r r h q1 q2 q3 q4 q7 q8 q9]
  have h11k : ∀ r, r = 10 ∨ r = 11 ∨ r = 12 → e11.nreg r = e9.nreg r := by
    intro r hr
    rw [yr11 r (by omega) (by omega), pr10 r (by omega) (by omega) (by omega) (by omega)
      (by omega)]
  obtain ⟨e12, k12, ex12, hk12, z14, z13a, z13b, zz, zlow, zr12, zo12⟩ :=
    dwPart_exec (P := P) (W' := W') (e := e11) (U := U) (H := H) (A := A) (Gc := Gc) (K := K)
      (neg := 1) (cbD := 4 * pc.length + 4 * ph.length) (LD := Interp.progLit pd)
      (cbS := 4 * pc.length + 4 * ph.length + 4 * pd.length) (LS := Interp.progLit ps)
      hpd hps hEH hEA rd₁ rs₁ le_rfl le_rfl hw11
      (h11r 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) |>.trans s0)
      (h11r 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) |>.trans s1)
      (h11r 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) |>.trans s2)
      (h11r 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) |>.trans s5)
      (h11r 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) |>.trans s6)
      (h11r 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) |>.trans s7)
      (h11r 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) |>.trans s8)
      (h11r 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) |>.trans s9)
      (by rw [h11k 12 (by omega), x12]) y29
      (by rw [h11r 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega), s4]; omega)
      (by rw [h11r 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega), s4]; omega)
      (fun i hi => by
        rw [h11k 10 (by omega), hw10e, ym11, plow _ (by omega), xm9]; exact hGc8 i hi)
      (fun i hi => by
        rw [h11k 11 (by omega), x11, ym11, plow _ (by omega)]; exact hK9 i hi)
      (by rw [h11k 10 (by omega), hw10e, yr11 13 (by omega) (by omega)]; omega)
      (by rw [h11k 11 (by omega), x11, yr11 13 (by omega) (by omega)]; omega)
      (fun j hj => by
        rw [h11r 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega), s4] at hj
        exact hat j hj)
      (fun x hx => by rw [ym11]; rw [yr11 13 (by omega) (by omega)] at hx; exact pz x hx)
      (fun i hi => by
        rw [ym11, plow _ (by omega), xm9, hcode8 _ (by omega)]; exact cc3 i hi)
      (fun i hi => by
        rw [ym11, plow _ (by omega), xm9, hcode8 _ (by omega)]; exact cc4 i hi)
      (by rw [yr11 13 (by omega) (by omega)]; omega)
      (by rw [yr11 13 (by omega) (by omega)]; omega) hinW (by omega)
      (fun i => by have := hGcW i; omega)
      (by rw [yr11 13 (by omega) (by omega), h11r 4 (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), s4];
          omega) (by omega)
  have g4' : e11.nreg 4 = D := (h11r 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans s4
  simp only [yr11 13 (by omega) (by omega)] at zlow
  simp only [g4'] at hk12
  have hw12 := ex12.wb_right
  -- the answer
  obtain ⟨e13, k13, ex13, hk13, u16, u50, ur13, um13, uo13⟩ :
      ∃ e13 k13, Exec P W' (block [.copyN 16 14, .loadN 50 11]) e12 e13 k13 ∧ k13 = 2 ∧
        e13.nreg 16 = a₁ ∧ e13.nreg 50 = K.getD 0 0 ∧
        (∀ r, r ≠ 16 → r ≠ 50 → e13.nreg r = e12.nreg r) ∧ e13.nmem = e12.nmem ∧
        e13.output = e12.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · exact z14
    · rw [zr12 11 (by omega) (by omega) (by omega) (by omega) (by omega), h11k 11 (by omega),
        x11, zlow OB2 (by omega), ym11, plow OB2 (by omega), xm9, ← g28]
      exact gout 0
    · intro r q1 q2; simp [upd_apply, q1, q2]
  have hw13 := ex13.wb_right
  obtain ⟨e14, k14, ex14, hk14, out14⟩ := decideB_exec (P := P) (W' := W') hw13
    (by rw [ur13 0 (by omega) (by omega), zr12 0 (by omega) (by omega) (by omega) (by omega)
          (by omega)]
        exact (h11r 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)).trans s0)
    (by rw [ur13 1 (by omega) (by omega), zr12 1 (by omega) (by omega) (by omega) (by omega)
          (by omega)]
        exact (h11r 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)).trans s1)
  have h15 : e13.nreg 15 = a₀ := by
    rw [ur13 15 (by omega) (by omega), zr12 15 (by omega) (by omega) (by omega) (by omega)
      (by omega), y15]
  rw [u16, u50, h15] at out14
  refine ⟨e14, _,
    .seq ex1 (.seq ex2 (.seq ex3 (.seq ex4 (.seq ex5 (.seq ex6 (.seq ex7 (.seq ex8
      (.seq ex9 (.seq ex10 (.seq ex11 (.seq ex12 (.seq ex13 ex14)))))))))))), ?_, ?_⟩
  · have := hlt8
    omega
  · rw [out14, uo13, zo12, yo11, po10, xo9, go8, wo7, fo6, vo5, uo4, to3, co2, so]; rfl

end whole

end Single

end ClarFries
