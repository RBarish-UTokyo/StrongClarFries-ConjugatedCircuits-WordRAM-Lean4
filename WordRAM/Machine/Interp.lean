module

public import WordRAM.Programs.Tactics
public import WordRAM.Machine.IsWord
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.Ring

/-!
# A word-RAM interpreter

A structured program `Interp.interp` that runs any word program stored in memory on an input
stored in memory, writing its output to memory, at a constant cost per simulated step
(`Interp.interp_exec`). With it a structured program can call any word program for which only
a `RunsWithin` theorem is known, any number of times, and use what it prints.

**Encoding.** Instruction `i` of the program is stored as the four words `iw` (an opcode and
up to three literal arguments) at `CB + 4 i`, …, `CB + 4 i + 3` (`progWords`, loaded by
`loadCode`). Opcodes: `halt` 0, `inputSize` 1, `constN` 2, `copyN` 3, `addN` 4, `subN` 5,
`mulN` 6, `divN` 7, `modN` 8, `loadN` 9, `storeN` 10, `readIn` 11, `rand` 12, `jump` 13,
`brLtN` 14, `outN` 15; the real instructions get 16 (they never occur in a word program).

**Layout of a call** (`Lay`). The simulated registers `r ≤ L` are kept at `RB + r` (`L` bounds
every literal of the program, `progLit`), the simulated memory cells `a ≤ W` at `MB + a` (`W` is
the word bound of the simulated run, so no other cell is ever read or written), the input words
`i ≤ W` at `IB + i`, and the printed words are appended at `OB, OB + 1, …`. The simulated
registers and memory must be zero at the start, so a caller uses fresh regions.

**Registers of the interpreter.** Bases `r100 = CB`, `r101 = RB`, `r102 = MB`, `r103 = IB`,
`r104 =` the number of input words (set by the caller and left unchanged); `r105` the output
pointer (set to `OB` by the caller); scratch `r106` (simulated program counter), `r107` (running
flag), `r108`–`r117`; constants `r(120 + j) = j` for `j ≤ 16`. All other registers and all memory
outside the simulated registers, the simulated memory and the printed words are unchanged.
-/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace WordRAM

namespace Machine

namespace Interp

open Stmt Programs

/-! ### Encoding of programs -/

/-- The four words of an instruction: an opcode and its literal arguments. -/
def ienc : Instr → ℕ × ℕ × ℕ × ℕ
  | .halt => (0, 0, 0, 0)
  | .inputSize r => (1, r, 0, 0)
  | .constN r k => (2, r, k, 0)
  | .copyN r a => (3, r, a, 0)
  | .addN r a b => (4, r, a, b)
  | .subN r a b => (5, r, a, b)
  | .mulN r a b => (6, r, a, b)
  | .divN r a b => (7, r, a, b)
  | .modN r a b => (8, r, a, b)
  | .loadN r a => (9, r, a, 0)
  | .storeN a r => (10, a, r, 0)
  | .readIn r a => (11, r, a, 0)
  | .rand r a => (12, r, a, 0)
  | .jump l => (13, l, 0, 0)
  | .brLtN a b l => (14, a, b, l)
  | .outN a => (15, a, 0, 0)
  | _ => (16, 0, 0, 0)

/-- The four words of an instruction, as a list. -/
def iw (i : Instr) : List ℕ := [(ienc i).1, (ienc i).2.1, (ienc i).2.2.1, (ienc i).2.2.2]

/-- The words of a program: four per instruction. -/
def progWords (prog : Program) : List ℕ := prog.flatMap iw

/-- The largest literal argument of an instruction. -/
def litB (i : Instr) : ℕ := max (ienc i).2.1 (max (ienc i).2.2.1 (ienc i).2.2.2)

/-- The largest literal argument of a program. -/
def progLit (prog : Program) : ℕ := prog.foldr (fun i m => max (litB i) m) 0

theorem litB_le_progLit {prog : Program} {i : Instr} (h : i ∈ prog) :
    litB i ≤ progLit prog := by
  induction prog with
  | nil => simp at h
  | cons j p ih =>
    simp only [progLit, List.foldr_cons] at *
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

@[simp] theorem length_iw (i : Instr) : (iw i).length = 4 := rfl

@[simp] theorem length_progWords (prog : Program) : (progWords prog).length = 4 * prog.length := by
  induction prog with
  | nil => rfl
  | cons i p ih =>
    simp only [progWords, List.flatMap_cons, List.length_append, length_iw] at *
    rw [ih, List.length_cons]; omega

theorem progWords_getD {prog : Program} {i : ℕ} (hi : i < prog.length) (j : ℕ) (hj : j < 4) :
    (progWords prog).getD (4 * i + j) 0 = (iw prog[i]).getD j 0 := by
  induction prog generalizing i with
  | nil => simp at hi
  | cons ins p ih =>
    have he : progWords (ins :: p) = iw ins ++ progWords p := rfl
    rw [he]
    rcases i with _ | i
    · simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getD_append _ _ _ _ (by simp; omega)]
    · have h4 : 4 * (i + 1) + j = (iw ins).length + (4 * i + j) := by simp; ring
      rw [h4, List.getD_append_right, Nat.add_sub_cancel_left, ih (by simpa using hi)]
      · rfl
      · omega

theorem iw_getD_le {i : Instr} {j : ℕ} (hj : 1 ≤ j) : (iw i).getD j 0 ≤ litB i := by
  unfold iw litB
  rcases j with _ | _ | _ | _ | j
  · omega
  · simp
  · simp
  · simp
  · simp

theorem iw_getD_zero_le (i : Instr) : (iw i).getD 0 0 ≤ 16 := by
  cases i <;> simp [iw, ienc]

/-! ### Registers and the program -/

/-- The constant register holding `j` (`j ≤ 16`). -/
abbrev kr (j : ℕ) : ℕ := 120 + j

/-- Load the words `ws` at the address in `r112`, advancing it (`r121 = 1`). -/
def loadW : List ℕ → Stmt
  | [] => .skip
  | w :: ws => .seq (block [.constN 117 w, .storeN 112 117, .addN 112 112 121]) (loadW ws)

/-- **Load a program** at the address `CB` held in `r100`. -/
def loadCode (prog : Program) : Stmt :=
  .seq (block [.constN 121 1, .copyN 112 100]) (loadW (progWords prog))

/-- Fetch the instruction at the simulated program counter: opcode `r108`, arguments `r109`,
`r110`, `r111`, the address `RB + x` of the first argument in `r116`, and the simulated
registers named by the three arguments in `r113`, `r114`, `r115`. -/
def fetch : Stmt := block [.mulN 112 124 106, .addN 112 112 100,
  .loadN 108 112, .addN 112 112 121, .loadN 109 112, .addN 112 112 121, .loadN 110 112,
  .addN 112 112 121, .loadN 111 112,
  .addN 116 101 109, .loadN 113 116, .addN 112 101 110, .loadN 114 112,
  .addN 112 101 111, .loadN 115 112]

/-- Advance the simulated program counter. -/
abbrev inc : Instr := .addN 106 106 121

/-- The cases, by opcode. -/
def cases : List Stmt :=
  [ block [.copyN 107 120],                                         -- halt
    block [.storeN 116 104, inc],                                   -- inputSize
    block [.storeN 116 110, inc],                                   -- constN
    block [.storeN 116 114, inc],                                   -- copyN
    block [.addN 117 114 115, .storeN 116 117, inc],                -- addN
    block [.subN 117 114 115, .storeN 116 117, inc],                -- subN
    block [.mulN 117 114 115, .storeN 116 117, inc],                -- mulN
    block [.divN 117 114 115, .storeN 116 117, inc],                -- divN
    block [.modN 117 114 115, .storeN 116 117, inc],                -- modN
    block [.addN 112 102 114, .loadN 117 112, .storeN 116 117, inc], -- loadN
    block [.addN 112 102 113, .storeN 112 114, inc],                -- storeN
    block [.addN 112 103 114, .loadN 117 112, .storeN 116 117, inc], -- readIn
    block [.storeN 116 120, inc],                                   -- rand
    block [.copyN 106 109],                                         -- jump
    .ifLtN 113 114 (block [.copyN 106 111]) (block [inc]),          -- brLtN
    block [.storeN 105 113, .addN 105 105 121, inc] ]               -- outN

/-- Dispatch on the opcode `r108`: the cases from opcode `j` on. -/
def disp : List Stmt → ℕ → Stmt
  | [], _ => block [.copyN 107 120]
  | s :: l, j => .ifLtN 108 (kr (j + 1)) s (disp l (j + 1))

/-- One simulated step. -/
def body : Stmt := .seq fetch (disp cases 0)

/-- Set the constants, the running flag and the simulated program counter. -/
def start : Stmt := block [.constN 120 0, .constN 121 1, .constN 122 2, .constN 123 3,
  .constN 124 4, .constN 125 5, .constN 126 6, .constN 127 7, .constN 128 8, .constN 129 9,
  .constN 130 10, .constN 131 11, .constN 132 12, .constN 133 13, .constN 134 14,
  .constN 135 15, .constN 136 16, .constN 107 1, .constN 106 0]

/-- **The interpreter.** -/
def interp : Stmt := .seq start (.whileLtN 120 107 body)

theorem wordOnly_loadW (ws : List ℕ) : (loadW ws).wordOnly = true := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [loadW, Stmt.wordOnly, ih, Instr.isReal, block]

theorem wordOnly_loadCode (prog : Program) : (loadCode prog).wordOnly = true := by
  simp [loadCode, Stmt.wordOnly, wordOnly_loadW, Instr.isReal, block]

theorem wordOnly_interp : interp.wordOnly = true := by
  decide

/-! ### Dispatch -/

section disp
variable {P : Input} {W : ℕ}

theorem disp_exec (l : List Stmt) (j m : ℕ) {e : Config} (Q : Config → ℕ → Prop)
    (hop : e.nreg 108 = j + m) (hk : ∀ i, i ≤ 16 → e.nreg (kr i) = i) (hm : m < l.length)
    (hl : j + l.length ≤ 16)
    (h : ∃ e' k, Exec P W l[m] e e' k ∧ Q e' (k + 2 * m + 1)) :
    ∃ e' k, Exec P W (disp l j) e e' k ∧ Q e' k := by
  induction l generalizing j m Q with
  | nil => simp at hm
  | cons s l ih =>
    simp only [List.length_cons] at hm hl
    rcases m with _ | m
    · refine spec_ifLtN_true ?_ ?_
      · rw [hop, hk _ (by omega)]; omega
      · simpa using h
    · refine spec_ifLtN_false ?_ ?_
      · rw [hop, hk _ (by omega)]; omega
      · refine ih (j + 1) m (fun e k => Q e (k + 2)) (by rw [hop]; omega) (by omega) (by omega) ?_
        obtain ⟨e', k, ex, q⟩ := h
        exact ⟨e', k, by simpa using ex, by
          have : k + 2 * (m + 1) + 1 = k + 2 * m + 1 + 2 := by ring
          rw [← this]; exact q⟩

end disp

/-! ### Loading -/

section load
variable {P : Input} {W : ℕ}

theorem loadW_exec (ws : List ℕ) (e : Config) (hw : WordsBounded W e) (h121 : e.nreg 121 = 1)
    (hws : ∀ w ∈ ws, w ≤ W) (hA : e.nreg 112 + ws.length ≤ W) :
    ∃ e' k, Exec P W (loadW ws) e e' k ∧ k = 3 * ws.length ∧
      (∀ i < ws.length, e'.nmem (e.nreg 112 + i) = ws.getD i 0) ∧
      (∀ a, (a < e.nreg 112 ∨ e.nreg 112 + ws.length ≤ a) → e'.nmem a = e.nmem a) ∧
      (∀ r, r ≠ 112 → r ≠ 117 → e'.nreg r = e.nreg r) ∧
      e'.nreg 112 = e.nreg 112 + ws.length ∧ e'.output = e.output := by
  induction ws generalizing e with
  | nil =>
    exact ⟨e, 0, .skip hw, rfl, fun i hi => by simp at hi, fun _ _ => rfl, fun _ _ _ => rfl,
      by simp, rfl⟩
  | cons w ws ih =>
    simp only [List.length_cons] at hA
    refine spec_seq ?_
    exec_block
    · exact hws w (by simp)
    · config_simp; omega
    · obtain ⟨e', k, ex, hk, hm, hfr, hr, h112, ho⟩ := ih _ ‹_› (by config_simp; exact h121)
        (fun w hw => hws w (by simp [hw])) (by config_simp; omega)
      config_simp at hm; config_simp at hfr; config_simp at hr; config_simp at h112
      config_simp at ho
      simp only [upd_apply] at hfr h112 hm
      rw [h121] at hm hfr h112
      refine ⟨e', k, ex, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · intro i hi
        rcases i with _ | i
        · rw [hfr _ (by left; omega)]; simp [upd_apply]
        · have := hm i (by simpa using hi)
          simp only [List.getD_cons_succ]
          rw [← this]; congr 1; omega
      · intro a ha
        rw [hfr _ (by simp only [List.length_cons] at ha; omega)]
        simp only [List.length_cons] at ha
        simp [upd_apply]; omega
      · intro r h1 h2
        rw [hr r h1 h2]; simp [upd_apply, h1, h2]
      · rw [h112]; simp; omega
      · rw [ho]

theorem progWords_le {prog : Program} {W : ℕ} (hl : progLit prog ≤ W) (h16 : 16 ≤ W) :
    ∀ w ∈ progWords prog, w ≤ W := by
  intro w hw
  obtain ⟨i, hi, hw⟩ := List.mem_flatMap.1 hw
  have hlit := litB_le_progLit hi
  simp only [iw, List.mem_cons, List.mem_nil_iff, or_false] at hw
  have h0 : (ienc i).1 ≤ 16 := by cases i <;> simp [ienc]
  unfold litB at hlit
  rcases hw with rfl | rfl | rfl | rfl <;> omega

/-- **Loading a program** at the address in `r100`. -/
theorem loadCode_exec {prog : Program} (e : Config) (hw : WordsBounded W e)
    (hl : progLit prog ≤ W) (h16 : 16 ≤ W) (hA : e.nreg 100 + 4 * prog.length ≤ W) :
    ∃ e' k, Exec P W (loadCode prog) e e' k ∧ k = 12 * prog.length + 2 ∧
      (∀ i < 4 * prog.length, e'.nmem (e.nreg 100 + i) = (progWords prog).getD i 0) ∧
      (∀ a, (a < e.nreg 100 ∨ e.nreg 100 + 4 * prog.length ≤ a) → e'.nmem a = e.nmem a) ∧
      (∀ r, r ≠ 112 → r ≠ 117 → r ≠ 121 → e'.nreg r = e.nreg r) ∧ e'.output = e.output := by
  unfold loadCode
  refine spec_seq ?_
  exec_block
  · omega
  · obtain ⟨e', k, ex, hk, hm, hfr, hr, h112, ho⟩ := loadW_exec (P := P) (progWords prog) _ ‹_›
      (by config_simp) (progWords_le hl h16) (by config_simp; simpa using hA)
    refine ⟨e', k, ex, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hk]; simp; ring
    · intro i hi; have := hm i (by simpa using hi); config_simp at this; exact this
    · intro a ha; rw [hfr a (by config_simp; simpa using ha)]
    · intro r h1 h2 h3; rw [hr r h1 h2]; config_simp; simp [upd_apply, h1, h3]
    · rw [ho]

end load

/-! ### The simulation relation -/

/-- The layout of a call: code at `CB`, simulated registers at `RB`, simulated memory at `MB`,
input at `IB`, output at `OB`; `L` bounds the literals of the program, `W` is the word bound and
`T` the step bound of the simulated run, `W'` the word bound of the interpreter. -/
structure Lay where
  /-- Code base. -/
  CB : ℕ
  /-- Base of the simulated registers. -/
  RB : ℕ
  /-- Base of the simulated memory. -/
  MB : ℕ
  /-- Base of the input. -/
  IB : ℕ
  /-- Base of the output. -/
  OB : ℕ
  /-- Bound on the literals of the program. -/
  L : ℕ
  /-- Word bound of the simulated run. -/
  W : ℕ
  /-- Step bound of the simulated run. -/
  T : ℕ
  /-- Word bound of the interpreter. -/
  W' : ℕ

/-- The intervals `[a, a + la)` and `[b, b + lb)` are disjoint. -/
def Disj (a la b lb : ℕ) : Prop := a + la ≤ b ∨ b + lb ≤ a

/-- A layout fit for `prog`: every address and literal fits the word bound `W'`, and the
regions written (simulated registers, simulated memory, output) are disjoint from each other and
from the regions read (code, input). -/
structure Lay.Ok (ly : Lay) (prog : Program) : Prop where
  lit : progLit prog ≤ ly.L
  k16 : 16 ≤ ly.W'
  bC : ly.CB + 4 * prog.length ≤ ly.W'
  bR : ly.RB + ly.L ≤ ly.W'
  bM : ly.MB + ly.W ≤ ly.W'
  bI : ly.IB + ly.W ≤ ly.W'
  bO : ly.OB + ly.T ≤ ly.W'
  dCR : Disj ly.CB (4 * prog.length) ly.RB (ly.L + 1)
  dCM : Disj ly.CB (4 * prog.length) ly.MB (ly.W + 1)
  dCO : Disj ly.CB (4 * prog.length) ly.OB ly.T
  dIR : Disj ly.IB (ly.W + 1) ly.RB (ly.L + 1)
  dIM : Disj ly.IB (ly.W + 1) ly.MB (ly.W + 1)
  dIO : Disj ly.IB (ly.W + 1) ly.OB ly.T
  dRM : Disj ly.RB (ly.L + 1) ly.MB (ly.W + 1)
  dRO : Disj ly.RB (ly.L + 1) ly.OB ly.T
  dMO : Disj ly.MB (ly.W + 1) ly.OB ly.T

/-- The cells the interpreter may write when `m` words have been printed. -/
def Wr (ly : Lay) (m : ℕ) (a : ℕ) : Prop :=
  (ly.RB ≤ a ∧ a ≤ ly.RB + ly.L) ∨ (ly.MB ≤ a ∧ a ≤ ly.MB + ly.W) ∨ (ly.OB ≤ a ∧ a < ly.OB + m)

/-- What does not change during a call: the bases, the constants, the code and the input. -/
structure Static (prog : Program) (d : List ℕ) (ly : Lay) (e : Config) : Prop where
  wb : WordsBounded ly.W' e
  b0 : e.nreg 100 = ly.CB
  b1 : e.nreg 101 = ly.RB
  b2 : e.nreg 102 = ly.MB
  b3 : e.nreg 103 = ly.IB
  b4 : e.nreg 104 = d.length
  kr : ∀ i, i ≤ 16 → e.nreg (kr i) = i
  code : ∀ i < 4 * prog.length, e.nmem (ly.CB + i) = (progWords prog).getD i 0
  inp : ∀ i ≤ ly.W, e.nmem (ly.IB + i) = d.getD i 0

/-- The interpreter state `e` represents the simulated configuration `c`. -/
structure Sim (ly : Lay) (c e : Config) : Prop where
  pc : e.nreg 106 = c.pc
  regs : ∀ r ≤ ly.L, e.nmem (ly.RB + r) = c.nreg r
  mem : ∀ a ≤ ly.W, e.nmem (ly.MB + a) = c.nmem a
  op : e.nreg 105 = ly.OB + c.output.length
  out : ∀ j < c.output.length, e.nmem (ly.OB + j) = c.output.getD j 0
  olen : c.output.length ≤ ly.T

/-- The frame of a step: registers below `105` and from `118` on, memory outside `Wr ly m` and
the output are unchanged. -/
def BFr (ly : Lay) (m : ℕ) (e e' : Config) : Prop :=
  (∀ r, (r < 105 ∨ 118 ≤ r) → e'.nreg r = e.nreg r) ∧ (∀ a, ¬ Wr ly m a → e'.nmem a = e.nmem a) ∧
    e'.output = e.output

/-- The registers after `fetch`. -/
structure Fetched (ly : Lay) (ins : Instr) (c e : Config) : Prop where
  op : e.nreg 108 = (iw ins).getD 0 0
  x : e.nreg 109 = (iw ins).getD 1 0
  y : e.nreg 110 = (iw ins).getD 2 0
  z : e.nreg 111 = (iw ins).getD 3 0
  tx : e.nreg 116 = ly.RB + (iw ins).getD 1 0
  u : e.nreg 113 = c.nreg ((iw ins).getD 1 0)
  v : e.nreg 114 = c.nreg ((iw ins).getD 2 0)
  w : e.nreg 115 = c.nreg ((iw ins).getD 3 0)

section sim
variable {prog : Program} {ly : Lay}

theorem ite_neg' {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

theorem Static.of_frame {d : List ℕ} {m : ℕ} {e e' : Config} (hok : ly.Ok prog)
    (hS : Static prog d ly e) (hF : BFr ly m e e') (hm : m ≤ ly.T)
    (hw : WordsBounded ly.W' e') : Static prog d ly e' := by
  obtain ⟨hr, hmem, -⟩ := hF
  have hD := hok.dCR; have hD2 := hok.dCM; have hD3 := hok.dCO; have hD4 := hok.dIR
  have hD5 := hok.dIM; have hD6 := hok.dIO
  unfold Disj at *
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr _ (by omega)]; exact hS.b0
  · rw [hr _ (by omega)]; exact hS.b1
  · rw [hr _ (by omega)]; exact hS.b2
  · rw [hr _ (by omega)]; exact hS.b3
  · rw [hr _ (by omega)]; exact hS.b4
  · intro i hi; rw [hr _ (Or.inr (by show 118 ≤ 120 + i; omega))]; exact hS.kr i hi
  · intro i hi; rw [hmem _ (by unfold Wr; omega)]; exact hS.code i hi
  · intro i hi; rw [hmem _ (by unfold Wr; omega)]; exact hS.inp i hi

theorem Sim.setReg {c c' e e' : Config} (hok : ly.Ok prog) (hS : Sim ly c e) {x v : ℕ}
    (hx : x ≤ ly.L) (hpc : e'.nreg 106 = c'.pc) (h105 : e'.nreg 105 = e.nreg 105)
    (hm : e'.nmem = upd e.nmem (ly.RB + x) v) (hr : c'.nreg = upd c.nreg x v)
    (hcm : c'.nmem = c.nmem) (ho : c'.output = c.output) : Sim ly c' e' := by
  have hD := hok.dRM; have hD2 := hok.dRO
  unfold Disj at hD hD2
  have hT := hS.olen
  refine ⟨hpc, ?_, ?_, ?_, ?_, by rw [ho]; exact hT⟩
  · intro r hr'
    rw [hm, hr, upd_apply, upd_apply]
    by_cases h : r = x
    · subst h; simp
    · rw [ite_neg' (by omega), ite_neg' h]; exact hS.regs r hr'
  · intro a ha
    rw [hm, hcm, upd_apply, ite_neg' (by omega)]; exact hS.mem a ha
  · rw [h105, ho]; exact hS.op
  · intro j hj
    rw [ho] at hj ⊢
    rw [hm, upd_apply, ite_neg' (by omega)]; exact hS.out j hj

theorem Sim.setMem {c c' e e' : Config} (hok : ly.Ok prog) (hS : Sim ly c e) {a v : ℕ}
    (ha : a ≤ ly.W) (hpc : e'.nreg 106 = c'.pc) (h105 : e'.nreg 105 = e.nreg 105)
    (hm : e'.nmem = upd e.nmem (ly.MB + a) v) (hr : c'.nreg = c.nreg)
    (hcm : c'.nmem = upd c.nmem a v) (ho : c'.output = c.output) : Sim ly c' e' := by
  have hD := hok.dRM; have hD2 := hok.dMO
  unfold Disj at hD hD2
  have hT := hS.olen
  refine ⟨hpc, ?_, ?_, ?_, ?_, by rw [ho]; exact hT⟩
  · intro r hr'
    rw [hm, hr, upd_apply, ite_neg' (by omega)]; exact hS.regs r hr'
  · intro b hb
    rw [hm, hcm, upd_apply, upd_apply]
    by_cases h : b = a
    · subst h; simp
    · rw [ite_neg' (by omega), ite_neg' h]; exact hS.mem b hb
  · rw [h105, ho]; exact hS.op
  · intro j hj
    rw [ho] at hj ⊢
    rw [hm, upd_apply, ite_neg' (by omega)]; exact hS.out j hj

theorem Sim.setPc {c c' e e' : Config} (hS : Sim ly c e) (hpc : e'.nreg 106 = c'.pc)
    (h105 : e'.nreg 105 = e.nreg 105) (hm : e'.nmem = e.nmem) (hr : c'.nreg = c.nreg)
    (hcm : c'.nmem = c.nmem) (ho : c'.output = c.output) : Sim ly c' e' := by
  refine ⟨hpc, ?_, ?_, ?_, ?_, by rw [ho]; exact hS.olen⟩
  · intro r hr'; rw [hm, hr]; exact hS.regs r hr'
  · intro a ha; rw [hm, hcm]; exact hS.mem a ha
  · rw [h105, ho]; exact hS.op
  · intro j hj; rw [ho] at hj ⊢; rw [hm]; exact hS.out j hj

theorem Sim.emit {c c' e e' : Config} (hok : ly.Ok prog) (hS : Sim ly c e) {v : ℕ}
    (hpc : e'.nreg 106 = c'.pc) (h105 : e'.nreg 105 = e.nreg 105 + 1)
    (hm : e'.nmem = upd e.nmem (e.nreg 105) v) (hr : c'.nreg = c.nreg)
    (hcm : c'.nmem = c.nmem) (ho : c'.output = c.output ++ [v])
    (hT : c'.output.length ≤ ly.T) : Sim ly c' e' := by
  have hD := hok.dRO; have hD2 := hok.dMO
  unfold Disj at hD hD2
  have hop := hS.op
  rw [ho] at hT
  simp only [List.length_append, List.length_singleton] at hT
  refine ⟨hpc, ?_, ?_, ?_, ?_, by rw [ho]; simpa using hT⟩
  · intro r hr'
    rw [hm, hr, upd_apply, ite_neg' (by omega)]; exact hS.regs r hr'
  · intro a ha
    rw [hm, hcm, upd_apply, ite_neg' (by omega)]; exact hS.mem a ha
  · rw [h105, hop, ho]; simp; omega
  · intro j hj
    rw [ho] at hj ⊢
    simp only [List.length_append, List.length_singleton] at hj
    rw [hm, upd_apply, hop]
    by_cases h : j = c.output.length
    · subst h; simp
    · rw [ite_neg' (by omega), List.getD_append _ _ _ _ (by omega)]; exact hS.out j (by omega)

end sim

/-! ### One step -/

section step
variable {prog : Program} {ly : Lay} {P : Input}

theorem lit_le {i : Instr} (hok : ly.Ok prog) (hi : i ∈ prog) {j : ℕ} (hj : 1 ≤ j) :
    (iw i).getD j 0 ≤ ly.L :=
  (iw_getD_le hj).trans ((litB_le_progLit hi).trans hok.lit)

theorem fetch_exec {d : List ℕ} {c e : Config} (hok : ly.Ok prog) (hS : Static prog d ly e)
    (hSim : Sim ly c e) (hpc : c.pc < prog.length) :
    ∃ e1 k, Exec P ly.W' fetch e e1 k ∧ k = 15 ∧ Fetched ly prog[c.pc] c e1 ∧
      e1.nmem = e.nmem ∧ e1.output = e.output ∧ (∀ r, (r < 108 ∨ 117 ≤ r) → e1.nreg r = e.nreg r)
          := by
  have hw := hS.wb
  have h124 : e.nreg 124 = 4 := hS.kr 4 (by omega)
  have h121 : e.nreg 121 = 1 := hS.kr 1 (by omega)
  have h106 := hSim.pc
  have h100 := hS.b0
  have h101 := hS.b1
  have hmem : prog[c.pc] ∈ prog := List.getElem_mem hpc
  have hcode : ∀ j < 4, e.nmem (ly.CB + (4 * c.pc + j)) = (iw prog[c.pc]).getD j 0 := by
    intro j hj
    rw [hS.code _ (by omega), progWords_getD hpc j hj]
  have hc0 : e.nmem (4 * c.pc + ly.CB) = (iw prog[c.pc]).getD 0 0 := by
    rw [← hcode 0 (by omega)]; congr 1; omega
  have hc1 : e.nmem (4 * c.pc + ly.CB + 1) = (iw prog[c.pc]).getD 1 0 := by
    rw [← hcode 1 (by omega)]; congr 1; omega
  have hc2 : e.nmem (4 * c.pc + ly.CB + 1 + 1) = (iw prog[c.pc]).getD 2 0 := by
    rw [← hcode 2 (by omega)]; congr 1; omega
  have hc3 : e.nmem (4 * c.pc + ly.CB + 1 + 1 + 1) = (iw prog[c.pc]).getD 3 0 := by
    rw [← hcode 3 (by omega)]; congr 1; omega
  have hl1 := lit_le hok hmem (j := 1) (by omega)
  have hl2 := lit_le hok hmem (j := 2) (by omega)
  have hl3 := lit_le hok hmem (j := 3) (by omega)
  have hbC := hok.bC
  have hbR := hok.bR
  have hr1 := hSim.regs _ hl1
  have hr2 := hSim.regs _ hl2
  have hr3 := hSim.regs _ hl3
  unfold fetch
  exec_block
  all_goals first
    | (config_simp; simp only [h124, h106, h100, h121, h101, hc0, hc1, hc2, hc3]; omega)
    | skip
  refine ⟨rfl, ?_, rfl, rfl, ?_⟩
  · simp only [h124, h106, h100, h121, h101, hc0, hc1, hc2, hc3] at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> config_simp <;>
      simp only [h124, h106, h100, h121, h101, hc0, hc1, hc2, hc3, hr1, hr2, hr3]
  · intro r hr
    config_simp
    simp only [upd_apply]
    split_ifs <;> first | rfl | omega

theorem BFr.of {m A v : ℕ} {e e' : Config}
    (hr : ∀ r, (r < 105 ∨ 118 ≤ r) → e'.nreg r = e.nreg r) (hm : e'.nmem = upd e.nmem A v)
    (hA : Wr ly m A) (ho : e'.output = e.output) : BFr ly m e e' := by
  refine ⟨hr, fun a ha => ?_, ho⟩
  rw [hm, upd_apply, ite_neg' (fun h : a = A => ha (h ▸ hA))]

theorem BFr.of_eq {m : ℕ} {e e' : Config}
    (hr : ∀ r, (r < 105 ∨ 118 ≤ r) → e'.nreg r = e.nreg r) (hm : e'.nmem = e.nmem)
    (ho : e'.output = e.output) : BFr ly m e e' :=
  ⟨hr, fun a _ => by rw [hm], ho⟩

/-- Side goals and frames of the cases. -/
macro "case_regs" : tactic =>
  `(tactic| (intro r hr; config_simp; simp only [upd_apply]; split_ifs <;> first | rfl | omega))

theorem disp_step {d : List ℕ} {c c' e : Config} {ins : Instr} (hok : ly.Ok prog)
    (hin : ins ∈ prog) (hins : prog[c.pc]? = some ins) (hreal : ins.isReal = false)
    (hst : step prog ⟨d, fun _ => 0⟩ c = some c') (hc : WordsBounded ly.W c)
    (hc' : WordsBounded ly.W c') (hlen : c'.output.length ≤ ly.T) (hpcl : c.pc < prog.length)
    (hS : Static prog d ly e) (hSim : Sim ly c e) (hF : Fetched ly ins c e) :
    ∃ e2 k, Exec P ly.W' (disp cases 0) e e2 k ∧ k ≤ 40 ∧ Sim ly c' e2 ∧
      BFr ly c'.output.length e e2 ∧ e2.nreg 107 = e.nreg 107 := by
  have hw := hS.wb
  have hk := hS.kr
  have hbM := hok.bM
  have hbC := hok.bC
  have hbR := hok.bR
  have hbI := hok.bI
  have hbO := hok.bO
  have h121 : e.nreg 121 = 1 := hS.kr 1 (by omega)
  have h120 : e.nreg 120 = 0 := hS.kr 0 (by omega)
  have h106 := hSim.pc
  have hpc1 : c.pc + 1 ≤ ly.W' := by omega
  have hx := lit_le hok hin (j := 1) (by omega)
  have hy := lit_le hok hin (j := 2) (by omega)
  have hz := lit_le hok hin (j := 3) (by omega)
  obtain ⟨hop, hxr, hyr, hzr, htx, hu, hv, hwv⟩ := hF
  cases ins with
  | halt => simp [step, hins] at hst
  | inputSize r =>
    simp only [step, hins, Option.some.injEq] at hst; subst hst
    simp only [iw, ienc, List.getD_cons_succ, List.getD_cons_zero]
        at hop hxr hyr hzr htx hu hv hwv hx hy hz
    refine disp_exec cases 0 1 _ (by rw [hop]) hk (by decide) (by decide) ?_
    simp only [cases, List.getElem_cons_succ, List.getElem_cons_zero]
    exec_block
    · config_simp; rw [h106, h121]; exact hpc1
    · refine ⟨by omega, ?_, ?_, by config_simp⟩
      · refine hSim.setReg hok hx ?_ (by config_simp) ?_ rfl rfl rfl
        · config_simp; rw [h106, h121]
        · config_simp; rw [htx, hS.b4]
      · refine BFr.of (by case_regs) (by config_simp; rw [htx, hS.b4]) (by unfold Wr; omega) rfl
  | constN r k =>
    simp only [step, hins, Option.some.injEq] at hst; subst hst
    simp only [iw, ienc, List.getD_cons_succ, List.getD_cons_zero]
        at hop hxr hyr hzr htx hu hv hwv hx hy hz
    refine disp_exec cases 0 2 _ (by rw [hop]) hk (by decide) (by decide) ?_
    simp only [cases, List.getElem_cons_succ, List.getElem_cons_zero]
    exec_block
    · config_simp; rw [h106, h121]; exact hpc1
    · refine ⟨by omega, ?_, ?_, by config_simp⟩
      · refine hSim.setReg hok hx ?_ (by config_simp) ?_ rfl rfl rfl
        · config_simp; rw [h106, h121]
        · config_simp; rw [htx, hyr]
      · refine BFr.of (by case_regs) (by config_simp; rw [htx, hyr]) (by unfold Wr; omega) rfl
  | copyN r a =>
    simp only [step, hins, Option.some.injEq] at hst; subst hst
    simp only [iw, ienc, List.getD_cons_succ, List.getD_cons_zero]
        at hop hxr hyr hzr htx hu hv hwv hx hy hz
    refine disp_exec cases 0 3 _ (by rw [hop]) hk (by decide) (by decide) ?_
    simp only [cases, List.getElem_cons_succ, List.getElem_cons_zero]
    exec_block
    · config_simp; rw [h106, h121]; exact hpc1
    · refine ⟨by omega, ?_, ?_, by config_simp⟩
      · refine hSim.setReg hok hx ?_ (by config_simp) ?_ rfl rfl rfl
        · config_simp; rw [h106, h121]
        · config_simp; rw [htx, hv]
      · refine BFr.of (by case_regs) (by config_simp; rw [htx, hv]) (by unfold Wr; omega) rfl
  | addN r a b =>
    simp only [step, hins, Option.some.injEq] at hst; subst hst
    simp only [iw, ienc, List.getD_cons_succ, List.getD_cons_zero]
        at hop hxr hyr hzr htx hu hv hwv hx hy hz
    refine disp_exec cases 0 4 _ (by rw [hop]) hk (by decide) (by decide) ?_
    simp only [cases, List.getElem_cons_succ, List.getElem_cons_zero]
    exec_block
    · config_simp; rw [hv, hwv]
      have hb := hc'.1 r; simp [upd_apply] at hb; omega
    · config_simp; rw [h106, h121]; exact hpc1
    · refine ⟨by omega, ?_, ?_, by config_simp⟩
      · refine hSim.setReg hok hx ?_ (by config_simp) ?_ rfl rfl rfl
        · config_simp; rw [h106, h121]
        · config_simp; rw [htx, hv, hwv]
      · refine BFr.of (by case_regs) (by config_simp; rw [htx, hv, hwv]) (by unfold Wr; omega) rfl
  | subN r a b =>
    simp only [step, hins, Option.some.injEq] at hst; subst hst
    simp only [iw, ienc, List.getD_cons_succ, List.getD_cons_zero]
        at hop hxr hyr hzr htx hu hv hwv hx hy hz
    refine disp_exec cases 0 5 _ (by rw [hop]) hk (by decide) (by decide) ?_
    simp only [cases, List.getElem_cons_succ, List.getElem_cons_zero]
    exec_block
    · config_simp; rw [h106, h121]; exact hpc1
    · refine ⟨by omega, ?_, ?_, by config_simp⟩
      · refine hSim.setReg hok hx ?_ (by config_simp) ?_ rfl rfl rfl
        · config_simp; rw [h106, h121]
        · config_simp; rw [htx, hv, hwv]
      · refine BFr.of (by case_regs) (by config_simp; rw [htx, hv, hwv]) (by unfold Wr; omega) rfl
  | mulN r a b =>
    simp only [step, hins, Option.some.injEq] at hst; subst hst
    simp only [iw, ienc, List.getD_cons_succ, List.getD_cons_zero]
        at hop hxr hyr hzr htx hu hv hwv hx hy hz
    refine disp_exec cases 0 6 _ (by rw [hop]) hk (by decide) (by decide) ?_
    simp only [cases, List.getElem_cons_succ, List.getElem_cons_zero]
    exec_block
    · config_simp; rw [hv, hwv]
      have hb := hc'.1 r; simp [upd_apply] at hb; omega
    · config_simp; rw [h106, h121]; exact hpc1
    · refine ⟨by omega, ?_, ?_, by config_simp⟩
      · refine hSim.setReg hok hx ?_ (by config_simp) ?_ rfl rfl rfl
        · config_simp; rw [h106, h121]
        · config_simp; rw [htx, hv, hwv]
      · refine BFr.of (by case_regs) (by config_simp; rw [htx, hv, hwv]) (by unfold Wr; omega) rfl
  | divN r a b =>
    simp only [step, hins, Option.some.injEq] at hst; subst hst
    simp only [iw, ienc, List.getD_cons_succ, List.getD_cons_zero]
        at hop hxr hyr hzr htx hu hv hwv hx hy hz
    refine disp_exec cases 0 7 _ (by rw [hop]) hk (by decide) (by decide) ?_
    simp only [cases, List.getElem_cons_succ, List.getElem_cons_zero]
    exec_block
    · config_simp; rw [h106, h121]; exact hpc1
    · refine ⟨by omega, ?_, ?_, by config_simp⟩
      · refine hSim.setReg hok hx ?_ (by config_simp) ?_ rfl rfl rfl
        · config_simp; rw [h106, h121]
        · config_simp; rw [htx, hv, hwv]
      · refine BFr.of (by case_regs) (by config_simp; rw [htx, hv, hwv]) (by unfold Wr; omega) rfl
  | modN r a b =>
    simp only [step, hins, Option.some.injEq] at hst; subst hst
    simp only [iw, ienc, List.getD_cons_succ, List.getD_cons_zero]
        at hop hxr hyr hzr htx hu hv hwv hx hy hz
    refine disp_exec cases 0 8 _ (by rw [hop]) hk (by decide) (by decide) ?_
    simp only [cases, List.getElem_cons_succ, List.getElem_cons_zero]
    exec_block
    · config_simp; rw [h106, h121]; exact hpc1
    · refine ⟨by omega, ?_, ?_, by config_simp⟩
      · refine hSim.setReg hok hx ?_ (by config_simp) ?_ rfl rfl rfl
        · config_simp; rw [h106, h121]
        · config_simp; rw [htx, hv, hwv]
      · refine BFr.of (by case_regs) (by config_simp; rw [htx, hv, hwv]) (by unfold Wr; omega) rfl
  | loadN r a =>
    simp only [step, hins, Option.some.injEq] at hst; subst hst
    simp only [iw, ienc, List.getD_cons_succ, List.getD_cons_zero]
        at hop hxr hyr hzr htx hu hv hwv hx hy hz
    have ha := hc.1 a
    have hma := hSim.mem _ ha
    refine disp_exec cases 0 9 _ (by rw [hop]) hk (by decide) (by decide) ?_
    simp only [cases, List.getElem_cons_succ, List.getElem_cons_zero]
    exec_block
    · config_simp; rw [hS.b2, hv]; omega
    · config_simp; rw [h106, h121]; exact hpc1
    · refine ⟨by omega, ?_, ?_, by config_simp⟩
      · refine hSim.setReg hok hx ?_ (by config_simp) ?_ rfl rfl rfl
        · config_simp; rw [h106, h121]
        · config_simp; rw [htx, hS.b2, hv, hma]
      · refine BFr.of (by case_regs) (by config_simp; rw [htx, hS.b2, hv,
          hma]) (by unfold Wr; omega) rfl
  | storeN a r =>
    simp only [step, hins, Option.some.injEq] at hst; subst hst
    simp only [iw, ienc, List.getD_cons_succ, List.getD_cons_zero]
        at hop hxr hyr hzr htx hu hv hwv hx hy hz
    have ha := hc.1 a
    refine disp_exec cases 0 10 _ (by rw [hop]) hk (by decide) (by decide) ?_
    simp only [cases, List.getElem_cons_succ, List.getElem_cons_zero]
    exec_block
    · config_simp; rw [hS.b2, hu]; omega
    · config_simp; rw [h106, h121]; exact hpc1
    · refine ⟨by omega, ?_, ?_, by config_simp⟩
      · refine hSim.setMem hok ha ?_ (by config_simp) ?_ rfl rfl rfl
        · config_simp; rw [h106, h121]
        · config_simp; rw [hS.b2, hu, hv]
      · refine BFr.of (by case_regs) (by config_simp; rw [hS.b2, hu, hv]) (by unfold Wr; omega) rfl
  | readIn r a =>
    simp only [step, hins, Option.some.injEq] at hst; subst hst
    simp only [iw, ienc, List.getD_cons_succ, List.getD_cons_zero]
        at hop hxr hyr hzr htx hu hv hwv hx hy hz
    have ha := hc.1 a
    have hia := hS.inp _ ha
    refine disp_exec cases 0 11 _ (by rw [hop]) hk (by decide) (by decide) ?_
    simp only [cases, List.getElem_cons_succ, List.getElem_cons_zero]
    exec_block
    · config_simp; rw [hS.b3, hv]; omega
    · config_simp; rw [h106, h121]; exact hpc1
    · refine ⟨by omega, ?_, ?_, by config_simp⟩
      · refine hSim.setReg hok hx ?_ (by config_simp) ?_ rfl rfl rfl
        · config_simp; rw [h106, h121]
        · config_simp; rw [htx, hS.b3, hv, hia]
      · refine BFr.of (by case_regs) (by config_simp; rw [htx, hS.b3, hv,
          hia]) (by unfold Wr; omega) rfl
  | rand r a =>
    simp only [step, hins, Option.some.injEq] at hst; subst hst
    simp only [iw, ienc, List.getD_cons_succ, List.getD_cons_zero]
        at hop hxr hyr hzr htx hu hv hwv hx hy hz
    refine disp_exec cases 0 12 _ (by rw [hop]) hk (by decide) (by decide) ?_
    simp only [cases, List.getElem_cons_succ, List.getElem_cons_zero]
    exec_block
    · config_simp; rw [h106, h121]; exact hpc1
    · refine ⟨by omega, ?_, ?_, by config_simp⟩
      · refine hSim.setReg hok hx ?_ (by config_simp) ?_ rfl rfl rfl
        · config_simp; rw [h106, h121]
        · config_simp; rw [htx, h120]
      · refine BFr.of (by case_regs) (by config_simp; rw [htx, h120]) (by unfold Wr; omega) rfl
  | jump l =>
    simp only [step, hins, Option.some.injEq] at hst; subst hst
    simp only [iw, ienc, List.getD_cons_succ, List.getD_cons_zero]
        at hop hxr hyr hzr htx hu hv hwv hx hy hz
    refine disp_exec cases 0 13 _ (by rw [hop]) hk (by decide) (by decide) ?_
    simp only [cases, List.getElem_cons_succ, List.getElem_cons_zero]
    exec_block
    · refine ⟨by omega, ?_, ?_, by config_simp⟩
      · exact hSim.setPc (by config_simp; rw [hxr]) (by config_simp) rfl rfl rfl rfl
      · exact BFr.of_eq (by case_regs) rfl rfl
  | brLtN a b l =>
    simp only [step, hins, Option.some.injEq] at hst; subst hst
    simp only [iw, ienc, List.getD_cons_succ, List.getD_cons_zero]
        at hop hxr hyr hzr htx hu hv hwv hx hy hz
    refine disp_exec cases 0 14 _ (by rw [hop]) hk (by decide) (by decide) ?_
    simp only [cases, List.getElem_cons_succ, List.getElem_cons_zero]
    by_cases hab : c.nreg a < c.nreg b
    · refine spec_ifLtN_true (by rw [hu, hv]; exact hab) ?_
      exec_block
      · refine ⟨by omega, ?_, ?_, by config_simp⟩
        · exact hSim.setPc (by config_simp; rw [hzr]; simp [hab]) (by config_simp) rfl rfl rfl rfl
        · exact BFr.of_eq (by case_regs) rfl rfl
    · refine spec_ifLtN_false (by rw [hu, hv]; exact hab) ?_
      exec_block
      · config_simp; rw [h106, h121]; exact hpc1
      · refine ⟨by omega, ?_, ?_, by config_simp⟩
        · exact hSim.setPc (by config_simp; rw [h106, h121]; simp [hab]) (by config_simp) rfl rfl
            rfl rfl
        · exact BFr.of_eq (by case_regs) rfl rfl
  | outN a =>
    simp only [step, hins, Option.some.injEq] at hst; subst hst
    simp only [iw, ienc, List.getD_cons_succ, List.getD_cons_zero]
        at hop hxr hyr hzr htx hu hv hwv hx hy hz
    have hop5 := hSim.op
    have hl' := hlen
    simp only [List.length_append, List.length_singleton] at hl'
    refine disp_exec cases 0 15 _ (by rw [hop]) hk (by decide) (by decide) ?_
    simp only [cases, List.getElem_cons_succ, List.getElem_cons_zero]
    exec_block
    · config_simp; rw [hop5, h121]; omega
    · config_simp; rw [h106, h121]; exact hpc1
    · refine ⟨by omega, ?_, ?_, by config_simp⟩
      · refine hSim.emit hok ?_ ?_ ?_ rfl rfl rfl hlen
        · config_simp; rw [h106, h121]
        · config_simp; rw [h121]
        · config_simp; rw [hu]
      · refine BFr.of (by case_regs) (by config_simp; rw [hu]) ?_ rfl
        unfold Wr; rw [hop5]; simp
  | _ => simp [Instr.isReal] at hreal

theorem fetch_frame {d : List ℕ} {c e e1 : Config} (hS : Static prog d ly e)
    (hSim : Sim ly c e) (hm : e1.nmem = e.nmem) (ho : e1.output = e.output)
    (hr : ∀ r, (r < 108 ∨ 117 ≤ r) → e1.nreg r = e.nreg r) (hok : ly.Ok prog)
    (hw : WordsBounded ly.W' e1) :
    Static prog d ly e1 ∧ Sim ly c e1 ∧ BFr ly 0 e e1 := by
  have hF : BFr ly 0 e e1 := BFr.of_eq (fun r h => hr r (by omega)) hm ho
  refine ⟨hS.of_frame hok hF (by omega) hw, ?_, hF⟩
  exact ⟨by rw [hr _ (by omega)]; exact hSim.pc, fun r h => by rw [hm]; exact hSim.regs r h,
    fun a h => by rw [hm]; exact hSim.mem a h, by rw [hr _ (by omega)]; exact hSim.op,
    fun j h => by rw [hm]; exact hSim.out j h, hSim.olen⟩

theorem Wr.mono {m m' a : ℕ} (h : Wr ly m a) (hm : m ≤ m') : Wr ly m' a := by
  unfold Wr at *; omega

/-- **One simulated step.** -/
theorem body_step {d : List ℕ} {c c' e : Config} (hok : ly.Ok prog) (hprog : prog.IsWord)
    (hst : step prog ⟨d, fun _ => 0⟩ c = some c') (hc : WordsBounded ly.W c)
    (hc' : WordsBounded ly.W c') (hlen : c'.output.length ≤ ly.T)
    (hS : Static prog d ly e) (hSim : Sim ly c e) :
    ∃ e2 k, Exec P ly.W' body e e2 k ∧ k ≤ 55 ∧ Sim ly c' e2 ∧ Static prog d ly e2 ∧
      BFr ly c'.output.length e e2 ∧ e2.nreg 107 = e.nreg 107 := by
  rcases hins : prog[c.pc]? with _ | ins
  · rw [step_none_of_none hins] at hst; exact nomatch hst
  obtain ⟨hpcl, hgi⟩ := List.getElem?_eq_some_iff.1 hins
  have hin : ins ∈ prog := hgi ▸ List.getElem_mem hpcl
  obtain ⟨e1, k1, ex1, hk1, hF, hm1, ho1, hr1⟩ := fetch_exec (P := P) hok hS hSim hpcl
  rw [hgi] at hF
  obtain ⟨hS1, hSim1, hB1⟩ := fetch_frame hS hSim hm1 ho1 hr1 hok ex1.wb_right
  obtain ⟨e2, k2, ex2, hk2, hSim2, hB2, h107⟩ :=
    disp_step (P := P) hok hin hins (hprog ins hin) hst hc hc' hlen hpcl hS1 hSim1 hF
  refine ⟨e2, k1 + k2, .seq ex1 ex2, by omega, hSim2,
    hS1.of_frame hok hB2 hlen ex2.wb_right, ?_, by rw [h107, hr1 _ (by omega)]⟩
  refine ⟨fun r h => by rw [hB2.1 r h, hB1.1 r h], fun a h => ?_, by rw [hB2.2.2, hB1.2.2]⟩
  rw [hB2.2.1 a h, hB1.2.1 a (fun h' => h (h'.mono (by omega)))]

/-- **The halting step**: the running flag is cleared. -/
theorem body_halt {d : List ℕ} {c e : Config} (hok : ly.Ok prog)
    (hins : prog[c.pc]? = some .halt) (hS : Static prog d ly e) (hSim : Sim ly c e) :
    ∃ e2 k, Exec P ly.W' body e e2 k ∧ k ≤ 55 ∧ Sim ly c e2 ∧ Static prog d ly e2 ∧
      BFr ly c.output.length e e2 ∧ e2.nreg 107 = 0 := by
  obtain ⟨hpcl, hgi⟩ := List.getElem?_eq_some_iff.1 hins
  obtain ⟨e1, k1, ex1, hk1, hF, hm1, ho1, hr1⟩ := fetch_exec (P := P) hok hS hSim hpcl
  rw [hgi] at hF
  obtain ⟨hS1, hSim1, hB1⟩ := fetch_frame hS hSim hm1 ho1 hr1 hok ex1.wb_right
  have hw1 := hS1.wb
  have h120 : e1.nreg 120 = 0 := hS1.kr 0 (by omega)
  have hop := hF.op
  simp only [iw, ienc, List.getD_cons_zero] at hop
  obtain ⟨e2, k2, ex2, hk2, hSim2, hB2, h107⟩ : ∃ e2 k2, Exec P ly.W' (disp cases 0) e1 e2 k2 ∧
      k2 ≤ 40 ∧ Sim ly c e2 ∧ BFr ly c.output.length e1 e2 ∧ e2.nreg 107 = 0 := by
    refine disp_exec cases 0 0 _ (by rw [hop]) hS1.kr (by decide) (by decide) ?_
    simp only [cases, List.getElem_cons_zero]
    exec_block
    refine ⟨by omega, ?_, ?_, by config_simp; exact h120⟩
    · exact hSim1.setPc (by config_simp; exact hSim1.pc) (by config_simp) rfl rfl rfl rfl
    · exact BFr.of_eq (by case_regs) rfl rfl
  refine ⟨e2, k1 + k2, .seq ex1 ex2, by omega, hSim2,
    hS1.of_frame hok hB2 hSim.olen ex2.wb_right, ?_, h107⟩
  refine ⟨fun r h => by rw [hB2.1 r h, hB1.1 r h], fun a h => ?_, by rw [hB2.2.2, hB1.2.2]⟩
  rw [hB2.2.1 a h, hB1.2.1 a (fun h' => h (h'.mono (by omega)))]

end step

/-! ### The run -/

theorem step_output_length {prog : Program} {P : Input} {c c' : Config}
    (hst : step prog P c = some c') : c'.output.length ≤ c.output.length + 1 := by
  rcases h : prog[c.pc]? with _ | ins
  · rw [step_none_of_none h] at hst; exact nomatch hst
  · cases ins <;> simp only [step, h] at hst <;> (try split at hst) <;> (try cases hst) <;>
      simp

theorem run_output_length {prog : Program} {P : Input} {i : ℕ} {c : Config}
    (h : run prog P i initConfig = some c) : c.output.length ≤ i := by
  induction i generalizing c with
  | zero => simp at h; subst h; simp [initConfig]
  | succ i ih =>
    rw [run_succ_right, Option.bind_eq_some_iff] at h
    obtain ⟨c₁, h₁, hs⟩ := h
    have := ih h₁
    have := step_output_length hs
    omega

section run
variable {prog : Program} {ly : Lay} {P : Input}

theorem start_exec {d : List ℕ} {e0 : Config} (hok : ly.Ok prog)
    (hw : WordsBounded ly.W' e0) (h100 : e0.nreg 100 = ly.CB) (h101 : e0.nreg 101 = ly.RB)
    (h102 : e0.nreg 102 = ly.MB) (h103 : e0.nreg 103 = ly.IB) (h104 : e0.nreg 104 = d.length)
    (h105 : e0.nreg 105 = ly.OB)
    (hcode : ∀ i < 4 * prog.length, e0.nmem (ly.CB + i) = (progWords prog).getD i 0)
    (hregs : ∀ r ≤ ly.L, e0.nmem (ly.RB + r) = 0) (hmem : ∀ a ≤ ly.W, e0.nmem (ly.MB + a) = 0)
    (hinp : ∀ i ≤ ly.W, e0.nmem (ly.IB + i) = d.getD i 0) :
    ∃ e1 k1, Exec P ly.W' start e0 e1 k1 ∧ k1 = 19 ∧ Static prog d ly e1 ∧
      Sim ly initConfig e1 ∧ (∀ r, (r < 105 ∨ 140 ≤ r) → e1.nreg r = e0.nreg r) ∧
      e1.nmem = e0.nmem ∧ e1.output = e0.output ∧ e1.nreg 107 = 1 := by
  have k16 := hok.k16
  unfold start
  exec_block
  all_goals first | omega | skip
  refine ⟨rfl, ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, rfl, rfl,
    by config_simp⟩
  · config_simp; exact h100
  · config_simp; exact h101
  · config_simp; exact h102
  · config_simp; exact h103
  · config_simp; exact h104
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> (simp only [kr, Nat.reduceAdd]; config_simp)
  · exact hcode
  · exact hinp
  · config_simp; rfl
  · intro r hr; simp [initConfig, hregs r hr]
  · intro a ha; simp [initConfig, hmem a ha]
  · config_simp; simp [initConfig, h105]
  · intro j hj; simp [initConfig] at hj
  · simp [initConfig]
  · intro r hr; simp (disch := omega) only [upd_other]

/-- **The interpreter.** If `prog` is a word program that runs on the input `d` within `T`
steps with word bound `W` and prints `out`, the interpreter started with the bases of a fit
layout in its registers, the program loaded at `CB`, zero simulated registers and memory, and the
input at `IB`, runs within `60 T + 30` steps, writes `out` at `OB` (leaving the output pointer at
`OB + |out|`), and changes no register below `105` or from `140` on, no cell outside the
simulated registers, the simulated memory and the printed words, and not the output. -/
theorem interp_exec {d out : List ℕ} {e0 : Config} (hprog : prog.IsWord)
    (hrun : RunsWithin prog ⟨d, fun _ => 0⟩ ly.W ly.T out) (hok : ly.Ok prog)
    (hw : WordsBounded ly.W' e0) (h100 : e0.nreg 100 = ly.CB) (h101 : e0.nreg 101 = ly.RB)
    (h102 : e0.nreg 102 = ly.MB) (h103 : e0.nreg 103 = ly.IB) (h104 : e0.nreg 104 = d.length)
    (h105 : e0.nreg 105 = ly.OB)
    (hcode : ∀ i < 4 * prog.length, e0.nmem (ly.CB + i) = (progWords prog).getD i 0)
    (hregs : ∀ r ≤ ly.L, e0.nmem (ly.RB + r) = 0) (hmem : ∀ a ≤ ly.W, e0.nmem (ly.MB + a) = 0)
    (hinp : ∀ i ≤ ly.W, e0.nmem (ly.IB + i) = d.getD i 0) :
    ∃ e' k, Exec P ly.W' interp e0 e' k ∧ k ≤ 60 * ly.T + 30 ∧ out.length < ly.T ∧
      e'.nreg 105 = ly.OB + out.length ∧ (∀ j < out.length, e'.nmem (ly.OB + j) = out.getD j 0) ∧
      (∀ r, (r < 105 ∨ 140 ≤ r) → e'.nreg r = e0.nreg r) ∧
      (∀ a, ¬ Wr ly out.length a → e'.nmem a = e0.nmem a) ∧ e'.output = e0.output := by
  obtain ⟨K, hKT, hbd, cK, hcK, hhalt, hout⟩ := hrun
  have k16 := hok.k16
  -- the start
  obtain ⟨e1, k1, ex1, hk1, hS1, hSim1, hr1, hm1, ho1, h107⟩ :=
    start_exec (P := P) hok hw h100 h101 h102 h103 h104 h105 hcode hregs hmem hinp
  -- the loop
  let I : ℕ → Config → Prop := fun i e => ∃ c, run prog ⟨d, fun _ => 0⟩ i initConfig = some c ∧
    i ≤ K ∧ Sim ly c e ∧ Static prog d ly e ∧
    (∀ r, (r < 105 ∨ 140 ≤ r) → e.nreg r = e0.nreg r) ∧
    (∀ a, ¬ Wr ly c.output.length a → e.nmem a = e0.nmem a) ∧ e.output = e0.output ∧
    (e.nreg 107 = 1 ∨ (e.nreg 107 = 0 ∧ i = K))
  let Φ : ℕ → Config → ℕ := fun i e => 60 * (K - i) + 60 * e.nreg 107
  have hI0 : I 0 e1 := ⟨initConfig, rfl, by omega, hSim1, hS1, hr1, fun a _ => by rw [hm1], ho1,
    Or.inl h107⟩
  obtain ⟨i, e', k2, ex2, hI', htest, hk2⟩ := Exec.whileLtN_ghost (P := P) (W := ly.W')
    (a := 120) (b := 107) (body := body) I Φ (fun i e h => by
      obtain ⟨c, -, -, -, hS, -⟩ := h; exact hS.wb) (fun i e hI ht => by
      obtain ⟨c, hrc, hiK, hSim, hS, hr, hm, ho, hrun⟩ := hI
      have h120 : e.nreg 120 = 0 := hS.kr 0 (by omega)
      have hrun1 : e.nreg 107 = 1 := by
        rcases hrun with h | ⟨h, -⟩
        · exact h
        · rw [h, h120] at ht; omega
      rcases Nat.lt_or_ge i K with hlt | hge
      · -- an ordinary step
        obtain ⟨c', hc'⟩ := run_eq_some_of_le hcK (show i + 1 ≤ K by omega)
        have hst : step prog ⟨d, fun _ => 0⟩ c = some c' := by
          rw [run_succ_right, hrc, Option.bind_some] at hc'; exact hc'
        obtain ⟨c₁, hc₁, hwc⟩ := hbd i (by omega)
        rw [hrc] at hc₁; cases hc₁
        obtain ⟨c₂, hc₂, hwc'⟩ := hbd (i + 1) (by omega)
        rw [hc'] at hc₂; cases hc₂
        have hlen := run_output_length hc'
        obtain ⟨e2, k, ex, hk, hSim2, hS2, hB, h107'⟩ :=
          body_step (P := P) hok hprog hst hwc hwc' (by omega) hS hSim
        refine ⟨i + 1, e2, k, ex, ⟨c', hc', by omega, hSim2, hS2, ?_, ?_, ?_, ?_⟩, ?_⟩
        · intro r hr'; rw [hB.1 r (by omega), hr r hr']
        · intro a ha
          have hmono := (step_output_append hst)
          rw [hB.2.1 a ha, hm a (fun h => ha (h.mono ?_))]
          obtain ⟨l, hl⟩ := hmono; rw [hl]; simp
        · rw [hB.2.2, ho]
        · left; rw [h107', hrun1]
        · simp only [Φ]; rw [h107', hrun1]
          have : K - i = (K - (i + 1)) + 1 := by omega
          rw [this]; omega
      · -- the halting step
        have hiK' : i = K := by omega
        subst hiK'
        rw [hcK] at hrc; cases hrc
        obtain ⟨e2, k, ex, hk, hSim2, hS2, hB, h107'⟩ := body_halt (P := P) hok hhalt hS hSim
        refine ⟨i, e2, k, ex, ⟨cK, hcK, le_rfl, hSim2, hS2, ?_, ?_, ?_, Or.inr ⟨h107', rfl⟩⟩, ?_⟩
        · intro r hr'; rw [hB.1 r (by omega), hr r hr']
        · intro a ha; rw [hB.2.1 a ha, hm a ha]
        · rw [hB.2.2, ho]
        · simp only [Φ]; rw [h107', hrun1]; omega) hI0
  obtain ⟨c, hrc, hiK, hSim, hS, hr, hm, ho, hrun⟩ := hI'
  have h120 : e'.nreg 120 = 0 := hS.kr 0 (by omega)
  have hfin : e'.nreg 107 = 0 ∧ i = K := by
    rcases hrun with h | h
    · rw [h, h120] at htest; omega
    · exact h
  obtain ⟨-, rfl⟩ := hfin
  rw [hcK] at hrc; cases hrc
  have hlenK := run_output_length hcK
  rw [hout] at hlenK hm
  have hSo := hSim.op; have hSout := hSim.out
  rw [hout] at hSo hSout
  refine ⟨e', k1 + k2, .seq ex1 ex2, ?_, by omega, hSo, hSout, hr, hm, ho⟩
  simp only [Φ, h107, Nat.sub_zero] at hk2
  omega

/-- **A call in fresh memory.** All memory from `F` on is zero; the program is loaded below `F`
and the input (padded with zeros up to `W`) lies below `F`. The interpreter, with the simulated
registers at `F`, the simulated memory at `F + L + 1` and the output at `OB = F + L + W + 2`, runs
within `60 T + 30` steps; afterwards the output pointer is `OB + |out|`, the memory from `OB` on
holds `out` followed by zeros, and nothing below `F` has changed. -/
theorem call_exec {d out : List ℕ} {W T L W' CB IB F : ℕ} {e : Config}
    (hprog : prog.IsWord) (hrun : RunsWithin prog ⟨d, fun _ => 0⟩ W T out)
    (hL : progLit prog ≤ L) (hw : WordsBounded W' e)
    (h100 : e.nreg 100 = CB) (h101 : e.nreg 101 = F) (h102 : e.nreg 102 = F + L + 1)
    (h103 : e.nreg 103 = IB) (h104 : e.nreg 104 = d.length)
    (h105 : e.nreg 105 = F + L + W + 2)
    (hcode : ∀ i < 4 * prog.length, e.nmem (CB + i) = (progWords prog).getD i 0)
    (hinp : ∀ i ≤ W, e.nmem (IB + i) = d.getD i 0)
    (hfresh : ∀ a, F ≤ a → e.nmem a = 0)
    (hCF : CB + 4 * prog.length ≤ F) (hIF : IB + W < F)
    (hW' : F + L + W + 2 + T ≤ W') (k16 : 16 ≤ W') :
    ∃ e' k, Exec P W' interp e e' k ∧ k ≤ 60 * T + 30 ∧ out.length < T ∧
      e'.nreg 105 = F + L + W + 2 + out.length ∧
      (∀ i, e'.nmem (F + L + W + 2 + i) = out.getD i 0) ∧
      (∀ a, F + L + W + 2 + out.length ≤ a → e'.nmem a = 0) ∧
      (∀ a < F, e'.nmem a = e.nmem a) ∧
      (∀ r, (r < 105 ∨ 140 ≤ r) → e'.nreg r = e.nreg r) ∧ e'.output = e.output := by
  let ly : Lay := ⟨CB, F, F + L + 1, IB, F + L + W + 2, L, W, T, W'⟩
  have hok : ly.Ok prog := by
    refine ⟨hL, k16, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [ly, Disj] <;> omega
  obtain ⟨e', k, ex, hk, hlt, h105', hout, hr, hm, ho⟩ :=
    interp_exec (ly := ly) (P := P) hprog hrun hok hw h100 h101 h102 h103 h104 h105 hcode
      (fun r _ => hfresh _ (by simp only [ly]; omega))
      (fun a _ => hfresh _ (by simp only [ly]; omega)) hinp
  refine ⟨e', k, ex, hk, hlt, h105', fun i => ?_, fun a ha => ?_, fun a ha => ?_, hr, ho⟩
  · by_cases hi : i < out.length
    · exact hout i hi
    · rw [hm _ (by simp only [Wr, ly]; omega), hfresh _ (by omega),
        List.getD_eq_default _ _ (by omega)]
  · rw [hm _ (by simp only [Wr, ly]; omega), hfresh _ (by omega)]
  · rw [hm _ (by simp only [Wr, ly]; omega)]

end run

end Interp

end Machine

end WordRAM
