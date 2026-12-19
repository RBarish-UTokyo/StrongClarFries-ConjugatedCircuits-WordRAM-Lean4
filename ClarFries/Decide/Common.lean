module

public import ClarFries.Decide.Words
public import WordRAM.Programs.Tactics

/-!
# Program blocks shared by the machine programs

The programs of `ClarFries/Decide/Search.lean`, `ClarFries/Decide/Match.lean` and the
Hopcroft–Karp modules read a list of words in the form of `ClarFries/Decide/Words.lean` and share
a register convention and a few blocks: `init` sets up the constant registers (`Consts`):
`r0 = 0`, `r1 = 1`, `r2 = n`, `r3 = 2 + n` (the input position of `off 0`), `r4 = 3 + 2n` (the
input position of `tgt 0`), `r14 = 2` and `r16 = m`; `readSlot` reads the target (into `r8`) and
the weight (into `r9`) of the slot `r6`; `push r` pushes `r` on a stack kept at `nmem (n + k)`, with
stack pointer `r11`.
-/

@[expose] public section

namespace ClarFries

namespace Code

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs Finset

/-! ### The program -/

/-- Read the target (into `r8`) and the weight (into `r9`) of slot `r6`. -/
def readSlot : Stmt := block [.addN 10 6 6, .addN 10 10 4, .readIn 8 10, .addN 10 10 1,
  .readIn 9 10]

/-- Push `r` on the stack. -/
def push (r : ℕ) : Stmt := block [.addN 10 2 11, .storeN 10 r, .addN 11 11 1]

/-- Set up the constants. -/
def init : Stmt := block [.readIn 2 0, .constN 1 1, .readIn 16 1, .constN 14 2, .addN 3 2 14,
  .addN 4 3 2, .addN 4 4 1, .copyN 6 0, .copyN 5 0, .copyN 11 0, .copyN 12 0, .copyN 13 0]

/-! ### Well-formed inputs -/

theorem off_le_off_of_mono {d : List ℕ} (hmono : ∀ v < nv d, off d v ≤ off d (v + 1)) {u v : ℕ}
    (huv : u ≤ v) (hv : v ≤ nv d) : off d u ≤ off d v := by
  induction v with
  | zero => obtain rfl : u = 0 := by omega
            exact le_rfl
  | succ v ih =>
    rcases Nat.eq_or_lt_of_le huv with rfl | h
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (hmono v (by omega))

/-! ### Blocks -/

/-- The input. -/
def inp (d : List ℕ) : Input := ⟨d, fun _ => 0⟩

/-- The constant registers. -/
def Consts (d : List ℕ) (c : Config) : Prop :=
  c.nreg 0 = 0 ∧ c.nreg 1 = 1 ∧ c.nreg 2 = nv d ∧ c.nreg 3 = 2 + nv d ∧
    c.nreg 4 = 3 + 2 * nv d ∧ c.nreg 14 = 2 ∧ c.nreg 16 = ns d

/-- The configuration after `readSlot`. -/
def afterRead (d : List ℕ) (c : Config) : Config :=
  { c with
    nreg := upd (upd (upd c.nreg 10 (4 + 2 * nv d + 2 * c.nreg 6)) 8 (tgt d (c.nreg 6))) 9
      (wt d (c.nreg 6)) }

section blocks
variable {d : List ℕ} {W : ℕ}

theorem readSlot_exec' (hwl : ∀ i, word d i ≤ W) (hs : 4 + 2 * nv d + 2 * ns d ≤ W) (c : Config)
    (hc : WordsBounded W c) (hC : Consts d c)
    (hi : c.nreg 6 < ns d) : Exec (inp d) W readSlot c (afterRead d c) 5 := by
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hC
  suffices ∃ c' k, Exec (inp d) W readSlot c c' k ∧ c' = afterRead d c ∧ k = 5 by
    obtain ⟨c', k, e, rfl, rfl⟩ := this; exact e
  unfold readSlot
  exec_block
  · omega
  · config_simp; omega
  · exact hwl _
  · config_simp; omega
  · exact hwl _
  · refine ⟨?_, rfl⟩
    congr 1
    funext r
    simp only [upd_apply, tgt, wt, word, inp]
    split_ifs <;> first | rfl | (congr 1; omega) | omega

theorem consts_of_frame {c c' : Config} (hC : Consts d c)
    (h : ∀ r, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 14 ∨ r = 16 → c'.nreg r = c.nreg r) :
    Consts d c' := by
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h _ (by omega)] <;> assumption

/-- The start, for any input whose words and positions are bounded by `W`. -/
theorem init_exec_gen (hwl : ∀ i, word d i ≤ W) (hs : 4 + 2 * nv d + 2 * ns d ≤ W) :
    ∃ c' k, Exec (inp d) W init initConfig c' k ∧ WordsBounded W c' ∧ Consts d c' ∧
      c'.nreg 5 = 0 ∧ c'.nreg 11 = 0 ∧ (∀ g, c'.nmem g = 0) ∧ c'.output = [] ∧ k = 12 := by
  have hw : WordsBounded W initConfig := ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  unfold init
  exec_block
  · exact hwl _
  · omega
  · exact hwl _
  · omega
  · config_simp; simp only [initConfig, inp]; unfold nv word at hs; omega
  · config_simp; simp only [initConfig, inp]; unfold nv word at hs; omega
  · config_simp; simp only [initConfig, inp]; unfold nv word at hs; omega
  · refine ⟨‹_›, ?_, ?_, ?_, fun g => ?_, ?_, rfl⟩
    all_goals config_simp
    all_goals simp [initConfig, inp, nv, ns, Consts, word]
    all_goals omega

/-- The `k`-th entry of the stack. -/
def stk (d : List ℕ) (c : Config) (k : ℕ) : ℕ := c.nmem (nv d + k)

/-- A stack of distinct entries in a set `S` is no longer than `S`. -/
theorem sp_le_card {f : ℕ → ℕ} {sp : ℕ} {S : Finset ℕ} (hS : ∀ k < sp, f k ∈ S)
    (hinj : ∀ k < sp, ∀ l < sp, f k = f l → k = l) : sp ≤ S.card := by
  have := Finset.card_le_card_of_injOn f (s := range sp) (t := S)
    (fun k hk => hS k (mem_range.1 hk))
    (fun k hk l hl h => hinj k (mem_range.1 hk) l (mem_range.1 hl) h)
  simpa using this

theorem sdiff_insert_eq {S P : Finset ℕ} {f : ℕ} (hf : f ∈ S \ P) :
    S \ P = insert f (S \ insert f P) := by
  ext x; simp only [mem_sdiff, mem_insert]
  constructor
  · rintro ⟨h1, h2⟩; by_cases hx : x = f <;> simp_all
  · rintro (rfl | ⟨h1, h2⟩)
    · exact mem_sdiff.1 hf
    · exact ⟨h1, fun h => h2 (Or.inr h)⟩

/-- The constant registers are unchanged. -/
def KeepsConsts (c c' : Config) : Prop :=
  ∀ r, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 14 ∨ r = 16 → c'.nreg r = c.nreg r

/-- The number of slots of a vertex. -/
def nslots (d : List ℕ) (u : ℕ) : ℕ := off d (u + 1) - off d u

end blocks

/-! ### Correctness and cost -/

end Code

end ClarFries
