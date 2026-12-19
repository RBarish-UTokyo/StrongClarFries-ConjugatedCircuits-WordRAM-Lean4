module

public import WordRAM.Programs.Tactics
public import ClarFries.Spec
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith

/-!
# Primality by trial division on the word RAM

`Primality.isPrime` reads one word `q` and prints `1` if `q` is prime and `0` otherwise, by trial
division by `d = 2, 3, …` while `d² ≤ q`: **`Primality.isPrime_runsWithin`**, within
`8 ⌊√q⌋ + 16` steps for every word bound `W ≥ 4 q + 8`.
-/

@[expose] public section

namespace ClarFries

namespace Primality

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs

/-- One step of the trial division: `r6 := q mod d`; if `r6 = 0` then the flag `r3 := 0`; then
`d := d + 1` and `r4 := d²`. Registers: `r1 = q`, `r2 = d`, `r3` the flag, `r4 = d²`,
`r8 = 1`. -/
def body : Stmt :=
  .seq (block [.modN 6 1 2]) <|
  .seq (.ifLtN 6 8 (block [.constN 3 0]) .skip) <|
  block [.addN 2 2 8, .mulN 4 2 2]

/-- **Primality by trial division**: read `q`, set the flag to `1` (to `0` if `q < 2`), divide by
`d = 2, 3, …` while `d² < q + 1`, clearing the flag on a divisor, and print the flag. -/
def primeS : Stmt :=
  .seq (block [.constN 0 0, .readIn 1 0, .constN 8 1, .addN 5 1 8, .constN 2 2, .constN 3 1,
      .constN 7 2, .mulN 4 2 2]) <|
  .seq (.ifLtN 1 7 (block [.constN 3 0]) .skip) <|
  .seq (.whileLtN 4 5 body) (block [.outN 3])

/-- The program. -/
def isPrime : Program := compile primeS 0 ++ [Instr.halt]

section

variable {P : Input} {W : ℕ}

/-- The loop invariant: `d ≥ 2`, `d = 2` or `d ≤ ⌊√q⌋ + 1`, `r4 = d²`, and the flag is `1` exactly
when `q ≥ 2` has no divisor in `[2, d)`. -/
def Inv (q : ℕ) (c : Config) : Prop :=
  WordsBounded W c ∧ c.nreg 1 = q ∧ c.nreg 5 = q + 1 ∧ c.nreg 8 = 1 ∧ 2 ≤ c.nreg 2 ∧
    (c.nreg 2 = 2 ∨ c.nreg 2 ≤ Nat.sqrt q + 1) ∧ c.nreg 4 = c.nreg 2 * c.nreg 2 ∧
    (c.nreg 3 = 0 ∨ c.nreg 3 = 1) ∧
    (c.nreg 3 = 1 ↔ (2 ≤ q ∧ ∀ m, 2 ≤ m → m < c.nreg 2 → ¬ m ∣ q)) ∧ c.output = []

lemma sq_le (q : ℕ) : (Nat.sqrt q + 1) * (Nat.sqrt q + 1) ≤ 4 * q + 4 := by
  have h1 := Nat.sqrt_le' q
  have h2 : Nat.sqrt q ≤ q := Nat.sqrt_le_self q
  nlinarith

theorem body_exec (q : ℕ) (hW : 4 * q + 8 ≤ W) {c : Config} (hI : Inv (W := W) q c)
    (ht : c.nreg 4 < c.nreg 5) :
    ∃ c' k, Exec P W body c c' k ∧ Inv (W := W) q c' ∧ k ≤ 6 ∧
      Nat.sqrt q + 2 - c'.nreg 2 < Nat.sqrt q + 2 - c.nreg 2 := by
  obtain ⟨hw, h1, h5, h8, hd2, hds, h4, h3b, h3, ho⟩ := hI
  generalize hd : c.nreg 2 = d at *
  have hdq : d * d ≤ q := by omega
  have hdsq : d ≤ Nat.sqrt q := Nat.le_sqrt.2 hdq
  have hsq := sq_le q
  -- `r6 := q mod d`
  obtain ⟨c₁, k₁, e₁, hk₁, r6, f1, o1⟩ : ∃ c₁ k₁, Exec P W (block [.modN 6 1 2]) c c₁ k₁ ∧
      k₁ = 1 ∧ c₁.nreg 6 = q % d ∧ (∀ x, x ≠ 6 → c₁.nreg x = c.nreg x) ∧
      c₁.output = c.output := by
    exec_block
    all_goals try omega
    refine ⟨rfl, ?_, fun x hx => ?_, rfl⟩
    · config_simp; rw [h1, hd]
    · config_simp; simp (disch := omega) only [upd_other]
  -- the flag
  obtain ⟨c₂, k₂, e₂, hk₂, r3, f2, o2⟩ : ∃ c₂ k₂,
      Exec P W (.ifLtN 6 8 (block [.constN 3 0]) .skip) c₁ c₂ k₂ ∧ k₂ ≤ 2 ∧
      (c₂.nreg 3 = if q % d = 0 then 0 else c.nreg 3) ∧
      (∀ x, x ≠ 3 → c₂.nreg x = c₁.nreg x) ∧ c₂.output = c₁.output := by
    have hw₁ := e₁.wb_right
    by_cases hz : q % d = 0
    · have hlt : c₁.nreg 6 < c₁.nreg 8 := by rw [r6, f1 8 (by omega), h8]; omega
      obtain ⟨c₂, k₂, e₂, hk₂, r3, f2, o2⟩ : ∃ c₂ k₂, Exec P W (block [.constN 3 0]) c₁ c₂ k₂ ∧
          k₂ = 1 ∧ c₂.nreg 3 = 0 ∧ (∀ x, x ≠ 3 → c₂.nreg x = c₁.nreg x) ∧
          c₂.output = c₁.output := by
        exec_block
        all_goals try omega
        refine ⟨rfl, ?_, fun x hx => ?_, rfl⟩
        · config_simp
        · config_simp; simp (disch := omega) only [upd_other]
      exact ⟨c₂, k₂ + 1, .ifLtN_true hlt e₂, by omega, by rw [r3, if_pos hz], f2, o2⟩
    · have hnlt : ¬ c₁.nreg 6 < c₁.nreg 8 := by rw [r6, f1 8 (by omega), h8]; omega
      refine ⟨c₁, 0 + 2, .ifLtN_false hnlt (.skip hw₁), by omega, ?_, fun _ _ => rfl, rfl⟩
      rw [if_neg hz, f1 3 (by omega)]
  -- `d := d + 1`, `r4 := d²`
  have hd1 : c₂.nreg 2 = d := by rw [f2 2 (by omega), f1 2 (by omega), hd]
  have h81 : c₂.nreg 8 = 1 := by rw [f2 8 (by omega), f1 8 (by omega), h8]
  obtain ⟨c₃, k₃, e₃, hk₃, r2, r4, f3, o3⟩ : ∃ c₃ k₃,
      Exec P W (block [.addN 2 2 8, .mulN 4 2 2]) c₂ c₃ k₃ ∧ k₃ = 2 ∧ c₃.nreg 2 = d + 1 ∧
      c₃.nreg 4 = (d + 1) * (d + 1) ∧ (∀ x, x ≠ 2 → x ≠ 4 → c₃.nreg x = c₂.nreg x) ∧
      c₃.output = c₂.output := by
    have hw₂ := e₂.wb_right
    exec_block
    all_goals try (config_simp; rw [hd1, h81]; nlinarith)
    refine ⟨rfl, ?_, ?_, fun x hx hx' => ?_, rfl⟩
    · config_simp; rw [hd1, h81]
    · config_simp; rw [hd1, h81]
    · config_simp; simp (disch := omega) only [upd_other]
  have g1 : c₃.nreg 1 = q := by
    rw [f3 1 (by omega) (by omega), f2 1 (by omega), f1 1 (by omega), h1]
  have g5 : c₃.nreg 5 = q + 1 := by
    rw [f3 5 (by omega) (by omega), f2 5 (by omega), f1 5 (by omega), h5]
  have g8 : c₃.nreg 8 = 1 := by rw [f3 8 (by omega) (by omega), h81]
  have g3 : c₃.nreg 3 = if q % d = 0 then 0 else c.nreg 3 := by
    rw [f3 3 (by omega) (by omega), r3]
  have g3b : c₃.nreg 3 = 0 ∨ c₃.nreg 3 = 1 := by rw [g3]; split_ifs <;> omega
  refine ⟨c₃, k₁ + (k₂ + k₃), .seq e₁ (.seq e₂ e₃), ⟨e₃.wb_right, g1, g5, g8, by omega,
    Or.inr (by omega), by rw [r4, r2], g3b, ?_, ?_⟩, by omega, by omega⟩
  · rw [g3, r2]
    by_cases hz : q % d = 0
    · rw [if_pos hz]
      constructor
      · intro hf; omega
      · rintro ⟨-, hm⟩; exact absurd (Nat.dvd_of_mod_eq_zero hz) (hm d hd2 (by omega))
    · rw [if_neg hz]
      constructor
      · intro hf
        obtain ⟨hq2, hm⟩ := h3.1 hf
        refine ⟨hq2, fun m hm2 hmd hdiv => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hmd with hmd | hmd
        · exact hm m hm2 hmd hdiv
        · subst hmd; exact hz (Nat.mod_eq_zero_of_dvd hdiv)
      · rintro ⟨hq2, hm⟩
        exact h3.2 ⟨hq2, fun m hm2 hmd => hm m hm2 (by omega)⟩
  · rw [o3, o2, o1, ho]

/-- **Primality by trial division**: `isPrime` on the input `[q]` prints `[1]` if `q` is prime and
`[0]` otherwise, within `8 ⌊√q⌋ + 16` steps, for every word bound `W ≥ 4 q + 8`. -/
theorem isPrime_runsWithin (q : ℕ) (hW : 4 * q + 8 ≤ W) :
    RunsWithin isPrime (Spec.inp [q]) W (8 * Nat.sqrt q + 16) [if q.Prime then 1 else 0] := by
  have hsq := sq_le q
  -- the prelude
  obtain ⟨c₁, k₁, e₁, hk₁, r1, r5, r8, r2, r3, r7, r4, o1⟩ : ∃ c₁ k₁,
      Exec (Spec.inp [q]) W (block [.constN 0 0, .readIn 1 0, .constN 8 1, .addN 5 1 8,
        .constN 2 2, .constN 3 1, .constN 7 2, .mulN 4 2 2]) initConfig c₁ k₁ ∧ k₁ = 8 ∧
      c₁.nreg 1 = q ∧ c₁.nreg 5 = q + 1 ∧ c₁.nreg 8 = 1 ∧ c₁.nreg 2 = 2 ∧ c₁.nreg 3 = 1 ∧
      c₁.nreg 7 = 2 ∧ c₁.nreg 4 = 4 ∧ c₁.output = [] := by
    have hw : WordsBounded W initConfig := by
      refine ⟨fun _ => by simp [initConfig], fun _ => by simp [initConfig]⟩
    exec_block
    all_goals try (config_simp; simp [Spec.inp]; omega)
    all_goals try omega
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> config_simp <;> simp [Spec.inp, initConfig]
  -- the flag for `q < 2`
  obtain ⟨c₂, k₂, e₂, hk₂, hI⟩ : ∃ c₂ k₂,
      Exec (Spec.inp [q]) W (.ifLtN 1 7 (block [.constN 3 0]) .skip) c₁ c₂ k₂ ∧ k₂ ≤ 2 ∧
      Inv (W := W) q c₂ := by
    have hw₁ := e₁.wb_right
    have hs2 : 2 ≤ Nat.sqrt q + 2 := by omega
    by_cases hq : q < 2
    · have hlt : c₁.nreg 1 < c₁.nreg 7 := by rw [r1, r7]; exact hq
      obtain ⟨c₂, k₂, e₂, hk₂, s3, f2, o2⟩ : ∃ c₂ k₂, Exec (Spec.inp [q]) W (block [.constN 3 0])
          c₁ c₂ k₂ ∧ k₂ = 1 ∧ c₂.nreg 3 = 0 ∧ (∀ x, x ≠ 3 → c₂.nreg x = c₁.nreg x) ∧
          c₂.output = c₁.output := by
        exec_block
        all_goals try omega
        refine ⟨rfl, ?_, fun x hx => ?_, rfl⟩
        · config_simp
        · config_simp; simp (disch := omega) only [upd_other]
      refine ⟨c₂, k₂ + 1, .ifLtN_true hlt e₂, by omega, e₂.wb_right, ?_, ?_, ?_, ?_, ?_, ?_,
        Or.inl s3, ?_, ?_⟩
      · rw [f2 1 (by omega), r1]
      · rw [f2 5 (by omega), r5]
      · rw [f2 8 (by omega), r8]
      · rw [f2 2 (by omega), r2]
      · exact Or.inl (by rw [f2 2 (by omega), r2])
      · rw [f2 4 (by omega), f2 2 (by omega), r4, r2]
      · rw [s3]; constructor
        · intro h; omega
        · rintro ⟨h, -⟩; omega
      · rw [o2, o1]
    · have hnlt : ¬ c₁.nreg 1 < c₁.nreg 7 := by rw [r1, r7]; exact hq
      refine ⟨c₁, 0 + 2, .ifLtN_false hnlt (.skip hw₁), by omega, hw₁, r1, r5, r8, by omega,
        Or.inl r2, by rw [r4, r2], Or.inr r3, ?_, o1⟩
      rw [r3, r2]
      constructor
      · intro _; exact ⟨by omega, fun m hm1 hm2 => by omega⟩
      · intro _; rfl
  -- the loop
  obtain ⟨c₃, k₃, e₃, hI₃, hnt, hk₃⟩ := Exec.whileLtN_bounded (P := Spec.inp [q]) (W := W)
    (a := 4) (b := 5) (body := body) (Inv (W := W) q) (fun c => Nat.sqrt q + 2 - c.nreg 2) 6
    (fun c hc => hc.1) (fun c hc ht => body_exec q hW hc ht) hI
  obtain ⟨hw₃, s1, s5, -, sd2, sds, s4, s3b, s3, so⟩ := hI₃
  -- print the flag
  obtain ⟨c₄, k₄, e₄, hk₄, o4⟩ : ∃ c₄ k₄, Exec (Spec.inp [q]) W (block [.outN 3]) c₃ c₄ k₄ ∧
      k₄ = 1 ∧ c₄.output = [c₃.nreg 3] := by
    exec_block
    all_goals try omega
    refine ⟨rfl, ?_⟩
    config_simp; rw [so]; rfl
  have hfl : c₃.nreg 3 = if q.Prime then 1 else 0 := by
    have hqd : q < c₃.nreg 2 * c₃.nreg 2 := by rw [s4, s5] at hnt; omega
    by_cases hp : q.Prime
    · rw [if_pos hp]
      refine s3.2 ⟨hp.two_le, fun m hm2 hmd hdiv => ?_⟩
      rcases hp.eq_one_or_self_of_dvd m hdiv with h1 | h1
      · omega
      · have hlt := Nat.sqrt_lt_self (show 1 < q from hp.one_lt)
        rcases sds with h2 | h2 <;> omega
    · rw [if_neg hp]
      rcases s3b with h0 | h1
      · exact h0
      · exfalso
        obtain ⟨hq2, hm⟩ := s3.1 h1
        apply hp
        refine Nat.prime_def_le_sqrt.2 ⟨hq2, fun m hm2 hms hdiv => hm m hm2 ?_ hdiv⟩
        have : m * m ≤ q := Nat.le_sqrt.1 hms
        nlinarith
  have hrun := runsWithin_of_exec_output (s := primeS) (.seq e₁ (.seq e₂ (.seq e₃ e₄)))
    (by rw [o4, hfl])
  refine RunsWithin.mono_steps (prog := isPrime) hrun ?_
  have : k₃ ≤ 8 * Nat.sqrt q + 2 := by
    have h2 : 2 ≤ c₂.nreg 2 := hI.2.2.2.2.1
    omega
  omega

end

end Primality

end ClarFries
