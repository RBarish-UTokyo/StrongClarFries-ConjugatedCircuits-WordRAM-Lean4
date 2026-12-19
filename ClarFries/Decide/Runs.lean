module

public import ClarFries.Spec

/-!
# The runs of the three decision procedures

The three decision procedures as separate runs of word programs, with the inputs between the runs
written out: `Spec.DeterministicPfaffianTest`,
`Spec.BipartiteRuns`, `Spec.BipartiteFlowRuns`, and the input `Spec.Skeleton.dwIn` of the glue
program. The single programs of `ClarFries/Decide/SinglePfSpec.lean`,
`ClarFries/Decide/SingleBipSpec.lean` and `ClarFries/Decide/SingleFlowSpec.lean` run the same
programs through an interpreter and compute these inputs themselves; the compared statements are
`Spec.PfaffianDecision`, `Spec.BipartiteDecision` and `Spec.BipartiteFlowDecision`.
-/

@[expose] public section

namespace ClarFries

namespace Spec

open Finset

section GraphCode

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Skeleton

/-- **The input of the glue program**: the code of the faces with colour bits, the vertices of
the slots, then the output `hk` of the matching program. -/
noncomputable def dwIn (X : Skeleton G) (col : V → ZMod 2) (neg : ℕ) (hk : List ℕ) :
    List ℕ :=
  X.dwHead col neg ++ List.ofFn (n := 2 * Fintype.card G.Dart) (fun j => X.atW j) ++ hk

end Skeleton

end GraphCode

/-- **The runs of the Pfaffian test modulo the first `2|E| + 3` primes.** Six word programs (no real
instruction, `WordRAM.Program.IsWord`). `isPrime` on `[q]` prints `[1]` if `q` is prime and `[0]`
otherwise, within `8 ⌊√q⌋ + 16` steps for every word bound `W ≥ 4 q + 8`, so the machine finds the
first `2|E| + 3` primes, all at most `16 (2|E| + 3)²`, by testing `q = 0, 1, 2, …`. `orient` and
`ray` run on the encoding `rotEnc` of the rotation system, and for every prime `p`, defect and
`z = 1, -1` the chain `signs`, `build`, `detMod` runs on `sigIn` and prints one word. The skeleton
is flip connected (any two Kekulé structures are joined by flips; true when there is none) **exactly
when**, for each of the first `2|E| + 3` primes `p`, the words printed for `z = 1` and `z = -1`
agree for every defect: the decision is exact. The step bounds are for the runs only: forming the
inputs `rotEnc` and `sigIn` and comparing the printed words are not counted. The statement does not
say what the words are; in the proofs they are determinants modulo `p` of signed adjacency matrices.
-/
def DeterministicPfaffianTest : Prop :=
  ∃ orient ray signs build detMod isPrime : WordRAM.Program,
    (WordRAM.Program.IsWord orient ∧ WordRAM.Program.IsWord ray ∧ WordRAM.Program.IsWord signs ∧
      WordRAM.Program.IsWord build ∧ WordRAM.Program.IsWord detMod ∧
      WordRAM.Program.IsWord isPrime) ∧
    (∀ q W : ℕ, 4 * q + 8 ≤ W →
      WordRAM.RunsWithin isPrime (inp [q]) W (8 * Nat.sqrt q + 16) [if q.Prime then 1 else 0]) ∧
    ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (X : Skeleton G) (eF : Face X.rot ≃ Fin (Fintype.card (Face X.rot)))
      (eD : G.Dart ≃ Fin (Fintype.card G.Dart)) (eV : V ≃ Fin (Fintype.card V)),
      ∃ (a : List ℕ) (r : Finset G.Dart → List ℕ) (val : ℕ → Finset G.Dart → ℤ → ℕ),
        WordRAM.RunsWithin orient (inp (rotEnc X.rot eF eD X.outerFace))
          (27 * Fintype.card V + 16) (225 * Fintype.card V + 99) a ∧
        (∀ D (hD : D ∈ X.defects),
          WordRAM.RunsWithin ray
            (inp (rotEnc X.rot eF eD X.outerFace ++ [(eF (X.defectFace hD) : ℕ)]))
            (27 * Fintype.card V + 16) (189 * Fintype.card V + 86) (r D)) ∧
        (∀ p : ℕ, p.Prime → ∀ D ∈ X.defects, ∀ z : ℤ, (z = 1 ∨ z = -1) →
          ∃ s b : List ℕ,
            WordRAM.RunsWithin signs
              (inp (X.sigIn eF eD eV p (fun t => a.getD t 0)
                (fun t => if z = -1 then (r D).getD t 0 else 0)))
              (Fintype.card V * Fintype.card V + p * p + p + 45 * Fintype.card V + 24)
              (84 * Fintype.card V + 18) s ∧
            WordRAM.RunsWithin build (inp s)
              (Fintype.card V * Fintype.card V + p * p + p + 45 * Fintype.card V + 24)
              (9 * (Fintype.card V * Fintype.card V) + 66 * Fintype.card V + 21) b ∧
            WordRAM.RunsWithin detMod (inp b)
              (Fintype.card V * Fintype.card V + p * p + p + 45 * Fintype.card V + 24)
              (11 * Fintype.card V ^ 3 + 37 * Fintype.card V ^ 2 +
                12 * Fintype.card V * Nat.log 2 p + 62 * Fintype.card V + 17) [val p D z]) ∧
        (∀ i ≤ 2 * G.edgeFinset.card + 2,
          Nat.nth Nat.Prime i ≤ 16 * (2 * G.edgeFinset.card + 3) ^ 2) ∧
        (X.FlipConnected ↔ ∀ i ≤ 2 * G.edgeFinset.card + 2, ∀ D ∈ X.defects,
          val (Nat.nth Nat.Prime i) D 1 = val (Nat.nth Nat.Prime i) D (-1))

/-- **The runs of the bipartite decision.** Four word programs (no real instruction,
`WordRAM.Program.IsWord`), each reading the output of the previous one, for a skeleton whose graph
is bipartite (has a proper 2-colouring): `color` on the code `ucode G` of the graph (no colouring)
prints the code `gcode G col` of the graph with a proper 2-colouring `col`; `hk` (a maximum matching
program, Hopcroft–Karp) on `gcode G col` prints a word `b` followed by a list `μ`, with `b = 1` iff
a Kekulé structure exists; for `neg = 0` and `neg = 1`, `dw` on the input `X.dwIn col neg (b :: μ)`
(the code of the faces with the colour bits of `col` and the atoms of the slots, followed by the
whole output of `hk`) prints a code `c_neg`; `search` on `c_neg` prints one word `a_neg`. The
skeleton is flip connected (any two Kekulé structures are joined by flips) **exactly when** `b = 0`
(there is no Kekulé structure) or `a₀ = a₁ = 1`. With `n` atoms, `color` takes at most `115 n + 30`
steps and `hk` at most `(640 n + 100)(2 ⌊√n⌋ + 3) + 17 n + 32` steps, both with words at most
`15 n + 4`, each run of `dw` at most `105 n + 34` steps with words at most `19 n + 6`, and each run
of `search` at most `147 n + 22` steps with words at most `12 n + 4`: in all `O(n^{3/2})` steps
summed over these six runs, for all defects at once. The bound charges only the runs: forming the
inputs `ucode G` and `X.dwIn col neg (b :: μ)` and the final test on `b`, `a₀`, `a₁` are not
counted. The statement does not say what `μ`, `c₀` and `c₁` are; in the proofs `μ` is a Kekulé
structure and `c_neg` the code of a digraph on the faces. -/
def BipartiteRuns : Prop :=
  ∃ color hk dw search : WordRAM.Program,
    (WordRAM.Program.IsWord color ∧ WordRAM.Program.IsWord hk ∧ WordRAM.Program.IsWord dw ∧
      WordRAM.Program.IsWord search) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (X : Skeleton G), (∃ col : V → ZMod 2, ∀ u v, G.Adj u v → col u ≠ col v) →
      ∃ (col : V → ZMod 2) (b : ℕ) (μ c₀ c₁ : List ℕ) (a₀ a₁ : ℕ),
        (∀ u v, G.Adj u v → col u ≠ col v) ∧
        WordRAM.RunsWithin color (inp (ucode G)) (15 * Fintype.card V + 4)
          (115 * Fintype.card V + 30) (gcode G col) ∧
        WordRAM.RunsWithin hk (inp (gcode G col)) (15 * Fintype.card V + 4)
          ((640 * Fintype.card V + 100) * (2 * Nat.sqrt (Fintype.card V) + 3) +
            17 * Fintype.card V + 32) (b :: μ) ∧
        b ≤ 1 ∧ (b = 1 ↔ ∃ M : G.Subgraph, M.IsPerfectMatching) ∧
        WordRAM.RunsWithin dw (inp (X.dwIn col 0 (b :: μ))) (19 * Fintype.card V + 6)
          (105 * Fintype.card V + 34) c₀ ∧
        WordRAM.RunsWithin dw (inp (X.dwIn col 1 (b :: μ))) (19 * Fintype.card V + 6)
          (105 * Fintype.card V + 34) c₁ ∧
        WordRAM.RunsWithin search (inp c₀) (12 * Fintype.card V + 4)
          (147 * Fintype.card V + 22) [a₀] ∧
        WordRAM.RunsWithin search (inp c₁) (12 * Fintype.card V + 4)
          (147 * Fintype.card V + 22) [a₁] ∧
        (X.FlipConnected ↔ b = 0 ∨ (a₀ = 1 ∧ a₁ = 1))

/-- **The runs of the bipartite decision by maximum flow, `O(n log³ n)` steps.** Six word
programs and constants `c`, `k`, for a skeleton with `n` atoms whose graph is bipartite, and every
word bound `W ≥ 28 n + 8` with `c (84 n + 14)^k ≤ W`: `color` on the code `ucode G` of the graph
prints the code `gcode G col` with a proper 2-colouring `col`; `enc` on the drawing `X.bkIn col`
(the plane bipartite graph with the colour bits of `col`) prints a list `e`; `flow` (a maximum-flow
program) on `e` prints `out` within `c (n + 1)(⌊log₂ n⌋ + 1)³` steps; `dec` on `X.bkIn col ++ out`
prints a word `b` followed by a list `μ`, with `b = 1` iff a Kekulé structure exists; for `neg = 0`
and `neg = 1`, `dw` on `X.dwIn col neg (b :: μ)` prints `c_neg`, and `search` on `c_neg` prints one
word `a_neg`. The skeleton is flip connected (any two Kekulé structures are joined by flips)
**exactly when** `b = 0` (there is no Kekulé structure) or `a₀ = a₁ = 1`. The other runs take `O(n)`
steps, so the eight runs together take `O(n log³ n)` steps. The bound charges only the runs: forming
the inputs `ucode G`, `X.bkIn col`, `X.bkIn col ++ out` and `X.dwIn col neg (b :: μ)` and the final
test on `b`, `a₀`, `a₁` are not counted. -/
def BipartiteFlowRuns : Prop :=
  ∃ (color enc flow dec dw search : WordRAM.Program) (c k : ℕ),
    (WordRAM.Program.IsWord color ∧ WordRAM.Program.IsWord enc ∧ WordRAM.Program.IsWord flow ∧
      WordRAM.Program.IsWord dec ∧ WordRAM.Program.IsWord dw ∧ WordRAM.Program.IsWord search) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (X : Skeleton G), (∃ col : V → ZMod 2, ∀ u v, G.Adj u v → col u ≠ col v) →
      ∀ W, 28 * Fintype.card V + 8 ≤ W → c * (84 * Fintype.card V + 14) ^ k ≤ W →
      ∃ (col : V → ZMod 2) (e out : List ℕ) (b : ℕ) (μ c₀ c₁ : List ℕ) (a₀ a₁ : ℕ),
        (∀ u v, G.Adj u v → col u ≠ col v) ∧
        WordRAM.RunsWithin color (inp (ucode G)) (15 * Fintype.card V + 4)
          (115 * Fintype.card V + 30) (gcode G col) ∧
        WordRAM.RunsWithin enc (inp (X.bkIn col)) W (162 * Fintype.card V + 30) e ∧
        WordRAM.RunsWithin flow (inp e) W
          (c * (Fintype.card V + 1) * (Nat.log 2 (Fintype.card V) + 1) ^ 3) out ∧
        WordRAM.RunsWithin dec (inp (X.bkIn col ++ out)) (W + 22 * Fintype.card V + 6)
          (104 * Fintype.card V + 29) (b :: μ) ∧
        b ≤ 1 ∧ (b = 1 ↔ ∃ M : G.Subgraph, M.IsPerfectMatching) ∧
        WordRAM.RunsWithin dw (inp (X.dwIn col 0 (b :: μ))) (19 * Fintype.card V + 6)
          (105 * Fintype.card V + 34) c₀ ∧
        WordRAM.RunsWithin dw (inp (X.dwIn col 1 (b :: μ))) (19 * Fintype.card V + 6)
          (105 * Fintype.card V + 34) c₁ ∧
        WordRAM.RunsWithin search (inp c₀) (12 * Fintype.card V + 4)
          (147 * Fintype.card V + 22) [a₀] ∧
        WordRAM.RunsWithin search (inp c₁) (12 * Fintype.card V + 4)
          (147 * Fintype.card V + 22) [a₁] ∧
        (X.FlipConnected ↔ b = 0 ∨ (a₀ = 1 ∧ a₁ = 1))

end Spec

end ClarFries
