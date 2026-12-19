module

public import ClarFries.Defs
public import ClarFries.ToLib
public import ClarFries.Torus.Main
public import ClarFries.Plane.Proper
public import ClarFries.Plane.Bridge
public import ClarFries.Core.Theorems
public import ClarFries.Flip.Basic
public import ClarFries.Decide.SinglePfSpec
public import ClarFries.Decide.SingleBipSpec
public import ClarFries.Decide.SingleFlowSpec

/-!
# The compared theorems

The library proves Theorems A and B for its own skeletons (`Skeleton.theoremA`,
`Skeleton.theoremB`), from the hexagon-system theorems `HexSystem.theoremA_of_heights` and
`HexSystem.theoremB_of_heights`, and the nanotorus theorems and the two characterizations of the
hypothesis for its own nanotori and skeletons. `Spec.Skeleton.toLib` and `Spec.Nanotorus.toLib`
turn a skeleton or nanotorus of `ClarFries/Spec.lean` into a library one, giving it its hexagonal
faces as designated hexagons, so that `hexes_eq` holds by definition. The compared theorems,
stated with the definitions of `ClarFries/Spec.lean`, are transferred along these maps. Their
statements are those of `Challenge.lean`, where each proof is replaced by `sorry`. The three
decision theorems restate `pfaffian_single` (`ClarFries/Decide/SinglePfSpec.lean`),
`bipartite_single` (`ClarFries/Decide/SingleBipSpec.lean`) and `bipartite_flow_single`
(`ClarFries/Decide/SingleFlowSpec.lean`).
-/

@[expose] public section

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ## Theorems A and B for library skeletons -/

/-- **Theorem A for library skeletons.** -/
theorem Skeleton.theoremA (X : Skeleton G) (hU : X.Unenclosed) (Y : Finset (Finset G.Dart))
    (hY : X.IsMaximumClarSet Y) (N : G.Subgraph) (hN : N.IsPerfectMatching)
    (hYN : Y ⊆ X.friesSet N) :
    ∃ S ⊆ Y, X.IsFriesOptimal (flip N S) ∧ Y ⊆ X.friesSet (flip N S) :=
  HexSystem.theoremA_of_heights X.coreHyp (X.altProper hU)
    (fun F hF => X.heightSystem hU hF) hY hN hYN

/-- **Theorem B for library skeletons.** -/
theorem Skeleton.theoremB (X : Skeleton G) (hU : X.Unenclosed) (M : G.Subgraph)
    (hM : X.IsFriesOptimal M) : ∃ Y ⊆ X.friesSet M, X.IsMaximumClarSet Y :=
  HexSystem.theoremB_of_heights X.coreHyp (X.altProper hU)
    (fun F hF => X.heightSystem hU hF) hM

-- CHALLENGE:BEGIN
/-! ## The theorems -/

/-- **Theorem A.** In a skeleton in which no conjugated circuit encloses a defect, let `Y` be a
Clar set of maximum size and `N` a Kekulé structure in which every hexagonal face of `Y` is
benzene-like. Then flipping a subset `S` of `Y` turns `N` into a Fries structure, in which every
face of `Y` is again benzene-like. -/
theorem theorem_A (X : Spec.Skeleton G) (hU : X.Unenclosed) (Y : Finset (Finset G.Dart))
    (hY : X.IsMaximumClarSet Y) (N : G.Subgraph) (hN : N.IsPerfectMatching)
    (hYN : Y ⊆ X.friesSet N) :
    ∃ S ⊆ Y, X.IsFriesOptimal (Spec.flip N S) ∧ Y ⊆ X.friesSet (Spec.flip N S) :=
  X.toLib.theoremA hU Y hY N hN hYN

/-- **Theorem B** (for fusenes, Conjecture 2 of Fowler, Myrvold and Bird). In a skeleton in which
no conjugated circuit encloses a defect, the Fries set of every Fries structure `M` contains a
Clar set of maximum size. -/
theorem theorem_B (X : Spec.Skeleton G) (hU : X.Unenclosed) (M : G.Subgraph)
    (hM : X.IsFriesOptimal M) : ∃ Y ⊆ X.friesSet M, X.IsMaximumClarSet Y :=
  X.toLib.theoremB hU M hM

/-- **Theorem A for carbon nanotori** (two distinct faces share at most one bond, `proper`), with
no enclosure hypothesis. -/
theorem nanotorus_A (T : Spec.Nanotorus G) (Y : Finset (Finset G.Dart))
    (hY : T.IsMaximumClarSet Y) (N : G.Subgraph) (hN : N.IsPerfectMatching)
    (hYN : Y ⊆ T.friesSet N) :
    ∃ S ⊆ Y, T.IsFriesOptimal (Spec.flip N S) ∧ Y ⊆ T.friesSet (Spec.flip N S) :=
  T.toLib.nanotorus_A' Y hY N hN hYN

/-- **Theorem B for carbon nanotori** (two distinct faces share at most one bond, `proper`), with
no enclosure hypothesis. -/
theorem nanotorus_B (T : Spec.Nanotorus G) (M : G.Subgraph)
    (hM : T.IsFriesOptimal M) : ∃ Y ⊆ T.friesSet M, T.IsMaximumClarSet Y :=
  T.toLib.nanotorus_B' M hM

/-- **`F = 2C` on carbon nanotori.** A Fries structure has exactly twice as many benzene-like
hexagonal faces as a maximum Clar set has sextets. -/
theorem nanotorus_fries_eq_two_clar (T : Spec.Nanotorus G) (M : G.Subgraph)
    (hM : T.IsFriesOptimal M) (Y : Finset (Finset G.Dart)) (hY : T.IsMaximumClarSet Y) :
    (T.friesSet M).card = 2 * Y.card :=
  T.toLib.nanotorus_fries_eq_two_clar' M hM Y hY

/-- **The enclosure lemma.** The hypothesis `Spec.Skeleton.Unenclosed`, stated through pairs of
Kekulé structures, says exactly that no conjugated circuit of any Kekulé structure encloses a
defect. -/
theorem Spec.Skeleton.unenclosed_iff (X : Spec.Skeleton G) :
    X.Unenclosed ↔ ∀ M : G.Subgraph, M.IsPerfectMatching → ∀ (u : V) (Z : G.Walk u u),
      Spec.ConjugatedCircuit M Z → ∀ D ∈ X.defects, ¬ X.Encloses Z D :=
  X.toLib.unenclosed_iff'

/-- **Flip connectivity.** No conjugated circuit of any Kekulé structure encloses a defect exactly
when every Kekulé structure is reached from every other by single hexagonal face flips (pairwise
reachability; both sides hold when there is no Kekulé structure). -/
theorem Spec.Skeleton.flipConnected_iff (X : Spec.Skeleton G) :
    X.FlipConnected ↔ X.Unenclosed :=
  X.toLib.flipConnected_iff_unenclosed

/-- **Deciding the hypothesis of Theorem A, any skeleton.** One word program reads the encoded
skeleton (its drawing, outer face and defect faces) and prints `[1]` exactly when the skeleton has
a Kekulé structure and no conjugated circuit (alternating cycle) encloses a defect, equivalently
(`Spec.Skeleton.flipConnected_iff`) when it has a Kekulé structure and is flip connected; it uses
Pfaffians modulo the first `2|E| + 3` primes and halts within `O((d + 1) n⁴)` steps for `n` atoms
and `d` defects, all its work charged. -/
theorem flipConnected_decision : Spec.PfaffianDecision :=
  pfaffian_single

/-- **Deciding the hypothesis of Theorem A, bipartite skeletons.** One word program reads the
encoded skeleton and, when its graph is bipartite, prints `[1]` exactly when the skeleton has a
Kekulé structure and no conjugated circuit (alternating cycle) encloses a defect; it computes a
2-colouring, runs Hopcroft–Karp and two searches on the faces and defects, and halts within
`O(n^{3/2})` steps for `n` atoms, all its work charged. -/
theorem bipartite_flipConnected_decision : Spec.BipartiteDecision :=
  bipartite_single

/-- **Deciding the hypothesis of Theorem A, bipartite skeletons, by maximum flow.** One word
program reads the encoded skeleton and, when its graph is bipartite, prints `[1]` exactly when the
skeleton has a Kekulé structure and no conjugated circuit (alternating cycle) encloses a defect; it
computes a 2-colouring, a maximum flow on the drawing and two searches on the faces and defects,
and halts within `O(n log³ n)` steps for `n` atoms, all its work charged. -/
theorem bipartite_flipConnected_flow_decision : Spec.BipartiteFlowDecision :=
  bipartite_flow_single
-- CHALLENGE:END

end ClarFries
