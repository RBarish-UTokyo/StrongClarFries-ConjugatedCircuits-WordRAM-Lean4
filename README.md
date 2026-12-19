# A proof of the strong Clar–Fries conjecture and its converse for aromatic hydrocarbons and carbon nanotori, with exact algorithms for the hypothesis, in Lean 4

A Lean 4 and Mathlib proof that the Clar and Fries rules of benzenoid aromaticity agree. For the
carbon skeleton of a polycyclic aromatic hydrocarbon in which no conjugated circuit (an alternating
cycle of a Kekulé structure) encloses a cavity or a non-hexagonal face, and for every carbon
nanotorus in which any two distinct faces share at most one bond (with no enclosure hypothesis in
that class), Lean proves: (A) every maximum Clar set is shown by a Fries structure, reached from any
Kekulé structure showing the set by flipping some of its sextets; (B) the benzene-like hexagonal
faces of every Fries structure include a maximum Clar set. Statement B is the strong Clar–Fries
conjecture (for fusenes, Conjecture 2 of Fowler, Myrvold and Bird, 2012) and implies the weak one
(their Conjecture 1). On these nanotori the Fries number is twice the Clar number. The hypothesis
holds exactly when every Kekulé structure is reached from every other by flipping benzene-like
hexagonal faces (pairwise reachability, which holds when there is no Kekulé structure). Lean proves
that whether a skeleton has a Kekulé structure and satisfies the hypothesis is decided exactly by
single programs on an explicit word RAM, each reading the encoded molecular graph (its drawing, with
the outer face and the defect faces) and printing `[1]` iff a Kekulé structure exists and no
conjugated circuit encloses a defect: for every skeleton in `O((d + 1) n⁴)` steps (`n` atoms, `d`
defects), by Pfaffians modulo the first `2|E| + 3` primes, and for every skeleton with a bipartite
graph in `O(n^{3/2})` steps, by computing a 2-colouring, Hopcroft–Karp and two searches on the faces
and defects, and in `O(n log³ n)` steps, with the Kekulé structure found by the maximum-flow
algorithm of Borradaile, Klein, Mozes, Nussbaum and Wulff-Nilsen for plane graphs. Each program does
all the work itself, with words of `O(log n)` bits, and every step is charged: its component programs
run inside it through an interpreter proved correct on the word RAM, and the
inputs between them are computed by the program. Skeletons are finite graphs with a rotation system
satisfying Euler's formula; Kekulé structures are Mathlib perfect matchings. The proofs use only the
axioms `propext`, `Classical.choice` and `Quot.sound`.

The Lean proof is based on a prose proof (by Robert D. Barish and Tetsuo Shibuya), which will appear
in a forthcoming manuscript.

This repository contains the statement of the 10 compared theorems, its solution and the 1,418
modules of the libraries `WordRAM`, `Kasteleyn`, `NestedDissection`, `PlanarSeparator`,
`PlanarFlow` and `ClarFries` they import. Most of the libraries other than `ClarFries` are reused,
unchanged, from earlier Palomar entries of Robert D. Barish (see *Reused code* below).

Authors: Robert D. Barish ([rbarish@ims.u-tokyo.ac.jp](mailto:rbarish@ims.u-tokyo.ac.jp)) and Tetsuo Shibuya
([tshibuya@hgc.jp](mailto:tshibuya@hgc.jp)).

Maintainer: Robert D. Barish ([rbarish@ims.u-tokyo.ac.jp](mailto:rbarish@ims.u-tokyo.ac.jp)).

## Contents

* `Challenge.lean`: the fixed statement (10 theorems, each `sorry`), SHA-256 `92b6cb98b74307d62ee5a65752d75b4386aaf8ee110895379392f5719269fcfe` (935 lines).
* `WordRAM/Spec.lean`: the machine model; `ClarFries/Spec.lean`: the other definitions. Both are
  copied verbatim into `Challenge.lean` (`ClarFries/Spec.lean` has the namespace `ClarFries.Spec`
  and imports only Mathlib and `WordRAM.Spec`, which imports only Mathlib).
* `ClarFries/Theorems.lean`: the 10 theorems, stated exactly as in `Challenge.lean`;
  `ClarFries/ToLib.lean`: the maps `Spec.Skeleton.toLib` and `Spec.Nanotorus.toLib` to the
  library's own definitions (`ClarFries/Defs.lean`).
* `Solution.lean`: imports the library (never `Challenge`) and proves the 10 theorems.
* `WordRAM/`, `Kasteleyn/`, `NestedDissection/`, `PlanarSeparator/`, `PlanarFlow/`, `ClarFries/`:
  the library modules (15, 18, 18, 114, 1,170 and 83); the root modules `Kasteleyn.lean`, …,
  `ClarFries.lean` import all modules of their library, except that `WordRAM.lean` (reused
  unchanged, and imported by the reused modules) does not import the two new modules
  `WordRAM/Machine/Interp.lean` and `WordRAM/Machine/Copy.lean`, which `ClarFries` imports.
* `Audit.lean`: prints the axioms of the 10 theorems and of 80 further theorems of the
  libraries.
* `comparator.json`: the configuration of `lake comparator`.
* `formalization.yaml`: metadata (schema v0.4).

## What is proved, exactly

This section states every notion used by `Challenge.lean` in mathematical language, next to the
Lean definition that encodes it (in `WordRAM/Spec.lean`, namespace `WordRAM`, and
`ClarFries/Spec.lean`, namespace `ClarFries.Spec`, both copied verbatim into `Challenge.lean`).

### Graphs, darts and drawings

* **Molecular graph.** `G : SimpleGraph V` is a finite simple graph (`[Fintype V]`): its vertices
  are the carbon atoms and its edges the carbon–carbon bonds; hydrogen atoms are omitted.
* **Darts.** A dart is an ordered pair `d = (u, v)` of adjacent atoms (Mathlib's `G.Dart`), a bond
  with a direction; `d.fst = u` is its tail, `d.snd = v` its head, and `d.symm = (v, u)` the
  reverse dart (`dartReverse`).
* **Rotation system.** A drawing is recorded combinatorially by the cyclic order of the bonds
  around each atom: a permutation `rot` of the darts such that `rot d` has the same tail as `d`
  (`rot_fst`) and the darts leaving any atom form a single cycle of `rot` (`rot_sameCycle`).
* **Faces.** The face permutation is `faceNext rot d = rot d.symm`: walking along the boundary of
  a face, the dart after `d` is obtained by turning at the head of `d`. A *face* is an orbit of
  `faceNext rot`, i.e. the set of darts that run along its boundary (`faceOf`, `faces`).
* **The plane.** For a connected graph, a rotation system describes a drawing on a closed
  orientable surface whose faces are the orbits above, and the surface is the sphere exactly when
  Euler's formula `|V| + |faces| = |E| + 2` holds; choosing one face as the unbounded *outer face*
  then gives a drawing in the plane, without crossings. This classical correspondence between
  rotation systems and drawings (Heffter, Edmonds) is the modelling step of the formalization and
  is not itself proved in Lean: in Lean, "drawn in the plane" *means* "a rotation system satisfying
  Euler's formula, with a designated outer face".
* **Hexagonal faces.** A face is a hexagon if it has exactly six darts whose six tails are
  distinct atoms: a face bounded by a cycle through six carbon atoms. In a skeleton, every face
  other than the outer face and the defects is a hexagon; these are its hexagonal faces
  (`Skeleton.hexFaces`). In a nanotorus every face is a hexagon (`Nanotorus.hexFaces`).

### Kekulé structures, Fries structures and Clar sets

These are defined once, for a rotation `rot` and the set `R` of its hexagonal faces, and
specialized to skeletons and nanotori (`Skeleton.friesSet`, `Nanotorus.IsMaximumClarSet` and so
on).

* **Kekulé structure.** A perfect matching `M : G.Subgraph` (`M.IsPerfectMatching`, Mathlib): a
  set of bonds such that every atom lies on exactly one of them. Its bonds are the double bonds;
  all other bonds are single.
* **Benzene-like face.** A hexagonal face `H` is benzene-like in `M` (`IsAlternating rot M H`) if
  its bonds alternate around it: for every boundary dart `d` of `H`, the bond of `d` is double
  exactly when the next bond along the boundary is single. For a hexagon and a perfect matching
  this says precisely that three of its six bonds, every other one, are double bonds of `M`.
* **Fries set.** `friesSet M` is the set of hexagonal faces that are benzene-like in `M`, written
  Fr(M).
* **Fries structure.** `IsFriesOptimal M`: `M` is a Kekulé structure and no Kekulé structure has
  more benzene-like faces, i.e. |Fr(M)| = F, the *Fries number* (the maximum of |Fr(M')| over all
  Kekulé structures `M'`).
* **Clar set.** `IsClarSet Y`: `Y` is a set of hexagonal faces, no two of which share an atom, and
  some Kekulé structure `M` makes all of them benzene-like (`Y ⊆ Fr(M)`; `M` *shows* `Y`). The
  faces of a Clar set are its *sextets*. A Clar set is a set of faces, not a Kekulé structure.
* **Maximum Clar set.** `IsMaximumClarSet Y`: `Y` is a Clar set and no Clar set has more faces;
  its size is the *Clar number* C.
* **Flip.** `flip N S` is the set of bonds obtained from `N` by exchanging double and single bonds
  on the boundaries of the faces of `S` (a bond on the boundary of a face of `S` is double in
  `flip N S` exactly when it is single in `N`; every other bond is as in `N`). For a set `S` of
  pairwise atom-disjoint hexagonal faces that are benzene-like in `N`, this replaces the three
  double bonds of every face of `S` by the three single bonds between them.

### Skeletons and fusenes

A **skeleton** (`ClarFries.Spec.Skeleton G`) is a molecular graph `G` with a rotation system and

1. Euler's formula `|V| + |faces| = |E| + 2` (`euler`): `G` is drawn in the plane;
2. a designated outer face `outer` (`outer`, `outer_mem`);
3. a set `defects` of faces other than the outer face (`defects_subset`): the cavities and the
   non-hexagonal faces (a defect may also be a hexagonal face, such as a hexagonal cavity);
4. every face other than the outer face and the defects has six darts with six distinct atoms
   (`hexagon`): every bounded face that is not a hexagon is a defect;
5. `G` is 2-connected (`twoConnected`: at least three atoms, connected, and still connected after
   the removal of any one atom);
6. every atom has two or three neighbours (`degree_two_or_three`);
7. every atom with two neighbours lies on the outer face or on a defect (`degree_two`).

A **fusene** is a skeleton without defects (`defects = ∅`): a 2-connected plane graph in which every
bounded face is a hexagon, every vertex has degree 2 or 3, and every vertex not on the boundary of
the outer face has degree 3.

### The hypothesis: no conjugated circuit (alternating cycle) encloses a defect

* **Conjugated circuit** (`ConjugatedCircuit M Z`), in graph-theoretic terms an *alternating
  cycle* of the perfect matching `M`: a cycle `Z` of `G` whose bonds are alternately double and
  single in the Kekulé structure `M` (at every atom of `Z`, exactly one of its two bonds
  on `Z` is double).
* **Enclosure** (`Skeleton.Encloses Z D`): the cycle `Z` encloses the face `D` if no dart of `D` is
  joined to a dart of the outer face by a walk on darts that never crosses a bond of `Z` (a step
  goes from a dart to the next dart of its face, or to its reverse dart across a bond not on `Z`;
  `AvoidStep`). In a plane drawing this says that `D` lies inside `Z`.
* **The hypothesis** (`Skeleton.Unenclosed`), as used by Theorems A and B: for any two Kekulé
  structures `M`, `M'`, every dart of every defect is joined to a dart of the outer face by steps
  (`Skeleton.Step M M'`: to the next dart of the same face, or to the reverse dart across a bond
  that is double in both `M` and `M'` or in neither) that never cross a bond on which `M` and `M'`
  differ. The **enclosure lemma** `Spec.Skeleton.unenclosed_iff` proves this equivalent to the
  chemical formulation: no conjugated circuit of any Kekulé structure encloses a defect. For a
  fusene it holds trivially.
* **Flip connectivity** (`Skeleton.FlipConnected`): any Kekulé structure is reached from any other
  by a finite sequence of single hexagonal face flips (`HexFaceFlip`: flip one hexagonal face that
  is benzene-like in the current structure). This is pairwise reachability in the flip graph of the
  Kekulé structures, so it holds when there is no Kekulé structure (an empty flip graph).
  `Spec.Skeleton.flipConnected_iff` proves flip connectivity equivalent to the hypothesis.

### Carbon nanotori

A **carbon nanotorus** (`ClarFries.Spec.Nanotorus G`) is a molecular graph with a rotation system
such that `G` is connected (`connected`), every atom has three neighbours (`cubic`), every face is
a hexagon (`hexagon`), Euler's formula `|V| + |faces| = |E|` holds, so that the surface is the
torus (`euler`), and two distinct faces share at most one bond (`proper`). The last condition is a
restriction: it excludes some cubic toroidal maps all of whose faces are hexagons with simple
boundaries, and the three nanotorus theorems below are proved only for nanotori satisfying it.

### The machine

**The word RAM (`WordRAM`).** A program is a finite list of instructions, addressed by list
position. A configuration has a program counter, natural registers and natural memory cells
(`ℕ → ℕ`), real registers and real memory cells (`ℕ → ℝ`), and an output list. The instructions
are: `halt`; reading the number of input words and the input word at a register address (`0` past
the end); natural constants, copy, `+`, truncated `-`, `*`, `/` (`0` on division by zero) and `%`
(`a % 0 = a`); natural load and store at a register address; the same for reals with real division
(division by zero is a fault); reading a word of the random tape; jumps; branches on `<` for
naturals and for reals; and appending a natural register to the output. Every instruction costs one
step. `WordRAM.RunsWithin prog P W T out` says: started on input `P` from the all-zero
configuration, `prog` executes some number `k` of instructions without fault and then stands at a
`halt` instruction, `k + 1 ≤ T` (the final `halt` is charged one step), every configuration along
the run (the last one included) has all natural registers and all natural memory cells at most
`W`, and the output at the end is `out`. Real registers are not bounded, so a program using them
is not a word-RAM program: `Instr.isReal` marks the instructions that read, write or compare reals,
and `Program.IsWord prog` says that `prog` contains none of them. The statements below require it
of every program. All inputs in the statements below have the random tape constantly `0` (`inp`).

### Deciding the hypothesis

The decided property is the one under which Theorems A and B say something: the skeleton has a
Kekulé structure and no conjugated circuit encloses a defect (equivalently, by
`Spec.Skeleton.flipConnected_iff`, it has a Kekulé structure and is flip connected). Each decision
program reads one list of natural numbers built from the skeleton alone, and these lists carry the
drawing with its outer face and its defect faces, not only the abstract graph: which faces can be
flipped depends on them, so two skeletons with the same graph can be decided differently.

* **The encoding of the rotation system** (`rotEnc`), from numberings `eF`, `eD` of the faces
  (`Face`, the cycles of `faceNext rot`) and of the darts, with the outer face as root:
  `[F, S, r, off 0, …, off F]` followed by three words per dart slot: `r` is the number of the
  outer face, the darts are listed face by face, `off u` is the first slot of face `u`, and for
  each dart the words are the face number and slot of its reverse and a bit, `1` iff its number is
  smaller than that of its reverse. `Skeleton.sigIn` lists, for a numbering `eV` of the atoms, the
  atoms of every bond and the slots of its two darts, after a word for the prime and before two
  sections (orientation bits and ray counts) that the program fills in.
* **The code of the graph** (`ucode G`): one block per atom (its darts, flagged `0`) and one slot
  per dart, pointing to the block of its head (`code`). With a 2-colouring `col` (`gcode G col`)
  the blocks are flagged `3` or `4` by the colour of their atom. `Skeleton.dwHead col neg` is the
  code of the faces, the outer face flagged as source and the defects as targets, with a colour bit
  per dart slot, and `Skeleton.atW` gives the numbers of the tail and head atoms of every slot.
* **The drawing as a plane bipartite graph** (`Skeleton.bkIn col`, words `Skeleton.bkW`): the
  numbers of atoms, faces and darts; five words per dart (numbered by `Fintype.equivFin`): the
  number of its tail atom (as in the code of the graph), of its reverse, of its face, of the next
  dart along its face, and the colour bit of its tail; then two words per atom: its colour bit and
  the complement.

The three inputs are `Skeleton.pfIn eF eD eV` (`rotEnc` with the outer face as root, the number
`d` of defects and the numbers of their faces in increasing order, and `sigIn` with prime `0`,
zero bits and zero counts), `Skeleton.bipIn` (`ucode G`, then `dwHead` with zero colour bits, then
the atoms of the slots), and `Skeleton.flowIn` (`bipIn` followed by `bkIn` with zero colour bits).
No colouring and no answer is part of an input.

**`ClarFries.flipConnected_decision`** (`Spec.PfaffianDecision`): there are a word program `P`
and constants `C`, `k` such that for every skeleton with `n` atoms and `d` defects and all
numberings `eF`, `eD`, `eV`, `P` run on `pfIn eF eD eV` halts within `C (d + 1)(n + 1)⁴` steps,
with every natural word at most `C (n + 1)^k`, and prints `[1]` if the skeleton has a Kekulé
structure and no conjugated circuit encloses a defect, `[0]` otherwise. In the proof, `P` runs the
component programs of the Pfaffian test through the interpreter: it computes a Kasteleyn orientation
once, tests `q = 0, 1, 2, …` by trial division until it has found the first `2|E| + 3` primes (all
at most `16 (2|E| + 3)²`), and for each prime `p` computes `det K mod p` for the signed adjacency
matrix `K` (a nonzero value for some `p` exactly when a Kekulé structure exists: with unit weights
the determinant is the square of the number of Kekulé structures, at most `4^|E|`, while the first
`2|E| + 3` primes have a larger product) and, for every defect, a ray to the outer face and
`det K(-1) mod p` with the crossed bonds weighted `-1`; it prints `[1]` iff some value without the
ray is nonzero and every defect's value equals it, for every prime. The candidates cost `O(n³)`
steps in all, and each prime `O((d + 1) n³)`.

**`ClarFries.bipartite_flipConnected_decision`** (`Spec.BipartiteDecision`): there are a word
program `P` and constants `C`, `k` such that for every skeleton with `n` atoms whose graph has a
proper 2-colouring, `P` run on `bipIn` halts within `C (n + 1)(⌊√n⌋ + 1)` steps, with every word at
most `C (n + 1)^k`, and prints `[1]` if the skeleton has a Kekulé structure and no conjugated
circuit encloses a defect, `[0]` otherwise. In the proof, `P` runs through the interpreter a
colouring program on `ucode G` (a depth-first search printing `gcode G col` for a proper colouring
`col`), Hopcroft–Karp on `gcode G col` (printing `b :: μ`, with `b = 1` iff a Kekulé structure
exists and then `μ` one), then for `neg = 0, 1` the glue program on the code of the faces with the
colour bits of `col` (which `P` writes from `dwHead` with zero bits and the flags of `gcode`), the
atoms of the slots and `b :: μ`, printing the code of the digraph on the faces with an arc across
every dart whose bond is double exactly when the dart starts at an atom of colour `neg`, and a
search on each digraph that checks that every defect is reached from the outer face; `P` prints
`[1]` iff `b = 1` and both searches succeed.

**`ClarFries.bipartite_flipConnected_flow_decision`** (`Spec.BipartiteFlowDecision`): as the
previous statement, on `flowIn`, within `C (n + 1)(⌊log₂ n⌋ + 1)³` steps, every word at most
`C (n + 1)^k` (words of `O(log n)` bits). In the proof, the Kekulé structure is found by the
maximum-flow program of the PlanarFlow library (the algorithm of Borradaile, Klein, Mozes,
Nussbaum and Wulff-Nilsen) on the matching network of the drawing (a pendant edge at every atom,
the pendant neighbours of the atoms of one colour being the sources and those of the other colour
the sinks), which `P` builds from `bkIn` with the colour bits it writes in; a decoder reads a
maximum matching off the flow.

**The interpreter.** `WordRAM/Machine/Interp.lean` stores a program as four words per instruction
and runs it on an input in memory, with the word bound of the run in a register: a run of `T`
steps of the stored program costs at most `60 T + 30` steps (`Interp.call_exec`), and
`WordRAM/Machine/Copy.lean` copies the input in and calls the interpreter in fresh memory
(`callAt_exec`). The single programs are structured programs (`Stmt`) compiled to word programs
(`Stmt.isWord_compile_halt`); their correctness theorems are `Single.oneBip_exec`,
`Single.oneFlow_exec` and `Single.onePf_exec`, on lists, and `bipartite_single`,
`bipartite_flow_single` and `pfaffian_single`, on skeletons. The component runs, with their
inputs written out, are also library theorems (`Spec.DeterministicPfaffianTest`,
`Spec.BipartiteRuns` and `Spec.BipartiteFlowRuns` in `ClarFries/Decide/Runs.lean`).

### The ten theorems

* **`ClarFries.theorem_A`** (converse of the strong Clar–Fries conjecture). For every skeleton
  satisfying the hypothesis, every maximum Clar set `Y` and every Kekulé structure `N` showing it,
  there is `S ⊆ Y` such that `flip N S` is a Fries structure and `Y ⊆ Fr(flip N S)`. Since every
  Clar set is shown by some Kekulé structure, every maximum Clar set consists of benzene-like
  hexagonal faces of some Fries structure, reached from any Kekulé structure showing the set by
  flipping some of its sextets.
* **`ClarFries.theorem_B`** (the strong Clar–Fries conjecture, Fowler, Myrvold and Bird, 2012,
  Conjecture 2). For every skeleton satisfying the hypothesis and every Fries structure `M`, some
  maximum Clar set is contained in Fr(M).
* **`ClarFries.nanotorus_A`, `ClarFries.nanotorus_B`.** The same two statements for every carbon
  nanotorus in the sense above (any two distinct faces share at most one bond), with no enclosure
  hypothesis.
* **`ClarFries.nanotorus_fries_eq_two_clar`.** On a carbon nanotorus, |Fr(M)| = 2|Y| for every Fries
  structure `M` and every maximum Clar set `Y`: the Fries number is twice the Clar number.
* **`ClarFries.Spec.Skeleton.unenclosed_iff`.** The hypothesis holds if and only if no conjugated
  circuit of any Kekulé structure encloses a defect.
* **`ClarFries.Spec.Skeleton.flipConnected_iff`.** Every Kekulé structure is reached from every
  other by flips (pairwise reachability) if and only if the hypothesis holds.
* **`ClarFries.flipConnected_decision`.** One word program reading the encoded skeleton prints
  `[1]` exactly when it has a Kekulé structure and no conjugated circuit encloses a defect, for
  every skeleton, in `O((d + 1) n⁴)` steps (above).
* **`ClarFries.bipartite_flipConnected_decision`.** The same for every skeleton with a bipartite
  graph, in `O(n^{3/2})` steps, the program computing a 2-colouring itself (above).
* **`ClarFries.bipartite_flipConnected_flow_decision`.** The same for every skeleton with a
  bipartite graph, in `O(n log³ n)` steps, by maximum flow (above).

If a skeleton or nanotorus has no Kekulé structure, it has no Clar set and no Fries structure, and
the Clar–Fries statements hold vacuously; such a skeleton is flip connected and satisfies the
hypothesis, and the three decision programs print `[0]` on it.

## Compared theorems

| Lean | Statement |
|---|---|
| `ClarFries.theorem_A` | Statement A for plane skeletons: every maximum Clar set is shown by a Fries structure |
| `ClarFries.theorem_B` | Statement B for plane skeletons: the strong Clar–Fries conjecture |
| `ClarFries.nanotorus_A` | Statement A for carbon nanotori in which distinct faces share at most one bond (no enclosure hypothesis) |
| `ClarFries.nanotorus_B` | Statement B for carbon nanotori in which distinct faces share at most one bond (no enclosure hypothesis) |
| `ClarFries.nanotorus_fries_eq_two_clar` | On carbon nanotori in which distinct faces share at most one bond, the Fries number is twice the Clar number |
| `ClarFries.Spec.Skeleton.unenclosed_iff` | The hypothesis holds iff no conjugated circuit of a Kekulé structure encloses a defect |
| `ClarFries.Spec.Skeleton.flipConnected_iff` | The hypothesis holds iff every Kekulé structure is reached from every other by flips (true when there is none) |
| `ClarFries.flipConnected_decision` | One word program on the encoded skeleton prints `[1]` iff a Kekulé structure exists and no conjugated circuit encloses a defect, any skeleton, `O((d + 1) n⁴)` steps |
| `ClarFries.bipartite_flipConnected_decision` | The same by one word program, skeletons with a bipartite graph (2-colouring computed by the program), `O(n^{3/2})` steps |
| `ClarFries.bipartite_flipConnected_flow_decision` | The same by one word program, skeletons with a bipartite graph, by maximum flow, `O(n log³ n)` steps |

## Libraries

| Library | Modules | Content |
|---|---|---|
| `WordRAM` | 15 | the machine, structured programs and their compilation, word programs, an interpreter of stored programs |
| `Kasteleyn` | 18 | Pfaffians and perfect matchings, rotation systems, faces and Kasteleyn orientations, the orientation program, rays to the outer face |
| `NestedDissection` | 18 | determinants modulo a prime on the machine, a bound on primes, separator trees |
| `PlanarSeparator` | 114 | the planar separator theorem and the linear-time separator program |
| `PlanarFlow` | 1,170 | flows in plane graphs, the maximum-flow program of Borradaile, Klein, Mozes, Nussbaum and Wulff-Nilsen, and the matching network of a plane bipartite graph |
| `ClarFries` | 83 | skeletons and nanotori, heights, Theorems A and B, flip connectivity, the Pfaffian test, trial division, the 2-colouring program, Hopcroft–Karp, the glue program, the search, the drawing of a skeleton for the maximum-flow program, and the three single decision programs |

## Reused code

This entry reuses code of the following Palomar entries of Robert D. Barish. A module listed as
*unchanged* is byte-for-byte the module of the cited version; only the modules this entry imports
are included.

* PlanarMaxFlow-WordRAM-Lean4 ([PALOMAR-2026-11-20-000001 v2](https://palomar-registry.org/entry?id=PALOMAR-2026-11-20-000001&version=2),
  *Flows and shortest paths in plane graphs, with machine programs including the maximum-flow
  algorithm of Borradaile, Klein, Mozes, Nussbaum and Wulff-Nilsen, in Lean 4*). Unchanged: every
  module of `PlanarFlow/` except the five new modules of the matching network
  (`PlanarFlow/BKMNW/PmIso.lean`, `PmNet.lean`, `PmEnc.lean`, `PmDec.lean`, `PmPipe.lean`); every
  module of `PlanarSeparator/`, every module of `WordRAM/` except the two new modules
  `WordRAM/Machine/Interp.lean` and `WordRAM/Machine/Copy.lean`, and the root module
  `WordRAM.lean` (which most of these modules import); the modules of `NestedDissection/` other than `RandomPrime.lean`;
  `Kasteleyn/Spec.lean`, `Kasteleyn/Plane/Cochain.lean` and `Kasteleyn/Plane/Map.lean`. The maximum-flow program run
  by the program of `Spec.BipartiteFlowDecision` is the program of that entry's theorem
  `PlanarFlow.maxflow_machine`.
* PlanarSeparator-NestedDissection-WordRAM-Lean4 ([PALOMAR-2026-11-21-000007 v2](https://palomar-registry.org/entry?id=PALOMAR-2026-11-21-000007&version=2),
  *The planar separator theorem and nested dissection, with a linear-time separator program on a
  word RAM, in Lean 4*). Unchanged: the modules of `WordRAM/`, 34 modules of `PlanarSeparator/`
  and 8 modules of `NestedDissection/` (the PlanarMaxFlow entry contains them too).
* Kasteleyn-Pfaffian-WordRAM-Lean4 ([PALOMAR-2026-11-20-000015 v2](https://palomar-registry.org/entry?id=PALOMAR-2026-11-20-000015&version=2),
  *Kasteleyn orientations and the Pfaffian method for plane graphs, with a linear-time
  orientation, in Lean 4*). Unchanged: every module of `Kasteleyn/` except
  `Kasteleyn/Machine/Ray.lean` and `Kasteleyn/Machine/RayBridge.lean`.
* PlanarHexagonFlipConnectivity-WordRAM-Lean4 ([PALOMAR-2026-11-28-000032 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-28-000032&version=1),
  *Flip connectivity of perfect matchings under hexagonal face flips, decided exactly by Pfaffians
  modulo the first 2|E| + 3 primes, on a word RAM, in Lean 4*). Unchanged:
  `Kasteleyn/Machine/Ray.lean`, `Kasteleyn/Machine/RayBridge.lean` and
  `NestedDissection/RandomPrime.lean`. Adapted: the modules of the Pfaffian test
  (`ClarFries/Decide/Deterministic.lean`, `KasteleynHex.lean`, `Parity.lean`,
  `ParityMachine.lean`, `ParityPipeline.lean`, `ParityTest.lean`, `PfaffianRun.lean`,
  `Primality.lean`), with that entry's names of the library (`FlipConnectivity`) and of the plane
  graph (`PlaneHexGraph`) replaced by `ClarFries` and `Skeleton`; the library statement
  `Spec.DeterministicPfaffianTest` (`ClarFries/Decide/Runs.lean`) is that entry's statement, for
  `Spec.Skeleton`, and the program of `Spec.PfaffianDecision` runs its programs.
* StrongClarFries-Fusenes-Lean4 ([PALOMAR-2026-11-29-000116 v2](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000116&version=2),
  *A proof of the strong Clar-Fries conjecture and its converse for fusenes, in Lean 4*). The
  planar part of the library `ClarFries` (heights and the plane case of Theorems A and B): 8
  modules unchanged and 14 in an extended form; this entry generalizes that entry's theorems from
  fusenes to skeletons with defects and to nanotori.

## Provenance

The Lean proof is based on a prose proof by Robert D. Barish and Tetsuo Shibuya, which will appear
in a forthcoming manuscript. Robert D. Barish directed the formalization: he set the task, the
target statements and the requirements, and before submission he read the definitions and the ten
theorem statements of `Challenge.lean` and checked them against the prose proof.

The statement file, the Lean proofs and the documentation, including this README and
`formalization.yaml`, were written with AI assistance: Claude Fable 5.1 and Claude Opus 5.5
(Anthropic), working as agents under the direction of Robert D. Barish. The Lean proofs are checked
mechanically (`lake build`, the axiom audit `Audit.lean`, and `lake comparator` with independent
kernels; see *Checking*). The `automation` and `review` sections of `formalization.yaml` record
the same information. Code reused from earlier Palomar entries is listed under *Reused code*.

## Checking

Toolchain `leanprover/lean4:v4.35.0-rc2`; Mathlib `065356127b1d` (`lakefile.toml`).

```bash
lake exe cache get && lake build
lake env lean Audit.lean          # every theorem: [propext, Classical.choice, Quot.sound] or fewer
lake comparator --config comparator.json --paranoid
```

Comparator needs `bwrap` and the toolchain's `bin` directory (which holds `nanoda_bin`) on
`PATH`. It checks that `Solution.lean` proves exactly the statements of `Challenge.lean` and
replays the proof with the toolchain's independent kernels.

## License

Apache-2.0 (`LICENSE`).
