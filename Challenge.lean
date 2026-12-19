module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.ZMod.Basic

/-!
# Challenge: the Fries and Clar rules agree

This file is the statement a reader should audit; it imports only Mathlib. It states:

* **Theorem A** (converse of the strong Clar–Fries conjecture). Every maximum Clar set is shown
  by a Fries structure, and from any Kekulé structure showing the set such a Fries structure is
  reached by flipping some of the set's sextets (`theorem_A`).
* **Theorem B** (the strong Clar–Fries conjecture; for fusenes, Conjecture 2 of Fowler, Myrvold
  and Bird, 2012). The benzene-like hexagonal faces of every Fries structure include a maximum Clar
  set (`theorem_B`).

Both are stated for the carbon skeleton of a polycyclic aromatic hydrocarbon in which no conjugated
circuit (alternating cycle of a Kekulé structure) encloses a cavity or a non-hexagonal face
(`theorem_A`, `theorem_B`), and, with no enclosure hypothesis, for carbon nanotori in which any two
distinct faces share at most one bond (`nanotorus_A`, `nanotorus_B`), where moreover `F = 2C`
(`nanotorus_fries_eq_two_clar`). For a skeleton, the hypothesis is equivalent to the statement that
no conjugated circuit encloses a defect (`Spec.Skeleton.unenclosed_iff`), and holds exactly when
every Kekulé structure is reached from every other by flipping benzene-like hexagonal faces one at a
time (`Spec.Skeleton.flipConnected_iff`): pairwise reachability in the flip graph of the Kekulé
structures (`Spec.Skeleton.FlipConnected`), which holds when there is no Kekulé structure.

Whether a skeleton has a Kekulé structure and satisfies the hypothesis is decided exactly by
single programs for a word RAM (`WordRAM`, below; the programs use no real instruction,
`WordRAM.Program.IsWord`), each reading the encoded skeleton (its drawing, with the outer face and
the defect faces) and printing `[1]` iff a Kekulé structure exists and no conjugated circuit
encloses a defect, `[0]` otherwise, with all its work charged and words of `O(log n)` bits: for
every skeleton by Pfaffians modulo the first `2|E| + 3` primes, in `O((d + 1) n⁴)` steps with `n`
atoms and `d` defects (`flipConnected_decision`), and for every skeleton whose graph is bipartite
by computing a 2-colouring, a maximum matching and two searches on the faces and defects, in
`O(n^{3/2})` steps (`bipartite_flipConnected_decision`), or with the matching found by maximum
flow in a plane graph, in `O(n log³ n)` steps (`bipartite_flipConnected_flow_decision`).

The definitions below are those of `WordRAM/Spec.lean` (the machine) and `ClarFries/Spec.lean`,
verbatim, where the machine, the rotation systems, skeletons, nanotori, chemical terms and
encodings are explained; the theorems are those of `ClarFries/Theorems.lean`, with `sorry`. The
comparator checks that every constant used by the statements is the same kernel constant in the
solution's environment.

Without a perfect matching there is no Clar set and no Fries structure: Theorems A and B are empty.
-/

@[expose] public section

namespace WordRAM

/-- The input of a run: a list of words and a random tape. -/
structure Input where
  /-- The input words. -/
  data : List ℕ
  /-- The random tape. -/
  tape : ℕ → ℕ

/-- The instruction set. `r`, `a`, `b` name registers; `k` is a literal natural; `z` a literal
integer; `l` a literal instruction address. -/
inductive Instr : Type
  /-- Stop; the run has succeeded. -/
  | halt
  /-- `nreg r := n`, the number of input words. -/
  | inputSize (r : ℕ)
  /-- `nreg r := k`. -/
  | constN (r k : ℕ)
  /-- `nreg r := nreg a`. -/
  | copyN (r a : ℕ)
  /-- `nreg r := nreg a + nreg b`. -/
  | addN (r a b : ℕ)
  /-- `nreg r := nreg a - nreg b` (truncated at zero). -/
  | subN (r a b : ℕ)
  /-- `nreg r := nreg a * nreg b`. -/
  | mulN (r a b : ℕ)
  /-- `nreg r := nreg a / nreg b` (`0` if `nreg b = 0`). -/
  | divN (r a b : ℕ)
  /-- `nreg r := nreg a % nreg b` (`nreg a` if `nreg b = 0`). -/
  | modN (r a b : ℕ)
  /-- `nreg r := nmem (nreg a)`. -/
  | loadN (r a : ℕ)
  /-- `nmem (nreg a) := nreg r`. -/
  | storeN (a r : ℕ)
  /-- `rreg r := z`. -/
  | constR (r : ℕ) (z : ℤ)
  /-- `rreg r := rreg a`. -/
  | copyR (r a : ℕ)
  /-- `rreg r := rreg a + rreg b`. -/
  | addR (r a b : ℕ)
  /-- `rreg r := rreg a - rreg b`. -/
  | subR (r a b : ℕ)
  /-- `rreg r := rreg a * rreg b`. -/
  | mulR (r a b : ℕ)
  /-- `rreg r := rreg a / rreg b`; faults if `rreg b = 0`. -/
  | divR (r a b : ℕ)
  /-- `rreg r := rmem (nreg a)`. -/
  | loadR (r a : ℕ)
  /-- `rmem (nreg a) := rreg r`. -/
  | storeR (a r : ℕ)
  /-- `nreg r :=` input word number `nreg a` (`0` past the end). -/
  | readIn (r a : ℕ)
  /-- `nreg r :=` word number `nreg a` of the random tape. -/
  | rand (r a : ℕ)
  /-- `pc := l`. -/
  | jump (l : ℕ)
  /-- If `nreg a < nreg b` then `pc := l` else continue. -/
  | brLtN (a b l : ℕ)
  /-- If `rreg a < rreg b` then `pc := l` else continue. -/
  | brLtR (a b l : ℕ)
  /-- Append `nreg a` to the output. -/
  | outN (a : ℕ)

/-- A program is a finite list of instructions; instruction addresses are list positions. -/
abbrev Program : Type := List Instr

/-- A real instruction: one that reads or writes a real register or a real memory cell, or
compares two real registers. -/
def Instr.isReal : Instr → Bool
  | .constR .. | .copyR .. | .addR .. | .subR .. | .mulR .. | .divR .. | .loadR .. | .storeR ..
  | .brLtR .. => true
  | _ => false

/-- A word program: it contains no real instruction, so its runs touch only the natural
registers and natural memory. -/
def Program.IsWord (prog : Program) : Prop := ∀ i ∈ prog, i.isReal = false

/-- A machine configuration. -/
structure Config where
  /-- The program counter. -/
  pc : ℕ
  /-- Natural registers. -/
  nreg : ℕ → ℕ
  /-- Real registers. -/
  rreg : ℕ → ℝ
  /-- Natural memory. -/
  nmem : ℕ → ℕ
  /-- Real memory. -/
  rmem : ℕ → ℝ
  /-- The words output so far, in order. -/
  output : List ℕ

/-- The initial configuration: program counter `0`, all registers and memory cells zero,
nothing output. -/
def initConfig : Config :=
  { pc := 0, nreg := fun _ => 0, rreg := fun _ => 0, nmem := fun _ => 0, rmem := fun _ => 0,
    output := [] }

/-- Update one entry of a register file or memory. -/
def upd {α : Type} (f : ℕ → α) (i : ℕ) (v : α) : ℕ → α :=
  fun j => if j = i then v else f j

/-- Execute one instruction of `prog` on input `P` from configuration `c`. Returns `none` on a
fault (program counter out of range, or real division by zero) or when the current instruction
is `halt`; otherwise the next configuration. -/
noncomputable def step (prog : Program) (P : Input) (c : Config) : Option Config :=
  match prog[c.pc]? with
  | none => none
  | some ins =>
    match ins with
    | .halt => none
    | .inputSize r => some { c with pc := c.pc + 1, nreg := upd c.nreg r P.data.length }
    | .constN r k => some { c with pc := c.pc + 1, nreg := upd c.nreg r k }
    | .copyN r a => some { c with pc := c.pc + 1, nreg := upd c.nreg r (c.nreg a) }
    | .addN r a b => some { c with pc := c.pc + 1, nreg := upd c.nreg r (c.nreg a + c.nreg b) }
    | .subN r a b => some { c with pc := c.pc + 1, nreg := upd c.nreg r (c.nreg a - c.nreg b) }
    | .mulN r a b => some { c with pc := c.pc + 1, nreg := upd c.nreg r (c.nreg a * c.nreg b) }
    | .divN r a b => some { c with pc := c.pc + 1, nreg := upd c.nreg r (c.nreg a / c.nreg b) }
    | .modN r a b => some { c with pc := c.pc + 1, nreg := upd c.nreg r (c.nreg a % c.nreg b) }
    | .loadN r a => some { c with pc := c.pc + 1, nreg := upd c.nreg r (c.nmem (c.nreg a)) }
    | .storeN a r => some { c with pc := c.pc + 1, nmem := upd c.nmem (c.nreg a) (c.nreg r) }
    | .constR r z => some { c with pc := c.pc + 1, rreg := upd c.rreg r (z : ℝ) }
    | .copyR r a => some { c with pc := c.pc + 1, rreg := upd c.rreg r (c.rreg a) }
    | .addR r a b => some { c with pc := c.pc + 1, rreg := upd c.rreg r (c.rreg a + c.rreg b) }
    | .subR r a b => some { c with pc := c.pc + 1, rreg := upd c.rreg r (c.rreg a - c.rreg b) }
    | .mulR r a b => some { c with pc := c.pc + 1, rreg := upd c.rreg r (c.rreg a * c.rreg b) }
    | .divR r a b =>
        if c.rreg b = 0 then none
        else some { c with pc := c.pc + 1, rreg := upd c.rreg r (c.rreg a / c.rreg b) }
    | .loadR r a => some { c with pc := c.pc + 1, rreg := upd c.rreg r (c.rmem (c.nreg a)) }
    | .storeR a r => some { c with pc := c.pc + 1, rmem := upd c.rmem (c.nreg a) (c.rreg r) }
    | .readIn r a => some { c with pc := c.pc + 1, nreg := upd c.nreg r (P.data.getD (c.nreg a) 0) }
    | .rand r a => some { c with pc := c.pc + 1, nreg := upd c.nreg r (P.tape (c.nreg a)) }
    | .jump l => some { c with pc := l }
    | .brLtN a b l => some { c with pc := if c.nreg a < c.nreg b then l else c.pc + 1 }
    | .brLtR a b l => some { c with pc := if c.rreg a < c.rreg b then l else c.pc + 1 }
    | .outN a => some { c with pc := c.pc + 1, output := c.output ++ [c.nreg a] }

/-- Run `k` instructions, faulting if any step faults. -/
noncomputable def run (prog : Program) (P : Input) : ℕ → Config → Option Config
  | 0, c => some c
  | k + 1, c => (step prog P c).bind (run prog P k)

/-- The configuration is at a `halt` instruction. -/
def AtHalt (prog : Program) (c : Config) : Prop := prog[c.pc]? = some Instr.halt

/-- Every natural register and every natural memory cell of `c` is at most `W`. -/
def WordsBounded (W : ℕ) (c : Config) : Prop :=
  (∀ r, c.nreg r ≤ W) ∧ (∀ a, c.nmem a ≤ W)

/-- `prog`, started on input `P` in the initial configuration, executes exactly `k`
instructions without faulting and then sits at `halt`, every configuration along the way
(including the final one) has its natural words bounded by `W`, and the output at the end is
`out`. The run is charged `k + 1` steps: one for each executed instruction and one for the final
`halt`. -/
def RunsWithin (prog : Program) (P : Input) (W : ℕ) (steps : ℕ) (out : List ℕ) : Prop :=
  ∃ k : ℕ, k + 1 ≤ steps ∧
    (∀ i, i ≤ k → ∃ c, run prog P i initConfig = some c ∧ WordsBounded W c) ∧
    ∃ c, run prog P k initConfig = some c ∧ AtHalt prog c ∧ c.output = out

end WordRAM

end

@[expose] public section

namespace ClarFries

namespace Spec

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ## Rotation systems and faces -/

/-- Reversal of darts, sending `d` to `d.symm`, as a permutation of the darts of `G`. -/
def dartReverse (G : SimpleGraph V) : Equiv.Perm G.Dart :=
  Function.Involutive.toPerm _ SimpleGraph.Dart.symm_involutive

/-- The face permutation of a rotation `rot`: `faceNext rot d = rot d.symm`. If `d` runs along
the boundary of a face, `faceNext rot d` is the next dart along that boundary. -/
def faceNext (rot : Equiv.Perm G.Dart) : Equiv.Perm G.Dart :=
  (dartReverse G).trans rot

/-- The face through the dart `d`: the set of darts on its boundary (the orbit of `d` under
`faceNext rot`, membership decided classically). -/
noncomputable def faceOf (rot : Equiv.Perm G.Dart) (d : G.Dart) : Finset G.Dart :=
  @Finset.filter G.Dart (fun d' => (faceNext rot).SameCycle d d')
    (fun d' => Classical.propDecidable ((faceNext rot).SameCycle d d')) univ

/-- The set of faces of the drawing given by `rot`. -/
noncomputable def faces (rot : Equiv.Perm G.Dart) : Finset (Finset G.Dart) :=
  univ.image (faceOf rot)

/-! ## Kekulé structures, Fries structures and Clar sets -/

section Kekule

variable (rot : Equiv.Perm G.Dart) (R : Finset (Finset G.Dart))

/-- The face `H` is *benzene-like* in `M` (`M`-alternating): for every boundary dart `d` of `H`,
exactly one of the bond of `d` and the next bond along the boundary is a double bond of `M`. -/
def IsAlternating (M : G.Subgraph) (H : Finset G.Dart) : Prop :=
  ∀ d ∈ H, (M.Adj d.fst d.snd ↔ ¬ M.Adj (faceNext rot d).fst (faceNext rot d).snd)

open Classical in
/-- The *Fries set* of `M`: the hexagonal faces (the faces of `R`) that are benzene-like in `M`. -/
noncomputable def friesSet (M : G.Subgraph) : Finset (Finset G.Dart) :=
  {H ∈ R | IsAlternating rot M H}

/-- `M` is a *Fries structure*: a Kekulé structure (perfect matching) such that no Kekulé
structure has more benzene-like hexagonal faces. -/
def IsFriesOptimal (M : G.Subgraph) : Prop :=
  M.IsPerfectMatching ∧
    ∀ M' : G.Subgraph, M'.IsPerfectMatching → (friesSet rot R M').card ≤ (friesSet rot R M).card

/-- A *Clar set*: a set of hexagonal faces, no two sharing an atom, that are all benzene-like in
one Kekulé structure. -/
def IsClarSet (Y : Finset (Finset G.Dart)) : Prop :=
  Y ⊆ R ∧
    (∀ H ∈ Y, ∀ H' ∈ Y, H ≠ H' →
      Disjoint (H.image (fun d : G.Dart => d.fst)) (H'.image (fun d : G.Dart => d.fst))) ∧
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ ∀ H ∈ Y, IsAlternating rot M H

/-- A *maximum* Clar set: no Clar set is larger. -/
def IsMaximumClarSet (Y : Finset (Finset G.Dart)) : Prop :=
  IsClarSet rot R Y ∧ ∀ Y' : Finset (Finset G.Dart), IsClarSet rot R Y' → Y'.card ≤ Y.card

end Kekule

/-- The bond joining `u` and `v` lies on the boundary of a face of the set `S`. -/
def OnBoundary (S : Finset (Finset G.Dart)) (u v : V) : Prop :=
  ∃ H ∈ S, ∃ d ∈ H, (d.fst = u ∧ d.snd = v) ∨ (d.fst = v ∧ d.snd = u)

/-- The *flip* of `N` along `S`: the bonds of `G` on the boundary of a face of `S` are double
exactly when they are single in `N`, and all other bonds are as in `N`. For a set `S` of pairwise
disjoint benzene-like hexagonal faces of a Kekulé structure `N`, this exchanges the three double
bonds of every face of `S` for the three single bonds between them. -/
def flip (N : G.Subgraph) (S : Finset (Finset G.Dart)) : G.Subgraph where
  verts := Set.univ
  Adj u v := G.Adj u v ∧ (N.Adj u v ↔ ¬ OnBoundary S u v)
  adj_sub h := h.1
  edge_vert _ := Set.mem_univ _
  symm := { symm := fun u v h => And.intro h.1.symm (by
    have hS : OnBoundary S v u ↔ OnBoundary S u v :=
      exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
        and_congr_right fun _ => or_comm
    rw [N.adj_comm, hS]; exact h.2) }

/-! ## 2-connectivity -/

/-- `G` is *2-connected*: it has at least three vertices, it is connected, and it stays connected
after the removal of any single vertex. -/
def TwoConnected (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧ ∀ v : V, (G.induce {w : V | w ≠ v}).Connected

/-! ## Skeletons: polycyclic aromatic hydrocarbons in the plane -/

/-- A *skeleton*: the carbon skeleton of a polycyclic aromatic hydrocarbon, drawn in the plane.

* `rot` is a rotation system: it maps every dart to a dart with the same tail (`rot_fst`), and the
  darts leaving a vertex form a single cycle of `rot` (`rot_sameCycle`).
* Euler's formula `|V| + |faces| = |E| + 2` holds (`euler`): the drawing is in the plane.
* `outer` is a face, the outer face; `defects` is a set of other faces, the cavities and the
  non-hexagonal faces; every remaining face is a hexagon, with six darts and six
  distinct tails (`hexagon`).
* `G` is 2-connected, every atom has two or three neighbours, and an atom with two neighbours lies
  on the outer face or on a defect.

A *fusene* is a skeleton without defects. -/
structure Skeleton (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- The rotation: the next dart around the common tail. -/
  rot : Equiv.Perm G.Dart
  /-- `rot` preserves the tail of a dart. -/
  rot_fst : ∀ d : G.Dart, (rot d).fst = d.fst
  /-- The darts leaving a vertex form one cycle of `rot`. -/
  rot_sameCycle : ∀ d d' : G.Dart, d.fst = d'.fst → rot.SameCycle d d'
  /-- Euler's formula: the drawing is in the plane. -/
  euler : Fintype.card V + (faces rot).card = G.edgeFinset.card + 2
  /-- The outer face. -/
  outer : Finset G.Dart
  outer_mem : outer ∈ faces rot
  /-- The defects: cavities and non-hexagonal faces. -/
  defects : Finset (Finset G.Dart)
  defects_subset : defects ⊆ (faces rot).erase outer
  /-- Every face other than the outer face and the defects is a hexagon: six darts with six
  distinct tails. -/
  hexagon : ∀ H ∈ (faces rot).erase outer \ defects,
    H.card = 6 ∧ (H.image (fun d : G.Dart => d.fst)).card = 6
  /-- `G` is 2-connected. -/
  twoConnected : TwoConnected G
  /-- Every atom has two or three neighbours. -/
  degree_two_or_three : ∀ v : V, G.degree v = 2 ∨ G.degree v = 3
  /-- An atom with two neighbours lies on the outer face or on a defect. -/
  degree_two : ∀ v : V, G.degree v = 2 →
    v ∈ outer.image (fun d : G.Dart => d.fst) ∨
      ∃ D ∈ defects, v ∈ D.image (fun d : G.Dart => d.fst)

namespace Skeleton

variable (X : Skeleton G)

/-- The hexagonal faces: the faces other than the outer face and the defects. -/
noncomputable def hexFaces : Finset (Finset G.Dart) := (faces X.rot).erase X.outer \ X.defects

/-- The successor of a dart along the boundary of its face. -/
def next : Equiv.Perm G.Dart := faceNext X.rot

/-- The Fries set of `M` in `X`. -/
noncomputable def friesSet (M : G.Subgraph) : Finset (Finset G.Dart) :=
  Spec.friesSet X.rot X.hexFaces M

/-- `M` is a Fries structure of `X`. -/
def IsFriesOptimal (M : G.Subgraph) : Prop := Spec.IsFriesOptimal X.rot X.hexFaces M

/-- `Y` is a maximum Clar set of `X`. -/
def IsMaximumClarSet (Y : Finset (Finset G.Dart)) : Prop :=
  Spec.IsMaximumClarSet X.rot X.hexFaces Y

/-- One step of a walk on darts that does not cross a bond on which `M` and `M'` differ: from a
dart `d` either to the next dart of the same face, or to the reverse dart `d.symm`, which lies on
the face across the bond of `d`, provided that bond is double in both of `M`, `M'` or in
neither. -/
def Step (M M' : G.Subgraph) (d e : G.Dart) : Prop :=
  e = X.next d ∨ (e = d.symm ∧ (M.Adj d.fst d.snd ↔ M'.Adj d.fst d.snd))

/-- **No conjugated circuit encloses a defect.** For any two Kekulé structures `M`, `M'`, every
dart of every defect is joined to a dart of the outer face by steps that never cross a bond on
which `M` and `M'` differ. The bonds on which `M` and `M'` differ form disjoint cycles, the
conjugated circuits of `M` that are flipped to obtain `M'`, and every conjugated circuit of `M`
arises in this way; a face is cut off from the outer face exactly when one of these cycles
encloses it. -/
def Unenclosed : Prop :=
  ∀ M M' : G.Subgraph, M.IsPerfectMatching → M'.IsPerfectMatching →
    ∀ D ∈ X.defects, ∀ d ∈ D, ∃ e ∈ X.outer, Relation.ReflTransGen (X.Step M M') d e

end Skeleton

/-! ## Nanotori -/

/-- A *carbon nanotorus*: a drawing on the torus all of whose faces are hexagons.

* `rot` is a rotation system, as for a skeleton;
* `G` is connected and every atom has three neighbours;
* every face is a hexagon, with six darts and six distinct tails (`hexagon`);
* Euler's formula `|V| + |faces| = |E|` holds (`euler`): the surface is the torus (this follows
  from the other conditions by counting, and is stated for the reader);
* two distinct faces share at most one bond (`proper`). -/
structure Nanotorus (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- The rotation: the next dart around the common tail. -/
  rot : Equiv.Perm G.Dart
  /-- `rot` preserves the tail of a dart. -/
  rot_fst : ∀ d : G.Dart, (rot d).fst = d.fst
  /-- The darts leaving a vertex form one cycle of `rot`. -/
  rot_sameCycle : ∀ d d' : G.Dart, d.fst = d'.fst → rot.SameCycle d d'
  /-- Every face is a hexagon: six darts with six distinct tails. -/
  hexagon : ∀ H ∈ faces rot, H.card = 6 ∧ (H.image (fun d : G.Dart => d.fst)).card = 6
  /-- `G` is connected. -/
  connected : G.Connected
  /-- Every atom has three neighbours. -/
  cubic : ∀ v : V, G.degree v = 3
  /-- Euler's formula: the drawing is on the torus. -/
  euler : Fintype.card V + (faces rot).card = G.edgeFinset.card
  /-- Two distinct faces share at most one bond. -/
  proper : ∀ H ∈ faces rot, ∀ H' ∈ faces rot, H ≠ H' →
    ∀ d ∈ H, ∀ d' ∈ H, d.symm ∈ H' → d'.symm ∈ H' → d = d'

namespace Nanotorus

variable (T : Nanotorus G)

/-- The hexagonal faces: all faces. -/
noncomputable def hexFaces : Finset (Finset G.Dart) := faces T.rot

/-- The Fries set of `M` in `T`. -/
noncomputable def friesSet (M : G.Subgraph) : Finset (Finset G.Dart) :=
  Spec.friesSet T.rot T.hexFaces M

/-- `M` is a Fries structure of `T`. -/
def IsFriesOptimal (M : G.Subgraph) : Prop := Spec.IsFriesOptimal T.rot T.hexFaces M

/-- `Y` is a maximum Clar set of `T`. -/
def IsMaximumClarSet (Y : Finset (Finset G.Dart)) : Prop :=
  Spec.IsMaximumClarSet T.rot T.hexFaces Y

end Nanotorus

/-! ## Conjugated circuits -/

/-- A *conjugated circuit* of a Kekulé structure `M` (an *alternating cycle* of the perfect
matching `M`): a cycle of `G` whose bonds are alternately double and single in `M` (at every atom
of the cycle, exactly one of its two bonds on the cycle is double). -/
def ConjugatedCircuit (M : G.Subgraph) {u : V} (Z : G.Walk u u) : Prop :=
  Z.IsCycle ∧ Z.toSubgraph.spanningCoe.IsAlternating M.spanningCoe

namespace Skeleton

variable (X : Skeleton G)

/-- One step of a walk on darts that does not cross a bond of the cycle `Z`: from a dart `d` to
the next dart of the same face, or to the reverse dart `d.symm` if the bond of `d` is not on `Z`. -/
def AvoidStep {u : V} (Z : G.Walk u u) (d e : G.Dart) : Prop :=
  e = X.next d ∨ (e = d.symm ∧ ¬ d.edge ∈ Z.edges)

/-- The cycle `Z` *encloses* the face `D`: no dart of `D` is joined to a dart of the outer face by
steps that do not cross a bond of `Z`. -/
def Encloses {u : V} (Z : G.Walk u u) (D : Finset G.Dart) : Prop :=
  ∀ d ∈ D, ∀ e ∈ X.outer, ¬ Relation.ReflTransGen (X.AvoidStep Z) d e

/-! ## Flip connectivity -/

/-- **One hexagonal face flip.** A hexagonal face `H` of `X` is benzene-like in `M` (exactly one
of any two consecutive bonds of `H` lies in `M`; for a perfect matching, three of the six bonds of
`H`), and `M'` is obtained by exchanging the bonds of `H` in `M` for the others. -/
def HexFaceFlip (M M' : G.Subgraph) : Prop :=
  ∃ H ∈ X.hexFaces, IsAlternating X.rot M H ∧ M' = flip M {H}

/-- **Flip connectivity.** Any perfect matching `M'` is reached from any perfect matching `M` by a
finite sequence of hexagonal face flips (pairwise reachability in the flip graph of the perfect
matchings). It holds in particular when there is no perfect matching. -/
def FlipConnected : Prop :=
  ∀ M M' : G.Subgraph, M.IsPerfectMatching → M'.IsPerfectMatching →
    Relation.ReflTransGen X.HexFaceFlip M M'

end Skeleton

end Spec

end ClarFries

namespace ClarFries

namespace Spec

open Finset

/-! ## The encoding of the rotation system

The faces as a type (`Face`: the cycles of `faceNext rot`), and the input of the orientation
program: for faces numbered by `eF`, darts numbered by `eD` and a root face `f₀`, the list of
`4 + F + 3 S` words `[F, S, r, off 0, …, off F, tg 0, rv 0, ini 0, tg 1, rv 1, ini 1, …]`: `r` is
the number of `f₀`; the darts are listed face by face, ordered by the key `(face number, eD x)`,
in slots `0, …, S - 1` (`pos`); the darts of the face numbered `u` occupy the slots
`off u ≤ i < off (u + 1)`; and for the dart `x` in slot `i`, `tg i` is the number of the face of
`x.symm`, `rv i` the slot of `x.symm`, and `ini i` an initial orientation bit (`1` iff
`eD x < eD x.symm`). -/

section RotEnc

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The faces of the drawing given by `rot`, as a type: the cycles of `faceNext rot`. -/
def Face (rot : Equiv.Perm G.Dart) : Type :=
  Quotient (Equiv.Perm.SameCycle.setoid (faceNext rot))

/-- The face of a dart, as an element of `Face rot`. -/
def face (rot : Equiv.Perm G.Dart) (d : G.Dart) : Face rot := Quotient.mk _ d

instance (rot : Equiv.Perm G.Dart) : Fintype (Face rot) :=
  @Quotient.fintype _ _ _ (Equiv.Perm.instDecidableRelSameCycle (faceNext rot))

/-- The list of the first `n` values of `w`. -/
def ofFun (n : ℕ) (w : ℕ → ℕ) : List ℕ := List.ofFn fun j : Fin n => w j

/-- The word `j` of the encoding of `(F, S, r, off, tg, rv, ini)`. -/
def encWord (F S r : ℕ) (ofs tgt rev bit : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j = 0 then F else if j = 1 then S else if j = 2 then r else if j < 4 + F then ofs (j - 3)
  else if (j - (4 + F)) % 3 = 0 then tgt ((j - (4 + F)) / 3)
  else if (j - (4 + F)) % 3 = 1 then rev ((j - (4 + F)) / 3) else bit ((j - (4 + F)) / 3)

/-- The words `[F, S, r, off 0, …, off F, tg 0, rv 0, ini 0, …]`. -/
def enc (F S r : ℕ) (ofs tgt rev bit : ℕ → ℕ) : List ℕ :=
  ofFun (4 + F + 3 * S) (encWord F S r ofs tgt rev bit)

variable (rot : Equiv.Perm G.Dart) (eF : Face rot ≃ Fin (Fintype.card (Face rot)))
  (eD : G.Dart ≃ Fin (Fintype.card G.Dart))

/-- The number of the face of a dart. -/
def fi (x : G.Dart) : ℕ := eF (face rot x)

/-- The sort key of a dart: face number first. -/
def key (x : G.Dart) : ℕ := fi rot eF x * Fintype.card G.Dart + eD x

/-- The slot of a dart: its rank by the key. -/
def pos (x : G.Dart) : ℕ := #{y | key rot eF eD y < key rot eF eD x}

/-- The first slot of the face numbered `u`. -/
def ofs (u : ℕ) : ℕ := #{y : G.Dart | fi rot eF y < u}

/-- The dart in slot `i` (there is exactly one if `i < Fintype.card G.Dart`). -/
noncomputable def dartAt (i : ℕ) (h : i < Fintype.card G.Dart) : G.Dart :=
  @Classical.epsilon G.Dart ⟨eD.symm ⟨i, h⟩⟩ fun x => pos rot eF eD x = i

/-- The initial orientation: from the dart with the smaller number. -/
def ini0 (x : G.Dart) : Bool := decide ((eD x : ℕ) < eD x.symm)

/-- **The input encoding the rotation system `rot`**, with root face `f₀`. -/
noncomputable def rotEnc (f₀ : Face rot) : List ℕ :=
  enc (Fintype.card (Face rot)) (Fintype.card G.Dart) (eF f₀) (ofs rot eF)
    (fun i => if h : i < Fintype.card G.Dart then
      fi rot eF (dartAt rot eF eD i h).symm else 0)
    (fun i => if h : i < Fintype.card G.Dart then
      pos rot eF eD (dartAt rot eF eD i h).symm else 0)
    (fun i => if h : i < Fintype.card G.Dart then
      (if ini0 eD (dartAt rot eF eD i h) then 1 else 0) else 0)

namespace Skeleton

variable (X : Skeleton G)

/-- A dart of a face. -/
noncomputable def dartOf {F : Finset G.Dart} (hF : F ∈ faces X.rot) : G.Dart :=
  (show ∃ a, faceOf X.rot a = F from
    (Finset.mem_image.1 hF).elim fun a ha => ⟨a, ha.2⟩).choose

/-- The outer face, as an element of `Face X.rot`. -/
noncomputable def outerFace : Face X.rot := face X.rot (X.dartOf X.outer_mem)

/-- A defect, as an element of `Face X.rot`. -/
noncomputable def defectFace {D : Finset G.Dart} (hD : D ∈ X.defects) : Face X.rot :=
  face X.rot (X.dartOf (mem_erase.1 (X.defects_subset hD)).2)

end Skeleton

end RotEnc

/-! ## The input of the matrix program

The edges are listed once each, as the dart from the smaller to the larger vertex (`edList`). The
input of the first matrix program is `[n, p, m, S]`, then for each edge its two vertices and the
slots of its two darts, then a bit per dart slot (the printed orientation) and a count per dart
slot (the printed ray counts, or zeros). -/

section Edges

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- The edges, each as its dart from the smaller to the larger vertex. -/
noncomputable def edList : List G.Dart := (univ.filter fun x : G.Dart => x.fst < x.snd).toList

namespace Skeleton

variable (X : Skeleton G) (eF : Face X.rot ≃ Fin (Fintype.card (Face X.rot)))
  (eD : G.Dart ≃ Fin (Fintype.card G.Dart)) (eV : V ≃ Fin (Fintype.card V))

/-- Word `r` of the entry of edge `k`: its vertices and the slots of its two darts. -/
noncomputable def entryW (k r : ℕ) : ℕ :=
  if hk : k < (edList G).length then
    (if r = 0 then eV (edList G)[k].fst else if r = 1 then eV (edList G)[k].snd
      else if r = 2 then pos X.rot eF eD (edList G)[k]
      else pos X.rot eF eD (edList G)[k].symm)
  else 0

/-- Word `j` of the input of the first matrix program. -/
noncomputable def sigW (p : ℕ) (a b : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j = 0 then Fintype.card V else if j = 1 then p else if j = 2 then (edList G).length
  else if j = 3 then Fintype.card G.Dart
  else if j < 4 + 4 * (edList G).length then X.entryW eF eD eV ((j - 4) / 4) ((j - 4) % 4)
  else if j < 4 + 4 * (edList G).length + Fintype.card G.Dart then
    a (j - 4 - 4 * (edList G).length)
  else b (j - 4 - 4 * (edList G).length - Fintype.card G.Dart)

/-- **The input of the first matrix program**: `[n, p, m, S]`, the `m` edge entries, the bits `a`
and the counts `b`, one per dart slot. -/
noncomputable def sigIn (p : ℕ) (a b : ℕ → ℕ) : List ℕ :=
  ofFun (4 + 4 * (edList G).length + 2 * Fintype.card G.Dart) (X.sigW eF eD eV p a b)

end Skeleton

end Edges

/-- The input of a list of words (the random tape unused). -/
def inp (d : List ℕ) : WordRAM.Input := ⟨d, fun _ => 0⟩

/-! ## Codes of block digraphs, as read by the machine -/

section Code

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The rank of `x` in a finset `s` under a numbering `e` of `D`. -/
noncomputable def rank (e : D ≃ Fin (Fintype.card D)) (s : Finset D) (x : D) : ℕ :=
  (s.filter fun y => e y < e x).card

variable (blk : D → Finset D) (nxt : D → D) (fv : Finset D → ℕ) (wv : D → ℕ)

open Classical in
/-- The blocks. -/
noncomputable def blocks : Finset (Finset D) := univ.image blk

/-- The number of a block. -/
noncomputable def bnum (f : Finset D) : ℕ :=
  if h : f ∈ blocks blk then ((blocks blk).equivFin ⟨f, h⟩ : ℕ) else 0

/-- The block with a given number. -/
noncomputable def bat (v : ℕ) : Finset D :=
  if h : v < (blocks blk).card then ((blocks blk).equivFin.symm ⟨v, h⟩).1 else ∅

/-- The offset of a block. -/
noncomputable def boff (v : ℕ) : ℕ := ∑ u ∈ range v, (bat blk u).card

/-- The slot of a dart. -/
noncomputable def bslot (x : D) : ℕ :=
  boff blk (bnum blk (blk x)) + rank (Fintype.equivFin D) (blk x) x

open Classical in
/-- The words of the code, with flag words `fv` on the blocks and weight words `wv` on the
darts: the number of blocks, the number of darts, the flags, the offsets, then for each slot the
number of the block of `nxt` of its dart and its weight. -/
noncomputable def cw (i : ℕ) : ℕ :=
  if i = 0 then (blocks blk).card
  else if i = 1 then Fintype.card D
  else if i < 2 + (blocks blk).card then fv (bat blk (i - 2))
  else if i < 3 + 2 * (blocks blk).card then boff blk (i - 2 - (blocks blk).card)
  else if (i - (3 + 2 * (blocks blk).card)) % 2 = 0 then
    (if h : ∃ x, bslot blk x = (i - (3 + 2 * (blocks blk).card)) / 2
      then bnum blk (blk (nxt h.choose)) else 0)
  else
    (if h : ∃ x, bslot blk x = (i - (3 + 2 * (blocks blk).card)) / 2 then wv h.choose else 0)

/-- The code of a block digraph. -/
noncomputable def code : List ℕ :=
  List.ofFn (n := 3 + 2 * (blocks blk).card + 2 * Fintype.card D) fun i => cw blk nxt fv wv i

open Classical in
/-- The flag words: `2` on the source block, `1` on the targets. -/
noncomputable def rFlag (src : Finset D) (T : Finset (Finset D)) (f : Finset D) : ℕ :=
  if f = src then 2 else if f ∈ T then 1 else 0

end Code

/-! ## The code of the graph and the input of the glue program -/

section GraphCode

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The darts at a vertex. -/
def fib (a : V) : Finset G.Dart := univ.filter fun x => x.fst = a

/-- The block of a dart in the code of the graph: the darts at its tail. -/
def gblk (x : G.Dart) : Finset G.Dart := fib x.fst

open Classical in
/-- The flag of a block of the code of the graph: `3` if its vertex has colour `0`, else `4`. -/
noncomputable def gFlag (col : V → ZMod 2) (f : Finset G.Dart) : ℕ :=
  if ∃ x ∈ f, col x.fst = 0 then 3 else 4

/-- **The code of the graph** with the colouring `col`, as read by the matching program: one block
per vertex (its darts, flagged by its colour), one slot per dart, pointing to the block of the
head of the dart. -/
noncomputable abbrev gcode (G : SimpleGraph V) [DecidableRel G.Adj] (col : V → ZMod 2) :
    List ℕ :=
  code (gblk (G := G)) (fun x : G.Dart => x.symm) (gFlag col) (fun _ => 0)

/-- **The code of the graph** without a colouring, the input of the colouring program: as
`gcode`, with every flag `0`. -/
noncomputable abbrev ucode (G : SimpleGraph V) [DecidableRel G.Adj] : List ℕ :=
  code (gblk (G := G)) (fun x : G.Dart => x.symm) (fun _ => 0) (fun _ => 0)

/-- The number of a vertex: the number of its block in the code of the graph. -/
noncomputable def anum (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) : ℕ :=
  bnum (gblk (G := G)) (fib (G := G) a)

namespace Skeleton

/-- The colour bit of a dart: `0` if its tail has colour `0`. -/
def gbit (col : V → ZMod 2) (x : G.Dart) : ℕ := if col x.fst = 0 then 0 else 1

/-- The code of the faces (the outer face as source, the defects as targets), with the colour
bit plus `neg` (mod 2) as the weight of every dart slot. -/
noncomputable abbrev dwHead (X : Skeleton G) (col : V → ZMod 2) (neg : ℕ) : List ℕ :=
  code (faceOf X.rot) (fun x : G.Dart => x.symm) (rFlag X.outer X.defects)
    (fun x => (gbit col x + neg) % 2)

/-- Word `j` of the vertex part: the number of the tail (`j` even) or head (`j` odd) vertex of
the dart in slot `j / 2` of the code of the faces. -/
noncomputable def atW (X : Skeleton G) (j : ℕ) : ℕ :=
  if h : ∃ x : G.Dart, bslot (faceOf X.rot) x = j / 2 then
    (if j % 2 = 0 then anum G h.choose.fst else anum G h.choose.snd)
  else 0

/-- Word `j` of the drawing as a plane bipartite graph: the numbers of vertices `nB`, of faces
and of darts; then five words per dart (in the order of `Fintype.equivFin`): the number of its tail
vertex, of its reverse, of its face, of the next dart along its face, and its colour bit; then two
words per vertex (in the order of `anum`): its colour bit and the complement. -/
noncomputable def bkW (X : Skeleton G) (col : V → ZMod 2) (j : ℕ) : ℕ :=
  if j = 0 then (blocks (gblk (G := G))).card else if j = 1 then Fintype.card (Face X.rot)
  else if j = 2 then Fintype.card G.Dart
  else if h : 3 ≤ j ∧ (j - 3) / 5 < Fintype.card G.Dart then
    let x := (Fintype.equivFin G.Dart).symm ⟨(j - 3) / 5, h.2⟩
    [anum G x.fst, Fintype.equivFin G.Dart x.symm, Fintype.equivFin (Face X.rot) (face X.rot x),
      Fintype.equivFin G.Dart (faceNext X.rot x), gbit col x].getD ((j - 3) % 5) 0
  else
    let b := if ∃ a, anum G a = (j - 3 - 5 * Fintype.card G.Dart) / 2 ∧ col a ≠ 0 then 1 else 0
    if (j - 3 - 5 * Fintype.card G.Dart) % 2 = 0 then b else 1 - b

/-- **The drawing of the skeleton as a plane bipartite graph**, with the colour bits of `col`:
`3 + 5 |darts| + 2 nB` words `bkW`. -/
noncomputable def bkIn (X : Skeleton G) (col : V → ZMod 2) : List ℕ :=
  ofFun (3 + 5 * Fintype.card G.Dart + 2 * (blocks (gblk (G := G))).card) (X.bkW col)

/-- **The input of the bipartite decision**: the code of the graph without a colouring
(`ucode G`), the code of the faces with the outer face as source, the defects as targets and zero
weights, and the numbers of the tail and head vertices of the dart in every slot of the code of
the faces. -/
noncomputable def bipIn (X : Skeleton G) : List ℕ :=
  ucode G ++ X.dwHead (fun _ => 0) 0 ++
    List.ofFn (n := 2 * Fintype.card G.Dart) (fun j => X.atW j)

/-- **The input of the bipartite decision by maximum flow**: `bipIn` followed by the drawing as a
plane bipartite graph with zero colour bits. -/
noncomputable def flowIn (X : Skeleton G) : List ℕ := X.bipIn ++ X.bkIn (fun _ => 0)

end Skeleton

end GraphCode


section Pfaffian

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Skeleton

variable (X : Skeleton G) (eF : Face X.rot ≃ Fin (Fintype.card (Face X.rot)))
  (eD : G.Dart ≃ Fin (Fintype.card G.Dart)) (eV : V ≃ Fin (Fintype.card V))

/-- The numbers of the faces of the defects, in increasing order. -/
noncomputable def defNums : List ℕ :=
  (X.defects.attach.image fun D => (eF (X.defectFace D.2) : ℕ)).sort (· ≤ ·)

/-- **The input of the Pfaffian decision**: the encoding of the rotation system with the outer
face as root, the number of defects and the numbers of their faces, and the input of the first
matrix program with prime `0`, zero bits and zero counts (the vertices and slots of every edge). -/
noncomputable def pfIn : List ℕ :=
  rotEnc X.rot eF eD X.outerFace ++ [(X.defNums eF).length] ++ X.defNums eF ++
    X.sigIn eF eD eV 0 (fun _ => 0) (fun _ => 0)

end Skeleton

end Pfaffian

open Classical in
/-- **Deciding the hypothesis of Theorem A, any skeleton, by Pfaffians.** One word program (no
real instruction, `WordRAM.Program.IsWord`) reads the encoded skeleton `X.pfIn eF eD eV`, for any
numbering of its faces, darts and atoms, and prints `[1]` if the skeleton has a Kekulé structure
and no conjugated circuit (alternating cycle) encloses a defect, `[0]` otherwise. With `n` atoms
and `d` defects it halts within `C (d + 1)(n + 1)⁴` steps, every word at most `C (n + 1)^k`
(words of `O(log n)` bits). -/
def PfaffianDecision : Prop :=
  ∃ (P : WordRAM.Program) (C k : ℕ), WordRAM.Program.IsWord P ∧
    ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (X : Skeleton G) (eF : Face X.rot ≃ Fin (Fintype.card (Face X.rot)))
      (eD : G.Dart ≃ Fin (Fintype.card G.Dart)) (eV : V ≃ Fin (Fintype.card V)),
      WordRAM.RunsWithin P (inp (X.pfIn eF eD eV)) (C * (Fintype.card V + 1) ^ k)
        (C * (X.defects.card + 1) * (Fintype.card V + 1) ^ 4)
        [if (∃ M : G.Subgraph, M.IsPerfectMatching) ∧ X.Unenclosed then 1 else 0]

open Classical in
/-- **Deciding the hypothesis of Theorem A, bipartite skeletons, by maximum matching.** One word
program (no real instruction) reads the encoded skeleton `X.bipIn` and, for every skeleton whose
graph has a proper 2-colouring, prints `[1]` if the skeleton has a Kekulé structure and no
conjugated circuit (alternating cycle) encloses a defect, `[0]` otherwise. With `n` atoms it halts
within `C (n + 1)(⌊√n⌋ + 1)` steps, every word at most `C (n + 1)^k`. The program computes a
2-colouring itself. -/
def BipartiteDecision : Prop :=
  ∃ (P : WordRAM.Program) (C k : ℕ), WordRAM.Program.IsWord P ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (X : Skeleton G), (∃ col : V → ZMod 2, ∀ u v, G.Adj u v → col u ≠ col v) →
      WordRAM.RunsWithin P (inp X.bipIn) (C * (Fintype.card V + 1) ^ k)
        (C * (Fintype.card V + 1) * (Nat.sqrt (Fintype.card V) + 1))
        [if (∃ M : G.Subgraph, M.IsPerfectMatching) ∧ X.Unenclosed then 1 else 0]

open Classical in
/-- **Deciding the hypothesis of Theorem A, bipartite skeletons, by maximum flow.** One word
program (no real instruction) reads the encoded skeleton `X.flowIn` and, for every skeleton whose
graph has a proper 2-colouring, prints `[1]` if the skeleton has a Kekulé structure and no
conjugated circuit (alternating cycle) encloses a defect, `[0]` otherwise. With `n` atoms it halts
within `C (n + 1)(⌊log₂ n⌋ + 1)³` steps, every word at most `C (n + 1)^k` (words of `O(log n)`
bits). The program computes a 2-colouring itself. -/
def BipartiteFlowDecision : Prop :=
  ∃ (P : WordRAM.Program) (C k : ℕ), WordRAM.Program.IsWord P ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (X : Skeleton G), (∃ col : V → ZMod 2, ∀ u v, G.Adj u v → col u ≠ col v) →
      WordRAM.RunsWithin P (inp X.flowIn) (C * (Fintype.card V + 1) ^ k)
        (C * (Fintype.card V + 1) * (Nat.log 2 (Fintype.card V) + 1) ^ 3)
        [if (∃ M : G.Subgraph, M.IsPerfectMatching) ∧ X.Unenclosed then 1 else 0]

end Spec

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ## The theorems -/

/-- **Theorem A.** In a skeleton in which no conjugated circuit encloses a defect, let `Y` be a
Clar set of maximum size and `N` a Kekulé structure in which every hexagonal face of `Y` is
benzene-like. Then flipping a subset `S` of `Y` turns `N` into a Fries structure, in which every
face of `Y` is again benzene-like. -/
theorem theorem_A (X : Spec.Skeleton G) (hU : X.Unenclosed) (Y : Finset (Finset G.Dart))
    (hY : X.IsMaximumClarSet Y) (N : G.Subgraph) (hN : N.IsPerfectMatching)
    (hYN : Y ⊆ X.friesSet N) :
    ∃ S ⊆ Y, X.IsFriesOptimal (Spec.flip N S) ∧ Y ⊆ X.friesSet (Spec.flip N S) := by
  sorry

/-- **Theorem B** (for fusenes, Conjecture 2 of Fowler, Myrvold and Bird). In a skeleton in which
no conjugated circuit encloses a defect, the Fries set of every Fries structure `M` contains a
Clar set of maximum size. -/
theorem theorem_B (X : Spec.Skeleton G) (hU : X.Unenclosed) (M : G.Subgraph)
    (hM : X.IsFriesOptimal M) : ∃ Y ⊆ X.friesSet M, X.IsMaximumClarSet Y := by
  sorry

/-- **Theorem A for carbon nanotori** (two distinct faces share at most one bond, `proper`), with
no enclosure hypothesis. -/
theorem nanotorus_A (T : Spec.Nanotorus G) (Y : Finset (Finset G.Dart))
    (hY : T.IsMaximumClarSet Y) (N : G.Subgraph) (hN : N.IsPerfectMatching)
    (hYN : Y ⊆ T.friesSet N) :
    ∃ S ⊆ Y, T.IsFriesOptimal (Spec.flip N S) ∧ Y ⊆ T.friesSet (Spec.flip N S) := by
  sorry

/-- **Theorem B for carbon nanotori** (two distinct faces share at most one bond, `proper`), with
no enclosure hypothesis. -/
theorem nanotorus_B (T : Spec.Nanotorus G) (M : G.Subgraph)
    (hM : T.IsFriesOptimal M) : ∃ Y ⊆ T.friesSet M, T.IsMaximumClarSet Y := by
  sorry

/-- **`F = 2C` on carbon nanotori.** A Fries structure has exactly twice as many benzene-like
hexagonal faces as a maximum Clar set has sextets. -/
theorem nanotorus_fries_eq_two_clar (T : Spec.Nanotorus G) (M : G.Subgraph)
    (hM : T.IsFriesOptimal M) (Y : Finset (Finset G.Dart)) (hY : T.IsMaximumClarSet Y) :
    (T.friesSet M).card = 2 * Y.card := by
  sorry

/-- **The enclosure lemma.** The hypothesis `Spec.Skeleton.Unenclosed`, stated through pairs of
Kekulé structures, says exactly that no conjugated circuit of any Kekulé structure encloses a
defect. -/
theorem Spec.Skeleton.unenclosed_iff (X : Spec.Skeleton G) :
    X.Unenclosed ↔ ∀ M : G.Subgraph, M.IsPerfectMatching → ∀ (u : V) (Z : G.Walk u u),
      Spec.ConjugatedCircuit M Z → ∀ D ∈ X.defects, ¬ X.Encloses Z D := by
  sorry

/-- **Flip connectivity.** No conjugated circuit of any Kekulé structure encloses a defect exactly
when every Kekulé structure is reached from every other by single hexagonal face flips (pairwise
reachability; both sides hold when there is no Kekulé structure). -/
theorem Spec.Skeleton.flipConnected_iff (X : Spec.Skeleton G) :
    X.FlipConnected ↔ X.Unenclosed := by
  sorry

/-- **Deciding the hypothesis of Theorem A, any skeleton.** One word program reads the encoded
skeleton (its drawing, outer face and defect faces) and prints `[1]` exactly when the skeleton has
a Kekulé structure and no conjugated circuit (alternating cycle) encloses a defect, equivalently
(`Spec.Skeleton.flipConnected_iff`) when it has a Kekulé structure and is flip connected; it uses
Pfaffians modulo the first `2|E| + 3` primes and halts within `O((d + 1) n⁴)` steps for `n` atoms
and `d` defects, all its work charged. -/
theorem flipConnected_decision : Spec.PfaffianDecision := by
  sorry

/-- **Deciding the hypothesis of Theorem A, bipartite skeletons.** One word program reads the
encoded skeleton and, when its graph is bipartite, prints `[1]` exactly when the skeleton has a
Kekulé structure and no conjugated circuit (alternating cycle) encloses a defect; it computes a
2-colouring, runs Hopcroft–Karp and two searches on the faces and defects, and halts within
`O(n^{3/2})` steps for `n` atoms, all its work charged. -/
theorem bipartite_flipConnected_decision : Spec.BipartiteDecision := by
  sorry

/-- **Deciding the hypothesis of Theorem A, bipartite skeletons, by maximum flow.** One word
program reads the encoded skeleton and, when its graph is bipartite, prints `[1]` exactly when the
skeleton has a Kekulé structure and no conjugated circuit (alternating cycle) encloses a defect; it
computes a 2-colouring, a maximum flow on the drawing and two searches on the faces and defects,
and halts within `O(n log³ n)` steps for `n` atoms, all its work charged. -/
theorem bipartite_flipConnected_flow_decision : Spec.BipartiteFlowDecision := by
  sorry

end ClarFries
