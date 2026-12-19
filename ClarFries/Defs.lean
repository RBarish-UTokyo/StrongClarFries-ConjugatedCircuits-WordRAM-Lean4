module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Hexagon systems, skeletons, nanotori, Fries structures and Clar sets

The basic definitions of the library. The core results (`ClarFries/Core`) are proved for a
*hexagon system* (`HexSystem`): a rotation system with a designated set `hexes` of dart sets, each
a hexagon (six darts with six distinct tails), under hypotheses that include that the hexagons are
faces (`HexesAreFaces`). A library *skeleton* (`Skeleton`) is a hexagon system in the plane, with
an outer face and defects, whose hexagons are exactly the faces other than the outer face and the
defects (`hexes_eq`); a library *nanotorus* (`Nanotorus`) is a hexagon system on the torus whose
hexagons are all its faces (`hexes_eq`). The compared theorems are stated with the definitions of
`ClarFries/Spec.lean` instead, in which skeletons and nanotori have no designated hexagons and the
hexagon condition is stated on their faces; `Spec.Skeleton.toLib` and `Spec.Nanotorus.toLib` (in
`ClarFries/Theorems.lean`) relate the two.

Without a perfect matching there is no Clar set and no Fries structure.
-/

@[expose] public section

namespace ClarFries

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

open Classical in
/-- The face through the dart `d`: the set of darts on its boundary (the orbit of `d` under
`faceNext rot`). -/
noncomputable def faceOf (rot : Equiv.Perm G.Dart) (d : G.Dart) : Finset G.Dart :=
  {d' | (faceNext rot).SameCycle d d'}

/-- The set of faces of the drawing given by `rot`. -/
noncomputable def faces (rot : Equiv.Perm G.Dart) : Finset (Finset G.Dart) :=
  univ.image (faceOf rot)

/-- A *hexagon system*: a drawing of `G` on an orientable surface, given by a rotation system, with
a designated set `hexes` of sets of darts, each a hexagon (six darts with six distinct tails).

* `rot` maps every dart to a dart with the same tail (`rot_fst`), and the darts leaving a vertex
  form a single cycle of `rot` (`rot_sameCycle`): a cyclic order of the bonds at each atom.
* every hexagon is bounded by six darts with six distinct tails (`hexagon`).

The structure does not require the hexagons to be faces: `Skeleton` and `Nanotorus` do
(`hexes_eq`), and the results stated for hexagon systems assume it where they need it
(`HexesAreFaces`). -/
structure HexSystem (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- The rotation: the next dart around the common tail. -/
  rot : Equiv.Perm G.Dart
  /-- `rot` preserves the tail of a dart. -/
  rot_fst : ∀ d : G.Dart, (rot d).fst = d.fst
  /-- The darts leaving a vertex form one cycle of `rot`. -/
  rot_sameCycle : ∀ d d' : G.Dart, d.fst = d'.fst → rot.SameCycle d d'
  /-- The designated hexagons, as sets of darts. -/
  hexes : Finset (Finset G.Dart)
  /-- Every designated hexagon has six darts with six distinct tails. -/
  hexagon : ∀ H ∈ hexes, H.card = 6 ∧ (H.image (fun d : G.Dart => d.fst)).card = 6

namespace HexSystem

variable (P : HexSystem G)

/-- The successor of a dart along the boundary of its face. -/
def next : Equiv.Perm G.Dart := faceNext P.rot

/-! ## Kekulé structures, Fries structures and Clar sets -/

/-- The face `H` is *benzene-like* in `M` (`M`-alternating): for every boundary dart `d` of `H`,
exactly one of the bond of `d` and the next bond along the boundary is a double bond of `M`. -/
def IsAlternating (M : G.Subgraph) (H : Finset G.Dart) : Prop :=
  ∀ d ∈ H, (M.Adj d.fst d.snd ↔ ¬ M.Adj (P.next d).fst (P.next d).snd)

open Classical in
/-- The *Fries set* of `M`: the set of hexagons that are benzene-like in `M`. -/
noncomputable def friesSet (M : G.Subgraph) : Finset (Finset G.Dart) :=
  {H ∈ P.hexes | P.IsAlternating M H}

/-- `M` is a *Fries structure*: a Kekulé structure (perfect matching) such that no Kekulé
structure has more benzene-like hexagons. -/
def IsFriesOptimal (M : G.Subgraph) : Prop :=
  M.IsPerfectMatching ∧
    ∀ M' : G.Subgraph, M'.IsPerfectMatching → (P.friesSet M').card ≤ (P.friesSet M).card

/-- A *Clar set*: a set of hexagons, no two sharing an atom, that are all benzene-like in one Kekulé
structure. -/
def IsClarSet (Y : Finset (Finset G.Dart)) : Prop :=
  Y ⊆ P.hexes ∧
    (∀ H ∈ Y, ∀ H' ∈ Y, H ≠ H' →
      Disjoint (H.image (fun d : G.Dart => d.fst)) (H'.image (fun d : G.Dart => d.fst))) ∧
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ ∀ H ∈ Y, P.IsAlternating M H

/-- A *maximum* Clar set: no Clar set is larger. -/
def IsMaximumClarSet (Y : Finset (Finset G.Dart)) : Prop :=
  P.IsClarSet Y ∧ ∀ Y' : Finset (Finset G.Dart), P.IsClarSet Y' → Y'.card ≤ Y.card

end HexSystem

/-- The bond joining `u` and `v` lies on the boundary of a face of the set `S`. -/
def OnBoundary (S : Finset (Finset G.Dart)) (u v : V) : Prop :=
  ∃ H ∈ S, ∃ d ∈ H, (d.fst = u ∧ d.snd = v) ∨ (d.fst = v ∧ d.snd = u)

/-- The *flip* of `N` along `S`: the bonds of `G` on the boundary of a face of `S` are double
exactly when they are single in `N`, and all other bonds are as in `N`. For a set `S` of pairwise
disjoint benzene-like hexagons of a Kekulé structure `N`, this exchanges the three double bonds of
every hexagon of `S` for the three single bonds between them. -/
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

/-! ## Skeletons: polycyclic aromatic hydrocarbons in the plane -/

/-- `G` is *2-connected*: it has at least three vertices, it is connected, and it stays connected
after the removal of any single vertex. -/
def TwoConnected (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧ ∀ v : V, (G.induce {w : V | w ≠ v}).Connected

/-- A *skeleton*: the carbon skeleton of a polycyclic aromatic hydrocarbon, drawn in the plane.

* Euler's formula `|V| + |faces| = |E| + 2` holds (`euler`): the drawing is in the plane.
* `outer` is a face, the outer face; `defects` is a set of other faces, the cavities and the
  non-hexagonal faces; the designated hexagons are exactly the remaining faces (`hexes_eq`), each
  with six darts and six distinct tails (`HexSystem.hexagon`).
* `G` is 2-connected, every atom has two or three neighbours, and an atom with two neighbours lies
  on the outer face or on a defect.

A *fusene* is a skeleton without defects. -/
structure Skeleton (G : SimpleGraph V) [DecidableRel G.Adj] extends HexSystem G where
  /-- Euler's formula: the drawing is in the plane. -/
  euler : Fintype.card V + (faces rot).card = G.edgeFinset.card + 2
  /-- The outer face. -/
  outer : Finset G.Dart
  outer_mem : outer ∈ faces rot
  /-- The defects: cavities and non-hexagonal faces. -/
  defects : Finset (Finset G.Dart)
  defects_subset : defects ⊆ (faces rot).erase outer
  /-- The hexagons are the faces that are neither the outer face nor defects. -/
  hexes_eq : hexes = (faces rot).erase outer \ defects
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

/-- A *carbon nanotorus*: a hexagon system on the torus all of whose faces are hexagons.

* `G` is connected and every atom has three neighbours;
* the designated hexagons are exactly the faces (`hexes_eq`), so every face is a hexagon;
* Euler's formula `|V| + |faces| = |E|` holds (`euler`): the surface is the torus (this follows
  from the other conditions by counting, and is stated for the reader);
* two distinct hexagons share at most one bond (`proper`). -/
structure Nanotorus (G : SimpleGraph V) [DecidableRel G.Adj] extends HexSystem G where
  /-- `G` is connected. -/
  connected : G.Connected
  /-- Every atom has three neighbours. -/
  cubic : ∀ v : V, G.degree v = 3
  /-- Every face is a hexagon. -/
  hexes_eq : hexes = faces rot
  /-- Euler's formula: the drawing is on the torus. -/
  euler : Fintype.card V + (faces rot).card = G.edgeFinset.card
  /-- Two distinct hexagons share at most one bond. -/
  proper : ∀ H ∈ hexes, ∀ H' ∈ hexes, H ≠ H' →
    ∀ d ∈ H, ∀ d' ∈ H, d.symm ∈ H' → d'.symm ∈ H' → d = d'

/-! ## Conjugated circuits -/

/-- A *conjugated circuit* of a Kekulé structure `M`: a cycle of `G` whose bonds are alternately
double and single in `M` (at every atom of the cycle, exactly one of its two bonds on the cycle is
double). -/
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

end Skeleton

/-! ## Flip connectivity -/

namespace Skeleton

variable (X : Skeleton G)

/-- **One hexagon flip.** A hexagon `H` of `X` is alternating in `M` (exactly one of any two
consecutive bonds of `H` lies in `M`; for a perfect matching, three of the six bonds of `H`), and
`M'` is obtained by exchanging the bonds of `H` in `M` for the others. -/
def HexFaceFlip (M M' : G.Subgraph) : Prop :=
  ∃ H ∈ X.hexes, X.IsAlternating M H ∧ M' = flip M {H}

/-- **Flip connectivity.** Any perfect matching `M'` is reached from any perfect matching `M` by a
finite sequence of hexagon flips: the flip graph of the perfect matchings is connected. -/
def FlipConnected : Prop :=
  ∀ M M' : G.Subgraph, M.IsPerfectMatching → M'.IsPerfectMatching →
    Relation.ReflTransGen X.HexFaceFlip M M'

end Skeleton

end ClarFries
