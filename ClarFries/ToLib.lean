module

public import ClarFries.Defs
public import ClarFries.Spec

/-!
# From the specification to the library

`Spec.Skeleton.toLib` and `Spec.Nanotorus.toLib` turn a skeleton or nanotorus of
`ClarFries/Spec.lean` into a library one (`ClarFries/Defs.lean`), giving it its hexagonal faces as
designated hexagons, so that `hexes_eq` holds by definition and the two sets of definitions agree by
unfolding.
-/

@[expose] public section

namespace ClarFries

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The library skeleton with the fields of a skeleton of the specification: its designated
hexagons are the hexagonal faces `X.hexFaces`, so `hexes_eq` holds by definition. -/
noncomputable def Spec.Skeleton.toLib (X : Spec.Skeleton G) : ClarFries.Skeleton G where
  rot := X.rot
  rot_fst := X.rot_fst
  rot_sameCycle := X.rot_sameCycle
  hexes := X.hexFaces
  hexagon := X.hexagon
  euler := X.euler
  outer := X.outer
  outer_mem := X.outer_mem
  defects := X.defects
  defects_subset := X.defects_subset
  hexes_eq := rfl
  twoConnected := X.twoConnected
  degree_two_or_three := X.degree_two_or_three
  degree_two := X.degree_two

/-- The library nanotorus with the fields of a nanotorus of the specification: its designated
hexagons are all its faces, so `hexes_eq` holds by definition. -/
noncomputable def Spec.Nanotorus.toLib (T : Spec.Nanotorus G) : ClarFries.Nanotorus G where
  rot := T.rot
  rot_fst := T.rot_fst
  rot_sameCycle := T.rot_sameCycle
  hexes := T.hexFaces
  hexagon := T.hexagon
  connected := T.connected
  cubic := T.cubic
  hexes_eq := rfl
  euler := T.euler
  proper := T.proper

end ClarFries
