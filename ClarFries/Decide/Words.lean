module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lists of words in compressed form

The machine programs read a digraph from a list of words `d`, in the form of
`ClarFries/Decide/Code.lean`:

* `n = d[0]` vertices `0, …, n-1`, `m = d[1]` slots;
* `flag v = d[2 + v]`, the flag of the vertex `v`;
* `off v = d[2 + n + v]` for `v ≤ n`: the slots of `v` are `off v ≤ i < off (v + 1)`;
* `tgt i = d[3 + 2n + 2i]`, `wt i = d[4 + 2n + 2i]`: slot `i` points to `tgt i`, with weight
  `wt i`.
-/

@[expose] public section

namespace ClarFries

namespace Code

open Finset

/-- The words of the input. -/
def word (d : List ℕ) (i : ℕ) : ℕ := d.getD i 0

def nv (d : List ℕ) : ℕ := word d 0
def ns (d : List ℕ) : ℕ := word d 1
def flag (d : List ℕ) (v : ℕ) : ℕ := word d (2 + v)
def off (d : List ℕ) (v : ℕ) : ℕ := word d (2 + nv d + v)
def tgt (d : List ℕ) (i : ℕ) : ℕ := word d (3 + 2 * nv d + 2 * i)
def wt (d : List ℕ) (i : ℕ) : ℕ := word d (4 + 2 * nv d + 2 * i)

end Code

end ClarFries
