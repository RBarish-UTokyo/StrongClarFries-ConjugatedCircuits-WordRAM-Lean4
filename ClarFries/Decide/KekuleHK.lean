module

public import ClarFries.Decide.Kekule
public import ClarFries.Decide.HKMain

/-!
# The code of the graph as an input of Hopcroft–Karp

For a proper 2-colouring, the code of the graph is a well-formed input of `HK.hk`, with words of
at most `9 n + 2 m + 4` values (`Code.henc_gcode`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

namespace Code

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {col : V → ZMod 2} (hcol : ∀ a b, G.Adj a b → col a ≠ col b) (hdart : ∀ a : V, ∃ x : G.Dart, x.fst = a)

theorem Matching.MEnc.mono' {d : List ℕ} {W W' : ℕ} (h : Matching.MEnc d W) (hW : W ≤ W') :
    Matching.MEnc d W' :=
  ⟨fun i => (h.word_le i).trans hW, h.size.trans hW, h.off_zero, h.off_last, h.off_mono, h.tgt_lt,
    h.graph⟩

include hcol in
theorem henc_gcode : HK.HEnc (gcode G col) (9 * nv (gcode G col) + 2 * ns (gcode G col) + 4) :=
  ⟨Matching.MEnc.mono' (menc_gcode hcol) (by omega), by omega⟩

end Code

end ClarFries
