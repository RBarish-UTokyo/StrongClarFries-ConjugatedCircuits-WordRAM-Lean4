module

public import ClarFries.Map.Graph
public import ClarFries.Map.Component

/-!
# Nanotori: basic facts

Every atom has three darts, forming one cycle of `rot`; every face is a hexagon with six darts.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Nanotorus

variable (T : Nanotorus G)
include T

theorem exists_dart (v : V) : ∃ d : G.Dart, d.fst = v := by
  have h : 0 < G.degree v := by rw [T.cubic]; norm_num
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 h
  exact ⟨⟨(v, w), hw⟩, rfl⟩

theorem orbitOf_rot (x : G.Dart) : orbitOf T.rot x = ({d : G.Dart | d.fst = x.fst} : Finset G.Dart) := by
  ext d; simp [T.toHexSystem.sameCycle_iff, eq_comm]

theorem period_rot (x : G.Dart) : period T.rot x = 3 := by
  rw [← card_orbitOf, orbitOf_rot, G.dart_fst_fiber_card_eq_degree, T.cubic]

theorem period_faceNext (x : G.Dart) : period (faceNext T.rot) x = 6 := by
  rw [← card_orbitOf, ← faceOf_eq_orbitOf]
  have h : faceOf T.rot x ∈ T.hexes := by rw [T.hexes_eq]; exact faceOf_mem_faces _ _
  exact (T.hexagon _ h).1

theorem cmap_connected : T.cmap.Connected := T.toHexSystem.cmap_connected T.connected

end Nanotorus

end ClarFries
