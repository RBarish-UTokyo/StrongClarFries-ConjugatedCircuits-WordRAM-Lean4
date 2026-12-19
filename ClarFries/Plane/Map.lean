module

public import ClarFries.Plane.Skeleton

/-!
# Exactness on a skeleton and on its dual

The map of a skeleton is connected and satisfies Euler's formula for the sphere, so closed
cochains are face coboundaries (`Skeleton.exact`), and, applying the same to the dual map,
cochains that sum to zero around every face are vertex coboundaries (`Skeleton.exact_dual`).
These replace the Jordan curve theorem. Integer cochains have integer potentials
(`CMap.cob_int`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset HexSystem

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

/-- Summing over all darts is summing over an orientation, each dart with its reverse. -/
theorem sum_orient {β : Type*} [AddCommMonoid β] (g : D → β) :
    ∑ x, g x = ∑ x ∈ M.orient, (g x + g (M.rev x)) := by
  classical
  rw [Finset.sum_add_distrib]
  have h1 : (M.orient.image M.rev) = M.orientᶜ := by
    ext d
    simp only [mem_image, mem_compl]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact fun h => (M.rev_mem_orient x).1 h hx
    · intro hd
      exact ⟨M.rev d, (M.rev_mem_orient d).2 hd, M.rev_rev' d⟩
  have h2 : ∑ x ∈ M.orient, g (M.rev x) = ∑ x ∈ M.orientᶜ, g x := by
    rw [← h1, Finset.sum_image (fun x _ y _ h => M.rev.injective h)]
  rw [h2, Finset.sum_add_sum_compl]

/-- Coboundaries of rational functions with integer values have integer potentials. -/
theorem cob_int (hc : M.Connected) {h : M.faces → ℚ} (hint : ∀ d, ∃ n : ℤ, M.cob h d = n)
    (d₀ : D) : ∀ d, ∃ n : ℤ, h ⟨M.face d, M.face_mem d⟩ - h ⟨M.face d₀, M.face_mem d₀⟩ = n := by
  intro d
  induction hc d₀ d with
  | refl => exact ⟨0, by simp⟩
  | @tail a b _ hab ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := hint a
    rw [cob_apply] at hm
    rcases hab with rfl | rfl
    · refine ⟨n - m, ?_⟩
      have e : M.face (M.rot a) = M.face (M.rev a) := M.face_rot a
      simp only [e]
      push_cast
      linarith
    · refine ⟨n - m, ?_⟩
      push_cast
      linarith

end CMap

namespace Skeleton

variable (X : Skeleton G)
include X

theorem connected : G.Connected := X.twoConnected.2.1

theorem exists_dart (v : V) : ∃ d : G.Dart, d.fst = v := by
  have h : 0 < G.degree v := by rcases X.degree_two_or_three v with h | h <;> omega
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 h
  exact ⟨⟨(v, w), hw⟩, rfl⟩

theorem cmap_connected : X.cmap.Connected := X.toHexSystem.cmap_connected X.connected

theorem cmap_euler : X.cmap.vertices.card + X.cmap.faces.card = X.cmap.orient.card + 2 := by
  rw [X.toHexSystem.cmap_vertices_card X.exists_dart, X.cmap_faces, X.cmap_orient_card]
  exact X.euler

/-- **Exactness on the sphere.** -/
theorem exact {c : G.Dart → ℚ} (hc : X.cmap.IsClosed c) : ∃ h, X.cmap.cob h = c :=
  X.cmap.exact_sphere X.cmap_connected X.cmap_euler hc

/-- **Exactness on the dual map.** A cochain that is antisymmetric and sums to zero around every
face is the difference of a function on vertices (rotation orbits) across each dart. -/
theorem exact_dual {c : G.Dart → ℚ} (hanti : ∀ d, c d.symm = - c d)
    (hface : ∀ d, ∑ x ∈ X.cmap.face d, c x = 0) :
    ∃ p : X.cmap.vertices → ℚ, ∀ d, c d =
      p ⟨X.cmap.vert d, X.cmap.vert_mem d⟩ - p ⟨X.cmap.vert d.symm, X.cmap.vert_mem _⟩ := by
  have hcl : X.cmap.dual.IsClosed c := ⟨hanti, fun d => by rw [CMap.dual_vert]; exact hface d⟩
  have heuler : X.cmap.dual.vertices.card + X.cmap.dual.faces.card =
      X.cmap.dual.orient.card + 2 := by
    rw [CMap.dual_vertices, CMap.dual_faces]
    have : X.cmap.dual.orient = X.cmap.orient := rfl
    rw [this]; have := X.cmap_euler; omega
  obtain ⟨p, hp⟩ := X.cmap.dual.exact_sphere X.cmap_connected.dual heuler hcl
  refine ⟨fun O => p ⟨O.1, by rw [CMap.dual_faces]; exact O.2⟩, fun d => ?_⟩
  rw [← hp, CMap.cob_apply]
  simp only [CMap.dual_face, CMap.dual_rev]
  rfl

end Skeleton

end ClarFries
