module

public import ClarFries.Defs
public import ClarFries.Map.Exact

/-!
# The combinatorial map of a hexagon system

A rotation system on the darts of a simple graph is a combinatorial map with `rev = Dart.symm`.
Its faces are the faces of `ClarFries.faces`, its vertices correspond to the vertices of the
graph that carry a dart, its edges to the edges of the graph, and it is connected when the graph
is.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem faceOf_eq_orbitOf (rot : Equiv.Perm G.Dart) (d : G.Dart) :
    faceOf rot d = orbitOf (faceNext rot) d := by
  ext x; simp [faceOf]

theorem faceOf_mem_faces (rot : Equiv.Perm G.Dart) (d : G.Dart) : faceOf rot d ∈ faces rot := by
  simp [faces]

namespace HexSystem

variable (P : HexSystem G)

/-- The combinatorial map of a hexagon system. -/
def cmap : CMap G.Dart where
  rot := P.rot
  rev := dartReverse G
  rev_rev d := by simp [dartReverse]
  rev_ne d := by simpa [dartReverse] using d.symm_ne

@[simp] theorem cmap_rot : P.cmap.rot = P.rot := rfl

@[simp] theorem cmap_rev (d : G.Dart) : P.cmap.rev d = d.symm := rfl

theorem cmap_faceNext : P.cmap.faceNext = faceNext P.rot := rfl

@[simp] theorem cmap_faceNext_apply (d : G.Dart) : P.cmap.faceNext d = P.rot d.symm := rfl

theorem next_eq (d : G.Dart) : P.next d = P.rot d.symm := rfl

theorem cmap_face (d : G.Dart) : P.cmap.face d = faceOf P.rot d := by
  ext x; simp [CMap.face, faceOf, cmap_faceNext]

theorem cmap_faces : P.cmap.faces = faces P.rot := by
  ext H
  simp only [CMap.faces, orbits, faces, mem_image, mem_univ, true_and]
  constructor <;> rintro ⟨d, rfl⟩
  · exact ⟨d, (P.cmap_face d).symm⟩
  · exact ⟨d, P.cmap_face d⟩

/-- `rot` and its powers preserve the tail of a dart. -/
theorem rot_pow_fst (d : G.Dart) (n : ℕ) : ((P.rot ^ n) d).fst = d.fst := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, P.rot_fst, ih]

theorem fst_eq_of_sameCycle {d d' : G.Dart} (h : P.rot.SameCycle d d') : d.fst = d'.fst := by
  obtain ⟨n, -, rfl⟩ := h.exists_nat_pow_eq
  exact (P.rot_pow_fst d n).symm

theorem sameCycle_iff {d d' : G.Dart} : P.rot.SameCycle d d' ↔ d.fst = d'.fst :=
  ⟨P.fst_eq_of_sameCycle, P.rot_sameCycle d d'⟩

/-- The next dart along the boundary starts at the head of the dart. -/
theorem next_fst (d : G.Dart) : (P.next d).fst = d.snd := by
  simp [next_eq, P.rot_fst]

theorem faceNext_fst (d : G.Dart) : (faceNext P.rot d).fst = d.snd := P.next_fst d

theorem cmap_vert (d : G.Dart) :
    P.cmap.vert d = (univ.filter fun x : G.Dart => x.fst = d.fst) := by
  ext x; simp [CMap.vert, P.sameCycle_iff, eq_comm]

/-- Darts with the same tail are joined by `rot` steps. -/
theorem reach_of_fst_eq {x y : G.Dart} (h : x.fst = y.fst) :
    Relation.ReflTransGen (fun a b => b = P.cmap.rot a ∨ b = P.cmap.rev a) x y := by
  obtain ⟨n, -, rfl⟩ := (P.rot_sameCycle x y h).exists_nat_pow_eq
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    refine (ih ?_).tail (Or.inl ?_)
    · exact (P.rot_pow_fst x n).symm
    · simp [pow_succ']

theorem reach_of_walk {u v : V} (p : G.Walk u v) :
    ∀ x y : G.Dart, x.fst = u → y.fst = v →
      Relation.ReflTransGen (fun a b => b = P.cmap.rot a ∨ b = P.cmap.rev a) x y := by
  induction p with
  | nil => intro x y hx hy; exact P.reach_of_fst_eq (hx.trans hy.symm)
  | @cons u w v hadj p ih =>
    intro x y hx hy
    let z : G.Dart := ⟨(u, w), hadj⟩
    have h1 := P.reach_of_fst_eq (x := x) (y := z) hx
    have h2 : Relation.ReflTransGen (fun a b => b = P.cmap.rot a ∨ b = P.cmap.rev a) z z.symm :=
      Relation.ReflTransGen.single (Or.inr rfl)
    exact (h1.trans h2).trans (ih z.symm y rfl hy)

theorem cmap_connected (hG : G.Connected) : P.cmap.Connected := by
  intro x y
  obtain ⟨p⟩ := hG.preconnected x.fst y.fst
  exact P.reach_of_walk p x y rfl rfl

/-- If every vertex carries a dart, the vertices of the map are the vertices of the graph. -/
theorem cmap_vertices_card (hdeg : ∀ v : V, ∃ d : G.Dart, d.fst = v) :
    P.cmap.vertices.card = Fintype.card V := by
  classical
  choose dartAt hdartAt using hdeg
  symm
  refine Finset.card_bij (s := Finset.univ) (fun v _ => P.cmap.vert (dartAt v))
    (fun v _ => P.cmap.vert_mem _) ?_ ?_
  · intro v _ v' _ h
    have := (orbitOf_eq_iff _).1 h
    rw [cmap_rot, P.sameCycle_iff, hdartAt, hdartAt] at this
    exact this
  · intro O hO
    obtain ⟨d, rfl⟩ := (mem_orbits _).1 hO
    refine ⟨d.fst, mem_univ _, ?_⟩
    exact (orbitOf_eq_iff _).2 ((P.sameCycle_iff).2 (hdartAt _))

theorem cmap_orient_card : P.cmap.orient.card = G.edgeFinset.card := by
  have h1 := P.cmap.card_orient
  have h2 := G.dart_card_eq_twice_card_edges
  omega

end HexSystem

end ClarFries
