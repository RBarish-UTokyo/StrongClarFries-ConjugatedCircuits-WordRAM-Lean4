module

public import ClarFries.Map.Period

/-!
# Connected components of a combinatorial map

`M.Reach a b`: `b` is reached from `a` by `rot` and `rev` steps. Reachability is symmetric,
since `rot` has finite order. The darts reachable from `y₀` carry a connected combinatorial map
`M.comp y₀` on a subtype, whose permutations are the restrictions of those of `M`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]

namespace CMap

variable (M : CMap D)

/-- One `rot` or `rev` step. -/
def Step (a b : D) : Prop := b = M.rot a ∨ b = M.rev a

/-- Reachability by `rot` and `rev` steps. -/
def Reach (a b : D) : Prop := Relation.ReflTransGen M.Step a b

theorem connected_iff : M.Connected ↔ ∀ a b, M.Reach a b := Iff.rfl

theorem reach_rot_pow (a : D) (n : ℕ) : M.Reach a ((M.rot ^ n) a) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    refine ih.tail (Or.inl ?_)
    rw [pow_succ', Equiv.Perm.mul_apply]

theorem reach_symm {a b : D} (h : M.Reach a b) : M.Reach b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine Relation.ReflTransGen.trans ?_ ih
    rcases hbc with rfl | rfl
    · have hp := period_pos M.rot b
      have : (M.rot ^ (period M.rot b - 1)) (M.rot b) = b := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hp, pow_period]
      have h' := M.reach_rot_pow (M.rot b) (period M.rot b - 1)
      rw [this] at h'
      exact h'
    · exact Relation.ReflTransGen.single (Or.inr (M.rev_rev b).symm)

theorem reach_trans {a b c : D} (h : M.Reach a b) (h' : M.Reach b c) : M.Reach a c :=
  Relation.ReflTransGen.trans h h'

open Classical in
/-- The darts reachable from `y₀`. -/
noncomputable def compSet (y₀ : D) : Finset D := {y | M.Reach y₀ y}

theorem mem_compSet {y₀ y : D} : y ∈ M.compSet y₀ ↔ M.Reach y₀ y := by
  classical
  simp [compSet]

theorem rot_mem_compSet_iff (y₀ y : D) : M.rot y ∈ M.compSet y₀ ↔ y ∈ M.compSet y₀ := by
  simp only [mem_compSet]
  refine ⟨fun h => M.reach_trans h (M.reach_symm (Relation.ReflTransGen.single (Or.inl rfl))),
    fun h => h.tail (Or.inl rfl)⟩

theorem rev_mem_compSet_iff (y₀ y : D) : M.rev y ∈ M.compSet y₀ ↔ y ∈ M.compSet y₀ := by
  simp only [mem_compSet]
  refine ⟨fun h => M.reach_trans h (M.reach_symm (Relation.ReflTransGen.single (Or.inr rfl))),
    fun h => h.tail (Or.inr rfl)⟩

/-- The connected component of `y₀`, as a combinatorial map on a subtype. -/
noncomputable def comp (y₀ : D) : CMap {y // y ∈ M.compSet y₀} where
  rot := M.rot.subtypePerm fun y => M.rot_mem_compSet_iff y₀ y
  rev := M.rev.subtypePerm fun y => M.rev_mem_compSet_iff y₀ y
  rev_rev y := Subtype.ext (M.rev_rev y.1)
  rev_ne y h := M.rev_ne y.1 (congrArg Subtype.val h)

variable (y₀ : D)

@[simp] theorem comp_rot_val (y : {y // y ∈ M.compSet y₀}) :
    ((M.comp y₀).rot y).1 = M.rot y.1 := rfl

@[simp] theorem comp_rev_val (y : {y // y ∈ M.compSet y₀}) :
    ((M.comp y₀).rev y).1 = M.rev y.1 := rfl

@[simp] theorem comp_faceNext_val (y : {y // y ∈ M.compSet y₀}) :
    ((M.comp y₀).faceNext y).1 = M.faceNext y.1 := rfl

theorem comp_rot_pow_val (n : ℕ) (y : {y // y ∈ M.compSet y₀}) :
    (((M.comp y₀).rot ^ n) y).1 = (M.rot ^ n) y.1 :=
  proj_pow (M.comp y₀).rot M.rot Subtype.val (fun _ => rfl) n y

theorem comp_faceNext_pow_val (n : ℕ) (y : {y // y ∈ M.compSet y₀}) :
    (((M.comp y₀).faceNext ^ n) y).1 = (M.faceNext ^ n) y.1 :=
  proj_pow (M.comp y₀).faceNext M.faceNext Subtype.val (fun _ => rfl) n y

theorem period_comp_rot (y : {y // y ∈ M.compSet y₀}) :
    period (M.comp y₀).rot y = period M.rot y.1 := by
  apply le_antisymm
  · apply period_le _ _ (period_pos _ _)
    apply Subtype.ext
    rw [comp_rot_pow_val, pow_period]
  · exact Nat.le_of_dvd (period_pos _ _)
      (period_dvd_proj (M.comp y₀).rot M.rot Subtype.val (fun _ => rfl) y)

theorem period_comp_faceNext (y : {y // y ∈ M.compSet y₀}) :
    period (M.comp y₀).faceNext y = period M.faceNext y.1 := by
  apply le_antisymm
  · apply period_le _ _ (period_pos _ _)
    apply Subtype.ext
    rw [comp_faceNext_pow_val, pow_period]
  · exact Nat.le_of_dvd (period_pos _ _)
      (period_dvd_proj (M.comp y₀).faceNext M.faceNext Subtype.val (fun _ => rfl) y)

theorem comp_connected : (M.comp y₀).Connected := by
  -- every dart of the component is reached from `y₀` inside the component
  have key : ∀ y (hy : M.Reach y₀ y),
      (M.comp y₀).Reach ⟨y₀, (M.mem_compSet).2 Relation.ReflTransGen.refl⟩
        ⟨y, (M.mem_compSet).2 hy⟩ := by
    intro y hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hb hbc ih =>
      refine ih.tail ?_
      rcases hbc with rfl | rfl
      · exact Or.inl (Subtype.ext rfl)
      · exact Or.inr (Subtype.ext rfl)
  intro a b
  have ha := key a.1 ((M.mem_compSet).1 a.2)
  have hb := key b.1 ((M.mem_compSet).1 b.2)
  exact (M.comp y₀).reach_trans ((M.comp y₀).reach_symm ha) hb

end CMap

end ClarFries
