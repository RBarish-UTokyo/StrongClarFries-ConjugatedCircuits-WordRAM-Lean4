module

public import ClarFries.Decide.BipartitePipeline
public import PlanarFlow.BKMNW.PmPipe

/-!
# The drawing of a skeleton as a plane bipartite graph

For a skeleton `X` with a 2-colouring `col`, `Skeleton.bkIn X col` is the drawing in the
encoding of `PlanarFlow/Spec.lean` (`PlanarFlow.Feas`), read by the encoder of the matching
network (`PlanarFlow.BKMNW.PmP.encP`): the atoms numbered as in the code of the graph
(`Code.anum`), the darts and the faces in a fixed order; for every dart its tail, reverse, face,
next dart along the face and as capacity the colour bit of its tail; for every atom the colour
bit and its complement (white atoms: `col ≠ 0`).

* `Skeleton.bkIso`: the map of the input is the map of the rotation system of `X`
  (`PlanarFlow.CombMap.ofRotation`).
* `Skeleton.bkIn_pmIn`: **the input is a plane bipartite graph** (`PlanarFlow.BKMNW.PmP.PmIn`).
* `Skeleton.bkIn_perfect_iff`: its perfect matchings are the Kekulé structures.
* `Skeleton.bkIn_word_le`: its words are at most `4 n` (`n` atoms).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset WordRAM PlanarFlow PlanarFlow.Feas

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Skeleton

variable (X : Skeleton G) (col : V → ZMod 2)

/-! ### Numberings -/

/-- The rotation system of a skeleton (without an order on the atoms). -/
def bkRot : Kasteleyn.RotationSystem G := ⟨X.rot, X.rot_fst, X.rot_sameCycle⟩

/-- The number of atoms of the code of the graph. -/
noncomputable abbrev nB (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Code.blocks (Code.gblk (G := G))).card

include X in
theorem anum_lt_nB (a : V) : Code.anum G a < nB G := by
  obtain ⟨x, rfl⟩ := X.exists_dart a
  rw [Code.anum_fst]; exact Code.bnum_lt (Code.mem_blocks x)

include X in
theorem anum_injective : Function.Injective (Code.anum G) := by
  intro a b h
  obtain ⟨x, rfl⟩ := X.exists_dart a
  obtain ⟨y, rfl⟩ := X.exists_dart b
  exact Code.bnum_gblk_inj h

/-- The atoms, numbered as in the code of the graph. -/
noncomputable def vNum : V ≃ Fin (nB G) :=
  Equiv.ofBijective (fun a => ⟨Code.anum G a, X.anum_lt_nB a⟩) ⟨fun a b h => X.anum_injective
    (congrArg Fin.val h), fun v => by
      obtain ⟨x, hx⟩ := Code.exists_dart_of_lt col (show (v : ℕ) < Code.nv (Code.gcode G col) by
        rw [Code.nv_code]; exact v.2)
      exact ⟨x.fst, Fin.ext (by rw [← hx]; rfl)⟩⟩

theorem vNum_val (a : V) : ((X.vNum col a : Fin _) : ℕ) = Code.anum G a := rfl

/-- The darts. -/
noncomputable def dNum : G.Dart ≃ Fin (Fintype.card G.Dart) := Fintype.equivFin _

/-- The faces. -/
noncomputable def fNum : X.bkRot.Face ≃ Fin (Fintype.card X.bkRot.Face) := Fintype.equivFin _

/-- The colour bit of an atom: `1` for white. -/
def bitc (a : V) : ℕ := if col a = 0 then 0 else 1

/-! ### The input -/

/-- Word `r` of a dart. -/
noncomputable def bkDW (x : G.Dart) (r : ℕ) : ℕ :=
  if r = 0 then Code.anum G x.fst else if r = 1 then (dNum x.symm : ℕ)
  else if r = 2 then (X.fNum (X.bkRot.face x) : ℕ) else if r = 3 then (dNum (X.bkRot.faceNext x) : ℕ)
  else bitc col x.fst

/-- Word `r` of an atom. -/
def bkVW (a : V) (r : ℕ) : ℕ := if r = 0 then bitc col a else 1 - bitc col a

/-- Word `j` of the input. -/
noncomputable def bkW (j : ℕ) : ℕ :=
  if j = 0 then nB G else if j = 1 then Fintype.card X.bkRot.Face
  else if j = 2 then Fintype.card G.Dart
  else if h : 3 ≤ j ∧ j < 3 + 5 * Fintype.card G.Dart then
    X.bkDW col (dNum.symm ⟨(j - 3) / 5, by omega⟩) ((j - 3) % 5)
  else if h' : (j - 3 - 5 * Fintype.card G.Dart) / 2 < nB G then
    bkVW col ((X.vNum col).symm ⟨_, h'⟩) ((j - 3 - 5 * Fintype.card G.Dart) % 2)
  else 0

/-- **The drawing of the skeleton as a plane bipartite graph.** -/
noncomputable def bkIn : List ℕ :=
  (List.range (3 + 5 * Fintype.card G.Dart + 2 * nB G)).map (X.bkW col)

section words

variable {X col}

theorem diteT' {α : Sort*} {q : Prop} [Decidable q] (h : q) {a : q → α} {b : ¬ q → α} :
    (if hq : q then a hq else b hq) = a h := by simp [h]

theorem word_bkIn (j : ℕ) : word (X.bkIn col) j =
    if j < 3 + 5 * Fintype.card G.Dart + 2 * nB G then X.bkW col j else 0 :=
  word_map_range _

theorem nv_bkIn : nv (X.bkIn col) = nB G := by
  rw [nv, word_bkIn, iteT (by omega), bkW]; simp

theorem nf_bkIn : nf (X.bkIn col) = Fintype.card X.bkRot.Face := by
  rw [nf, word_bkIn, iteT (by omega), bkW]; simp

theorem nd_bkIn : nd (X.bkIn col) = Fintype.card G.Dart := by
  rw [nd, word_bkIn, iteT (by omega), bkW]; simp

theorem length_bkIn : (X.bkIn col).length = 5 * nd (X.bkIn col) + 3 + 2 * nv (X.bkIn col) := by
  rw [nd_bkIn, nv_bkIn]; simp [bkIn]; ring

theorem dart_bkIn (x : G.Dart) {r : ℕ} (hr : r < 5) :
    word (X.bkIn col) ((dNum x : ℕ) * 5 + 3 + r) = X.bkDW col x r := by
  have hx := (dNum x).2
  rw [word_bkIn, iteT (by omega), bkW, iteF (by omega), iteF (by omega), iteF (by omega),
    diteT' (⟨by omega, by omega⟩ : 3 ≤ (dNum x : ℕ) * 5 + 3 + r ∧ _)]
  have e1 : ((dNum x : ℕ) * 5 + 3 + r - 3) / 5 = dNum x := by omega
  have e2 : ((dNum x : ℕ) * 5 + 3 + r - 3) % 5 = r := by omega
  have e3 : (⟨((dNum x : ℕ) * 5 + 3 + r - 3) / 5, by omega⟩ : Fin (Fintype.card G.Dart)) =
      dNum x := Fin.ext e1
  rw [e3, Equiv.symm_apply_apply, e2]

theorem vert_bkIn (a : V) {r : ℕ} (hr : r < 2) :
    word (X.bkIn col) (Code.anum G a * 2 + (nd (X.bkIn col) * 5 + 3) + r) = bkVW col a r := by
  have ha := X.anum_lt_nB a
  rw [nd_bkIn, word_bkIn, iteT (by omega), bkW, iteF (by omega), iteF (by omega),
    iteF (by omega), diteF (fun h' => by omega), diteT' (by omega)]
  have e1 : (Code.anum G a * 2 + (Fintype.card G.Dart * 5 + 3) + r - 3 - 5 * Fintype.card G.Dart) / 2 =
      Code.anum G a := by omega
  have e2 : (Code.anum G a * 2 + (Fintype.card G.Dart * 5 + 3) + r - 3 - 5 * Fintype.card G.Dart) % 2 =
      r := by omega
  have e3 : (⟨(Code.anum G a * 2 + (Fintype.card G.Dart * 5 + 3) + r - 3 - 5 * Fintype.card G.Dart) / 2,
      by omega⟩ : Fin (nB G)) = X.vNum col a := Fin.ext e1
  rw [e3, Equiv.symm_apply_apply, e2]

theorem tl_bkIn (x : G.Dart) : tl (X.bkIn col) (dNum x) = Code.anum G x.fst := by
  unfold tl; simpa [bkDW] using dart_bkIn (X := X) (col := col) x (r := 0) (by omega)

theorem rv_bkIn (x : G.Dart) : rv (X.bkIn col) (dNum x) = dNum x.symm := by
  unfold rv; have := dart_bkIn (X := X) (col := col) x (r := 1) (by omega)
  rw [this]; simp [bkDW]

theorem fc_bkIn (x : G.Dart) : fc (X.bkIn col) (dNum x) = X.fNum (X.bkRot.face x) := by
  unfold fc; rw [show (dNum x : ℕ) * 5 + 3 + 1 + 1 = (dNum x : ℕ) * 5 + 3 + 2 by omega,
    dart_bkIn x (by omega)]; simp [bkDW]

theorem nx_bkIn (x : G.Dart) : nx (X.bkIn col) (dNum x) = dNum (X.bkRot.faceNext x) := by
  unfold nx; rw [show (dNum x : ℕ) * 5 + 6 = (dNum x : ℕ) * 5 + 3 + 3 by omega,
    dart_bkIn x (by omega)]; simp [bkDW]

theorem cp_bkIn (x : G.Dart) : cp (X.bkIn col) (dNum x) = bitc col x.fst := by
  unfold cp; rw [show (dNum x : ℕ) * 5 + 3 + 1 + 1 + 2 = (dNum x : ℕ) * 5 + 3 + 4 by omega,
    dart_bkIn x (by omega)]; simp [bkDW]

theorem bp_bkIn (a : V) : bp (X.bkIn col) (Code.anum G a) = bitc col a := by
  unfold bp; simpa [bkVW] using vert_bkIn (X := X) (col := col) a (r := 0) (by omega)

theorem bn_bkIn (a : V) : bn (X.bkIn col) (Code.anum G a) = 1 - bitc col a := by
  unfold bn; rw [vert_bkIn a (by omega)]; simp [bkVW]

end words

/-! ### The map of the input -/

/-- The darts, as darts of the input. -/
noncomputable def bkD : G.Dart ≃ Fin (nd (X.bkIn col)) := dNum.trans (finCongr nd_bkIn.symm)

/-- The atoms, as vertices of the input. -/
noncomputable def bkV : V ≃ Fin (nv (X.bkIn col)) := (X.vNum col).trans (finCongr nv_bkIn.symm)

/-- The faces, as faces of the input. -/
noncomputable def bkF : X.bkRot.Face ≃ Fin (nf (X.bkIn col)) :=
  X.fNum.trans (finCongr nf_bkIn.symm)

theorem bkIn_wf : Wf (X.bkIn col) :=
  wf_of_equiv (M' := CombMap.ofRotation X.bkRot) (X.bkD col) (X.bkV col) (X.bkF col)
    (fun x => rv_bkIn x) (fun x => tl_bkIn x) (fun x => fc_bkIn x) (fun x => nx_bkIn x)

/-- **The map of the input is the map of the rotation system of the skeleton.** -/
noncomputable def bkIso : CombMap.MapIso (map (X.bkIn_wf col)) (CombMap.ofRotation X.bkRot) :=
  mapIso_of_equiv (M' := CombMap.ofRotation X.bkRot) (X.bkD col) (X.bkV col) (X.bkF col)
    (fun x => rv_bkIn x) (fun x => tl_bkIn x) (fun x => fc_bkIn x) (fun x => nx_bkIn x)

theorem card_face_bk : Fintype.card X.bkRot.Face = (faces X.rot).card := by
  classical
  let g : X.bkRot.Face → Finset G.Dart :=
    Quotient.lift (faceOf X.rot) fun a b (h : (faceNext X.rot).SameCycle a b) => by
      ext x; simp only [faceOf, mem_filter, mem_univ, true_and]
      exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩
  have hg : Function.Injective g := by
    intro f f' hff
    obtain ⟨a, rfl⟩ := X.bkRot.face_surjective f
    obtain ⟨b, rfl⟩ := X.bkRot.face_surjective f'
    change faceOf X.rot a = faceOf X.rot b at hff
    rw [Kasteleyn.RotationSystem.face_eq_face_iff]
    have : b ∈ faceOf X.rot a := by
      rw [hff]; simp [faceOf, Equiv.Perm.SameCycle.refl]
    simp only [faceOf, mem_filter, mem_univ, true_and] at this
    exact this
  have himg : faces X.rot = univ.image g := by
    ext F; simp only [faces, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨X.bkRot.face a, rfl⟩
    · rintro ⟨f, rfl⟩
      obtain ⟨a, rfl⟩ := X.bkRot.face_surjective f
      exact ⟨a, rfl⟩
  rw [himg, card_image_of_injective _ hg, card_univ]

/-- **A skeleton is plane** (as a rotation system without an order on the atoms). -/
theorem bkRot_isPlane : X.bkRot.IsPlane :=
  ⟨X.twoConnected.2.1, by rw [card_face_bk]; exact X.euler⟩

variable (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
include hcol

theorem bitc_ne (x : G.Dart) : bitc col x.fst = 1 ↔ ¬ bitc col x.snd = 1 := by
  have h := hcol _ _ x.adj
  unfold bitc
  generalize col x.fst = a at h
  generalize col x.snd = b at h
  revert a b; decide

omit hcol in
theorem bitc_le (a : V) : bitc col a ≤ 1 := by unfold bitc; split_ifs <;> omega

/-- **The input is a plane bipartite graph.** -/
theorem bkIn_pmIn : BKMNW.PmP.PmIn (X.bkIn col) := by
  have I := X.bkIso col
  have hD : ∀ i < nd (X.bkIn col), ∃ x : G.Dart, (dNum x : ℕ) = i := fun i hi =>
    ⟨dNum.symm ⟨i, by rwa [nd_bkIn] at hi⟩, by simp⟩
  have hA : ∀ v < nv (X.bkIn col), ∃ a : V, Code.anum G a = v := fun v hv =>
    ⟨(X.vNum col).symm ⟨v, by rwa [nv_bkIn] at hv⟩, by rw [← vNum_val, Equiv.apply_symm_apply]⟩
  refine ⟨X.bkIn_wf col, I.isPlane (CombMap.ofRotation_isPlane X.bkRot_isPlane),
    rotT_of_map _ (I.rotTrans (MSSP.ofRotation_rotTrans _)),
    faceT_of_map _ (I.faceTrans (BKMNW.ofRotation_faceTrans _)), fun v hv => ?_, fun i hi => ?_,
    fun i hi => ?_, fun v hv => ?_, length_bkIn⟩
  · obtain ⟨a, rfl⟩ := hA v hv
    rw [bp_bkIn, bn_bkIn]
    have := bitc_le col a
    omega
  · obtain ⟨x, rfl⟩ := hD i hi
    unfold BKMNW.PmP.hdW
    rw [tl_bkIn, rv_bkIn, tl_bkIn, bp_bkIn, bp_bkIn]
    exact bitc_ne col hcol x
  · obtain ⟨x, rfl⟩ := hD i hi
    rw [cp_bkIn, tl_bkIn, bp_bkIn]
  · obtain ⟨a, rfl⟩ := hA v hv
    obtain ⟨x, rfl⟩ := X.exists_dart a
    exact ⟨dNum x, by rw [nd_bkIn]; exact (dNum x).2, tl_bkIn x⟩

/-- **The perfect matchings of the input are the Kekulé structures.** -/
theorem bkIn_perfect_iff :
    (∃ Mt, BKMNW.IsPerfect (map (X.bkIn_wf col)) (BKMNW.PmP.wht (X.bkIn col)) Mt) ↔
      ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  have hW : ∀ v, BKMNW.PmP.wht (X.bkIn col) v ↔ (fun a => col a ≠ 0) ((X.bkIso col).τ v) := by
    intro v
    obtain ⟨a, rfl⟩ := (X.bkIso col).τ.symm.surjective v
    simp only [Equiv.apply_symm_apply]
    have e : (((X.bkIso col).τ.symm a : Fin _) : ℕ) = Code.anum G a := rfl
    unfold BKMNW.PmP.wht
    rw [e, bp_bkIn]; unfold bitc; split_ifs with h <;> simp [h]
  rw [(X.bkIso col).exists_isPerfect_iff (W' := fun a => col a ≠ 0) hW]
  exact BKMNW.exists_isPerfect_ofRotation_iff fun a b hab => by
    have := hcol a b hab
    generalize col a = x at this
    generalize col b = y at this
    revert x y; decide

omit hcol in
include X in
theorem nB_eq : nB G = Fintype.card V := by
  rw [← Fintype.card_fin (nB G)]; exact (Fintype.card_congr (X.vNum fun _ => 0)).symm

omit hcol in
theorem bkDW_le (x : G.Dart) (r : ℕ) :
    X.bkDW col x r ≤ Fintype.card G.Dart + Fintype.card V := by
  have hnB : nB G = Fintype.card V := by
    rw [← Fintype.card_fin (nB G)]; exact (Fintype.card_congr (X.vNum col)).symm
  have hF : Fintype.card X.bkRot.Face ≤ Fintype.card G.Dart :=
    Fintype.card_le_of_surjective _ X.bkRot.face_surjective
  unfold bkDW
  split_ifs
  · have := X.anum_lt_nB x.fst; omega
  · have := (dNum (G := G) x.symm).2; omega
  · have := (X.fNum (X.bkRot.face x)).2; omega
  · have := (dNum (G := G) (X.bkRot.faceNext x)).2; omega
  · have := bitc_le col x.fst
    have : 0 < Fintype.card G.Dart := Fintype.card_pos_iff.2 ⟨x⟩
    omega

omit hcol in
/-- The words of the input are at most `D + n`. -/
theorem bkIn_word_le (j : ℕ) : word (X.bkIn col) j ≤ Fintype.card G.Dart + Fintype.card V := by
  have hnB : nB G = Fintype.card V := by
    rw [← Fintype.card_fin (nB G)]; exact (Fintype.card_congr (X.vNum col)).symm
  have hF : Fintype.card X.bkRot.Face ≤ Fintype.card G.Dart :=
    Fintype.card_le_of_surjective _ X.bkRot.face_surjective
  rw [word_bkIn]
  split_ifs with hj
  swap; · omega
  unfold bkW
  split_ifs with h0 h1 h2 h3 h4
  · omega
  · omega
  · omega
  · exact X.bkDW_le col _ _
  · unfold bkVW
    split_ifs
    · have := bitc_le col ((X.vNum col).symm ⟨_, h4⟩); omega
    · omega
  · omega

end Skeleton

end ClarFries
