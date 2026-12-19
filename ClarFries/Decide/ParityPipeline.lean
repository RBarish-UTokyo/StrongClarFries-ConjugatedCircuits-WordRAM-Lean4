module

public import ClarFries.Decide.ParityMachine
public import NestedDissection.DetModChain

/-!
# The Pfaffian parity test on the machine: the pipeline

The parity test of a skeleton `X` modulo a prime `p` is a pipeline of five verified
machine programs, each reading the output of the previous one:

1. `Kasteleyn.Orient.orient` on the encoding of `X` prints a Kasteleyn orientation (one bit per
   dart slot), in `O(n)` steps;
2. for each defect `D`, `Kasteleyn.Orient.ray` on the encoding followed by `D` prints the slot
   counts of a ray of `D`, in `O(n)` steps;
3. `NestedDissection.DetMod.signs` reads the edges (one dart `u → v` with `u < v` per edge), the
   orientation bits and the ray counts (or zeros, for `z = 1`) and prints the signed entries of
   `K_D(z)`, in `O(n)` steps;
4. `NestedDissection.DetMod.build` prints the matrix modulo `p`, in `O(n²)` steps;
5. `NestedDissection.DetMod.detMod` prints `det K_D(z) mod p`, in `O(n³ + n log p)` steps.

The input of step 3 is `sigIn`: a header, the edge list, then the outputs of steps 1 and 2.

## Main results

* `ClarFries.Skeleton.listed_kmatK`: the entries printed in step 3 are those of
  `K_D(z)`.
* `ClarFries.Skeleton.parity_pipeline`: **the parity test on the machine**.
-/

@[expose] public section

namespace ClarFries

open Finset Equiv Kasteleyn WordRAM WordRAM.Machine WordRAM.Machine.Stmt
open Kasteleyn.Orient (pos rotEnc rotW ofFun getD_ofFun getD_ofFun_ge pos_lt pos_injective)
open NestedDissection.DetMod (dim prm bm sS su sv si sj sa sb ss sgn Simple Listed SEnc SFull)

universe u

variable {V : Type u} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The edges -/

variable (G) in
/-- The edges, each as its dart from the smaller to the larger vertex. -/
noncomputable def edList : List G.Dart := (univ.filter fun x : G.Dart => x.fst < x.snd).toList

theorem mem_edList {x : G.Dart} : x ∈ edList G ↔ x.fst < x.snd := by simp [edList]

theorem nodup_edList : (edList G).Nodup := Finset.nodup_toList _

theorem edList_lt {k : ℕ} (hk : k < (edList G).length) : (edList G)[k].fst < (edList G)[k].snd :=
  mem_edList.1 (List.getElem_mem hk)

theorem edList_length_le : (edList G).length ≤ Fintype.card G.Dart := by
  rw [edList, Finset.length_toList]; exact (card_le_card (subset_univ _)).trans_eq card_univ

namespace Skeleton

variable (X : Skeleton G) (eF : X.toRot.Face ≃ Fin (Fintype.card X.toRot.Face))
  (eD : G.Dart ≃ Fin (Fintype.card G.Dart)) (eV : V ≃ Fin (Fintype.card V))

/-- Word `r` of the entry of edge `k`: its vertices and the slots of its two darts. -/
noncomputable def entryW (k r : ℕ) : ℕ :=
  if hk : k < (edList G).length then
    (if r = 0 then eV (edList G)[k].fst else if r = 1 then eV (edList G)[k].snd
      else if r = 2 then pos X.toRot eF eD (edList G)[k]
      else pos X.toRot eF eD (edList G)[k].symm)
  else 0

/-- Word `j` of the input of `signs`. -/
noncomputable def sigW (p : ℕ) (a b : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j = 0 then Fintype.card V else if j = 1 then p else if j = 2 then (edList G).length
  else if j = 3 then Fintype.card G.Dart
  else if j < 4 + 4 * (edList G).length then X.entryW eF eD eV ((j - 4) / 4) ((j - 4) % 4)
  else if j < 4 + 4 * (edList G).length + Fintype.card G.Dart then
    a (j - 4 - 4 * (edList G).length)
  else b (j - 4 - 4 * (edList G).length - Fintype.card G.Dart)

/-- **The input of `signs`**: `[n, p, m, S]`, the `m` edge entries, the bits `a` (the output of
`orient`) and the counts `b` (the output of `ray`, or zeros), one per slot. -/
noncomputable def sigIn (p : ℕ) (a b : ℕ → ℕ) : List ℕ :=
  ofFun (4 + 4 * (edList G).length + 2 * Fintype.card G.Dart) (X.sigW eF eD eV p a b)

variable {X eF eD eV} {p : ℕ} {a b : ℕ → ℕ}

theorem getD_sigIn_entry {k r : ℕ} (hk : k < (edList G).length) (hr : r < 4) :
    (X.sigIn eF eD eV p a b).getD (4 + 4 * k + r) 0 = X.entryW eF eD eV k r := by
  rw [sigIn, getD_ofFun (by omega)]
  unfold sigW
  split_ifs <;> first | omega | (congr 1 <;> omega)

theorem dim_sigIn : dim (X.sigIn eF eD eV p a b) = Fintype.card V := by
  rw [dim, sigIn, getD_ofFun (by omega)]; simp [sigW]

theorem prm_sigIn : prm (X.sigIn eF eD eV p a b) = p := by
  rw [prm, sigIn, getD_ofFun (by omega)]; simp [sigW]

theorem bm_sigIn : bm (X.sigIn eF eD eV p a b) = (edList G).length := by
  rw [bm, sigIn, getD_ofFun (by omega)]; simp [sigW]

theorem sS_sigIn : sS (X.sigIn eF eD eV p a b) = Fintype.card G.Dart := by
  rw [sS, sigIn, getD_ofFun (by omega)]; simp [sigW]

theorem su_sigIn {k : ℕ} (hk : k < (edList G).length) :
    su (X.sigIn eF eD eV p a b) k = eV (edList G)[k].fst := by
  rw [su, show 4 + 4 * k = 4 + 4 * k + 0 from rfl, getD_sigIn_entry hk (by omega)]
  simp [entryW, hk]

theorem sv_sigIn {k : ℕ} (hk : k < (edList G).length) :
    sv (X.sigIn eF eD eV p a b) k = eV (edList G)[k].snd := by
  rw [sv, show 5 + 4 * k = 4 + 4 * k + 1 by omega, getD_sigIn_entry hk (by omega)]
  simp [entryW, hk]

theorem si_sigIn {k : ℕ} (hk : k < (edList G).length) :
    si (X.sigIn eF eD eV p a b) k = pos X.toRot eF eD (edList G)[k] := by
  rw [si, show 6 + 4 * k = 4 + 4 * k + 2 by omega, getD_sigIn_entry hk (by omega)]
  simp [entryW, hk]

theorem sj_sigIn {k : ℕ} (hk : k < (edList G).length) :
    sj (X.sigIn eF eD eV p a b) k = pos X.toRot eF eD (edList G)[k].symm := by
  rw [sj, show 7 + 4 * k = 4 + 4 * k + 3 by omega, getD_sigIn_entry hk (by omega)]
  simp [entryW, hk]

theorem sa_sigIn {t : ℕ} (ht : t < Fintype.card G.Dart) : sa (X.sigIn eF eD eV p a b) t = a t := by
  rw [sa, bm_sigIn, sigIn, getD_ofFun (by omega)]
  unfold sigW
  split_ifs <;> first | omega | (congr 1; omega)

theorem sb_sigIn {t : ℕ} (ht : t < Fintype.card G.Dart) : sb (X.sigIn eF eD eV p a b) t = b t := by
  rw [sb, bm_sigIn, sS_sigIn, sigIn, getD_ofFun (by omega)]
  unfold sigW
  split_ifs <;> first | omega | (congr 1; omega)

/-- The common word bound of the pipeline. -/
noncomputable def pipeW (X : Skeleton G) (p : ℕ) : ℕ :=
  rotW X.toRot + Fintype.card V * Fintype.card V + p * p + p + 4 * (edList G).length +
    2 * Fintype.card G.Dart + 8

theorem sFull_sigIn (hp : p.Prime) (ha : ∀ t < Fintype.card G.Dart, a t ≤ 1)
    (hb : ∀ t < Fintype.card G.Dart, b t ≤ Fintype.card X.toRot.Face) :
    SFull (X.sigIn eF eD eV p a b) (X.pipeW p) := by
  have hm := edList_length_le (G := G)
  have hV : Fintype.card V ≤ Fintype.card V * Fintype.card V :=
    Nat.le_mul_self _
  have hp1 : p ≤ p * p + p := Nat.le_add_left _ _
  unfold pipeW rotW
  refine ⟨⟨fun j => ?_, fun k hk => ?_, ?_⟩, ?_, fun k hk => ?_, ?_, ?_⟩
  · rcases Nat.lt_or_ge j (4 + 4 * (edList G).length + 2 * Fintype.card G.Dart) with hj | hj
    · rw [sigIn, getD_ofFun hj]
      unfold sigW
      split_ifs with h0 h1 h2 h3 h4 h5
      · omega
      · omega
      · omega
      · omega
      · unfold entryW
        split_ifs
        all_goals first
          | (have := (eV (edList G)[(j - 4) / 4].fst).2; omega)
          | (have := (eV (edList G)[(j - 4) / 4].snd).2; omega)
          | (have := pos_lt (M := X.toRot) (eF := eF) (eD := eD) (edList G)[(j - 4) / 4]; omega)
          | (have := pos_lt (M := X.toRot) (eF := eF) (eD := eD) (edList G)[(j - 4) / 4].symm;
              omega)
          | omega
      · have := ha (j - 4 - 4 * (edList G).length) (by omega); omega
      · have := hb (j - 4 - 4 * (edList G).length - Fintype.card G.Dart) (by omega); omega
    · rw [sigIn, getD_ofFun_ge hj]; exact Nat.zero_le _
  · rw [bm_sigIn] at hk
    rw [si_sigIn hk, sj_sigIn hk, sS_sigIn]
    exact ⟨pos_lt _, pos_lt _⟩
  · rw [bm_sigIn, sS_sigIn]; omega
  · rw [prm_sigIn]; exact hp
  · rw [bm_sigIn] at hk
    rw [su_sigIn hk, sv_sigIn hk, dim_sigIn]; exact ⟨(eV _).2, (eV _).2⟩
  · rw [dim_sigIn]; omega
  · rw [prm_sigIn]; omega

theorem simple_sigIn :
    Simple (bm (X.sigIn eF eD eV p a b)) (su (X.sigIn eF eD eV p a b))
      (sv (X.sigIn eF eD eV p a b)) := by
  rw [bm_sigIn]
  refine ⟨fun k hk => ?_, fun k hk k' hk' hne => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [su_sigIn hk, sv_sigIn hk]
    exact fun e => (edList G)[k].adj.ne (eV.injective (Fin.ext e))
  · rw [su_sigIn hk, sv_sigIn hk, su_sigIn hk', sv_sigIn hk'] at h
    have h1 := eV.injective (Fin.ext h.1)
    have h2 := eV.injective (Fin.ext h.2)
    have : (edList G)[k] = (edList G)[k'] := SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
    exact hne ((nodup_edList.getElem_inj_iff).1 this)
  · rw [su_sigIn hk, sv_sigIn hk, su_sigIn hk', sv_sigIn hk'] at h
    have h1 := eV.injective (Fin.ext h.1)
    have h2 := eV.injective (Fin.ext h.2)
    have := edList_lt hk; have := edList_lt hk'
    rw [h1, h2] at *
    exact lt_asymm ‹(edList G)[k'].fst < (edList G)[k'].snd› ‹_›

/-! ### The matrix -/

/-- An integer matrix on the vertices, modulo `q`, on `Fin n` through `e`. -/
noncomputable def modMat {n : ℕ} (q : ℕ) (e : Fin n ≃ V) (K : Matrix V V ℤ) :
    Matrix (Fin n) (Fin n) (ZMod q) :=
  (K.map (Int.castRingHom (ZMod q))).submatrix e e

theorem det_modMat {n : ℕ} (q : ℕ) (e : Fin n ≃ V) (K : Matrix V V ℤ) :
    (modMat q e K).det = (K.det : ZMod q) := by
  rw [modMat, Matrix.det_submatrix_equiv_self]
  exact (RingHom.map_det (Int.castRingHom (ZMod q)) K).symm

theorem cast_neg_one_pow (q N : ℕ) : (((-1 : ℤ) ^ N : ℤ) : ZMod q) = sgn q (N % 2) := by
  rcases Nat.even_or_odd N with h | h
  · rw [h.neg_one_pow, Nat.even_iff.1 h]; simp
  · rw [h.neg_one_pow, Nat.odd_iff.1 h]; simp

theorem sgn_succ (q N : ℕ) : sgn q ((N + 1) % 2) = - sgn q (N % 2) := by
  rcases Nat.mod_two_eq_zero_or_one N with h | h
  · rw [h, show (N + 1) % 2 = 1 by omega]; simp
  · rw [h, show (N + 1) % 2 = 0 by omega]; simp

/-- The numbering of the vertices used by the machine matrix. -/
noncomputable def vertEquiv (hdim : dim (X.sigIn eF eD eV p a b) = Fintype.card V) :
    Fin (dim (X.sigIn eF eD eV p a b)) ≃ V :=
  (finCongr hdim).trans eV.symm

theorem eV_vertEquiv (hdim : dim (X.sigIn eF eD eV p a b) = Fintype.card V)
    (i : Fin (dim (X.sigIn eF eD eV p a b))) : ((eV (vertEquiv hdim i) : ℕ)) = i := by
  simp [vertEquiv]

/-- **The entries printed by `signs` are those of `K(z)`**, for `z = ±1`, when the bits `a`
give the orientation `o` and the counts `b` are the darts of `L` (`z = -1`) or zero (`z = 1`). -/
theorem listed_kmatK (o : G.Dart → Bool) (ho : IsOrientation o) (L : List G.Dart) {z : ℤ}
    (hz : z = 1 ∨ z = -1)
    (ha : ∀ x : G.Dart, a (pos X.toRot eF eD x) ≤ 1 ∧ o x = decide (a (pos X.toRot eF eD x) = 1))
    (hb : ∀ x : G.Dart, b (pos X.toRot eF eD x) = if z = -1 then L.count x else 0)
    (hdim : dim (X.sigIn eF eD eV p a b) = Fintype.card V) :
    Listed (bm (X.sigIn eF eD eV p a b)) (su (X.sigIn eF eD eV p a b))
      (sv (X.sigIn eF eD eV p a b)) (ss (X.sigIn eF eD eV p a b))
      (modMat (prm (X.sigIn eF eD eV p a b)) (vertEquiv hdim) (kmatK o L z)) := by
  generalize prm (X.sigIn eF eD eV p a b) = q
  have hS := fun x => pos_lt (M := X.toRot) (eF := eF) (eD := eD) x
  -- the exponent of an entry and the sign printed for it
  have key : ∀ x : G.Dart, (((if o x then 0 else 1) +
      (if z = -1 then edgeCrossings L s(x.fst, x.snd) else 0)) % 2 : ℕ) =
      (a (pos X.toRot eF eD x) + 1 + b (pos X.toRot eF eD x) +
        b (pos X.toRot eF eD x.symm)) % 2 := by
    intro x
    obtain ⟨ha1, ho1⟩ := ha x
    have hc : b (pos X.toRot eF eD x) + b (pos X.toRot eF eD x.symm) =
        if z = -1 then edgeCrossings L s(x.fst, x.snd) else 0 := by
      rw [hb, hb]; split_ifs
      · rw [edgeCrossings_eq]
      · rfl
    rw [Nat.add_assoc _ (b _), hc, ho1]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha1 with e | e <;> rw [e] <;> simp <;> omega
  have hE : ∀ (i : Fin (dim (X.sigIn eF eD eV p a b))) (y : V), (i : ℕ) = eV y →
      vertEquiv hdim i = y := fun i y h => by
    apply eV.injective; apply Fin.ext; rw [eV_vertEquiv, h]
  rw [bm_sigIn]
  refine ⟨fun k hk i j hi hj => ?_, fun k hk i j hi hj => ?_, fun i j hz' => ?_⟩
  · rw [su_sigIn hk] at hi; rw [sv_sigIn hk] at hj
    simp only [modMat, Matrix.submatrix_apply, Matrix.map_apply, hE i _ hi, hE j _ hj,
      eq_intCast]
    rw [kmatK_dart o L hz, cast_neg_one_pow, key, ss, si_sigIn hk, sj_sigIn hk, sa_sigIn (hS _),
      sb_sigIn (hS _), sb_sigIn (hS _)]
  · rw [sv_sigIn hk] at hi; rw [su_sigIn hk] at hj
    simp only [modMat, Matrix.submatrix_apply, Matrix.map_apply, hE i _ hi, hE j _ hj,
      eq_intCast]
    have h1 := kmatK_dart o L hz (edList G)[k].symm
    simp only [SimpleGraph.Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap] at h1
    change kmatK o L z (edList G)[k].snd (edList G)[k].fst = _ at h1
    rw [h1, cast_neg_one_pow, ho, Sym2.eq_swap, ss, si_sigIn hk, sj_sigIn hk, sa_sigIn (hS _),
      sb_sigIn (hS _), sb_sigIn (hS _), ← key, ← sgn_succ]
    congr 1
    cases o (edList G)[k] <;> simp <;> omega
  · simp only [modMat, Matrix.submatrix_apply, Matrix.map_apply, eq_intCast]
    generalize hu : vertEquiv hdim i = u at *
    generalize hv : vertEquiv hdim j = v at *
    have hiu : (i : ℕ) = eV u := by rw [← hu, eV_vertEquiv]
    have hjv : (j : ℕ) = eV v := by rw [← hv, eV_vertEquiv]
    by_cases hadj : G.Adj u v
    · exfalso
      rcases lt_trichotomy u v with h | h | h
      · have hm : (⟨(u, v), hadj⟩ : G.Dart) ∈ edList G := mem_edList.2 h
        obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hm
        refine (hz' k hk).1 ⟨?_, ?_⟩
        · rw [su_sigIn hk, hkx, hiu]
        · rw [sv_sigIn hk, hkx, hjv]
      · exact hadj.ne h
      · have hm : (⟨(v, u), hadj.symm⟩ : G.Dart) ∈ edList G := mem_edList.2 h
        obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hm
        refine (hz' k hk).2 ⟨?_, ?_⟩
        · rw [sv_sigIn hk, hkx, hiu]
        · rw [su_sigIn hk, hkx, hjv]
    · unfold kmatK signedAdj; simp [hadj]

/-! ### The pipeline -/

variable (X eF eD) in
/-- The orientation read from the bits printed by `orient`. -/
def oDec (o : ℕ → ℕ) (x : G.Dart) : Bool := decide (o (pos X.toRot eF eD x) = 1)

variable (X eF eD) in
/-- The counts fed to `signs`: those printed by `ray` for `z = -1`, zeros for `z = 1`. -/
def cnt (z : ℤ) (L : List G.Dart) (t : ℕ) : ℕ :=
  if z = -1 then (L.map (pos X.toRot eF eD)).count t else 0

theorem val_cast_congr {q p : ℕ} (h : q = p) (x : ℤ) :
    ((x : ZMod q)).val = ((x : ZMod p)).val := by subst h; rfl

/-- **The parity test on the machine.** For a skeleton `X` there are bits `o` and rays
`P` such that:

* `orient` on the encoding of `X` prints `o` within `36 F + 39 S + 27` steps, and `o` gives a
  Kasteleyn orientation;
* for each defect `D`, `ray` on the encoding followed by `D` prints the slot counts of `P D`, a
  dual path from `D` to the outer face, within `26 F + 37 S + 34` steps;
* for each prime `p`, defect `D` and `z = ±1`, `signs` on `sigIn` (the edges, `o`, and the
  counts of `P D` or zeros), then `build` on its output, then `detMod` on that output, print
  `det K_D(z) mod p`.

All runs have their words bounded by `rotW` (the first two) or `pipeW p` (the last three). -/
theorem parity_pipeline :
    ∃ (o : ℕ → ℕ) (P : Finset G.Dart → List G.Dart),
      RunsWithin (compile Orient.orient 0 ++ [Instr.halt])
        (Orient.inp (rotEnc X.toRot eF eD X.outerFace)) (rotW X.toRot)
        (36 * Fintype.card X.toRot.Face + 39 * Fintype.card G.Dart + 27)
        ((List.range (Fintype.card G.Dart)).map o) ∧
      (∀ t < Fintype.card G.Dart, o t ≤ 1) ∧
      X.toRot.IsKasteleyn (oDec X eF eD o) X.outerFace ∧
      (∀ D (hD : D ∈ X.defects), X.DualPath D (P D) X.outer ∧
        RunsWithin (compile Orient.ray 0 ++ [Instr.halt])
          (Orient.inp (rotEnc X.toRot eF eD X.outerFace ++ [(eF (X.defectFace hD) : ℕ)]))
          (rotW X.toRot) (26 * Fintype.card X.toRot.Face + 37 * Fintype.card G.Dart + 34)
          ((List.range (Fintype.card G.Dart)).map (cnt X eF eD (-1) (P D)))) ∧
      ∀ p : ℕ, p.Prime → ∀ D ∈ X.defects, ∀ z : ℤ, (z = 1 ∨ z = -1) →
        RunsWithin (compile NestedDissection.DetMod.signs 0 ++ [Instr.halt])
          (NestedDissection.DetMod.inp (X.sigIn eF eD eV p o (cnt X eF eD z (P D))))
          (X.pipeW p) (28 * (edList G).length + 18)
          (NestedDissection.DetMod.sout (X.sigIn eF eD eV p o (cnt X eF eD z (P D)))) ∧
        RunsWithin (compile NestedDissection.DetMod.build 0 ++ [Instr.halt])
          (NestedDissection.DetMod.inp
            (NestedDissection.DetMod.sout (X.sigIn eF eD eV p o (cnt X eF eD z (P D)))))
          (X.pipeW p) (9 * (Fintype.card V * Fintype.card V) + 22 * (edList G).length + 21)
          (NestedDissection.DetMod.bout
            (NestedDissection.DetMod.sout (X.sigIn eF eD eV p o (cnt X eF eD z (P D))))) ∧
        RunsWithin (compile NestedDissection.DetMod.detMod 0 ++ [Instr.halt])
          (NestedDissection.DetMod.inp (NestedDissection.DetMod.bout
            (NestedDissection.DetMod.sout (X.sigIn eF eD eV p o (cnt X eF eD z (P D))))))
          (X.pipeW p)
          (NestedDissection.DetMod.detCost (X.sigIn eF eD eV p o (cnt X eF eD z (P D))) + 1)
          [((kmatK (oDec X eF eD o) (P D) z).det : ZMod p).val] := by
  have hG := X.twoConnected.2.1
  have he := Orient.oEnc_rotEnc (eF := eF) (eD := eD) hG X.outerFace
  have hnd : Orient.nd (rotEnc X.toRot eF eD X.outerFace) = Fintype.card G.Dart :=
    Orient.nd_enc
  have hnf : Orient.nf (rotEnc X.toRot eF eD X.outerFace) = Fintype.card X.toRot.Face :=
    Orient.nf_enc
  obtain ⟨o, hO, hR⟩ := Orient.orient_runsWithin he
  rw [hnf, hnd] at hR
  have hK := Orient.isKasteleyn_of_isOrient hO
  have hbit : ∀ t < Fintype.card G.Dart, o t ≤ 1 := fun t ht => hO.1 t (by rw [hnd]; exact ht)
  classical
  let P : Finset G.Dart → List G.Dart := fun D =>
    if hD : D ∈ X.defects then (X.machine_ray eF eD hD).choose else []
  have hP : ∀ D (hD : D ∈ X.defects), X.DualPath D (P D) X.outer ∧
      (P D).length ≤ Fintype.card X.toRot.Face ∧
      RunsWithin (compile Orient.ray 0 ++ [Instr.halt])
        (Orient.inp (rotEnc X.toRot eF eD X.outerFace ++ [(eF (X.defectFace hD) : ℕ)]))
        (rotW X.toRot) (26 * Fintype.card X.toRot.Face + 37 * Fintype.card G.Dart + 34)
        ((List.range (Fintype.card G.Dart)).map (((P D).map (pos X.toRot eF eD)).count ·)) :=
    fun D hD => by
      simp only [P, dif_pos hD]; exact (X.machine_ray eF eD hD).choose_spec
  refine ⟨o, P, hR, hbit, hK, fun D hD => ⟨(hP D hD).1, ?_⟩,
    fun p hp D hD z hz => ?_⟩
  · have e : cnt X eF eD (-1) (P D) = fun t => ((P D).map (pos X.toRot eF eD)).count t := by
      funext t; simp [cnt]
    rw [e]; exact (hP D hD).2.2
  -- the last three stages
  have hb : ∀ t < Fintype.card G.Dart, cnt X eF eD z (P D) t ≤ Fintype.card X.toRot.Face := by
    intro t _
    unfold cnt; split_ifs
    · exact (List.count_le_length).trans (by rw [List.length_map]; exact (hP D hD).2.1)
    · exact Nat.zero_le _
  have hf := sFull_sigIn (X := X) (eF := eF) (eD := eD) (eV := eV) hp hbit hb
  have hdim := dim_sigIn (X := X) (eF := eF) (eD := eD) (eV := eV) (p := p) (a := o)
    (b := cnt X eF eD z (P D))
  have hM := listed_kmatK (X := X) (eF := eF) (eD := eD) (eV := eV) (p := p) (a := o)
    (b := cnt X eF eD z (P D)) (oDec X eF eD o) hK.1 (P D) hz
    (fun x => ⟨hbit _ (pos_lt x), rfl⟩)
    (fun x => by
      unfold cnt
      split_ifs
      · exact List.count_map_of_injective _ _ pos_injective x
      · rfl) hdim
  obtain ⟨h1, h2, h3⟩ := NestedDissection.DetMod.signs_build_detMod hf simple_sigIn hM
  rw [bm_sigIn] at h1 h2
  rw [dim_sigIn] at h2
  rw [det_modMat, val_cast_congr prm_sigIn] at h3
  exact ⟨h1, h2, h3⟩

/-! ### The decision and its cost -/

/-- **The decision.** With a Kasteleyn orientation and rays as printed by the pipeline,
`Unenclosed` holds iff the two determinants agree for every defect; if it holds, the two outputs of
the pipeline agree for every prime and every defect; if it fails, they agree for every defect for
at most `2 |E| + 2` of the primes up to `N`. -/
theorem parity_decision {o : ℕ → ℕ} {P : Finset G.Dart → List G.Dart}
    (hK : X.toRot.IsKasteleyn (oDec X eF eD o) X.outerFace)
    (hP : ∀ D ∈ X.defects, X.DualPath D (P D) X.outer) (N : ℕ) :
    (X.Unenclosed ↔ ∀ D ∈ X.defects,
      (kmatK (oDec X eF eD o) (P D) 1).det = (kmatK (oDec X eF eD o) (P D) (-1)).det) ∧
    (X.Unenclosed → ∀ p : ℕ, p.Prime → ∀ D ∈ X.defects,
      [((kmatK (oDec X eF eD o) (P D) 1).det : ZMod p).val] =
        [((kmatK (oDec X eF eD o) (P D) (-1)).det : ZMod p).val]) ∧
    (¬ X.Unenclosed → ((Nat.primesLE N).filter fun p => ∀ D ∈ X.defects,
      [((kmatK (oDec X eF eD o) (P D) 1).det : ZMod p).val] =
        [((kmatK (oDec X eF eD o) (P D) (-1)).det : ZMod p).val]).card ≤
      2 * G.edgeFinset.card + 2) := by
  have hmc := X.parity_test_mod_K P hP hK N
  refine ⟨X.unenclosed_iff_det_K P hP hK, fun hU p _ D hD => by rw [hmc.1 hU p D hD],
    fun hU => (le_of_eq ?_).trans (hmc.2 hU)⟩
  congr 1
  refine Finset.filter_congr fun p hp => forall₂_congr fun D _ => ?_
  have : NeZero p := ⟨(Nat.prime_of_mem_primesLE hp).ne_zero⟩
  simp only [List.cons.injEq, and_true]
  exact ZMod.val_injective _ |>.eq_iff

theorem card_dart_le (X : Skeleton G) : Fintype.card G.Dart ≤ 3 * Fintype.card V := by
  classical
  rw [SimpleGraph.dart_card_eq_sum_degrees]
  calc ∑ v, G.degree v ≤ ∑ _v : V, 3 :=
        sum_le_sum fun v _ => by rcases X.degree_two_or_three v with h | h <;> omega
    _ = 3 * Fintype.card V := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]

theorem card_face_le (X : Skeleton G) : Fintype.card X.toRot.Face ≤ 3 * Fintype.card V + 2 := by
  have h1 := X.euler
  have h2 := SimpleGraph.dart_card_eq_twice_card_edges (G := G)
  have h3 := X.card_dart_le
  rw [X.card_face]
  omega

/-- **The cost of the parity test modulo `p`.** The orientation, a ray and the two chains
`signs`, `build`, `detMod` per defect, take at most
`(d + 1) (22 n³ + 92 n² + 613 n + 24 n log₂ p + 198)` steps in total, for `n` vertices and `d`
defects: `O(d (n³ + n log p))`. -/
theorem parity_cost (p : ℕ) (b₁ b₂ : Finset G.Dart → ℕ → ℕ) (o : ℕ → ℕ) :
    (36 * Fintype.card X.toRot.Face + 39 * Fintype.card G.Dart + 27) +
      ∑ D ∈ X.defects, ((26 * Fintype.card X.toRot.Face + 37 * Fintype.card G.Dart + 34) +
        ((28 * (edList G).length + 18) +
          (9 * (Fintype.card V * Fintype.card V) + 22 * (edList G).length + 21) +
          (NestedDissection.DetMod.detCost (X.sigIn eF eD eV p o (b₁ D)) + 1)) +
        ((28 * (edList G).length + 18) +
          (9 * (Fintype.card V * Fintype.card V) + 22 * (edList G).length + 21) +
          (NestedDissection.DetMod.detCost (X.sigIn eF eD eV p o (b₂ D)) + 1))) ≤
      (X.defects.card + 1) * (22 * Fintype.card V ^ 3 + 92 * Fintype.card V ^ 2 +
        613 * Fintype.card V + 24 * (Fintype.card V * Nat.log 2 p) + 198) := by
  have hS := X.card_dart_le
  have hF := X.card_face_le
  have hm := edList_length_le (G := G)
  generalize hB : 22 * Fintype.card V ^ 3 + 92 * Fintype.card V ^ 2 + 613 * Fintype.card V +
    24 * (Fintype.card V * Nat.log 2 p) + 198 = B
  have hc : ∀ b : ℕ → ℕ, (28 * (edList G).length + 18) +
      (9 * (Fintype.card V * Fintype.card V) + 22 * (edList G).length + 21) +
      (NestedDissection.DetMod.detCost (X.sigIn eF eD eV p o b) + 1) ≤
      50 * (edList G).length + 11 * Fintype.card V ^ 3 + 46 * Fintype.card V ^ 2 +
        12 * (Fintype.card V * Nat.log 2 p) + 62 * Fintype.card V + 56 := by
    intro b
    have := NestedDissection.DetMod.signs_build_detMod_cost (X.sigIn eF eD eV p o b)
    rw [bm_sigIn, dim_sigIn, prm_sigIn] at this
    rw [show 12 * (Fintype.card V * Nat.log 2 p) = 12 * Fintype.card V * Nat.log 2 p by ring]
    exact this
  have hD : ∀ D ∈ X.defects, ((26 * Fintype.card X.toRot.Face + 37 * Fintype.card G.Dart + 34) +
        ((28 * (edList G).length + 18) +
          (9 * (Fintype.card V * Fintype.card V) + 22 * (edList G).length + 21) +
          (NestedDissection.DetMod.detCost (X.sigIn eF eD eV p o (b₁ D)) + 1)) +
        ((28 * (edList G).length + 18) +
          (9 * (Fintype.card V * Fintype.card V) + 22 * (edList G).length + 21) +
          (NestedDissection.DetMod.detCost (X.sigIn eF eD eV p o (b₂ D)) + 1))) ≤ B := by
    intro D _
    have h1 := hc (b₁ D); have h2 := hc (b₂ D)
    omega
  calc _ ≤ B + ∑ _D ∈ X.defects, B := by
        refine Nat.add_le_add (by omega) (sum_le_sum hD)
    _ = (X.defects.card + 1) * B := by rw [sum_const, smul_eq_mul]; ring

end Skeleton

end ClarFries
