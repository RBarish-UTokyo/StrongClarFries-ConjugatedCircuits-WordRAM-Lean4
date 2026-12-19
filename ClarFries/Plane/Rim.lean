module

public import ClarFries.Plane.Bridge

/-!
# Rims of defects

* `Skeleton.face_once`: a face of a skeleton passes through each atom at most once. If a face had
  two corners at an atom `v`, a cycle through `v` separating them (it exists because `G` stays
  connected without `v`) would be the coboundary of a height on faces that differs at the two
  corners. This replaces the Jordan curve theorem by exactness, as in the enclosure lemma
  (`ClarFries/Plane/Bridge.lean`).
* `Skeleton.flip_face_isPerfectMatching`: flipping a face whose boundary alternates in a Kekulé
  structure gives a Kekulé structure.
* `Skeleton.not_alternating_defect` (first half of the rim test, Part 4a): under
  `Skeleton.Unenclosed`, no defect rim is alternating in any Kekulé structure. Flipping an
  alternating rim gives a Kekulé structure differing from the first on the whole rim, and no step
  leaves the defect without crossing the rim.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset HexSystem

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem count_cons_ite {α : Type*} [DecidableEq α] (d z : α) (L : List α) :
    (d :: L).count z = L.count z + if z = d then 1 else 0 := by
  rw [List.count_cons]
  by_cases hz : z = d
  · subst hz; simp
  · simp [hz, Ne.symm hz]

/-- The cochain of a walk: how often it traverses a dart, minus how often its reverse. -/
noncomputable def walkCochain {a b : V} (W : G.Walk a b) (z : G.Dart) : ℚ :=
  (W.darts.count z : ℚ) - W.darts.count z.symm

theorem walkCochain_symm {a b : V} (W : G.Walk a b) (z : G.Dart) :
    walkCochain W z.symm = - walkCochain W z := by
  simp [walkCochain]

theorem sum_walkCochain {a b : V} (W : G.Walk a b) (u : V) :
    ∑ z ∈ univ.filter (fun z : G.Dart => z.fst = u), walkCochain W z =
      (if u = a then 1 else 0) - (if u = b then 1 else 0) := by
  classical
  induction W with
  | nil => simp [walkCochain]
  | @cons a a' b h p ih =>
    set d₀ : G.Dart := ⟨(a, a'), h⟩
    have e : ∀ z : G.Dart, walkCochain (SimpleGraph.Walk.cons h p) z =
        walkCochain p z + (if z = d₀ then 1 else 0) - (if z.symm = d₀ then 1 else 0) := by
      intro z
      simp only [walkCochain, SimpleGraph.Walk.darts_cons, count_cons_ite]
      push_cast; ring
    rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_sub_distrib, Finset.sum_add_distrib, ih]
    have h1 : ∑ z ∈ univ.filter (fun z : G.Dart => z.fst = u), (if z = d₀ then (1 : ℚ) else 0) =
        if u = a then 1 else 0 := by
      rw [Finset.sum_ite_eq']
      simp only [mem_filter, mem_univ, true_and]
      by_cases hu : u = a <;> simp [d₀, hu, eq_comm]
    have h2 : ∑ z ∈ univ.filter (fun z : G.Dart => z.fst = u),
        (if z.symm = d₀ then (1 : ℚ) else 0) = if u = a' then 1 else 0 := by
      have : ∀ z : G.Dart, (z.symm = d₀ ↔ z = d₀.symm) := fun z =>
        ⟨fun h => by rw [← h, SimpleGraph.Dart.symm_symm], fun h => by
          rw [h, SimpleGraph.Dart.symm_symm]⟩
      simp only [this]
      rw [Finset.sum_ite_eq']
      simp only [mem_filter, mem_univ, true_and]
      by_cases hu : u = a' <;> simp [d₀, hu, eq_comm]
    rw [h1, h2]; ring

theorem walkCochain_isClosed {G : SimpleGraph V} [DecidableRel G.Adj] (P : HexSystem G)
    {a b : V} (W : G.Walk a b) (hab : a = b) : P.cmap.IsClosed (walkCochain W) := by
  refine ⟨fun z => walkCochain_symm W z, fun d => ?_⟩
  rw [P.cmap_vert, sum_walkCochain, hab]
  ring

namespace Skeleton

variable (X : Skeleton G)

theorem faceOf_rot_eq (d : G.Dart) : faceOf X.rot (X.rot d) = faceOf X.rot d.symm := by
  have := X.toHexSystem.faceOf_rot_symm d.symm
  rwa [SimpleGraph.Dart.symm_symm] at this

/-- **A face passes through each atom at most once.** -/
theorem face_once {x y : G.Dart} (hxy : faceOf X.rot x = faceOf X.rot y) (hfst : x.fst = y.fst) :
    x = y := by
  classical
  by_contra hne
  set v := x.fst
  -- a path from `x.snd` to `y.snd` avoiding `v`
  have hxv : x.snd ≠ v := fun h => G.ne_of_adj x.adj h.symm
  have hyv : y.snd ≠ v := fun h => G.ne_of_adj y.adj (h.trans hfst).symm
  have hconn := (X.twoConnected.2.2 v).preconnected ⟨x.snd, hxv⟩ ⟨y.snd, hyv⟩
  obtain ⟨p⟩ := hconn
  let q : G.Walk x.snd y.snd := p.map (SimpleGraph.Embedding.induce _).toHom
  have hq : ∀ d ∈ q.darts, d.fst ≠ v ∧ d.snd ≠ v := by
    intro d hd
    have hd' : d ∈ (p.map (SimpleGraph.Embedding.induce {w | w ≠ v}).toHom).darts := hd
    rw [SimpleGraph.Walk.darts_map, List.mem_map] at hd'
    clear hd
    have hd := hd'
    obtain ⟨d', -, hd'⟩ := hd
    rw [← hd']
    exact ⟨d'.fst.2, d'.snd.2⟩
  let W : G.Walk x.fst y.fst := SimpleGraph.Walk.cons x.adj (q.append (SimpleGraph.Walk.cons
    y.symm.adj SimpleGraph.Walk.nil))
  have hWd : W.darts = x :: (q.darts ++ [y.symm]) := by
    simp only [W, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_append]
    rfl
  -- the values of the cochain at the darts leaving `v`
  have hval : ∀ z : G.Dart, z.fst = v →
      walkCochain W z = (if z = x then 1 else 0) - (if z = y then 1 else 0) := by
    intro z hz
    have hsing : ∀ w : G.Dart, [y.symm].count w = if w = y.symm then 1 else 0 := by
      intro w; rw [count_cons_ite]; simp
    have c1 : W.darts.count z = if z = x then 1 else 0 := by
      rw [hWd, count_cons_ite, List.count_append, hsing]
      have h0 : q.darts.count z = 0 :=
        List.count_eq_zero.2 fun hm => (hq z hm).1 hz
      have hy' : z ≠ y.symm := fun h => hyv (by rw [← hz, h]; rfl)
      rw [h0]
      by_cases h : z = x
      · simp [h]
        exact fun h' => hy' (h.trans h')
      · simp [h, hy']
    have c2 : W.darts.count z.symm = if z = y then 1 else 0 := by
      rw [hWd, count_cons_ite, List.count_append, hsing]
      have h0 : q.darts.count z.symm = 0 :=
        List.count_eq_zero.2 fun hm => (hq _ hm).2 (by rw [← hz]; rfl)
      have hx' : z.symm ≠ x := fun h => hxv (by rw [← h]; exact hz)
      have e : (z.symm = y.symm) ↔ (z = y) :=
        ⟨fun h => by simpa using congrArg SimpleGraph.Dart.symm h, fun h => by rw [h]⟩
      rw [h0]
      simp only [hx', e, ite_false, zero_add, add_zero]
    simp only [walkCochain, c1, c2]
    split_ifs <;> simp
  -- its height
  obtain ⟨h, hh⟩ := X.exact (walkCochain_isClosed X.toHexSystem W hfst)
  let H : G.Dart → ℚ := fun z => h ⟨X.cmap.face z, X.cmap.face_mem z⟩
  have hH : ∀ z, walkCochain W z = H z - H z.symm := fun z => (congrFun hh z).symm
  have hHface : ∀ z z', faceOf X.rot z = faceOf X.rot z' → H z = H z' := by
    intro z z' e
    simp only [H, X.toHexSystem.cmap_face, e]
  have hrot : ∀ z, z.fst = v → H (X.rot z) = H z - walkCochain W z := by
    intro z _
    rw [hHface _ _ (X.faceOf_rot_eq z), hH z]; ring
  -- turning from `x` to `y` around `v` crosses the cycle once
  have hsc : X.rot.SameCycle x y := X.toHexSystem.rot_sameCycle x y hfst
  have hex : ∃ j : ℕ, 0 < j ∧ (X.rot ^ j) x = y := by
    obtain ⟨i, hi⟩ := hsc.exists_nat_pow_eq
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0, pow_zero, Equiv.Perm.one_apply] at hi
      exact absurd hi hne
    · exact ⟨i, hpos, hi⟩
  set j := Nat.find hex
  have hj : 0 < j ∧ (X.rot ^ j) x = y := Nat.find_spec hex
  have hjmin : ∀ k, 0 < k → k < j → (X.rot ^ k) x ≠ y := fun k hk hkj e =>
    Nat.find_min hex hkj ⟨hk, e⟩
  have hkx : ∀ k, 0 < k → k < j → (X.rot ^ k) x ≠ x := by
    intro k hk hkj e
    have : (X.rot ^ (j - k)) x = y := by
      have := hj.2
      rw [show j = (j - k) + k by omega, pow_add, Equiv.Perm.mul_apply, e] at this
      exact this
    exact hjmin (j - k) (by omega) (by omega) this
  have hfstk : ∀ k, ((X.rot ^ k) x).fst = v := fun k => X.toHexSystem.rot_pow_fst x k
  have hstep : ∀ k, 0 < k → k ≤ j → H ((X.rot ^ k) x) = H x - 1 := by
    intro k hk hkj
    induction k with
    | zero => omega
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hrot _ (hfstk k), hval _ (hfstk k)]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp [hne]
      · rw [ih hk0 (by omega)]
        simp only [hkx k hk0 (by omega), hjmin k hk0 (by omega), ite_false]
        ring
  have := hstep j hj.1 le_rfl
  rw [hj.2, hHface y x hxy.symm] at this
  linarith

theorem next_mem_faceOf (d : G.Dart) : X.next d ∈ faceOf X.rot d := by
  simp only [faceOf, mem_filter, mem_univ, true_and]
  exact ⟨1, by simp [X.toHexSystem.next_eq, faceNext, dartReverse]⟩

theorem mem_faceOf_iff_of_mem {F : Finset G.Dart} (hF : F ∈ faces X.rot) {d e : G.Dart}
    (hd : d ∈ F) : e ∈ F ↔ e ∈ faceOf X.rot d := by
  rw [X.faceOf_eq_of_mem_faces hF hd]

theorem next_mem_face {F : Finset G.Dart} (hF : F ∈ faces X.rot) {d : G.Dart} (hd : d ∈ F) :
    X.next d ∈ F := by
  rw [X.mem_faceOf_iff_of_mem hF hd]; exact X.next_mem_faceOf d

theorem prev_mem_face {F : Finset G.Dart} (hF : F ∈ faces X.rot) {d : G.Dart} (hd : d ∈ F) :
    X.prev d ∈ F := by
  rw [X.mem_faceOf_iff_of_mem hF hd]
  have h := X.next_mem_faceOf (X.prev d)
  rw [X.next_prev] at h
  have e := X.faceOf_eq_of_mem_faces (faceOf_mem_faces X.rot (X.prev d)) h
  rw [e]; simp [faceOf, Equiv.Perm.SameCycle.refl]

/-- **Flipping an alternating face gives a Kekulé structure.** -/
theorem flip_face_isPerfectMatching {M : G.Subgraph} (hM : M.IsPerfectMatching)
    {D : Finset G.Dart} (hD : D ∈ faces X.rot) (ha : X.IsAlternating M D) :
    (flip M {D}).IsPerfectMatching := by
  classical
  have hMu := SimpleGraph.Subgraph.isPerfectMatching_iff.1 hM
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro v
  have hfl : ∀ w, (flip M {D}).Adj v w ↔ G.Adj v w ∧ (M.Adj v w ↔ ¬ OnBoundary {D} v w) :=
    fun w => Iff.rfl
  by_cases hv : ∃ d ∈ D, d.fst = v
  · obtain ⟨d, hd, hdv⟩ := hv
    set p := X.prev d
    have hp : p ∈ D := X.prev_mem_face hD hd
    have hpn : X.next p = d := X.next_prev d
    have hpv : p.snd = v := by rw [X.prev_snd, hdv]
    -- the boundary bonds at `v`
    have hb : ∀ w, OnBoundary {D} v w ↔ w = d.snd ∨ w = p.fst := by
      intro w
      constructor
      · rintro ⟨H, hH, e, he, h⟩
        rw [mem_singleton] at hH; subst hH
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          have : e = d := X.face_once (by
            rw [X.faceOf_eq_of_mem_faces hD he, X.faceOf_eq_of_mem_faces hD hd]) (h1.trans hdv.symm)
          rw [← h2, this]
        · right
          have hn : X.next e = d := X.face_once (by
            rw [X.faceOf_eq_of_mem_faces hD (X.next_mem_face hD he),
              X.faceOf_eq_of_mem_faces hD hd]) (by rw [X.toHexSystem.next_fst, h2, hdv])
          have : e = p := by rw [← X.prev_next e, hn]
          rw [← h1, this]
      · rintro (rfl | rfl)
        · exact ⟨D, mem_singleton_self D, d, hd, Or.inl ⟨hdv, rfl⟩⟩
        · exact ⟨D, mem_singleton_self D, p, hp, Or.inr ⟨rfl, hpv⟩⟩
    have halt := ha p hp
    rw [hpn] at halt
    have hpadj : M.Adj p.fst p.snd ↔ M.Adj v p.fst := by rw [hpv]; exact M.adj_comm _ _
    rw [hpadj, hdv] at halt
    by_cases hdm : M.Adj v d.snd
    · refine ⟨p.fst, ?_, fun w hw => ?_⟩
      · beta_reduce; rw [hfl, hb]
        refine ⟨by rw [← hpv]; exact p.adj.symm, ?_⟩
        have : ¬ M.Adj v p.fst := fun h => (halt.1 h) hdm
        tauto
      · beta_reduce at hw; rw [hfl, hb] at hw
        obtain ⟨hG, hw⟩ := hw
        by_contra hne
        by_cases hwd : w = d.snd
        · subst hwd; tauto
        · have hMw : ¬ M.Adj v w := fun h => hwd ((hMu v).unique h hdm)
          tauto
    · have hpm : M.Adj v p.fst := by tauto
      refine ⟨d.snd, ?_, fun w hw => ?_⟩
      · beta_reduce; rw [hfl, hb]
        refine ⟨by rw [← hdv]; exact d.adj, ?_⟩
        tauto
      · beta_reduce at hw; rw [hfl, hb] at hw
        obtain ⟨hG, hw⟩ := hw
        by_contra hne
        by_cases hwp : w = p.fst
        · subst hwp; tauto
        · have hMw : ¬ M.Adj v w := fun h => hwp ((hMu v).unique h hpm)
          tauto
  · push Not at hv
    have hnb : ∀ w, ¬ OnBoundary {D} v w := by
      rintro w ⟨H, hH, e, he, h⟩
      rw [mem_singleton] at hH; subst hH
      rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hv e he h1
      · exact hv _ (X.next_mem_face hD he) (by rw [X.toHexSystem.next_fst, h2])
    obtain ⟨w, hw, hu⟩ := hMu v
    refine ⟨w, ?_, fun w' hw' => ?_⟩
    · beta_reduce; rw [hfl]; exact ⟨M.adj_sub hw, by simp [hnb, hw]⟩
    · beta_reduce at hw'; rw [hfl] at hw'
      exact hu w' (by simpa [hnb] using hw'.2)

/-- **Rim test, first half** (Part 4a): under `Skeleton.Unenclosed`, the rim of a defect is
alternating in no Kekulé structure. -/
theorem not_alternating_defect (hU : X.Unenclosed) {M : G.Subgraph} (hM : M.IsPerfectMatching)
    {D : Finset G.Dart} (hD : D ∈ X.defects) : ¬ X.IsAlternating M D := by
  intro ha
  have hDf : D ∈ faces X.rot := mem_of_mem_erase (X.defects_subset hD)
  have hM' := X.flip_face_isPerfectMatching hM hDf ha
  obtain ⟨d, hd⟩ := X.face_nonempty hD
  obtain ⟨e, he, hde⟩ := hU M (flip M {D}) hM hM' D hD d hd
  have hinv : ∀ z, Relation.ReflTransGen (X.Step M (flip M {D})) d z → z ∈ D := by
    intro z hz
    induction hz with
    | refl => exact hd
    | @tail b c _ hst ih =>
      rcases hst with h | ⟨h, hiff⟩
      · rw [h]; exact X.next_mem_face hDf ih
      · exfalso
        have hb : OnBoundary {D} b.fst b.snd := ⟨D, mem_singleton_self D, b, ih, Or.inl ⟨rfl, rfl⟩⟩
        have : (flip M {D}).Adj b.fst b.snd ↔
            (G.Adj b.fst b.snd ∧ (M.Adj b.fst b.snd ↔ ¬ OnBoundary {D} b.fst b.snd)) := Iff.rfl
        rw [this] at hiff
        have := b.adj
        tauto
  have heD := hinv e hde
  have h1 := X.faceOf_eq_of_mem_faces hDf heD
  have h2 := X.faceOf_eq_of_mem_faces X.outer_mem he
  have := X.defects_subset hD
  rw [← h1, h2] at this
  simp at this

end Skeleton

end ClarFries
