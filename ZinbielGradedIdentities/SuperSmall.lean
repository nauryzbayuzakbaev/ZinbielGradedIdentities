/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.SuperDerivation

/-!
# Minimal bases of the identities of `NF^s_1`, `NF^s_2`, `NF^s_3` (Theorem 44 (`thm:supersmall`))

* `SSm.gen1`, `SSm.gen2`, `SSm.gen3`: the generating sets of Theorem 44;
* `SSm.B2`, `SSm.B3`, `SSm.B4`: the superalgebras of the proof (`B_1` is `NF_2`);
* `SSm.thmA_gen`, `SSm.thmA_min`, `SSm.thmB_gen`, `SSm.thmB_min`, `SSm.thmC_gen`, `SSm.thmC_min`:
  Theorem 44.
-/

open Module Finset

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

namespace SSm

open ZinbielGradings (cNFs IsZinbielSuperalgebra Grading)
open Chain (e)
open Sup (xv QTab)
open SCyc (Lab PL T mono)
open SDer (P omega wt lw)

/-! ### Definitions -/

/-- Theorem 44 (`thm:supersmall`), (A): the polynomial `x`. -/
noncomputable def X1 : (Lab 1).F ℂ := xv ℂ 0 0 0

/-- Theorem 44 (`thm:supersmall`): the polynomial `x_1 x_2`. -/
noncomputable def XX : (Lab 1).F ℂ := xv ℂ 0 0 0 * xv ℂ 0 0 1

/-- Theorem 44 (`thm:supersmall`): the polynomial `y_1 x_1`. -/
noncomputable def YX : (Lab 1).F ℂ := xv ℂ 0 1 0 * xv ℂ 0 0 0

/-- Theorem 44 (`thm:supersmall`): the polynomial `y_1 (y_2 y_3) - y_2 (y_1 y_3)`. -/
noncomputable def U3 : (Lab 1).F ℂ :=
  xv ℂ 0 1 0 * (xv ℂ 0 1 1 * xv ℂ 0 1 2) - xv ℂ 0 1 1 * (xv ℂ 0 1 0 * xv ℂ 0 1 2)

/-- Theorem 44 (`thm:supersmall`), (A): the generating set `{x}`. -/
noncomputable def gen1 : Set ((Lab 1).F ℂ) := {X1}

/-- Theorem 44 (`thm:supersmall`), (B): the generating set
`{x_1 x_2, x_1 y_1, y_1 x_1, y_1 y_2 - y_2 y_1}`. -/
noncomputable def gen2 : Set ((Lab 1).F ℂ) := {XX, SDer.U1, YX, SDer.U2}

/-- Theorem 44 (`thm:supersmall`), (C): the generating set
`{x_1 x_2, x_1 y_1, y_1 y_2 - y_2 y_1, y_1 (y_2 y_3) - y_2 (y_1 y_3)}`. -/
noncomputable def gen3 : Set ((Lab 1).F ℂ) := {XX, SDer.U1, SDer.U2, U3}

/-- A generating set is minimal if none of its elements follows from the other ones. -/
def IsMinGen (S : Set ((Lab 1).F ℂ)) : Prop := ∀ f ∈ S, f ∉ (Lab 1).tIdeal (S \ {f})

section Ids

variable {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A]

/-- The trivial grading of a superalgebra. -/
noncomputable def triv {Q : ZMod 2 → Submodule ℂ A} (hQ : IsZinbielSuperalgebra Q) :
    Grading Q (ZMod 1) where
  comp _ := ⊤
  isGrading := ⟨fun i => by
    rw [iSup_eq_bot.2 fun j => iSup_eq_bot.2 fun h => absurd (Subsingleton.elim j i) h]
    exact disjoint_bot_right, by rw [iSup_const], fun _ _ => Submodule.mem_top⟩
  parity _ := hQ.isSuperalgebra.isGradedSubspace_top

/-- The identities of a Zinbiel superalgebra. -/
noncomputable def Ids {Q : ZMod 2 → Submodule ℂ A} (hQ : IsZinbielSuperalgebra Q) :
    Submodule ℂ ((Lab 1).F ℂ) := (Lab 1).TG (triv hQ)

end Ids

/-- The superalgebra with the basis `e_0, e_1, e_2` of the parities `p` and with the only non-zero
product `e_i e_j = e_2`. -/
noncomputable def oneTab (i₀ j₀ : Fin 3) (p : Fin 3 → ZMod 2) : ZinbielGradings.Table ℂ 3 :=
  ⟨fun i j k => if i = i₀ ∧ j = j₀ ∧ k = 2 then 1 else 0, p⟩

/-- Proof of Theorem 44 (`thm:supersmall`): `B_2` with the even basis vector `u = e_0`, the odd
basis vectors `v = e_1`, `w = e_2` and the only non-zero product `u v = w`. -/
noncomputable def B2 : ZinbielGradings.Table ℂ 3 := oneTab 0 1 ![0, 1, 1]

/-- Proof of Theorem 44 (`thm:supersmall`): `B_3` with the even basis vector `u = e_0`, the odd
basis vectors `v = e_1`, `w = e_2` and the only non-zero product `v u = w`. -/
noncomputable def B3 : ZinbielGradings.Table ℂ 3 := oneTab 1 0 ![0, 1, 1]

/-- Proof of Theorem 44 (`thm:supersmall`): `B_4` with the odd basis vectors `v_1 = e_0`,
`v_2 = e_1`, the even basis vector `w = e_2` and the only non-zero product `v_1 v_2 = w`. -/
noncomputable def B4 : ZinbielGradings.Table ℂ 3 := oneTab 0 1 ![1, 1, 0]

/-! ### Theorem 44 (`thm:supersmall`), (A) -/

/-! ### Auxiliary statements -/

theorem comp_top (g : ZMod 1) : ((Lab 1).grading ℂ).comp g = ⊤ := by
  refine top_le_iff.1 (((Lab 1).grading ℂ).isGrading.iSup_eq_top.ge.trans (iSup_le fun h => ?_))
  rw [Subsingleton.elim h g]

theorem mem_lab {g : ZMod 1} {p : ZMod 2} {u : (Lab 1).F ℂ} (hu : u ∈ (Lab 1).parity ℂ p) :
    u ∈ ((Lab 1).grading ℂ).comp g ⊓ (Lab 1).parity ℂ p :=
  ⟨by rw [comp_top]; exact Submodule.mem_top, hu⟩

/-- A graded endomorphism of `F` with prescribed images of three variables. -/
theorem endo₃ {x y z : (Lab 1).Var} (hyx : y ≠ x) (hzx : z ≠ x) (hzy : z ≠ y)
    {u v w : (Lab 1).F ℂ} (hu : u ∈ (Lab 1).parity ℂ (PL 1 x)) (hv : v ∈ (Lab 1).parity ℂ (PL 1 y))
    (hw : w ∈ (Lab 1).parity ℂ (PL 1 z)) :
    ∃ φ : (Lab 1).F ℂ →ₙₐ[ℂ] (Lab 1).F ℂ, (Lab 1).IsGradedHom ((Lab 1).grading ℂ) φ ∧
      φ (FreeZ.var ℂ _ x) = u ∧ φ (FreeZ.var ℂ _ y) = v ∧ φ (FreeZ.var ℂ _ z) = w := by
  classical
  obtain ⟨φ, hφ, hφv⟩ := (Lab 1).exists_endo (K := ℂ)
    (fun t => if t = x then u else if t = y then v else if t = z then w else FreeZ.var ℂ _ t)
    (fun t => by
      by_cases h1 : t = x
      · subst h1; rw [ite_eq_left rfl]; exact mem_lab hu
      by_cases h2 : t = y
      · subst h2; rw [ite_eq_right h1, ite_eq_left rfl]; exact mem_lab hv
      by_cases h3 : t = z
      · subst h3; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]; exact mem_lab hw
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
      exact (Lab 1).var_mem_comp t)
  refine ⟨φ, hφ, ?_, ?_, ?_⟩
  · rw [hφv, ite_eq_left rfl]
  · rw [hφv, ite_eq_right hyx, ite_eq_left rfl]
  · rw [hφv, ite_eq_right hzx, ite_eq_right hzy, ite_eq_left rfl]

theorem idx_ne {s t : ZMod 1 × ZMod 2} {i j : ℕ} (h : i ≠ j) : ((s, i) : (Lab 1).Var) ≠ (t, j) :=
  fun h' => h (congrArg Prod.snd h')

theorem par_ne {p q : ZMod 2} {i j : ℕ} (h : p ≠ q) :
    ((((0 : ZMod 1), p), i) : (Lab 1).Var) ≠ (((0 : ZMod 1), q), j) :=
  fun h' => h (congrArg (fun z => z.1.2) h')

section Subst

variable {J : Submodule ℂ ((Lab 1).F ℂ)} (hJ : (Lab 1).IsTIdeal J) {u v w : (Lab 1).F ℂ}

include hJ

theorem sub_X1 (h : X1 ∈ J) (hu : u ∈ (Lab 1).parity ℂ 0) : u ∈ J := by
  obtain ⟨φ, hφ, h1, -⟩ := SInf.exists_endo₂ (d := 1) (x := ((0, 0), 0)) (y := ((0, 0), 1))
    (idx_ne one_ne_zero) (mem_lab hu) (mem_lab hu)
  have := hJ.stable φ hφ _ h
  rwa [X1, xv, h1] at this

theorem sub_XX (h : XX ∈ J) (hu : u ∈ (Lab 1).parity ℂ 0) (hv : v ∈ (Lab 1).parity ℂ 0) :
    u * v ∈ J := by
  obtain ⟨φ, hφ, h1, h2⟩ := SInf.exists_endo₂ (d := 1) (x := ((0, 0), 0)) (y := ((0, 0), 1))
    (idx_ne one_ne_zero) (mem_lab hu) (mem_lab hv)
  have := hJ.stable φ hφ _ h
  rwa [XX, xv, xv, map_mul, h1, h2] at this

theorem sub_U1 (h : SDer.U1 ∈ J) (hu : u ∈ (Lab 1).parity ℂ 0) (hv : v ∈ (Lab 1).parity ℂ 1) :
    u * v ∈ J := by
  obtain ⟨φ, hφ, h1, h2⟩ := SInf.exists_endo₂ (d := 1) (x := ((0, 0), 0)) (y := ((0, 1), 0))
    (par_ne one_ne_zero) (mem_lab hu) (mem_lab hv)
  have := hJ.stable φ hφ _ h
  rwa [SDer.U1, xv, xv, map_mul, h1, h2] at this

theorem sub_YX (h : YX ∈ J) (hu : u ∈ (Lab 1).parity ℂ 1) (hv : v ∈ (Lab 1).parity ℂ 0) :
    u * v ∈ J := by
  obtain ⟨φ, hφ, h1, h2⟩ := SInf.exists_endo₂ (d := 1) (x := ((0, 1), 0)) (y := ((0, 0), 0))
    (par_ne zero_ne_one) (mem_lab hu) (mem_lab hv)
  have := hJ.stable φ hφ _ h
  rwa [YX, xv, xv, map_mul, h1, h2] at this

theorem sub_U2 (h : SDer.U2 ∈ J) (hu : u ∈ (Lab 1).parity ℂ 1) (hv : v ∈ (Lab 1).parity ℂ 1) :
    u * v - v * u ∈ J := by
  obtain ⟨φ, hφ, h1, h2⟩ := SInf.exists_endo₂ (d := 1) (x := ((0, 1), 0)) (y := ((0, 1), 1))
    (idx_ne one_ne_zero) (mem_lab hu) (mem_lab hv)
  have := hJ.stable φ hφ _ h
  rwa [SDer.U2, xv, xv, map_sub, map_mul, map_mul, h1, h2] at this

theorem sub_U3 (h : U3 ∈ J) (hu : u ∈ (Lab 1).parity ℂ 1) (hv : v ∈ (Lab 1).parity ℂ 1)
    (hw : w ∈ (Lab 1).parity ℂ 1) : u * (v * w) - v * (u * w) ∈ J := by
  obtain ⟨φ, hφ, h1, h2, h3⟩ := endo₃ (x := ((0, 1), 0)) (y := ((0, 1), 1)) (z := ((0, 1), 2))
    (idx_ne one_ne_zero) (idx_ne two_ne_zero) (idx_ne (by omega)) hu hv hw
  have := hJ.stable φ hφ _ h
  rwa [U3, xv, xv, xv, map_sub, map_mul, map_mul, map_mul, map_mul, h1, h2, h3] at this

end Subst

theorem var_par (z : (Lab 1).Var) : FreeZ.var ℂ (PL 1) z ∈ (Lab 1).parity ℂ (PL 1 z) :=
  ((Lab 1).var_mem ℂ z).2

theorem par_mul {p q : ZMod 2} {u v : (Lab 1).F ℂ} (hu : u ∈ (Lab 1).parity ℂ p)
    (hv : v ∈ (Lab 1).parity ℂ q) : u * v ∈ (Lab 1).parity ℂ (p + q) :=
  (FreeZ.isZinbielSuperalgebra ℂ (PL 1)).isSuperalgebra.mul_mem hu hv

theorem par_odd {u v : (Lab 1).F ℂ} (hu : u ∈ (Lab 1).parity ℂ 1)
    (hv : v ∈ (Lab 1).parity ℂ 1) : u * v ∈ (Lab 1).parity ℂ 0 := by
  have := par_mul hu hv
  rwa [show (1 + 1 : ZMod 2) = 0 by decide] at this

theorem rn_cons (y z : (Lab 1).Var) (l : List (Lab 1).Var) :
    SInf.rn (y :: z :: l) = FreeZ.var ℂ (PL 1) y * SInf.rn (z :: l) := rfl

theorem rn_basis (y : (Lab 1).Var) (l : List (Lab 1).Var) :
    SInf.rn (y :: l) = FreeZ.basis ℂ (PL 1) (y, l) := (FreeZ.basis_eq_rnorm y l).symm

theorem rn_par (l : List (Lab 1).Var) : ∃ p, SInf.rn l ∈ (Lab 1).parity ℂ p := by
  induction l with
  | nil => exact ⟨0, Submodule.zero_mem _⟩
  | cons y l ih =>
    cases l with
    | nil => exact ⟨_, var_par y⟩
    | cons z l =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨_, par_mul (var_par y) hp⟩

theorem rn_append {J : Submodule ℂ ((Lab 1).F ℂ)} (hJ : (Lab 1).IsTIdeal J)
    (l r : List (Lab 1).Var) (hr : r ≠ []) (h : SInf.rn r ∈ J) : SInf.rn (l ++ r) ∈ J := by
  induction l with
  | nil => exact h
  | cons y l ih =>
    obtain ⟨z, w, hw⟩ : ∃ z w, l ++ r = z :: w := List.exists_cons_of_ne_nil (by simp [hr])
    rw [List.cons_append, hw, rn_cons, ← hw]
    exact hJ.mul_left _ _ ih

theorem xv_par (p : ZMod 2) (i : ℕ) : xv ℂ (0 : ZMod 1) p i ∈ (Lab 1).parity ℂ p :=
  var_par (((0 : ZMod 1), p), i)

section IdsLemmas

variable {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] {Q : ZMod 2 → Submodule ℂ A} (hQ : IsZinbielSuperalgebra Q)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem mem_Ids (f : (Lab 1).F ℂ) : f ∈ Ids hQ ↔
    ∀ a : (Lab 1).Var → A, (∀ z, a z ∈ Q (PL 1 z)) → FreeZ.evalLin (PL 1) a f = 0 :=
  forall_congr' fun _ => imp_congr_left (forall_congr' fun _ => ⟨fun h => h.2,
    fun h => ⟨Submodule.mem_top, h⟩⟩)

theorem isT_Ids : (Lab 1).IsTIdeal (Ids hQ) := (Lab 1).isTIdeal_TG hQ _

include hQ in
theorem ev_mul {a : (Lab 1).Var → A} (ha : ∀ z, a z ∈ Q (PL 1 z)) (f g : (Lab 1).F ℂ) :
    FreeZ.evalLin (PL 1) a (f * g) = FreeZ.evalLin (PL 1) a f * FreeZ.evalLin (PL 1) a g :=
  FreeZ.evalLin_mul hQ ha f g

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem ev_xv (a : (Lab 1).Var → A) (p : ZMod 2) (i : ℕ) :
    FreeZ.evalLin (PL 1) a (xv ℂ (0 : ZMod 1) p i) = a ((0, p), i) := SInf.evalLin_xv a 0 p i

theorem XX_mem (h : ∀ u ∈ Q 0, ∀ v ∈ Q 0, u * v = 0) : XX ∈ Ids hQ := by
  refine (mem_Ids hQ _).2 fun a ha => ?_
  rw [XX, ev_mul hQ ha, ev_xv, ev_xv]
  exact h _ (ha (((0 : ZMod 1), (0 : ZMod 2)), 0))
    _ (ha (((0 : ZMod 1), (0 : ZMod 2)), 1))

theorem U1_mem (h : ∀ u ∈ Q 0, ∀ v ∈ Q 1, u * v = 0) : SDer.U1 ∈ Ids hQ := by
  refine (mem_Ids hQ _).2 fun a ha => ?_
  rw [SDer.U1, ev_mul hQ ha, ev_xv, ev_xv]
  exact h _ (ha (((0 : ZMod 1), (0 : ZMod 2)), 0))
    _ (ha (((0 : ZMod 1), (1 : ZMod 2)), 0))

theorem YX_mem (h : ∀ u ∈ Q 1, ∀ v ∈ Q 0, u * v = 0) : YX ∈ Ids hQ := by
  refine (mem_Ids hQ _).2 fun a ha => ?_
  rw [YX, ev_mul hQ ha, ev_xv, ev_xv]
  exact h _ (ha (((0 : ZMod 1), (1 : ZMod 2)), 0))
    _ (ha (((0 : ZMod 1), (0 : ZMod 2)), 0))

theorem U2_mem (h : ∀ u ∈ Q 1, ∀ v ∈ Q 1, u * v = v * u) : SDer.U2 ∈ Ids hQ := by
  refine (mem_Ids hQ _).2 fun a ha => ?_
  rw [SDer.U2, map_sub, ev_mul hQ ha, ev_mul hQ ha, ev_xv, ev_xv]
  exact sub_eq_zero.2 (h _ (ha (((0 : ZMod 1), (1 : ZMod 2)), 0))
    _ (ha (((0 : ZMod 1), (1 : ZMod 2)), 1)))

theorem XX_eq (h : XX ∈ Ids hQ) {u v : A} (hu : u ∈ Q 0) (hv : v ∈ Q 0) : u * v = 0 := by
  let a : (Lab 1).Var → A := fun z => if h : z.1.2 = 0 then if z.2 = 0 then u else v else 0
  have ha : ∀ z, a z ∈ Q (PL 1 z) := fun z => by
    by_cases h0 : z.1.2 = 0
    · rw [show PL 1 z = 0 from h0]
      simp only [a, h0, dite_true]
      split_ifs
      exacts [hu, hv]
    · simp only [a, h0, dite_false]
      exact Submodule.zero_mem _
  have := (mem_Ids hQ _).1 h a ha
  rw [XX, ev_mul hQ ha, ev_xv, ev_xv] at this
  simpa [a] using this

theorem mixed_eq {u v : A} (hu : u ∈ Q 0) (hv : v ∈ Q 1) :
    (SDer.U1 ∈ Ids hQ → u * v = 0) ∧ (YX ∈ Ids hQ → v * u = 0) := by
  let a : (Lab 1).Var → A := fun z => if z.1.2 = 0 then u else v
  have ha : ∀ z, a z ∈ Q (PL 1 z) := fun z => by
    by_cases h0 : z.1.2 = 0
    · rw [show PL 1 z = 0 from h0]
      simpa only [a, h0, ite_true] using hu
    · rw [show PL 1 z = 1 from (Sup.zmod2 _).resolve_left h0]
      simpa only [a, h0, ite_false] using hv
  constructor <;> intro h <;> have := (mem_Ids hQ _).1 h a ha
  · rw [SDer.U1, ev_mul hQ ha, ev_xv, ev_xv] at this
    simpa [a] using this
  · rw [YX, ev_mul hQ ha, ev_xv, ev_xv] at this
    simpa [a] using this

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- Homogeneous odd values of `y_1, y_2, y_3`. -/
theorem exists_odd {u v w : A} (hu : u ∈ Q 1) (hv : v ∈ Q 1) (hw : w ∈ Q 1) :
    ∃ a : (Lab 1).Var → A, (∀ z, a z ∈ Q (PL 1 z)) ∧ a ((0, 1), 0) = u ∧ a ((0, 1), 1) = v ∧
      a ((0, 1), 2) = w := by
  refine ⟨fun z => if z.1.2 = 0 then 0 else if z.2 = 0 then u else if z.2 = 1 then v else w,
    fun z => ?_, by simp, by simp, by simp⟩
  by_cases h0 : z.1.2 = 0
  · simp only [h0, ite_true]
    exact Submodule.zero_mem _
  · rw [show PL 1 z = 1 from (Sup.zmod2 _).resolve_left h0]
    simp only [h0, ite_false]
    split_ifs
    exacts [hu, hv, hw]

theorem U2_eq (h : SDer.U2 ∈ Ids hQ) {u v : A} (hu : u ∈ Q 1) (hv : v ∈ Q 1) : u * v = v * u := by
  obtain ⟨a, ha, h0, h1, -⟩ := exists_odd hu hv hv
  have := (mem_Ids hQ _).1 h a ha
  rw [SDer.U2, map_sub, ev_mul hQ ha, ev_mul hQ ha, ev_xv, ev_xv, h0, h1] at this
  exact sub_eq_zero.1 this

theorem U3_eq (h : U3 ∈ Ids hQ) {u v w : A} (hu : u ∈ Q 1) (hv : v ∈ Q 1) (hw : w ∈ Q 1) :
    u * (v * w) - v * (u * w) = 0 := by
  obtain ⟨a, ha, h0, h1, h2⟩ := exists_odd hu hv hw
  have := (mem_Ids hQ _).1 h a ha
  rwa [U3, map_sub, ev_mul hQ ha, ev_mul hQ ha, ev_mul hQ ha, ev_mul hQ ha, ev_xv, ev_xv, ev_xv,
    h0, h1, h2] at this

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem deg_three (h : ∀ u v w : A, u * (v * w) = 0) :
    FreeZ.wordSpan ℂ (PL 1) (fun l => 3 ≤ l.length) ≤ Ids hQ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨x, l⟩, hl, rfl⟩
  refine (mem_Ids hQ _).2 fun a _ => ?_
  match l, hl with
  | [], hl => exact absurd hl (by simp)
  | [_], hl => exact absurd hl (by simp)
  | y :: z :: l, _ =>
    rw [FreeZ.evalLin_basis]
    exact h _ _ _

theorem U3_long : U3 ∈ FreeZ.wordSpan ℂ (PL 1) (fun l => 3 ≤ l.length) :=
  Submodule.sub_mem _
    (by
      have := FreeZ.basis_mem_wordSpan (K := ℂ) (par := PL 1) (p := fun l => 3 ≤ l.length)
        ((((0 : ZMod 1), (1 : ZMod 2)), 0), [((0, 1), 1), ((0, 1), 2)]) le_rfl
      rwa [FreeZ.basis_eq_rnorm] at this)
    (by
      have := FreeZ.basis_mem_wordSpan (K := ℂ) (par := PL 1) (p := fun l => 3 ≤ l.length)
        ((((0 : ZMod 1), (1 : ZMod 2)), 1), [((0, 1), 0), ((0, 1), 2)]) le_rfl
      rwa [FreeZ.basis_eq_rnorm] at this)

end IdsLemmas

/-! ### The algebras with one non-zero product -/

theorem one_mul_apply (i₀ j₀ : Fin 3) (p : Fin 3 → ZMod 2) (x y : (oneTab i₀ j₀ p).Alg)
    (k : Fin 3) : (x * y) k = if k = 2 then x i₀ * y j₀ else 0 := by
  rw [ZinbielGradings.Table.mul_apply,
    Finset.sum_eq_single i₀ (fun i _ hi => by simp [oneTab, hi]) (by simp),
    Finset.sum_eq_single j₀ (fun j _ hj => by simp [oneTab, hj]) (by simp)]
  simp [oneTab]

theorem one_e (i₀ j₀ : Fin 3) (p : Fin 3 → ZMod 2) (i j : Fin 3) :
    (oneTab i₀ j₀ p).e i * (oneTab i₀ j₀ p).e j =
      if i = i₀ ∧ j = j₀ then (oneTab i₀ j₀ p).e 2 else 0 := by
  funext k
  rw [one_mul_apply, NFZ.tab_e_apply, NFZ.tab_e_apply]
  by_cases h : i = i₀ ∧ j = j₀
  · rw [ite_eq_left h, NFZ.tab_e_apply, h.1, h.2]
    simp
  · rw [ite_eq_right h, ZinbielGradings.Table.zero_apply]
    rcases not_and_or.1 h with h | h <;> simp [Ne.symm h]

theorem one_triple {i₀ j₀ : Fin 3} (hi : i₀ ≠ 2) (hj : j₀ ≠ 2) (p : Fin 3 → ZMod 2)
    (a b c : (oneTab i₀ j₀ p).Alg) : a * b * c = 0 ∧ a * (b * c) = 0 := by
  constructor <;> funext k <;>
    simp [one_mul_apply, hi, hj, ZinbielGradings.Table.zero_apply]

theorem one_zinbiel {i₀ j₀ : Fin 3} (hi : i₀ ≠ 2) (hj : j₀ ≠ 2) {p : Fin 3 → ZMod 2}
    (hp : p 2 = p i₀ + p j₀) : IsZinbielSuperalgebra (oneTab i₀ j₀ p).parity := by
  refine ⟨?_, fun {i j k x y z} _ _ _ => by
    rw [(one_triple hi hj p _ _ _).1, (one_triple hi hj p _ _ _).2, (one_triple hi hj p _ _ _).2]
    simp⟩
  rw [show (oneTab i₀ j₀ p).parity = fun q => Submodule.span ℂ ((oneTab i₀ j₀ p).e ''
    {i | (oneTab i₀ j₀ p).par i = q}) from funext fun q => (oneTab i₀ j₀ p).parity_eq_span q]
  refine (Grading.ofBasis (P := ZinbielGradings.trivialParity ℂ (oneTab i₀ j₀ p).Alg)
    (oneTab i₀ j₀ p).e (fun _ => 0) (fun _ => by simp [ZinbielGradings.trivialParity])
    (oneTab i₀ j₀ p).par fun i j => ?_).isGrading
  rw [one_e]
  split_ifs with h
  · refine Submodule.subset_span ⟨2, ?_, rfl⟩
    change p 2 = p i + p j
    rw [h.1, h.2, hp]
  · exact Submodule.zero_mem _

theorem one_coord {i₀ j₀ : Fin 3} {p : Fin 3 → ZMod 2} {q : ZMod 2} {x : (oneTab i₀ j₀ p).Alg}
    (hx : x ∈ (oneTab i₀ j₀ p).parity q) (i : Fin 3) (h : p i ≠ q) : x i = 0 := hx i h

theorem one_mul_zero {i₀ j₀ : Fin 3} {p : Fin 3 → ZMod 2} {x y : (oneTab i₀ j₀ p).Alg}
    (h : x i₀ = 0 ∨ y j₀ = 0) : x * y = 0 := by
  funext k
  rw [one_mul_apply]
  rcases h with h | h <;> simp [h, ZinbielGradings.Table.zero_apply]

theorem one_e_mem {i₀ j₀ : Fin 3} {p : Fin 3 → ZMod 2} (i : Fin 3) :
    (oneTab i₀ j₀ p).e i ∈ (oneTab i₀ j₀ p).parity (p i) := by
  rw [ZinbielGradings.Table.parity_eq_span]
  exact Submodule.subset_span ⟨i, rfl, rfl⟩

/-- Proof of Theorem 44 (`thm:supersmall`), (A): `NF^s_1 = ℂ e_1` is odd with zero product. -/
theorem nf1 : NFs.parity ℂ (1 : ℕ) 0 = ⊥ ∧ NFs.parity ℂ (1 : ℕ) 1 = ⊤ ∧
    (⊤ : Submodule ℂ (NFs ℂ (1 : ℕ))) = Submodule.span ℂ {e 1} ∧
      ∀ u v : NFs ℂ (1 : ℕ), u * v = 0 := by
  have h0 : ∀ k : ℕ, k ≠ 1 → (e k : NFs ℂ (1 : ℕ)) = 0 := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact Chain.e_eq_zero (Or.inl rfl)
    · exact Chain.e_eq_zero (Or.inr (by exact_mod_cast (show 1 < k by omega)))
  have h1 : (⊤ : Submodule ℂ (NFs ℂ (1 : ℕ))) = Submodule.span ℂ {e 1} := by
    refine le_antisymm ?_ le_top
    rw [← Chain.tail_one]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, -, rfl⟩
    by_cases hk : k = 1
    · rw [hk]; exact Submodule.mem_span_singleton_self _
    · rw [h0 k hk]; exact Submodule.zero_mem _
  refine ⟨Submodule.span_eq_bot.2 ?_, top_le_iff.1 (h1.le.trans ?_), h1, fun u v => ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    refine h0 k ?_
    rintro rfl
    exact absurd (show ((1 : ℕ) : ZMod 2) = 0 from hk) (by decide)
  · refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span ⟨1, ?_, rfl⟩))
    exact Nat.cast_one
  · have hu : ∀ u : NFs ℂ (1 : ℕ), u ∈ Chain.tail ℂ cNFs (1 : ℕ) 1 := fun u => by
      rw [Chain.tail_one]; exact Submodule.mem_top
    have := Chain.tail_mul_le le_rfl le_rfl (Submodule.apply_mem_map₂ _ (hu u) (hu v))
    rwa [Chain.tail_eq_bot (by norm_num), Submodule.mem_bot] at this

theorem isT_T (n : ℕ∞) : (Lab 1).IsTIdeal (T n 1) :=
  (Lab 1).isTIdeal_TG (NFs.isZinbielSuperalgebra ℂ n) _

theorem isT_gen (S : Set ((Lab 1).F ℂ)) : (Lab 1).IsTIdeal ((Lab 1).tIdeal S) :=
  (Lab 1).isTIdeal_tIdeal S

theorem mono_rn {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (σ : Equiv.Perm (Fin m)) :
    mono x σ = SInf.rn (List.ofFn fun j => x (σ j)) := by
  rw [SInf.rn, List.map_ofFn]
  rfl

/-- The condition on the coefficients of an identity on the level `ω`. -/
theorem crit {n m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab 1).Var) (hx : omega x ≤ n)
    {α : Equiv.Perm (Fin m) → ℂ} (h : ∑ σ, α σ • mono x σ ∈ T n 1) :
    ∑ σ, α σ * ((Sup.coefS (List.ofFn fun j => lw (x (σ j))) : ℕ) : ℂ) = 0 := by
  have hP : ∑ σ, α σ • mono x σ ∈ P x :=
    Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (SDer.mono_mem x σ)
  have h1 := (SDer.mem_T_iff_levels n x hP).1 h (omega x) (by exact_mod_cast hx) _
    (SDer.isK_lw x) rfl
  rw [SDer.cs_sum] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun σ _ => by
    rw [SDer.cs_mono' hm x σ (k := fun i => lw (x i)) fun i => SDer.lw_pos _]

theorem omega_ge {m : ℕ} (x : Fin m ↪ (Lab 1).Var) : m ≤ omega x := by
  have := SDer.omega_eq x
  omega

theorem one_var {n : ℕ} (x : Fin 1 ↪ (Lab 1).Var) (hx : omega x ≤ n) {f : (Lab 1).F ℂ}
    (hf : f ∈ P x) (h : f ∈ T n 1) : f = 0 := by
  rcases SDer.cases_P hf with ⟨h0, -⟩ | ⟨hm, α, rfl⟩
  · exact absurd h0 one_ne_zero
  · have h1 := crit hm x hx h
    rw [Fintype.sum_unique] at h1 ⊢
    have h2 : α default = 0 := by simpa [Sup.coefS] using h1
    rw [h2, zero_smul]

/-- Proof of Theorem 44 (`thm:supersmall`), (A): every product of two variables, and every monomial
of degree at least two, is a consequence of `x`. -/
theorem words_X1 : (∀ y z : (Lab 1).Var,
    FreeZ.var ℂ (PL 1) y * FreeZ.var ℂ (PL 1) z ∈ (Lab 1).tIdeal gen1) ∧
      ∀ (y : (Lab 1).Var) (l : List (Lab 1).Var), l ≠ [] →
        FreeZ.basis ℂ (PL 1) (y, l) ∈ (Lab 1).tIdeal gen1 := by
  have hJ := isT_gen gen1
  have h0 : X1 ∈ (Lab 1).tIdeal gen1 := (Lab 1).subset_tIdeal _ rfl
  have h2 : ∀ y z : (Lab 1).Var,
      FreeZ.var ℂ (PL 1) y * FreeZ.var ℂ (PL 1) z ∈ (Lab 1).tIdeal gen1 := fun y z => by
    have hy := var_par y
    have hz := var_par z
    rcases Sup.zmod2 (PL 1 y) with h | h <;> rw [h] at hy
    · exact hJ.mul_right _ _ (sub_X1 hJ h0 hy)
    · rcases Sup.zmod2 (PL 1 z) with h' | h' <;> rw [h'] at hz
      · exact hJ.mul_left _ _ (sub_X1 hJ h0 hz)
      · exact sub_X1 hJ h0 (par_odd hy hz)
  refine ⟨h2, fun y l hl => ?_⟩
  obtain ⟨z, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [← rn_basis]
  clear hl
  induction l generalizing y z with
  | nil => exact h2 y z
  | cons w l ih => exact hJ.mul_left _ _ (ih z w)

/-- Theorem 44 (`thm:supersmall`), (A): `T(NF^s_1) = ⟨x⟩^T`. -/
theorem thmA_gen : T (1 : ℕ) 1 = (Lab 1).tIdeal gen1 := by
  have hJ := isT_gen gen1
  have h0 : X1 ∈ (Lab 1).tIdeal gen1 := (Lab 1).subset_tIdeal _ rfl
  refine le_antisymm ?_ ((Lab 1).tIdeal_le (isT_T _) ?_)
  · rw [SDer.thmC le_rfl]
    refine (Lab 1).tIdeal_le hJ ?_
    rintro f ((⟨m, x, σ, h, rfl⟩ | ⟨h, m, x, hx, hf⟩) | ⟨-, rfl⟩)
    · have hw := (SDer.omega_eq x).2.2 σ
      rw [mono_rn]
      change SInf.rn _ ∈ (Lab 1).tIdeal gen1
      match hl : List.ofFn fun j => x (σ j) with
      | [] => exact Submodule.zero_mem _
      | [y] =>
        rw [hl, SDer.wt_cons, show wt [] = 0 from rfl] at hw
        refine sub_X1 hJ h0 ?_
        have hy := var_par y
        rcases SDer.lw_cases y with h' | h'
        · rwa [h'.1] at hy
        · omega
      | y :: z :: l =>
        rw [rn_basis]
        exact words_X1.2 y _ (by simp)
    · have hm := omega_ge x
      have : f = 0 := by
        rcases Nat.eq_zero_or_pos m with rfl | hm'
        · rcases SDer.cases_P hf with ⟨-, h⟩ | ⟨h, -⟩
          · exact h
          · omega
        · obtain rfl : m = 1 := by omega
          exact one_var x hx hf h
      rw [this]
      exact Submodule.zero_mem _
    · exact h0
  · rintro _ rfl
    exact SDer.genC_subset le_rfl (Or.inr ⟨rfl, rfl⟩)

theorem not_of_Ids {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] {Q : ZMod 2 → Submodule ℂ A} (hQ : IsZinbielSuperalgebra Q)
    {S : Set ((Lab 1).F ℂ)} {f : (Lab 1).F ℂ} (h : ∀ g ∈ S, g ≠ f → g ∈ Ids hQ)
    (hf : f ∉ Ids hQ) : f ∉ (Lab 1).tIdeal (S \ {f}) := fun h' =>
  hf ((Lab 1).tIdeal_le (S := S \ {f}) (isT_Ids hQ) (fun g hg => h g hg.1 hg.2) h')

/-- Theorem 44 (`thm:supersmall`), (A): the generating set `{x}` is minimal. -/
theorem thmA_min : IsMinGen gen1 := by
  rintro _ rfl h
  have hbot : (Lab 1).IsTIdeal (⊥ : Submodule ℂ ((Lab 1).F ℂ)) := by
    refine ⟨fun f g hg => ?_, fun f g hf => ?_, fun φ _ f hf => ?_⟩
    · rw [(Submodule.mem_bot ℂ).1 hg, mul_zero]; exact Submodule.zero_mem _
    · rw [(Submodule.mem_bot ℂ).1 hf, zero_mul]; exact Submodule.zero_mem _
    · rw [(Submodule.mem_bot ℂ).1 hf, map_zero]; exact Submodule.zero_mem _
  have h1 := (Lab 1).tIdeal_le (S := gen1 \ {X1}) hbot (fun g hg => absurd hg.1 hg.2) h
  exact (FreeZ.basis ℂ (PL 1)).ne_zero ((((0 : ZMod 1), (0 : ZMod 2)), 0), [])
    ((Submodule.mem_bot ℂ).1 h1)

/-! ### The superalgebras `B_1, …, B_4` -/

/-- Proof of Theorem 44 (`thm:supersmall`): the products of the basis vectors of `B_2`, `B_3`,
`B_4`. -/
theorem B_products :
    (B2.e 0 * B2.e 1 = B2.e 2 ∧ ∀ i j, (i, j) ≠ (0, 1) → B2.e i * B2.e j = 0) ∧
    (B3.e 1 * B3.e 0 = B3.e 2 ∧ ∀ i j, (i, j) ≠ (1, 0) → B3.e i * B3.e j = 0) ∧
    (B4.e 0 * B4.e 1 = B4.e 2 ∧ ∀ i j, (i, j) ≠ (0, 1) → B4.e i * B4.e j = 0) := by
  refine ⟨⟨?_, fun i j h => ?_⟩, ⟨?_, fun i j h => ?_⟩, ⟨?_, fun i j h => ?_⟩⟩
  · exact (one_e _ _ _ _ _).trans (ite_eq_left ⟨rfl, rfl⟩)
  · exact (one_e _ _ _ _ _).trans (ite_eq_right fun h' => h (Prod.ext h'.1 h'.2))
  · exact (one_e _ _ _ _ _).trans (ite_eq_left ⟨rfl, rfl⟩)
  · exact (one_e _ _ _ _ _).trans (ite_eq_right fun h' => h (Prod.ext h'.1 h'.2))
  · exact (one_e _ _ _ _ _).trans (ite_eq_left ⟨rfl, rfl⟩)
  · exact (one_e _ _ _ _ _).trans (ite_eq_right fun h' => h (Prod.ext h'.1 h'.2))

theorem nf2_mul (a b : NF ℂ (2 : ℕ)) : a * b ∈ Chain.tail ℂ ZinbielGradings.cNF 2 2 :=
  (Cyc.NF2_mul a b).2

theorem nf2_top (a : NF ℂ (2 : ℕ)) : a ∈ Chain.tail ℂ ZinbielGradings.cNF 2 1 := by
  rw [Chain.tail_one]; exact Submodule.mem_top

/-- Proof of Theorem 44 (`thm:supersmall`): in `B_1 = NF_2`, `B_2`, `B_3`, `B_4` the product of any
three elements is zero. -/
theorem B_triple : (∀ a b c : NF ℂ (2 : ℕ), a * b * c = 0 ∧ a * (b * c) = 0) ∧
    (∀ a b c : B2.Alg, a * b * c = 0 ∧ a * (b * c) = 0) ∧
    (∀ a b c : B3.Alg, a * b * c = 0 ∧ a * (b * c) = 0) ∧
    ∀ a b c : B4.Alg, a * b * c = 0 ∧ a * (b * c) = 0 := by
  have hz : ∀ a b : NF ℂ (2 : ℕ), (a ∈ Chain.tail ℂ ZinbielGradings.cNF 2 2 ∨
      b ∈ Chain.tail ℂ ZinbielGradings.cNF 2 2) → a * b = 0 := by
    intro a b h
    have h3 : a * b ∈ Chain.tail ℂ ZinbielGradings.cNF 2 3 := by
      rcases h with h | h
      · exact Chain.tail_mul_le (M := 2) (N := 1) (by omega) le_rfl
          (Submodule.apply_mem_map₂ _ h (nf2_top b))
      · exact Chain.tail_mul_le (M := 1) (N := 2) le_rfl (by omega)
          (Submodule.apply_mem_map₂ _ (nf2_top a) h)
    rwa [Chain.tail_eq_bot (by norm_num), Submodule.mem_bot] at h3
  exact ⟨fun a b c => ⟨hz _ _ (Or.inl (nf2_mul a b)), hz _ _ (Or.inr (nf2_mul b c))⟩,
    one_triple (by decide) (by decide) _, one_triple (by decide) (by decide) _,
    one_triple (by decide) (by decide) _⟩

/-- Proof of Theorem 44 (`thm:supersmall`): `B_2` is a Zinbiel superalgebra. -/
theorem B2_zinbiel : IsZinbielSuperalgebra B2.parity := by
  exact one_zinbiel (by decide) (by decide) (by decide)

/-- Proof of Theorem 44 (`thm:supersmall`): `B_3` is a Zinbiel superalgebra. -/
theorem B3_zinbiel : IsZinbielSuperalgebra B3.parity := by
  exact one_zinbiel (by decide) (by decide) (by decide)

/-- Proof of Theorem 44 (`thm:supersmall`): `B_4` is a Zinbiel superalgebra. -/
theorem B4_zinbiel : IsZinbielSuperalgebra B4.parity := by
  exact one_zinbiel (by decide) (by decide) (by decide)

theorem mem_word_zero {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    (a : (Lab 1).Var → A) (y : (Lab 1).Var) (l : List (Lab 1).Var) (z : (Lab 1).Var)
    (hz : z ∈ y :: l) (h : a z = 0) :
    FreeZ.evalLin (PL 1) a (FreeZ.basis ℂ (PL 1) (y, l)) = 0 := by
  rw [FreeZ.evalLin_basis]
  induction l generalizing y with
  | nil =>
    rw [List.mem_singleton] at hz
    rw [← hz]
    exact h
  | cons w l ih =>
    change a y * rnorm (a w) (l.map a) = 0
    rcases List.mem_cons.1 hz with rfl | hz
    · rw [h, zero_mul]
    · rw [ih w hz, mul_zero]

/-- Proof of Theorem 44 (`thm:supersmall`): `B_1 = NF_2`, with zero odd part, satisfies all
identities involving odd variables, but not `x_1 x_2`. -/
theorem B1_ids : NF.parity ℂ (2 : ℕ) 1 = ⊥ ∧
    (∀ (y : (Lab 1).Var) (l : List (Lab 1).Var), (∃ z ∈ y :: l, PL 1 z = 1) →
      FreeZ.basis ℂ (PL 1) (y, l) ∈ Ids (NF.isZinbielSuperalgebra ℂ (2 : ℕ))) ∧
      XX ∉ Ids (NF.isZinbielSuperalgebra ℂ (2 : ℕ)) := by
  have h1 : NF.parity ℂ (2 : ℕ) 1 = ⊥ := ite_eq_right one_ne_zero
  refine ⟨h1, fun y l ⟨z, hz, hz1⟩ => (mem_Ids _ _).2 fun a ha => ?_, fun h => ?_⟩
  · refine mem_word_zero a y l z hz ?_
    have := ha z
    rw [hz1, h1] at this
    exact (Submodule.mem_bot ℂ).1 this
  · have h0 : ∀ u : NF ℂ (2 : ℕ), u ∈ NF.parity ℂ (2 : ℕ) 0 := fun u => by
      change u ∈ if (0 : ZMod 2) = 0 then ⊤ else ⊥
      rw [ite_eq_left rfl]
      exact Submodule.mem_top
    have h2 := XX_eq _ h (h0 (e 1)) (h0 (e 1))
    rw [NF.e_mul_e ℂ _ le_rfl le_rfl] at h2
    refine Chain.e_ne_zero (K := ℂ) (c := ZinbielGradings.cNF) (n := (2 : ℕ)) (k := 2)
      (by omega) le_rfl ?_
    simpa using h2

/-- Proof of Theorem 44 (`thm:supersmall`): `B_2` satisfies `x_1 x_2`, `y_1 x_1`, (U2) and all
polynomials whose monomials have degree at least three, but not (U1). -/
theorem B2_ids : XX ∈ Ids B2_zinbiel ∧ YX ∈ Ids B2_zinbiel ∧ SDer.U2 ∈ Ids B2_zinbiel ∧
    FreeZ.wordSpan ℂ (PL 1) (fun l => 3 ≤ l.length) ≤ Ids B2_zinbiel ∧
      SDer.U1 ∉ Ids B2_zinbiel := by
  refine ⟨XX_mem _ fun u _ v hv => one_mul_zero (Or.inr (one_coord hv 1 (by decide))),
    YX_mem _ fun u _ v hv => one_mul_zero (Or.inr (one_coord hv 1 (by decide))),
    U2_mem _ fun u hu v hv => ?_, deg_three _ fun u v w => (B_triple.2.1 u v w).2, fun h => ?_⟩
  · exact (one_mul_zero (Or.inl (one_coord hu 0 (by decide)))).trans
      (one_mul_zero (Or.inl (one_coord hv 0 (by decide)))).symm
  · have := (mixed_eq B2_zinbiel (one_e_mem 0) (one_e_mem 1)).1 h
    exact B2.e.ne_zero 2 (B_products.1.1.symm.trans this)

/-- Proof of Theorem 44 (`thm:supersmall`): `B_3` satisfies `x_1 x_2`, (U1), (U2) and all
polynomials whose monomials have degree at least three, but not `y_1 x_1`. -/
theorem B3_ids : XX ∈ Ids B3_zinbiel ∧ SDer.U1 ∈ Ids B3_zinbiel ∧ SDer.U2 ∈ Ids B3_zinbiel ∧
    FreeZ.wordSpan ℂ (PL 1) (fun l => 3 ≤ l.length) ≤ Ids B3_zinbiel ∧ YX ∉ Ids B3_zinbiel := by
  refine ⟨XX_mem _ fun u hu v _ => one_mul_zero (Or.inl (one_coord hu 1 (by decide))),
    U1_mem _ fun u hu v _ => one_mul_zero (Or.inl (one_coord hu 1 (by decide))),
    U2_mem _ fun u hu v hv => ?_, deg_three _ fun u v w => (B_triple.2.2.1 u v w).2, fun h => ?_⟩
  · exact (one_mul_zero (Or.inr (one_coord hv 0 (by decide)))).trans
      (one_mul_zero (Or.inr (one_coord hu 0 (by decide)))).symm
  · have := (mixed_eq B3_zinbiel (one_e_mem 0) (one_e_mem 1)).2 h
    exact B3.e.ne_zero 2 (B_products.2.1.1.symm.trans this)

/-- Proof of Theorem 44 (`thm:supersmall`): `B_4` satisfies `x_1 x_2`, (U1), `y_1 x_1` and all
polynomials whose monomials have degree at least three, but not (U2). -/
theorem B4_ids : XX ∈ Ids B4_zinbiel ∧ SDer.U1 ∈ Ids B4_zinbiel ∧ YX ∈ Ids B4_zinbiel ∧
    FreeZ.wordSpan ℂ (PL 1) (fun l => 3 ≤ l.length) ≤ Ids B4_zinbiel ∧
      SDer.U2 ∉ Ids B4_zinbiel := by
  refine ⟨XX_mem _ fun u hu v _ => one_mul_zero (Or.inl (one_coord hu 0 (by decide))),
    U1_mem _ fun u hu v _ => one_mul_zero (Or.inl (one_coord hu 0 (by decide))),
    YX_mem _ fun u _ v hv => one_mul_zero (Or.inr (one_coord hv 1 (by decide))),
    deg_three _ fun u v w => (B_triple.2.2.2 u v w).2, fun h => ?_⟩
  have : B4.e 0 * B4.e 1 = B4.e 1 * B4.e 0 := U2_eq B4_zinbiel h (one_e_mem 0) (one_e_mem 1)
  rw [B_products.2.2.1, B_products.2.2.2 1 0 (by decide)] at this
  exact B4.e.ne_zero 2 this

/-! ### Theorem 44 (`thm:supersmall`), (B) -/

theorem nfs_zero {n i j : ℕ} (h : i = 0 ∨ j = 0 ∨ n < i + j) :
    (e i : NFs ℂ (n : ℕ∞)) * e j = 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Chain.e_eq_zero (Or.inl rfl), zero_mul]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Chain.e_eq_zero (k := 0) (Or.inl rfl), mul_zero]
  rw [NFs.e_mul_e ℂ _ hi hj, Chain.e_eq_zero (Or.inr (by exact_mod_cast (by omega : n < i + j))),
    smul_zero]

theorem nfs_one (n : ℕ∞) {j : ℕ} (hj : 1 ≤ j) : (e 1 : NFs ℂ n) * e j = e (1 + j) := by
  rw [NFs.e_mul_e ℂ _ le_rfl hj, cNFs_one j hj, Nat.cast_one, one_smul]

/-- Proof of Theorem 44 (`thm:supersmall`), (B): in `NF^s_2` we have `e_1 e_1 = e_2`, and all other
products of the basis vectors vanish. -/
theorem nf2 : (e 1 : NFs ℂ (2 : ℕ)) * e 1 = e 2 ∧
    ∀ i j, (i, j) ≠ (1, 1) → (e i : NFs ℂ (2 : ℕ)) * e j = 0 := by
  refine ⟨nfs_one _ le_rfl, fun i j h => nfs_zero ?_⟩
  by_contra hc
  exact h (Prod.ext (by dsimp only; omega) (by dsimp only; omega))

/-- Proof of Theorem 44 (`thm:supersmall`), (B): the four polynomials are identities of `NF^s_2`. -/
theorem gen2_sub : gen2 ⊆ T (2 : ℕ) 1 := by
  rintro f (rfl | rfl | rfl | rfl)
  · have h := SDer.thmA_monomial (n := 2) ((0, 0), 0) [((0, 0), 1)] (by decide)
    rw [← rn_basis] at h
    exact h
  · exact (SDer.U_mem _).1
  · have h := SDer.thmA_monomial (n := 2) ((0, 1), 0) [((0, 0), 0)] (by decide)
    rw [← rn_basis] at h
    exact h
  · exact (SDer.U_mem _).2

/-- Proof of Theorem 44 (`thm:supersmall`), (B), (C): for `n ≥ 2` the non-zero multilinear
identities of weight at most `2` are the multiples of (U2) in two different odd variables. -/
theorem weight_two {n m : ℕ} (hn : 2 ≤ n) (x : Fin m ↪ (Lab 1).Var) (hx : omega x ≤ 2)
    {f : (Lab 1).F ℂ} (hf : f ∈ P x) : f ∈ T n 1 ↔ f = 0 ∨ ∃ y z : (Lab 1).Var,
      PL 1 y = 1 ∧ PL 1 z = 1 ∧ y ≠ z ∧ ∃ c : ℂ, f = c •
        (FreeZ.var ℂ (PL 1) y * FreeZ.var ℂ (PL 1) z -
          FreeZ.var ℂ (PL 1) z * FreeZ.var ℂ (PL 1) y) := by
  constructor
  · intro h
    have hm := omega_ge x
    rcases SDer.cases_P hf with ⟨-, h0⟩ | ⟨hm1, α, hα⟩
    · exact Or.inl h0
    obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
    · exact Or.inl (one_var x (hx.trans hn) hf h)
    · right
      have h2 : lw (x 0) + lw (x 1) ≤ 2 := by rwa [omega, Fin.sum_univ_two] at hx
      have p0 := SDer.lw_pos (x 0)
      have p1 := SDer.lw_pos (x 1)
      have h0 : PL 1 (x 0) = 1 ∧ lw (x 0) = 1 := (SDer.lw_cases _).resolve_left (by omega)
      have h1 : PL 1 (x 1) = 1 ∧ lw (x 1) = 1 := (SDer.lw_cases _).resolve_left (by omega)
      rw [hα] at h
      have hc := crit hm1 x (hx.trans hn) h
      rw [Cyc.sum_perm_two] at hc
      have c1 : (List.ofFn fun j => lw (x ((1 : Equiv.Perm (Fin 2)) j))) = [1, 1] := by
        simp [List.ofFn_succ, h0.2, h1.2]
      have c2 : (List.ofFn fun j => lw (x (Equiv.swap (0 : Fin 2) 1 j))) = [1, 1] := by
        simp [List.ofFn_succ, h0.2, h1.2]
      rw [c1, c2, show Sup.coefS [1, 1] = 1 by decide, Nat.cast_one, mul_one, mul_one] at hc
      refine ⟨x 0, x 1, h0.1, h1.1, fun h' => absurd (x.injective h') (by decide), α 1, ?_⟩
      rw [hα, Cyc.sum_perm_two, show mono x (Equiv.swap 0 1) = FreeZ.var ℂ (PL 1) (x 1) *
        FreeZ.var ℂ (PL 1) (x 0) from rfl, eq_neg_of_add_eq_zero_right hc, smul_sub, neg_smul,
        ← sub_eq_add_neg]
      rfl
  · rintro (rfl | ⟨y, z, hy, hz, -, c, rfl⟩)
    · exact Submodule.zero_mem _
    · have h1 := var_par y
      have h2 := var_par z
      rw [hy] at h1
      rw [hz] at h2
      exact Submodule.smul_mem _ _ (sub_U2 (isT_T _) (SDer.U_mem _).2 h1 h2)

theorem even_left' {J : Submodule ℂ ((Lab 1).F ℂ)} (hJ : (Lab 1).IsTIdeal J) (h1 : XX ∈ J)
    (h2 : SDer.U1 ∈ J) {u v : (Lab 1).F ℂ} {p : ZMod 2} (hu : u ∈ (Lab 1).parity ℂ 0)
    (hv : v ∈ (Lab 1).parity ℂ p) : u * v ∈ J := by
  rcases Sup.zmod2 p with rfl | rfl
  · exact sub_XX hJ h1 hu hv
  · exact sub_U1 hJ h2 hu hv

theorem words_two' (l : List (Lab 1).Var) (h : 3 ≤ wt l) :
    SInf.rn l ∈ (Lab 1).tIdeal gen2 := by
  have hJ := isT_gen gen2
  have g1 : XX ∈ (Lab 1).tIdeal gen2 := (Lab 1).subset_tIdeal _ (Or.inl rfl)
  have g2 : SDer.U1 ∈ (Lab 1).tIdeal gen2 := (Lab 1).subset_tIdeal _ (Or.inr (Or.inl rfl))
  have g3 : YX ∈ (Lab 1).tIdeal gen2 := (Lab 1).subset_tIdeal _ (Or.inr (Or.inr (Or.inl rfl)))
  have w0 : wt [] = 0 := rfl
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons y l ih =>
    have hy := var_par y
    match l with
    | [] =>
      rw [SDer.wt_cons, w0] at h
      rcases SDer.lw_cases y with h' | h' <;> omega
    | z :: l =>
      rw [rn_cons]
      rcases SDer.lw_cases y with h0 | h0 <;> rw [h0.1] at hy
      · obtain ⟨p, hp⟩ := rn_par (z :: l)
        exact even_left' hJ g1 g2 hy hp
      · by_cases hw : 3 ≤ wt (z :: l)
        · exact hJ.mul_left _ _ (ih hw)
        · rw [SDer.wt_cons, SDer.wt_cons] at h
          rw [SDer.wt_cons] at hw
          have hz := var_par z
          match l with
          | [] =>
            rw [w0] at h
            rcases SDer.lw_cases z with h1 | h1
            · rw [h1.1] at hz
              exact sub_YX hJ g3 hy hz
            · omega
          | [w] =>
            rw [SDer.wt_cons, w0] at h hw
            have hw' := var_par w
            rcases SDer.lw_cases z with h1 | h1 <;> rcases SDer.lw_cases w with h2 | h2 <;>
              try omega
            rw [h1.1] at hz
            rw [h2.1] at hw'
            exact sub_YX hJ g3 hy (par_odd hz hw')
          | w :: w' :: l =>
            rw [SDer.wt_cons, SDer.wt_cons] at hw
            have p1 := SDer.lw_pos z
            have p2 := SDer.lw_pos w
            have p3 := SDer.lw_pos w'
            omega

/-- Proof of Theorem 44 (`thm:supersmall`), (B): the monomials of weights `3` and `4` which occur in
the proof: `x_1 y_1`, `y_1 x_1`, `y_1 (y_2 y_3)`, `x_1 x_2`, `x_1 (y_1 y_2)`, `y_1 (x_1 y_2)`,
`y_1 (y_2 x_1)` and `y_1 (y_2 (y_3 y_4))`, for arbitrary even `x_i` and odd `y_i`. -/
theorem monomials_two {x x' y y' y'' y''' : (Lab 1).Var} (hx : PL 1 x = 0) (hx' : PL 1 x' = 0)
    (hy : PL 1 y = 1) (hy' : PL 1 y' = 1) (hy'' : PL 1 y'' = 1) (hy''' : PL 1 y''' = 1) :
    SInf.rn [x, y] ∈ (Lab 1).tIdeal gen2 ∧ SInf.rn [y, x] ∈ (Lab 1).tIdeal gen2 ∧
    SInf.rn [y, y', y''] ∈ (Lab 1).tIdeal gen2 ∧ SInf.rn [x, x'] ∈ (Lab 1).tIdeal gen2 ∧
    SInf.rn [x, y, y'] ∈ (Lab 1).tIdeal gen2 ∧ SInf.rn [y, x, y'] ∈ (Lab 1).tIdeal gen2 ∧
    SInf.rn [y, y', x] ∈ (Lab 1).tIdeal gen2 ∧
    SInf.rn [y, y', y'', y'''] ∈ (Lab 1).tIdeal gen2 := by
  refine ⟨words_two' _ ?_, words_two' _ ?_, words_two' _ ?_, words_two' _ ?_, words_two' _ ?_,
    words_two' _ ?_, words_two' _ ?_, words_two' _ ?_⟩ <;>
    simp [wt, SDer.lw_even, SDer.lw_odd, hx, hx', hy, hy', hy'', hy''']

/-- Proof of Theorem 44 (`thm:supersmall`), (B): every monomial of weight at least `3` is a
consequence of the four polynomials. -/
theorem words_two (l : List (Lab 1).Var) (h : 3 ≤ wt l) :
    SInf.rn l ∈ (Lab 1).tIdeal gen2 := by
  exact words_two' l h

/-- Theorem 44 (`thm:supersmall`), (B):
`T(NF^s_2) = ⟨x_1 x_2, x_1 y_1, y_1 x_1, y_1 y_2 - y_2 y_1⟩^T`. -/
theorem thmB_gen : T (2 : ℕ) 1 = (Lab 1).tIdeal gen2 := by
  have hJ := isT_gen gen2
  refine le_antisymm ?_ ((Lab 1).tIdeal_le (isT_T _) gen2_sub)
  rw [SDer.thmC (by omega)]
  refine (Lab 1).tIdeal_le hJ ?_
  rintro f ((⟨m, x, σ, h, rfl⟩ | ⟨h, m, x, hx, hf⟩) | ⟨h, -⟩)
  · rw [mono_rn]
    exact words_two _ (by rw [(SDer.omega_eq x).2.2 σ]; omega)
  · rcases (weight_two le_rfl x hx hf).1 h with rfl | ⟨y, z, hy, hz, -, c, rfl⟩
    · exact Submodule.zero_mem _
    · have h1 := var_par y
      have h2 := var_par z
      rw [hy] at h1
      rw [hz] at h2
      exact Submodule.smul_mem _ _ (sub_U2 hJ
        ((Lab 1).subset_tIdeal _ (Or.inr (Or.inr (Or.inr rfl)))) h1 h2)
  · omega

theorem B1_all : SDer.U1 ∈ Ids (NF.isZinbielSuperalgebra ℂ (2 : ℕ)) ∧
    YX ∈ Ids (NF.isZinbielSuperalgebra ℂ (2 : ℕ)) ∧
    SDer.U2 ∈ Ids (NF.isZinbielSuperalgebra ℂ (2 : ℕ)) ∧
    U3 ∈ Ids (NF.isZinbielSuperalgebra ℂ (2 : ℕ)) := by
  have h0 : ∀ u ∈ NF.parity ℂ (2 : ℕ) 1, u = 0 := fun u hu => by
    rw [B1_ids.1] at hu
    exact (Submodule.mem_bot ℂ).1 hu
  refine ⟨U1_mem _ fun u _ v hv => by rw [h0 v hv, mul_zero],
    YX_mem _ fun u hu v _ => by rw [h0 u hu, zero_mul],
    U2_mem _ fun u hu v _ => by rw [h0 u hu, zero_mul, mul_zero],
    deg_three _ (fun u v w => (B_triple.1 u v w).2) U3_long⟩

/-- Theorem 44 (`thm:supersmall`), (B): the generating set is minimal. -/
theorem thmB_min : IsMinGen gen2 := by
  rintro f (rfl | rfl | rfl | rfl)
  · refine not_of_Ids (NF.isZinbielSuperalgebra ℂ (2 : ℕ)) ?_ B1_ids.2.2
    rintro g (rfl | rfl | rfl | rfl) h
    exacts [absurd rfl h, B1_all.1, B1_all.2.1, B1_all.2.2.1]
  · refine not_of_Ids B2_zinbiel ?_ B2_ids.2.2.2.2
    rintro g (rfl | rfl | rfl | rfl) h
    exacts [B2_ids.1, absurd rfl h, B2_ids.2.1, B2_ids.2.2.1]
  · refine not_of_Ids B3_zinbiel ?_ B3_ids.2.2.2.2
    rintro g (rfl | rfl | rfl | rfl) h
    exacts [B3_ids.1, B3_ids.2.1, absurd rfl h, B3_ids.2.2.1]
  · refine not_of_Ids B4_zinbiel ?_ B4_ids.2.2.2.2
    rintro g (rfl | rfl | rfl | rfl) h
    exacts [B4_ids.1, B4_ids.2.1, B4_ids.2.2.1, absurd rfl h]

/-! ### Theorem 44 (`thm:supersmall`), (C) -/

/-- Proof of Theorem 44 (`thm:supersmall`), (C): in `NF^s_3` we have `e_1 e_1 = e_2`,
`e_1 e_2 = e_3`, and all other products of the basis vectors vanish. -/
theorem nf3 : (e 1 : NFs ℂ (3 : ℕ)) * e 1 = e 2 ∧ (e 1 : NFs ℂ (3 : ℕ)) * e 2 = e 3 ∧
    ∀ i j, (i, j) ≠ (1, 1) → (i, j) ≠ (1, 2) → (e i : NFs ℂ (3 : ℕ)) * e j = 0 := by
  refine ⟨nfs_one _ le_rfl, nfs_one _ (by omega), fun i j h1 h2 => ?_⟩
  by_cases h : i = 0 ∨ j = 0 ∨ 3 < i + j
  · exact nfs_zero h
  · obtain ⟨rfl, rfl⟩ : i = 2 ∧ j = 1 := by
      have a1 : ¬ (i = 1 ∧ j = 1) := fun h => h1 (Prod.ext h.1 h.2)
      have a2 : ¬ (i = 1 ∧ j = 2) := fun h => h2 (Prod.ext h.1 h.2)
      omega
    rw [NFs.e_mul_e ℂ _ (by omega) le_rfl, show cNFs 2 1 = 0 by decide, Nat.cast_zero, zero_smul]

theorem ofFn_ones {x : Fin 3 ↪ (Lab 1).Var} (hx : ∀ i, PL 1 (x i) = 1)
    (σ : Equiv.Perm (Fin 3)) : Sup.coefS (List.ofFn fun j => lw (x (σ j))) = 1 := by
  simp only [SDer.lw_odd (hx _)]
  decide

theorem omega_three {x : Fin 3 ↪ (Lab 1).Var} (hx : ∀ i, PL 1 (x i) = 1) : omega x = 3 := by
  simp only [omega, SDer.lw_odd (hx _)]
  rfl

/-- The identities of `NF^s_3` in `P_{0,3}`. -/
theorem P03_iff (x : Fin 3 ↪ (Lab 1).Var) (hx : ∀ i, PL 1 (x i) = 1)
    (α : Equiv.Perm (Fin 3) → ℂ) : ∑ σ, α σ • mono x σ ∈ T (3 : ℕ) 1 ↔ ∑ σ, α σ = 0 := by
  constructor
  · intro h
    have h1 := crit (by omega) x (omega_three hx).le h
    simpa only [ofFn_ones hx, Nat.cast_one, mul_one] using h1
  · intro h
    have hP : ∑ σ, α σ • mono x σ ∈ P x :=
      Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (SDer.mono_mem x σ)
    refine (SDer.mem_T_iff_levels _ x hP).2 fun N hN k hk hs => ?_
    have hN' : N ≤ 3 := by exact_mod_cast hN
    have h1 : k = fun i => lw (x i) := by
      refine ((SDer.kappa_unique x).2 k).1 ⟨hk, le_antisymm ?_ (SDer.level_parity x hk).2⟩
      rw [omega_three hx, hs]
      exact hN'
    subst h1
    rw [SDer.cs_sum, ← h]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [SDer.cs_mono' (by omega) x σ (k := fun i => lw (x i)) fun i => SDer.lw_pos _,
      ofFn_ones hx, Nat.cast_one, mul_one]

/-- The variables `y_1, y_2, y_3`. -/
def yyy : Fin 3 ↪ (Lab 1).Var where
  toFun i := ((0, 1), (i : ℕ))
  inj' _ _ h := Fin.ext (congrArg Prod.snd h)

theorem U3_T : U3 ∈ T (3 : ℕ) 1 := by
  have h := (P03_iff yyy (fun _ => rfl)
    (fun σ => (if σ = 1 then 1 else 0) - if σ = Equiv.swap 0 1 then 1 else 0)).2 (by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' , Finset.sum_ite_eq']
      simp)
  simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  exact h

/-- Proof of Theorem 44 (`thm:supersmall`), (C): the four polynomials are identities of `NF^s_3`. -/
theorem gen3_sub : gen3 ⊆ T (3 : ℕ) 1 := by
  rintro f (rfl | rfl | rfl | rfl)
  · have h := SDer.thmA_monomial (n := 3) ((0, 0), 0) [((0, 0), 1)] (by decide)
    rw [← rn_basis] at h
    exact h
  · exact (SDer.U_mem _).1
  · exact (SDer.U_mem _).2
  · exact U3_T

/-- Proof of Theorem 44 (`thm:supersmall`), (C): the identities of `NF^s_3` in `P_{1,1}` are the
multiples of `x_1 y_1`. -/
theorem P11_three {x y : (Lab 1).Var} (hx : PL 1 x = 0) (hy : PL 1 y = 1) (a b : ℂ) :
    a • (FreeZ.var ℂ (PL 1) x * FreeZ.var ℂ (PL 1) y) +
      b • (FreeZ.var ℂ (PL 1) y * FreeZ.var ℂ (PL 1) x) ∈ T (3 : ℕ) 1 ↔ b = 0 := by
  have hx' := var_par x
  have hy' := var_par y
  rw [hx] at hx'
  rw [hy] at hy'
  have h1 := sub_U1 (isT_T (3 : ℕ)) (SDer.U_mem _).1 hx' hy'
  constructor
  · intro h
    let a : (Lab 1).Var → NFs ℂ (3 : ℕ) := fun z => if PL 1 z = 0 then e 2 else e 1
    have ha : ∀ z, a z ∈ NFs.parity ℂ (3 : ℕ) (PL 1 z) := fun z => by
      rcases Sup.zmod2 (PL 1 z) with h | h <;> simp only [a, h]
      · exact Submodule.subset_span ⟨2, by decide, rfl⟩
      · exact Submodule.subset_span ⟨1, by decide, rfl⟩
    have hv : ∀ z, FreeZ.evalLin (PL 1) a (FreeZ.var ℂ (PL 1) z) = a z := fun z =>
      FreeZ.evalLin_basis a z []
    have h2 := (SDer.mem_T _ _).1 h a ha
    have hm := FreeZ.evalLin_mul (NFs.isZinbielSuperalgebra ℂ (3 : ℕ)) ha
    rw [map_add, map_smul, map_smul, hm, hm, hv, hv, show a x = e 2 from ite_eq_left hx,
      show a y = e 1 from ite_eq_right (by rw [hy]; exact one_ne_zero), nf3.2.1,
      nf3.2.2 2 1 (by decide) (by decide), smul_zero, zero_add] at h2
    exact (smul_eq_zero.1 h2).resolve_right (Chain.e_ne_zero (by omega) le_rfl)
  · rintro rfl
    rw [zero_smul, add_zero]
    exact Submodule.smul_mem _ _ h1

/-- Proof of Theorem 44 (`thm:supersmall`), (C): all six right-normed monomials of `P_{0,3}` take
the value `e_3` at `(e_1, e_1, e_1)`, and the identities of `NF^s_3` in `P_{0,3}` are the
polynomials with zero sum of the coefficients. -/
theorem P03_three (x : Fin 3 ↪ (Lab 1).Var) (hx : ∀ i, PL 1 (x i) = 1) :
    (∀ (σ : Equiv.Perm (Fin 3)) (a : (Lab 1).Var → NFs ℂ (3 : ℕ)), (∀ i, a (x i) = e 1) →
      FreeZ.evalLin (PL 1) a (mono x σ) = e 3) ∧
    ∀ α : Equiv.Perm (Fin 3) → ℂ, ∑ σ, α σ • mono x σ ∈ T (3 : ℕ) 1 ↔ ∑ σ, α σ = 0 := by
  refine ⟨fun σ a ha => ?_, P03_iff x hx⟩
  rw [SDer.eval_mono _ (by omega) x σ (k := fun _ => 1) (fun _ => le_rfl) a ha,
    show Sup.coefS (List.ofFn fun _ : Fin 3 => 1) = 1 by decide, Nat.cast_one, one_smul]
  rfl

/-- Proof of Theorem 44 (`thm:supersmall`), (C): the polynomials of `P_{0,3}` with zero sum of the
coefficients are spanned by the polynomials `y (y' y'' - y'' y')` and
`y (y' y'') - y' (y y'')`, which are consequences of the four polynomials. -/
theorem P03_span (x : Fin 3 ↪ (Lab 1).Var) (hx : ∀ i, PL 1 (x i) = 1)
    (α : Equiv.Perm (Fin 3) → ℂ) (hα : ∑ σ, α σ = 0) :
    ∑ σ, α σ • mono x σ ∈ Submodule.span ℂ
      {f | ∃ σ : Equiv.Perm (Fin 3), f = mono x σ - mono x (σ * Equiv.swap 1 2) ∨
        f = mono x σ - mono x (σ * Equiv.swap 0 1)} ∧
    ∀ σ : Equiv.Perm (Fin 3), mono x σ - mono x (σ * Equiv.swap 1 2) =
        FreeZ.var ℂ (PL 1) (x (σ 0)) *
          (FreeZ.var ℂ (PL 1) (x (σ 1)) * FreeZ.var ℂ (PL 1) (x (σ 2)) -
            FreeZ.var ℂ (PL 1) (x (σ 2)) * FreeZ.var ℂ (PL 1) (x (σ 1))) ∧
      mono x σ - mono x (σ * Equiv.swap 1 2) ∈ (Lab 1).tIdeal gen3 ∧
      mono x σ - mono x (σ * Equiv.swap 0 1) =
        FreeZ.var ℂ (PL 1) (x (σ 0)) *
          (FreeZ.var ℂ (PL 1) (x (σ 1)) * FreeZ.var ℂ (PL 1) (x (σ 2))) -
        FreeZ.var ℂ (PL 1) (x (σ 1)) *
          (FreeZ.var ℂ (PL 1) (x (σ 0)) * FreeZ.var ℂ (PL 1) (x (σ 2))) ∧
      mono x σ - mono x (σ * Equiv.swap 0 1) ∈ (Lab 1).tIdeal gen3 := by
  have hJ := isT_gen gen3
  have g3 : SDer.U2 ∈ (Lab 1).tIdeal gen3 :=
    (Lab 1).subset_tIdeal _ (Or.inr (Or.inr (Or.inl rfl)))
  have g4 : U3 ∈ (Lab 1).tIdeal gen3 := (Lab 1).subset_tIdeal _ (Or.inr (Or.inr (Or.inr rfl)))
  have hv : ∀ i, FreeZ.var ℂ (PL 1) (x i) ∈ (Lab 1).parity ℂ 1 := fun i => by
    have := var_par (x i)
    rwa [hx i] at this
  have e1 : ∀ σ : Equiv.Perm (Fin 3), mono x σ - mono x (σ * Equiv.swap 1 2) =
      FreeZ.var ℂ (PL 1) (x (σ 0)) *
        (FreeZ.var ℂ (PL 1) (x (σ 1)) * FreeZ.var ℂ (PL 1) (x (σ 2)) -
          FreeZ.var ℂ (PL 1) (x (σ 2)) * FreeZ.var ℂ (PL 1) (x (σ 1))) := fun σ =>
    (mul_sub _ _ _).symm
  refine ⟨?_, fun σ => ⟨e1 σ, ?_, rfl, sub_U3 hJ g4 (hv _) (hv _) (hv _)⟩⟩
  · set W := Submodule.span ℂ {f | ∃ σ : Equiv.Perm (Fin 3),
      f = mono x σ - mono x (σ * Equiv.swap 1 2) ∨ f = mono x σ - mono x (σ * Equiv.swap 0 1)}
      with hW
    have a1 : ∀ σ, mono x σ - mono x (σ * Equiv.swap 1 2) ∈ W := fun σ =>
      Submodule.subset_span ⟨σ, Or.inl rfl⟩
    have a2 : ∀ σ, mono x σ - mono x (σ * Equiv.swap 0 1) ∈ W := fun σ =>
      Submodule.subset_span ⟨σ, Or.inr rfl⟩
    have hmul : ∀ s t : Equiv.Perm (Fin 3), (∀ σ, mono x σ - mono x (σ * s) ∈ W) →
        (∀ σ, mono x σ - mono x (σ * t) ∈ W) → ∀ σ, mono x σ - mono x (σ * (s * t)) ∈ W := by
      intro s t hs ht σ
      have := Submodule.add_mem _ (hs σ) (ht (σ * s))
      rwa [sub_add_sub_cancel, mul_assoc] at this
    have key : ∀ τ : Equiv.Perm (Fin 3), τ = Equiv.swap 1 2 * Equiv.swap 1 2 ∨
        τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
        τ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
        τ = Equiv.swap 0 1 * (Equiv.swap 1 2 * Equiv.swap 0 1) := by decide
    have hall : ∀ τ : Equiv.Perm (Fin 3), mono x 1 - mono x τ ∈ W := fun τ => by
      have : ∀ σ, mono x σ - mono x (σ * τ) ∈ W := by
        rcases key τ with h | h | h | h | h | h <;> rw [h]
        exacts [hmul _ _ a1 a1, a1, a2, hmul _ _ a1 a2, hmul _ _ a2 a1,
          hmul _ _ a2 (hmul _ _ a1 a2)]
      simpa only [one_mul] using this 1
    have h1 : ∑ σ, α σ • mono x σ = -∑ σ, α σ • (mono x 1 - mono x σ) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul, hα, zero_smul, zero_sub, neg_neg]
    rw [h1]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (hall σ))
  · rw [e1]
    exact hJ.mul_left _ _ (sub_U2 hJ g3 (hv _) (hv _))

/-- Proof of Theorem 44 (`thm:supersmall`), (C): the product of an even and a homogeneous element
lies in `J`; in particular, every monomial in which an even letter is not the last one lies
in `J`. -/
theorem even_left : (∀ {u v : (Lab 1).F ℂ} {p : ZMod 2}, u ∈ (Lab 1).parity ℂ 0 →
    v ∈ (Lab 1).parity ℂ p → u * v ∈ (Lab 1).tIdeal gen3) ∧
      ∀ (l₁ l₂ : List (Lab 1).Var) (z : (Lab 1).Var), PL 1 z = 0 → l₂ ≠ [] →
        SInf.rn (l₁ ++ z :: l₂) ∈ (Lab 1).tIdeal gen3 := by
  have hJ := isT_gen gen3
  have g1 : XX ∈ (Lab 1).tIdeal gen3 := (Lab 1).subset_tIdeal _ (Or.inl rfl)
  have g2 : SDer.U1 ∈ (Lab 1).tIdeal gen3 := (Lab 1).subset_tIdeal _ (Or.inr (Or.inl rfl))
  refine ⟨fun hu hv => even_left' hJ g1 g2 hu hv, fun l₁ l₂ z hz hl => ?_⟩
  obtain ⟨w, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  refine rn_append hJ _ _ (by simp) ?_
  have h1 := var_par z
  rw [hz] at h1
  obtain ⟨p, hp⟩ := rn_par (w :: l)
  exact even_left' hJ g1 g2 h1 hp

/-- Proof of Theorem 44 (`thm:supersmall`), (C): for odd `u_1, u_2` and even `V`,
`(u_1 u_2) V = u_1 (u_2 V) + u_1 (V u_2)`, where `(u_1 u_2) V` and `u_1 (V u_2)` lie in `J`; hence
`u_1 (u_2 V) ∈ J`. -/
theorem odd_odd_even {u₁ u₂ V : (Lab 1).F ℂ} (h1 : u₁ ∈ (Lab 1).parity ℂ 1)
    (h2 : u₂ ∈ (Lab 1).parity ℂ 1) (hV : V ∈ (Lab 1).parity ℂ 0) :
    u₁ * u₂ * V = u₁ * (u₂ * V) + u₁ * (V * u₂) ∧ u₁ * u₂ * V ∈ (Lab 1).tIdeal gen3 ∧
      u₁ * (V * u₂) ∈ (Lab 1).tIdeal gen3 ∧ u₁ * (u₂ * V) ∈ (Lab 1).tIdeal gen3 := by
  have hJ := isT_gen gen3
  have h0 := (FreeZ.isZinbielSuperalgebra ℂ (PL 1)).zinbiel h1 h2 hV
  rw [show ZinbielGradings.koszulSign 1 0 = 1 by decide, one_smul] at h0
  have h3 := even_left.1 (par_odd h1 h2) hV
  have h4 := hJ.mul_left u₁ _ (even_left.1 hV h2)
  refine ⟨h0, h3, h4, ?_⟩
  rw [eq_sub_of_add_eq h0.symm]
  exact Submodule.sub_mem _ h3 h4

/-- Proof of Theorem 44 (`thm:supersmall`), (C): a monomial of weight at least `4` has an even
letter which is not the last one, or it has a right factor `y_i (y_j x_l)` or
`y_i (y_j (y_k y_l))`. -/
theorem shape_four (l : List (Lab 1).Var) (h : 4 ≤ wt l) :
    (∃ l₁ l₂ z, l = l₁ ++ z :: l₂ ∧ PL 1 z = 0 ∧ l₂ ≠ []) ∨
    (∃ l₁ y y' x, l = l₁ ++ [y, y', x] ∧ PL 1 y = 1 ∧ PL 1 y' = 1 ∧ PL 1 x = 0) ∨
    ∃ l₁ y y' y'' y''', l = l₁ ++ [y, y', y'', y'''] ∧ PL 1 y = 1 ∧ PL 1 y' = 1 ∧
      PL 1 y'' = 1 ∧ PL 1 y''' = 1 := by
  have w0 : wt [] = 0 := rfl
  induction l with
  | nil => rw [w0] at h; omega
  | cons y t ih =>
    by_cases ht : 4 ≤ wt t
    · rcases ih ht with ⟨l₁, l₂, z, rfl, h1⟩ | ⟨l₁, a, b, c, rfl, h1⟩ | ⟨l₁, a, b, c, d, rfl, h1⟩
      · exact Or.inl ⟨y :: l₁, l₂, z, rfl, h1⟩
      · exact Or.inr (Or.inl ⟨y :: l₁, a, b, c, rfl, h1⟩)
      · exact Or.inr (Or.inr ⟨y :: l₁, a, b, c, d, rfl, h1⟩)
    · rw [SDer.wt_cons] at h
      rcases SDer.lw_cases y with hy | hy
      · refine Or.inl ⟨[], t, y, rfl, hy.1, ?_⟩
        rintro rfl
        rw [w0] at h
        omega
      · match t with
        | [] => rw [w0] at h; omega
        | [a] =>
          rw [SDer.wt_cons, w0] at h
          rcases SDer.lw_cases a with ha | ha <;> omega
        | [a, b] =>
          rw [SDer.wt_cons, SDer.wt_cons, w0] at h ht
          rcases SDer.lw_cases a with ha | ha
          · exact Or.inl ⟨[y], [b], a, rfl, ha.1, by simp⟩
          · rcases SDer.lw_cases b with hb | hb
            · exact Or.inr (Or.inl ⟨[], y, a, b, rfl, hy.1, ha.1, hb.1⟩)
            · omega
        | [a, b, c] =>
          rw [SDer.wt_cons, SDer.wt_cons, SDer.wt_cons, w0] at h ht
          have p1 := SDer.lw_pos a
          have p2 := SDer.lw_pos b
          have p3 := SDer.lw_pos c
          exact Or.inr (Or.inr ⟨[], y, a, b, c, rfl, hy.1,
            ((SDer.lw_cases a).resolve_left (by omega)).1,
            ((SDer.lw_cases b).resolve_left (by omega)).1,
            ((SDer.lw_cases c).resolve_left (by omega)).1⟩)
        | a :: b :: c :: d :: t =>
          rw [SDer.wt_cons, SDer.wt_cons, SDer.wt_cons, SDer.wt_cons] at ht
          have p1 := SDer.lw_pos a
          have p2 := SDer.lw_pos b
          have p3 := SDer.lw_pos c
          have p4 := SDer.lw_pos d
          omega

/-- Proof of Theorem 44 (`thm:supersmall`), (C): every monomial of weight at least `4` lies
in `J`. -/
theorem words_three (l : List (Lab 1).Var) (h : 4 ≤ wt l) :
    SInf.rn l ∈ (Lab 1).tIdeal gen3 := by
  have hJ := isT_gen gen3
  have hv : ∀ {z : (Lab 1).Var} {p : ZMod 2}, PL 1 z = p →
      FreeZ.var ℂ (PL 1) z ∈ (Lab 1).parity ℂ p := fun {z p} hz => hz ▸ var_par z
  rcases shape_four l h with ⟨l₁, l₂, z, rfl, h1, h2⟩ | ⟨l₁, a, b, c, rfl, h1, h2, h3⟩ |
    ⟨l₁, a, b, c, d, rfl, h1, h2, h3, h4⟩
  · exact even_left.2 l₁ l₂ z h1 h2
  · exact rn_append hJ _ _ (by simp) (odd_odd_even (hv h1) (hv h2) (hv h3)).2.2.2
  · exact rn_append hJ _ _ (by simp)
      (odd_odd_even (hv h1) (hv h2) (par_odd (hv h3) (hv h4))).2.2.2

/-- Theorem 44 (`thm:supersmall`), (C):
`T(NF^s_3) = ⟨x_1 x_2, x_1 y_1, y_1 y_2 - y_2 y_1, y_1 (y_2 y_3) - y_2 (y_1 y_3)⟩^T`. -/
theorem thmC_gen : T (3 : ℕ) 1 = (Lab 1).tIdeal gen3 := by
  have hJ := isT_gen gen3
  have g2 : SDer.U1 ∈ (Lab 1).tIdeal gen3 := (Lab 1).subset_tIdeal _ (Or.inr (Or.inl rfl))
  have hv : ∀ {z : (Lab 1).Var} {p : ZMod 2}, PL 1 z = p →
      FreeZ.var ℂ (PL 1) z ∈ (Lab 1).parity ℂ p := fun {z p} hz => hz ▸ var_par z
  refine le_antisymm ?_ ((Lab 1).tIdeal_le (isT_T _) gen3_sub)
  rw [SDer.thmC (by omega)]
  refine (Lab 1).tIdeal_le hJ ?_
  rintro f ((⟨m, x, σ, h, rfl⟩ | ⟨h, m, x, hx, hf⟩) | ⟨h, -⟩)
  · rw [mono_rn]
    exact words_three _ (by rw [(SDer.omega_eq x).2.2 σ]; omega)
  · by_cases h2 : omega x ≤ 2
    · rcases (weight_two (by omega) x h2 hf).1 h with rfl | ⟨y, z, hy, hz, -, c, rfl⟩
      · exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (sub_U2 hJ
          ((Lab 1).subset_tIdeal _ (Or.inr (Or.inr (Or.inl rfl)))) (hv hy) (hv hz))
    · have hm := omega_ge x
      rcases SDer.cases_P hf with ⟨-, rfl⟩ | ⟨hm1, α, hα⟩
      · exact Submodule.zero_mem _
      obtain rfl | rfl | rfl : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      · rw [one_var x hx hf h]
        exact Submodule.zero_mem _
      · rw [hα, Cyc.sum_perm_two, show mono x (Equiv.swap 0 1) = FreeZ.var ℂ (PL 1) (x 1) *
          FreeZ.var ℂ (PL 1) (x 0) from rfl, show mono x 1 = FreeZ.var ℂ (PL 1) (x 0) *
          FreeZ.var ℂ (PL 1) (x 1) from rfl] at h ⊢
        rw [omega, Fin.sum_univ_two] at hx h2
        rcases SDer.lw_cases (x 0) with h0 | h0 <;> rcases SDer.lw_cases (x 1) with h1 | h1
        · omega
        · rw [(P11_three h0.1 h1.1 _ _).1 h, zero_smul, add_zero]
          exact Submodule.smul_mem _ _ (sub_U1 hJ g2 (hv h0.1) (hv h1.1))
        · rw [add_comm] at h ⊢
          rw [(P11_three h1.1 h0.1 _ _).1 h, zero_smul, add_zero]
          exact Submodule.smul_mem _ _ (sub_U1 hJ g2 (hv h1.1) (hv h0.1))
        · omega
      · rw [omega, Fin.sum_univ_three] at hx
        have p0 := SDer.lw_pos (x 0)
        have p1 := SDer.lw_pos (x 1)
        have p2 := SDer.lw_pos (x 2)
        have hodd : ∀ i, PL 1 (x i) = 1 := by
          intro i
          refine ((SDer.lw_cases (x i)).resolve_left ?_).1
          fin_cases i <;> dsimp only <;> rintro ⟨-, h'⟩ <;> simp at h' <;> omega
        rw [hα] at h ⊢
        obtain ⟨a1, a2⟩ := P03_span x hodd α ((P03_iff x hodd α).1 h)
        refine (Submodule.span_le.2 ?_) a1
        rintro _ ⟨σ, rfl | rfl⟩
        exacts [(a2 σ).2.1, (a2 σ).2.2.2]
  · omega

/-- Proof of Theorem 44 (`thm:supersmall`), (C): in the superalgebra `B` of the proof of Theorem 23
(`thm:NFsZ`), (C), the even elements annihilate everything from the left, the even part has zero
square and the product of two odd elements is symmetric; `B` satisfies `x_1 x_2`, (U1), (U2), while
`y_1 (y_2 y_3) - y_2 (y_1 y_3)` takes the value `q_1 - q_2 ≠ 0` at `(u, v, w)`. -/
theorem B_ids : (∀ a ∈ (QTab ℂ).parity 0, ∀ b, a * b = 0) ∧
    (∀ a ∈ (QTab ℂ).parity 1, ∀ b ∈ (QTab ℂ).parity 1, a * b = b * a) ∧
    XX ∈ Ids (Sup.Q_isZinbiel (K := ℂ)) ∧ SDer.U1 ∈ Ids (Sup.Q_isZinbiel (K := ℂ)) ∧
    SDer.U2 ∈ Ids (Sup.Q_isZinbiel (K := ℂ)) ∧
    (QTab ℂ).e 0 * ((QTab ℂ).e 1 * (QTab ℂ).e 2) - (QTab ℂ).e 1 * ((QTab ℂ).e 0 * (QTab ℂ).e 2) =
      (QTab ℂ).e 3 - (QTab ℂ).e 4 ∧ (QTab ℂ).e 3 - (QTab ℂ).e 4 ≠ 0 ∧
    U3 ∉ Ids (Sup.Q_isZinbiel (K := ℂ)) := by
  have m1 : (QTab ℂ).e 1 * (QTab ℂ).e 2 = (QTab ℂ).e 6 := Sup.Q_mul 1 2
  have m2 : (QTab ℂ).e 0 * (QTab ℂ).e 6 = (QTab ℂ).e 3 := Sup.Q_mul 0 6
  have m3 : (QTab ℂ).e 0 * (QTab ℂ).e 2 = (QTab ℂ).e 7 := Sup.Q_mul 0 2
  have m4 : (QTab ℂ).e 1 * (QTab ℂ).e 7 = (QTab ℂ).e 4 := Sup.Q_mul 1 7
  have hv : (QTab ℂ).e 0 * ((QTab ℂ).e 1 * (QTab ℂ).e 2) -
      (QTab ℂ).e 1 * ((QTab ℂ).e 0 * (QTab ℂ).e 2) = (QTab ℂ).e 3 - (QTab ℂ).e 4 := by
    rw [m1, m2, m3, m4]
  have hne : (QTab ℂ).e 3 - (QTab ℂ).e 4 ≠ 0 := fun h =>
    absurd ((QTab ℂ).e.injective (sub_eq_zero.1 h)) (by decide)
  refine ⟨fun a ha b => Sup.Q_even_mul ha b, fun a ha b hb => Sup.Q_odd_comm ha hb,
    XX_mem _ fun u hu v _ => Sup.Q_even_mul hu v, U1_mem _ fun u hu v _ => Sup.Q_even_mul hu v,
    U2_mem _ fun u hu v hv => Sup.Q_odd_comm hu hv, hv, hne, fun h => hne ?_⟩
  rw [← hv]
  exact U3_eq _ h (Sup.Q_mem_parity 0) (Sup.Q_mem_parity 1) (Sup.Q_mem_parity 2)

/-- Theorem 44 (`thm:supersmall`), (C): the generating set is minimal. -/
theorem thmC_min : IsMinGen gen3 := by
  rintro f (rfl | rfl | rfl | rfl)
  · refine not_of_Ids (NF.isZinbielSuperalgebra ℂ (2 : ℕ)) ?_ B1_ids.2.2
    rintro g (rfl | rfl | rfl | rfl) h
    exacts [absurd rfl h, B1_all.1, B1_all.2.2.1, B1_all.2.2.2]
  · refine not_of_Ids B2_zinbiel ?_ B2_ids.2.2.2.2
    rintro g (rfl | rfl | rfl | rfl) h
    exacts [B2_ids.1, absurd rfl h, B2_ids.2.2.1, B2_ids.2.2.2.1 U3_long]
  · refine not_of_Ids B4_zinbiel ?_ B4_ids.2.2.2.2
    rintro g (rfl | rfl | rfl | rfl) h
    exacts [B4_ids.1, B4_ids.2.1, absurd rfl h, B4_ids.2.2.2.1 U3_long]
  · refine not_of_Ids (Sup.Q_isZinbiel (K := ℂ)) ?_ B_ids.2.2.2.2.2.2.2
    rintro g (rfl | rfl | rfl | rfl) h
    exacts [B_ids.2.2.1, B_ids.2.2.2.1, B_ids.2.2.2.2.1, absurd rfl h]

end SSm

end ZinbielGradedIdentities
