/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.NFsInf
import ZinbielGradedIdentities.Derivation

/-!
# Identities of the superalgebras `NF^s_n` (Lemma 42 (`lem:superder`), Theorem 43 (`thm:superord`))

* `SDer.omega`, `SDer.IsK`, `SDer.cs`, `SDer.Nq`: weights, the sets `K(p, q)`, the coefficients
  `c_f(k)` and the numbers `N_q(n)`;
* `SDer.D`, `SDer.D_mul`, `SDer.level_eq`, `SDer.van_pred`: Lemma 42;
* `SDer.thmA`, `SDer.thmA_rank`, `SDer.thmB`, `SDer.thmC`, `SDer.thmC_finite`, `SDer.thmD`,
  `SDer.thmD_poly`: Theorem 43.
-/

open Module Finset Polynomial

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

namespace SDer

open Chain (e)
open Sup (xv coefS Adm)
open SCyc (Lab PL T mono AdmPerm)
open ZinbielGradings (cNF cNFs leftPow)
open SMod (isoLin)

/-! ### Definitions -/

/-- The weight of a letter: `2` for an even and `1` for an odd letter. -/
def lw (z : (Lab 1).Var) : ℕ := if PL 1 z = 0 then 2 else 1

/-- Section 5: the weight of a monomial: `2p + q`, where `p` (resp. `q`) is the number of the even
(resp. odd) letters, counted with multiplicities. -/
def wt (l : List (Lab 1).Var) : ℕ := (l.map lw).sum

/-- The weight `ω = 2p + q` of the multilinear polynomials in `x_1, …, x_m`. -/
def omega {m : ℕ} (x : Fin m ↪ (Lab 1).Var) : ℕ := ∑ i, lw (x i)

/-- The number `q` of the odd variables among `x_1, …, x_m`. -/
def odds {m : ℕ} (x : Fin m ↪ (Lab 1).Var) : ℕ := (Finset.univ.filter fun i => PL 1 (x i) = 1).card

/-- The variables `x_1, …, x_p, y_1, …, y_q`. -/
def xy (p q : ℕ) : Fin (p + q) ↪ (Lab 1).Var where
  toFun := Fin.addCases (fun i : Fin p => (((0 : ZMod 1), (0 : ZMod 2)), (i : ℕ)))
    fun j : Fin q => (((0 : ZMod 1), (1 : ZMod 2)), (j : ℕ))
  inj' := by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Fin.addCases_left, Fin.addCases_right] <;> intro h
    · exact congrArg _ (Fin.ext (congrArg Prod.snd h))
    · exact absurd (congrArg (fun z => z.1.2) h) zero_ne_one
    · exact absurd (congrArg (fun z => z.1.2) h) one_ne_zero
    · exact congrArg _ (Fin.ext (congrArg Prod.snd h))

/-- Section 5: the multilinear component of `F` in `x_1, …, x_m`. -/
noncomputable abbrev P {m : ℕ} (x : Fin m ↪ (Lab 1).Var) : Submodule ℂ ((Lab 1).F ℂ) :=
  FreeZ.multilin ℂ (PL 1) x

/-- Section 5: `k ∈ K(p, q)`: `k_i ≥ 1`, and `k_i` has the parity of `x_i`. -/
def IsK {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (k : Fin m → ℕ) : Prop :=
  ∀ i, 1 ≤ k i ∧ (k i : ZMod 2) = PL 1 (x i)

/-- The substitution `x_i ↦ e_{k_i}` (and `z ↦ 0` for the other variables). -/
noncomputable def ev (n : ℕ∞) {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (k : Fin m → ℕ) :
    (Lab 1).Var → NFs ℂ n := Function.extend x (fun i => e (k i)) 0

/-- The coefficient of `e_N` in an element of `NF^s_∞`. -/
noncomputable def coeffN (N : ℕ) : NFs ℂ ⊤ →ₗ[ℂ] ℂ :=
  if h : 1 ≤ N then Finsupp.lapply ⟨N, h, le_top⟩ ∘ₗ (Chain.basis ℂ cNFs ⊤).repr.toLinearMap else 0

/-- Section 5: the number `c_f(k)`, defined by `f(e_{k_1}, …, e_{k_m}) = c_f(k) e_{|k|}` in
`NF^s_∞`. -/
noncomputable def cs {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (f : (Lab 1).F ℂ) (k : Fin m → ℕ) : ℂ :=
  coeffN (∑ i, k i) (FreeZ.evalLin (PL 1) (ev ⊤ x k) f)

/-- Section 5: `c_f` vanishes on the level `N`. -/
def Vanishes {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (f : (Lab 1).F ℂ) (N : ℕ) : Prop :=
  ∀ k, IsK x k → ∑ i, k i = N → cs x f k = 0

/-- Section 5: the number `N_q(n) ∈ {n - 1, n}` with `N_q(n) ≡ q (mod 2)`. -/
def Nq (q n : ℕ) : ℕ := if n % 2 = q % 2 then n else n - 1

/-- Lemma 42 (`lem:superder`): `μ_{2a} = a(a+1)`, `μ_{2a+1} = (a+1)²`. -/
def mu (k : ℕ) : ℕ := if k % 2 = 0 then k / 2 * (k / 2 + 1) else (k / 2 + 1) ^ 2

/-- Lemma 42 (`lem:superder`): the linear map `D(e_{2a}) = a(a+1) e_{2a+2}`,
`D(e_{2a+1}) = (a+1)² e_{2a+3}` of `NF^s_∞`. -/
noncomputable def D : NFs ℂ ⊤ →ₗ[ℂ] NFs ℂ ⊤ :=
  (Chain.basis ℂ cNFs ⊤).constr ℂ fun k => (mu (k : ℕ) : ℂ) • e ((k : ℕ) + 2)

/-- The codimension `dim P_{p,q}/(P_{p,q} ∩ T(NF^s_n))`. -/
noncomputable def codim (n : ℕ∞) {m : ℕ} (x : Fin m ↪ (Lab 1).Var) : ℕ :=
  finrank ℂ (P x ⧸ (T n 1).submoduleOf (P x))

/-- Theorem 43 (`thm:superord`), (A): the matrix `(c_w(k))_{|k| = N, w}`, where
`w = [x_{σ(1)} ⋯ x_{σ(m)}]`. -/
noncomputable def levelMatrix {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (N : ℕ) :
    Matrix {k : Fin m → ℕ // IsK x k ∧ ∑ i, k i = N} (Equiv.Perm (Fin m)) ℂ :=
  fun k σ => cs x (mono x σ) k.1

/-- Section 5, (U1): `x_1 y_1`. -/
noncomputable def U1 : (Lab 1).F ℂ := xv ℂ 0 0 0 * xv ℂ 0 1 0

/-- Section 5, (U2): `y_1 y_2 - y_2 y_1`. -/
noncomputable def U2 : (Lab 1).F ℂ := xv ℂ 0 1 0 * xv ℂ 0 1 1 - xv ℂ 0 1 1 * xv ℂ 0 1 0

/-- Theorem 43 (`thm:superord`), (C): the multilinear monomials of the weights `n + 1` and `n + 2`,
the multilinear identities of weight at most `n` and, if `n = 1`, the polynomial `x`. -/
def genC (n : ℕ) : Set ((Lab 1).F ℂ) :=
  {f | ∃ (m : ℕ) (x : Fin m ↪ (Lab 1).Var) (σ : Equiv.Perm (Fin m)),
    (omega x = n + 1 ∨ omega x = n + 2) ∧ f = mono x σ} ∪
  {f | f ∈ T n 1 ∧ ∃ (m : ℕ) (x : Fin m ↪ (Lab 1).Var), omega x ≤ n ∧ f ∈ P x} ∪
  {f | n = 1 ∧ f = xv ℂ 0 0 0}

/-- The embedding of the free algebra into the free superalgebra, `x_i ↦ x_i` (even variables). -/
noncomputable def evF : (Cyc.Lab 1).F ℂ →ₗ[ℂ] (Lab 1).F ℂ :=
  FreeZ.evalLin (Cyc.PL 1) fun z => FreeZ.var ℂ (PL 1) (((0 : ZMod 1), (0 : ZMod 2)), z.2)

/-! ### Section 5: preliminaries -/

theorem adm_iff {n : ℕ∞} {a : (Lab 1).Var → NFs ℂ n} :
    (Lab 1).Admissible (NFs.Gam ℂ n 1) a ↔ ∀ z, a z ∈ NFs.parity ℂ n (PL 1 z) := by
  refine forall_congr' fun z => ?_
  rw [SCyc.supercyc_C_one]

/-- Section 5: the identities of the superalgebra `NF^s_n`: `f(a_1, …, a_m) = 0` for all `a_i` of
the parities of the variables. -/
theorem mem_T (n : ℕ∞) (f : (Lab 1).F ℂ) : f ∈ T n 1 ↔ ∀ a : (Lab 1).Var → NFs ℂ n,
    (∀ z, a z ∈ NFs.parity ℂ n (PL 1 z)) → FreeZ.evalLin (PL 1) a f = 0 := by
  exact forall_congr' fun a => imp_congr_left adm_iff

/-- Section 5: (U1), (U2) generate `T(NF^s_∞)`. -/
theorem U_generate : T ⊤ 1 = (Lab 1).tIdeal {U1, U2} := by
  rw [SInf.remark_one]
  rfl

/-- Section 5: (U1), (U2) are identities of every `NF^s_n`, `1 ≤ n ≤ ∞`. -/
theorem U_mem (n : ℕ∞) : U1 ∈ T n 1 ∧ U2 ∈ T n 1 := by
  exact ⟨SCyc.evenOdd_mem n 1 ⟨0, 0, rfl⟩, SCyc.oddComm_mem n 1 ⟨0, 0, rfl⟩⟩

theorem lw_even {z : (Lab 1).Var} (h : PL 1 z = 0) : lw z = 2 := ite_eq_left h

theorem lw_odd {z : (Lab 1).Var} (h : PL 1 z = 1) : lw z = 1 :=
  ite_eq_right fun h' => one_ne_zero (h.symm.trans h')

theorem lw_cases (z : (Lab 1).Var) : (PL 1 z = 0 ∧ lw z = 2) ∨ (PL 1 z = 1 ∧ lw z = 1) := by
  rcases Sup.zmod2 (PL 1 z) with h | h
  · exact Or.inl ⟨h, lw_even h⟩
  · exact Or.inr ⟨h, lw_odd h⟩

theorem lw_pos (z : (Lab 1).Var) : 1 ≤ lw z := by
  rcases lw_cases z with h | h <;> omega

theorem lw_le {z : (Lab 1).Var} {k : ℕ} (hk : 1 ≤ k) (h : (k : ZMod 2) = PL 1 z) : lw z ≤ k := by
  rcases lw_cases z with ⟨h0, h1⟩ | ⟨-, h1⟩
  · rw [h0, ZMod.natCast_eq_zero_iff_even] at h
    obtain ⟨j, rfl⟩ := h
    omega
  · omega

theorem wt_cons (z : (Lab 1).Var) (l : List (Lab 1).Var) : wt (z :: l) = lw z + wt l := by
  rw [wt, List.map_cons, List.sum_cons, wt]

theorem mem_tail_lw {n : ℕ∞} {z : (Lab 1).Var} {u : NFs ℂ n}
    (hu : u ∈ NFs.parity ℂ n (PL 1 z)) : u ∈ Chain.tail ℂ cNFs n (lw z) := by
  refine (Submodule.span_le.2 ?_ : NFs.parity ℂ n (PL 1 z) ≤ _) hu
  rintro _ ⟨k, hk, rfl⟩
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · rw [Chain.e_eq_zero (Or.inl rfl)]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨k, lw_le h0 hk, rfl⟩

/-- Section 5: every value of a monomial of weight `ω` on homogeneous elements lies in
`⟨e_ω, e_{ω+1}, …⟩`. -/
theorem value_mem (n : ℕ∞) (y : (Lab 1).Var) (l : List (Lab 1).Var) (a : (Lab 1).Var → NFs ℂ n)
    (ha : ∀ z, a z ∈ NFs.parity ℂ n (PL 1 z)) :
    FreeZ.evalLin (PL 1) a (FreeZ.basis ℂ (PL 1) (y, l)) ∈
      Submodule.span ℂ {u : NFs ℂ n | ∃ k, wt (y :: l) ≤ k ∧ u = e k} := by
  change _ ∈ Chain.tail ℂ cNFs n (wt (y :: l))
  rw [FreeZ.evalLin_basis]
  induction l generalizing y with
  | nil =>
    rw [wt_cons]
    exact mem_tail_lw (ha y)
  | cons z l ih =>
    rw [wt_cons, List.map_cons, rnorm_cons]
    exact SCyc.tail_mul (lw_pos y) (by rw [wt_cons]; have := lw_pos z; omega)
      (mem_tail_lw (ha y)) (ih z)

theorem xy_left {p q : ℕ} (i : Fin p) :
    xy p q (Fin.castAdd q i) = (((0 : ZMod 1), (0 : ZMod 2)), (i : ℕ)) := by
  exact Fin.addCases_left (motive := fun _ => (ZMod 1 × ZMod 2) × ℕ)
    (left := fun i : Fin p => (((0 : ZMod 1), (0 : ZMod 2)), (i : ℕ)))
    (right := fun j : Fin q => (((0 : ZMod 1), (1 : ZMod 2)), (j : ℕ))) i

theorem xy_right {p q : ℕ} (j : Fin q) :
    xy p q (Fin.natAdd p j) = (((0 : ZMod 1), (1 : ZMod 2)), (j : ℕ)) := by
  exact Fin.addCases_right (motive := fun _ => (ZMod 1 × ZMod 2) × ℕ)
    (left := fun i : Fin p => (((0 : ZMod 1), (0 : ZMod 2)), (i : ℕ)))
    (right := fun j : Fin q => (((0 : ZMod 1), (1 : ZMod 2)), (j : ℕ))) j

theorem xy_left_par {p q : ℕ} (i : Fin p) : PL 1 (xy p q (Fin.castAdd q i)) = 0 := by
  rw [xy_left]
  rfl

theorem xy_right_par {p q : ℕ} (j : Fin q) : PL 1 (xy p q (Fin.natAdd p j)) = 1 := by
  rw [xy_right]
  rfl

/-- Section 5: the variables `x_1, …, x_p, y_1, …, y_q`: the weight is `2p + q`, there are `q` odd
variables, and `K(p, q)` consists of the `k` with `k_i ≥ 1`, `k_i` even for `i ≤ p` and odd for
`i > p`. -/
theorem xy_spec (p q : ℕ) : omega (xy p q) = 2 * p + q ∧ odds (xy p q) = q ∧
    ∀ k : Fin (p + q) → ℕ, IsK (xy p q) k ↔
      (∀ i, 1 ≤ k i) ∧ (∀ i : Fin p, Even (k (Fin.castAdd q i))) ∧
        ∀ j : Fin q, Odd (k (Fin.natAdd p j)) := by
  refine ⟨?_, ?_, fun k => ⟨fun h => ⟨fun i => (h i).1, fun i => ?_, fun j => ?_⟩, ?_⟩⟩
  · rw [omega, Fin.sum_univ_add]
    simp only [lw_even (xy_left_par _), lw_odd (xy_right_par _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  · rw [odds, Finset.card_filter, Fin.sum_univ_add]
    simp only [xy_left_par, xy_right_par, zero_ne_one, ite_false, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_zero, mul_one, zero_add]
  · exact ZMod.natCast_eq_zero_iff_even.1 ((h _).2.trans (xy_left_par i))
  · exact ZMod.natCast_eq_one_iff_odd.1 ((h _).2.trans (xy_right_par j))
  · rintro ⟨h1, h2, h3⟩ i
    refine ⟨h1 i, ?_⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [xy_left_par]
      exact ZMod.natCast_eq_zero_iff_even.2 (h2 i)
    · rw [xy_right_par]
      exact ZMod.natCast_eq_one_iff_odd.2 (h3 j)

/-- Section 5: `ω = 2p + q`, where `p + q = m`. -/
theorem omega_eq {m : ℕ} (x : Fin m ↪ (Lab 1).Var) : omega x = 2 * (m - odds x) + odds x ∧
    odds x ≤ m ∧ ∀ σ : Equiv.Perm (Fin m), wt (List.ofFn fun j => x (σ j)) = omega x := by
  have h1 : odds x ≤ m := (Finset.card_filter_le _ _).trans (by simp)
  have h2 : omega x + odds x = 2 * m := by
    rw [omega, odds, Finset.card_filter, ← Finset.sum_add_distrib]
    have h3 : ∀ i, lw (x i) + (if PL 1 (x i) = 1 then 1 else 0) = 2 := fun i => by
      rcases lw_cases (x i) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h', h] <;> simp
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  refine ⟨by omega, h1, fun σ => ?_⟩
  rw [wt, List.map_ofFn, List.sum_ofFn]
  exact Equiv.sum_comp σ fun i => lw (x i)

theorem cases_P {m : ℕ} {x : Fin m ↪ (Lab 1).Var} {f : (Lab 1).F ℂ} (hf : f ∈ P x) :
    (m = 0 ∧ f = 0) ∨
      (1 ≤ m ∧ ∃ α : Equiv.Perm (Fin m) → ℂ, f = ∑ σ, α σ • mono x σ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [P, FreeZ.multilin_zero] at hf
    exact Or.inl ⟨rfl, (Submodule.mem_bot ℂ).1 hf⟩
  · obtain ⟨b, hb⟩ := SCyc.mono_basis hm x
    refine Or.inr ⟨hm, fun σ => b.repr ⟨f, hf⟩ σ, ?_⟩
    have h := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
    rw [Submodule.coe_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun σ _ => ?_)
    rw [Submodule.coe_smul, hb]

theorem mono_mem {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (σ : Equiv.Perm (Fin m)) :
    mono x σ ∈ P x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [mono, List.ofFn_zero]
    exact Submodule.zero_mem _
  · obtain ⟨b, hb⟩ := SCyc.mono_basis hm x
    rw [← hb]
    exact Subtype.property _

/-- The value of a right-normed monomial in any algebra. -/
theorem eval_mono_word {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A] {m : ℕ}
    (x : Fin m ↪ (Lab 1).Var) (σ : Equiv.Perm (Fin m)) (a : (Lab 1).Var → A) :
    FreeZ.evalLin (PL 1) a (mono x σ) = rnormList (List.ofFn fun j => a (x (σ j))) := by
  cases m with
  | zero =>
    rw [mono, List.ofFn_zero, List.ofFn_zero]
    exact map_zero _
  | succ m =>
    have h : mono x σ =
        FreeZ.basis ℂ (PL 1) (x (σ 0), List.ofFn fun j : Fin m => x (σ j.succ)) := by
      rw [FreeZ.basis_eq_rnorm, List.map_ofFn, mono, List.ofFn_succ]
      rfl
    rw [h, FreeZ.evalLin_basis, List.map_ofFn, List.ofFn_succ]
    rfl

theorem eval_mono (n : ℕ∞) {m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab 1).Var)
    (σ : Equiv.Perm (Fin m)) {k : Fin m → ℕ} (hk : ∀ i, 1 ≤ k i) (a : (Lab 1).Var → NFs ℂ n)
    (ha : ∀ i, a (x i) = e (k i)) : FreeZ.evalLin (PL 1) a (mono x σ) =
      ((coefS (List.ofFn fun j => k (σ j)) : ℕ) : ℂ) • e (∑ i, k i) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h := Sup.rnorm_e (K := ℂ) n (k (σ 0)) (List.ofFn fun j : Fin m => k (σ j.succ)) (by
    intro b hb
    rw [← List.ofFn_succ (f := fun j => k (σ j))] at hb
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hb
    exact hk _)
  rw [← List.ofFn_succ (f := fun j => k (σ j)), List.sum_ofFn, Equiv.sum_comp σ k,
    List.map_ofFn] at h
  rw [eval_mono_word, ← h, List.ofFn_succ]
  simp only [ha]
  rfl

theorem ev_apply (n : ℕ∞) {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (k : Fin m → ℕ) (i : Fin m) :
    ev n x k (x i) = e (k i) := x.injective.extend_apply _ _ _

theorem ev_mem (n : ℕ∞) {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {k : Fin m → ℕ} (hk : IsK x k)
    (z : (Lab 1).Var) : ev n x k z ∈ NFs.parity ℂ n (PL 1 z) := by
  by_cases hz : ∃ i, x i = z
  · obtain ⟨i, rfl⟩ := hz
    rw [ev_apply, ← (hk i).2]
    exact Chain.e_mem_superParity _
  · rw [ev, Function.extend_apply' _ _ _ hz]
    exact Submodule.zero_mem _

theorem coeffN_e {N : ℕ} (hN : 1 ≤ N) : coeffN N (e N) = 1 := by
  rw [coeffN, dite_eq_left hN]
  change (Chain.basis ℂ cNFs ⊤).repr (e N) ⟨N, hN, le_top⟩ = 1
  rw [Chain.basis_repr_e (⟨N, hN, le_top⟩ : Idx ⊤), Finsupp.single_eq_same]

theorem cs_zero {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (k : Fin m → ℕ) : cs x 0 k = 0 := by
  rw [cs, map_zero, map_zero]

theorem cs_sum {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (α : Equiv.Perm (Fin m) → ℂ) (k : Fin m → ℕ) :
    cs x (∑ σ, α σ • mono x σ) k = ∑ σ, α σ * cs x (mono x σ) k := by
  simp only [cs, map_sum, map_smul, smul_eq_mul]

theorem sum_pos' {m : ℕ} (hm : 1 ≤ m) {k : Fin m → ℕ} (hk : ∀ i, 1 ≤ k i) : 1 ≤ ∑ i, k i :=
  (hk ⟨0, by omega⟩).trans
    (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

theorem cs_mono' {m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab 1).Var) (σ : Equiv.Perm (Fin m))
    {k : Fin m → ℕ} (hk : ∀ i, 1 ≤ k i) :
    cs x (mono x σ) k = ((coefS (List.ofFn fun j => k (σ j)) : ℕ) : ℂ) := by
  rw [cs, eval_mono ⊤ hm x σ hk _ (ev_apply ⊤ x k), map_smul, coeffN_e (sum_pos' hm hk),
    smul_eq_mul, mul_one]

/-- Section 5: `f(e_{k_1}, …, e_{k_m}) = c_f(k) e_{|k|}` for `f ∈ P_{p,q}` and `k ∈ K(p, q)`, in
`NF^s_n` for every `n ≤ ∞`. -/
theorem cs_spec (n : ℕ∞) {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    {k : Fin m → ℕ} (hk : IsK x k) (a : (Lab 1).Var → NFs ℂ n) (ha : ∀ i, a (x i) = e (k i)) :
    FreeZ.evalLin (PL 1) a f = cs x f k • e (∑ i, k i) := by
  rcases cases_P hf with ⟨-, rfl⟩ | ⟨hm, α, rfl⟩
  · rw [map_zero, cs_zero, zero_smul]
  · rw [map_sum, cs_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_smul, eval_mono n hm x σ (fun i => (hk i).1) a ha, cs_mono' hm x σ fun i => (hk i).1,
      smul_smul]

/-- Section 5: `|k| ≡ q (mod 2)` and `|k| ≥ 2p + q` for `k ∈ K(p, q)`. -/
theorem level_parity {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {k : Fin m → ℕ} (hk : IsK x k) :
    ∑ i, k i ≡ odds x [MOD 2] ∧ omega x ≤ ∑ i, k i := by
  refine ⟨(ZMod.natCast_eq_natCast_iff _ _ _).1 ?_, ?_⟩
  · rw [odds, Finset.card_filter, Nat.cast_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hk i).2]
    rcases Sup.zmod2 (PL 1 (x i)) with h | h <;> rw [h] <;> simp
  · exact Finset.sum_le_sum fun i _ => lw_le (hk i).1 (hk i).2

/-- The product `[a_0 a_1 ⋯ a_m]` as a multilinear map. -/
noncomputable def mulWA (A : Type*) [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] :
    (m : ℕ) → MultilinearMap (RingHom.id ℂ) (fun _ : Fin (m + 1) => A) A
  | 0 => MultilinearMap.ofSubsingleton (ι := Fin 1) (RingHom.id ℂ) _ _ 0 LinearMap.id
  | m + 1 => LinearMap.uncurryLeft (M := fun _ : Fin (m + 1 + 1) => A)
      { toFun := fun a => (LinearMap.mulLeft ℂ a).compMultilinearMap (mulWA A m)
        map_add' := fun a b => by ext v; simp [add_mul]
        map_smul' := fun c a => by ext v; exact smul_mul_assoc c a _ }

theorem mulWA_apply (A : Type*) [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] (m : ℕ) (b : Fin (m + 1) → A) :
    mulWA A m b = rnormList (List.ofFn b) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, ← Cyc.evalWord_eq_rnormList, IntegralModel.evalWord_cons_ofFn,
      Cyc.evalWord_eq_rnormList, ← ih]
    rfl

/-- The values of a multilinear polynomial are given by a multilinear map. -/
theorem exists_lin (A : Type*) [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) :
    ∃ F : MultilinearMap (RingHom.id ℂ) (fun _ : Fin m => A) A,
      ∀ a : (Lab 1).Var → A, FreeZ.evalLin (PL 1) a f = F fun i => a (x i) := by
  rcases cases_P hf with ⟨-, rfl⟩ | ⟨hm, α, rfl⟩
  · exact ⟨0, fun a => map_zero _⟩
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine ⟨∑ σ, α σ • (mulWA A m).domDomCongr σ, fun a => ?_⟩
    simp only [map_sum, map_smul, eval_mono_word, sum_apply, smul_apply,
      MultilinearMap.domDomCongr_apply, mulWA_apply]

/-- Section 5: `f ∈ P_{p,q}` is an identity of `NF^s_n` iff `c_f` vanishes on all levels `N ≤ n`. -/
theorem mem_T_iff_levels (n : ℕ∞) {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ}
    (hf : f ∈ P x) : f ∈ T n 1 ↔ ∀ N : ℕ, (N : ℕ∞) ≤ n → Vanishes x f N := by
  constructor
  · rintro h N hN k hk rfl
    rcases cases_P hf with ⟨-, rfl⟩ | ⟨hm, -⟩
    · exact cs_zero x k
    · have h1 := (mem_T n f).1 h _ (ev_mem n x hk)
      rw [cs_spec n x hf hk _ (ev_apply n x k)] at h1
      exact (smul_eq_zero.1 h1).resolve_right
        (Chain.e_ne_zero (sum_pos' hm fun i => (hk i).1) hN)
  · intro h
    refine (mem_T n f).2 fun a ha => ?_
    obtain ⟨F, hF⟩ := exists_lin (NFs ℂ n) x hf
    have hmem := Cyc.multilinear_mem F
      (fun i => {u | ∃ k : ℕ, 1 ≤ k ∧ (k : ZMod 2) = PL 1 (x i) ∧ u = e k}) ⊥ (by
        intro b hb
        choose k h1 h2 h3 using hb
        have hk : IsK x k := fun i => ⟨h1 i, h2 i⟩
        have h4 : b = fun i => ev n x k (x i) := funext fun i => by rw [ev_apply, h3]
        rw [Submodule.mem_bot, h4, ← hF, cs_spec n x hf hk _ (ev_apply n x k)]
        by_cases hN : ((∑ i, k i : ℕ) : ℕ∞) ≤ n
        · rw [h _ hN k hk rfl, zero_smul]
        · rw [Chain.e_eq_zero (Or.inr (not_le.1 hN)), smul_zero]) (fun i => a (x i)) (fun i => by
          refine (Submodule.span_le.2 ?_ : NFs.parity ℂ n (PL 1 (x i)) ≤ _) (ha (x i))
          rintro _ ⟨k, hk, rfl⟩
          rcases Nat.eq_zero_or_pos k with rfl | h0
          · rw [Chain.e_eq_zero (Or.inl rfl)]
            exact Submodule.zero_mem _
          · exact Submodule.subset_span ⟨k, h0, hk, rfl⟩)
    rw [hF]
    exact (Submodule.mem_bot ℂ).1 hmem

/-- Section 5: `N_q(n)` is the only element of `{n - 1, n}` which is congruent to `q` modulo `2`. -/
theorem Nq_spec {n : ℕ} (hn : 1 ≤ n) (q N : ℕ) :
    ((N = n - 1 ∨ N = n) ∧ N ≡ q [MOD 2]) ↔ N = Nq q n := by
  unfold Nat.ModEq Nq
  split_ifs <;> omega

/-! ### Lemma 42 (`lem:superder`) -/

theorem mu_even (a : ℕ) : mu (2 * a) = a * (a + 1) := by
  rw [mu, ite_eq_left (by omega), show 2 * a / 2 = a by omega]

theorem mu_odd (a : ℕ) : mu (2 * a + 1) = (a + 1) ^ 2 := by
  rw [mu, ite_eq_right (by omega), show (2 * a + 1) / 2 = a by omega]

theorem D_e (k : ℕ) : D (e k) = (mu k : ℂ) • e (k + 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Chain.e_eq_zero (Or.inl rfl), map_zero, show mu 0 = 0 from rfl, Nat.cast_zero, zero_smul]
  · have h : (e k : NFs ℂ ⊤) = Chain.basis ℂ cNFs ⊤ ⟨k, hk, le_top⟩ :=
      Chain.e_eq_basis (K := ℂ) (c := cNFs) (⟨k, hk, le_top⟩ : Idx ⊤)
    rw [h, D, Basis.constr_basis]

/-- Lemma 42 (`lem:superder`): `D(e_{2a}) = a(a+1) e_{2a+2}` and `D(e_{2a+1}) = (a+1)² e_{2a+3}`. -/
theorem D_basis : (∀ a : ℕ, 1 ≤ a → D (e (2 * a)) = (a * (a + 1) : ℂ) • e (2 * a + 2)) ∧
    ∀ a : ℕ, D (e (2 * a + 1)) = ((a + 1) ^ 2 : ℂ) • e (2 * a + 3) := by
  refine ⟨fun a _ => ?_, fun a => ?_⟩
  · rw [D_e, mu_even]
    push_cast
    rfl
  · rw [D_e, mu_odd]
    push_cast
    rfl

/-- Lemma 42 (`lem:superder`): `D` is even. -/
theorem D_even (p : ZMod 2) {a : NFs ℂ ⊤} (ha : a ∈ NFs.parity ℂ ⊤ p) :
    D a ∈ NFs.parity ℂ ⊤ p := by
  induction ha using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul c x _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    rw [D_e]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨k + 2, ?_, rfl⟩)
    rw [Nat.cast_add, hk, show ((2 : ℕ) : ZMod 2) = 0 from rfl, add_zero]

/-- Proof of Lemma 42 (`lem:superder`): `u² (u^a/a!)' = a(a+1) u^{a+1}/(a+1)!` and
`u (u · u^a/a!)' = (a+1)² u^{a+1}/(a+1)!`. -/
theorem model_basis (a : ℕ) :
    (X ^ 2 * derivative (C ((a.factorial : ℂ)⁻¹) * X ^ a) : ℂ[X]) =
      C (a * (a + 1) : ℂ) * (C (((a + 1).factorial : ℂ)⁻¹) * X ^ (a + 1)) ∧
    (X * derivative (X * (C ((a.factorial : ℂ)⁻¹) * X ^ a)) : ℂ[X]) =
      C ((a + 1) ^ 2 : ℂ) * (C (((a + 1).factorial : ℂ)⁻¹) * X ^ (a + 1)) := by
  have h0 : ∀ a : ℕ, (a.factorial : ℂ) ≠ 0 := fun a => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h1 : ∀ a : ℕ, ((a : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero
  constructor
  · rcases a with _ | a
    · simp
    · rw [derivative_C_mul_X_pow, mul_left_comm, ← pow_add, ← mul_assoc, ← C_mul,
        show 2 + (a + 1 - 1) = a + 1 + 1 by omega]
      congr 2
      rw [Nat.factorial_succ (a + 1)]
      have := h0 (a + 1)
      have := h1 (a + 1)
      push_cast at *
      field_simp
  · rw [mul_left_comm X, ← pow_succ', derivative_C_mul_X_pow, mul_left_comm, ← pow_succ',
      ← mul_assoc, ← C_mul, show a + 1 - 1 + 1 = a + 1 by omega]
    congr 2
    rw [Nat.factorial_succ]
    have := h0 a
    have := h1 a
    push_cast at *
    field_simp

/-- The polynomial `f` of the element `f + θ g` of the model. -/
noncomputable def pE : SMod.SModel ℂ →ₗ[ℂ] ℂ[X] where
  toFun x := IntegralModel.PModel.toPoly ℂ x.1
  map_add' x y := IntegralModel.PModel.toPoly_add ℂ x.1 y.1
  map_smul' c x := IntegralModel.PModel.toPoly_smul ℂ c x.1

/-- The polynomial `g` of the element `f + θ g` of the model. -/
noncomputable def pO : SMod.SModel ℂ →ₗ[ℂ] ℂ[X] where
  toFun x := x.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pE_even {a : ℕ} (ha : 1 ≤ a) : pE (isoLin ℂ (e (2 * a))) =
    C ((a.factorial : ℂ)⁻¹) * X ^ a ∧ pO (isoLin ℂ (e (2 * a))) = 0 := by
  rw [SMod.isoLin_even ℂ ha]
  exact ⟨IntegralModel.PModel.toPoly_mon ℂ ha, rfl⟩

theorem pE_odd (a : ℕ) : pE (isoLin ℂ (e (2 * a + 1))) = 0 ∧
    pO (isoLin ℂ (e (2 * a + 1))) = C ((a.factorial : ℂ)⁻¹) * X ^ a := by
  rw [SMod.isoLin_odd ℂ a]
  exact ⟨(IntegralModel.PModel.toPolyLin ℂ).map_zero, rfl⟩

/-- Proof of Lemma 42 (`lem:superder`): in the model `𝓔 ⊕ 𝓞` we have `D(f) = u² f'` and
`D(θ g) = θ u (u g)'`. -/
theorem D_model (a : NFs ℂ ⊤) :
    IntegralModel.PModel.toPoly ℂ (isoLin ℂ (D a)).1 =
      X ^ 2 * derivative (IntegralModel.PModel.toPoly ℂ (isoLin ℂ a).1) ∧
    (isoLin ℂ (D a)).2 = X * derivative (X * (isoLin ℂ a).2) := by
  have h1 : pE ∘ₗ (isoLin ℂ).toLinearMap ∘ₗ D = LinearMap.mulLeft ℂ (X ^ 2 : ℂ[X]) ∘ₗ
      derivative ∘ₗ pE ∘ₗ (isoLin ℂ).toLinearMap := by
    refine (Chain.basis ℂ cNFs ⊤).ext fun k => ?_
    rw [← Chain.e_eq_basis]
    change pE (isoLin ℂ (D (e k))) = X ^ 2 * derivative (pE (isoLin ℂ (e k)))
    have hk := k.2.1
    rcases Nat.even_or_odd' (k : ℕ) with ⟨a, ha | ha⟩ <;> rw [ha]
    · rw [D_basis.1 a (by omega), map_smul, map_smul, ← mul_add_one 2 a, (pE_even (by omega)).1,
        (pE_even (by omega)).1, (model_basis a).1, smul_eq_C_mul]
    · rw [D_basis.2 a, map_smul, map_smul, show 2 * a + 3 = 2 * (a + 1) + 1 by ring, (pE_odd _).1,
        (pE_odd _).1, smul_zero, map_zero, mul_zero]
  have h2 : pO ∘ₗ (isoLin ℂ).toLinearMap ∘ₗ D = LinearMap.mulLeft ℂ (X : ℂ[X]) ∘ₗ
      derivative ∘ₗ LinearMap.mulLeft ℂ (X : ℂ[X]) ∘ₗ pO ∘ₗ (isoLin ℂ).toLinearMap := by
    refine (Chain.basis ℂ cNFs ⊤).ext fun k => ?_
    rw [← Chain.e_eq_basis]
    change pO (isoLin ℂ (D (e k))) = X * derivative (X * pO (isoLin ℂ (e k)))
    have hk := k.2.1
    rcases Nat.even_or_odd' (k : ℕ) with ⟨a, ha | ha⟩ <;> rw [ha]
    · rw [D_basis.1 a (by omega), map_smul, map_smul, ← mul_add_one 2 a, (pE_even (by omega)).2,
        (pE_even (by omega)).2, smul_zero, mul_zero, map_zero, mul_zero]
    · rw [D_basis.2 a, map_smul, map_smul, show 2 * a + 3 = 2 * (a + 1) + 1 by ring, (pE_odd _).2,
        (pE_odd _).2, (model_basis a).2, smul_eq_C_mul]
  exact ⟨LinearMap.congr_fun h1 a, LinearMap.congr_fun h2 a⟩

/-- Proof of Lemma 42 (`lem:superder`): the computations for the products `(θ f) · g` and
`(θ f) · (θ g)`. -/
theorem model_leibniz (f g : ℂ[X]) :
    X * derivative (X * f) * g + f * (X ^ 2 * derivative g) = X * derivative (X * (f * g)) ∧
    X * derivative (X * f) * g + f * (X * derivative (X * g)) =
      derivative (X * f) * (X * g) + X * f * derivative (X * g) ∧
    derivative (X * f) * (X * g) + X * f * derivative (X * g) = derivative (X ^ 2 * f * g) ∧
    IntegralModel.formalInt ℂ (derivative (X ^ 2 * f * g)) = X ^ 2 * f * g ∧
    X ^ 2 * f * g = X ^ 2 * derivative (IntegralModel.formalInt ℂ (f * g)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [derivative_mul, derivative_X]
    ring
  · ring
  · simp only [derivative_mul, derivative_X, pow_two]
    ring
  · refine IntegralModel.eq_of_derivative_eq ℂ (IntegralModel.derivative_formalInt ℂ _) ?_
    simp only [(IntegralModel.coeff_formalInt ℂ _ 0).1, pow_two, mul_assoc, coeff_X_mul_zero]
  · rw [IntegralModel.derivative_formalInt, mul_assoc]

/-- Proof of Lemma 42 (`lem:superder`): `D(f) · θ g + f · D(θ g) = 0 = D(f · θ g)`. -/
theorem even_odd_leibniz {a b : NFs ℂ ⊤} (ha : a ∈ NFs.parity ℂ ⊤ 0)
    (hb : b ∈ NFs.parity ℂ ⊤ 1) : D a * b + a * D b = 0 ∧ D (a * b) = 0 := by
  rw [Sup.even_mul_odd ⊤ (D_even 0 ha) hb, Sup.even_mul_odd ⊤ ha (D_even 1 hb),
    Sup.even_mul_odd ⊤ ha hb, map_zero, add_zero]
  exact ⟨rfl, rfl⟩

/-- Lemma 42 (`lem:superder`): `D` is a derivation. -/
theorem D_mul (a b : NFs ℂ ⊤) : D (a * b) = D a * b + a * D b := by
  have hE : ∀ u v : SMod.SModel ℂ, pE (u * v) = IntegralModel.formalInt ℂ
      (derivative (pE u) * pE v) + IntegralModel.formalInt ℂ (pO u * pO v) := fun u v =>
    IntegralModel.PModel.toPoly_add ℂ (u.1 * v.1) (SMod.intE ℂ (u.2 * v.2))
  have hO : ∀ u v : SMod.SModel ℂ, pO (u * v) = pO u * pE v := fun _ _ => rfl
  have h1 : ∀ a, pE (isoLin ℂ (D a)) = X ^ 2 * derivative (pE (isoLin ℂ a)) := fun a =>
    (D_model a).1
  have h2 : ∀ a, pO (isoLin ℂ (D a)) = X * derivative (X * pO (isoLin ℂ a)) := fun a =>
    (D_model a).2
  refine (isoLin ℂ).injective (Prod.ext (IntegralModel.PModel.toPoly_injective ℂ ?_) ?_)
  · change pE (isoLin ℂ (D (a * b))) = pE (isoLin ℂ (D a * b + a * D b))
    rw [h1, map_add, map_add, SMod.isoLin_mul, SMod.isoLin_mul, SMod.isoLin_mul, hE, hE, hE, h1, h1,
      h2, h2]
    refine IntegralModel.eq_of_derivative_eq ℂ ?_ ?_
    · simp only [map_add, IntegralModel.derivative_formalInt, derivative_mul, derivative_X, pow_two]
      ring
    · simp only [coeff_add, (IntegralModel.coeff_formalInt ℂ _ 0).1, pow_two, mul_assoc,
        coeff_X_mul_zero, add_zero]
  · change pO (isoLin ℂ (D (a * b))) = pO (isoLin ℂ (D a * b + a * D b))
    rw [h2, map_add, map_add, SMod.isoLin_mul, SMod.isoLin_mul, SMod.isoLin_mul, hO, hO, hO, h1, h2]
    exact (model_leibniz _ _).1.symm

open Classical in
/-- Proof of Lemma 42 (`lem:superder`):
`D(f(a_1, …, a_m)) = ∑_i f(a_1, …, D(a_i), …, a_m)` for every multilinear `f`, without signs. -/
theorem D_multilinear {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (a : (Lab 1).Var → NFs ℂ ⊤) : D (FreeZ.evalLin (PL 1) a f) =
      ∑ i, FreeZ.evalLin (PL 1) (Function.update a (x i) (D (a (x i)))) f := by
  rcases cases_P hf with ⟨-, rfl⟩ | ⟨hm, α, rfl⟩
  · simp only [map_zero, Finset.sum_const_zero]
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [map_sum, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    rw [eval_mono_word, ← Cyc.evalWord_eq_rnormList, Der.derivation_ofFn D D_mul,
      ← Equiv.sum_comp σ fun i =>
        FreeZ.evalLin (PL 1) (Function.update a (x i) (D (a (x i)))) (mono x σ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mono_word, ← Cyc.evalWord_eq_rnormList]
    congr 2
    funext l
    by_cases hl : l = j
    · rw [hl, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hl,
        Function.update_of_ne fun h => hl (σ.injective (x.injective h))]

/-- Lemma 42 (`lem:superder`): `μ_{2a} = a(a+1)`, `μ_{2a+1} = (a+1)²`, and `μ_N > 0` for `N ≥ 1`. -/
theorem mu_spec : (∀ a, mu (2 * a) = a * (a + 1)) ∧ (∀ a, mu (2 * a + 1) = (a + 1) ^ 2) ∧
    ∀ N, 1 ≤ N → 0 < mu N := by
  refine ⟨mu_even, mu_odd, fun N hN => ?_⟩
  rcases Nat.even_or_odd' N with ⟨a, rfl | rfl⟩
  · rw [mu_even]
    exact Nat.mul_pos (by omega) (by omega)
  · rw [mu_odd]
    exact Nat.pow_pos (by omega)

theorem isK_add {m : ℕ} {x : Fin m ↪ (Lab 1).Var} {k : Fin m → ℕ} (hk : IsK x k) (i : Fin m) :
    IsK x (k + Pi.single i 2) := fun j => by
  have h := hk j
  rw [Pi.add_apply]
  refine ⟨h.1.trans (Nat.le_add_right _ _), ?_⟩
  rw [Nat.cast_add, h.2]
  by_cases hj : j = i
  · rw [hj, Pi.single_eq_same, show ((2 : ℕ) : ZMod 2) = 0 from rfl, add_zero]
  · rw [Pi.single_eq_of_ne hj, Nat.cast_zero, add_zero]

theorem sum_add {m : ℕ} (k : Fin m → ℕ) (i : Fin m) :
    ∑ j, (k + Pi.single i 2 : Fin m → ℕ) j = ∑ j, k j + 2 := by
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib, Finset.sum_pi_single', ite_eq_left (Finset.mem_univ _)]

/-- Lemma 42 (`lem:superder`), (eq:superlevel): `μ_{|k|} c_f(k) = ∑_i μ_{k_i} c_f(k + 2ε_i)`. -/
theorem level_eq {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    {k : Fin m → ℕ} (hk : IsK x k) :
    (mu (∑ i, k i) : ℂ) * cs x f k = ∑ i, (mu (k i) : ℂ) * cs x f (k + Pi.single i 2) := by
  classical
  obtain ⟨F, hF⟩ := exists_lin (NFs ℂ ⊤) x hf
  have h1 := D_multilinear x hf (ev ⊤ x k)
  rw [cs_spec ⊤ x hf hk _ (ev_apply ⊤ x k), map_smul, D_e, smul_smul] at h1
  have h2 : ∀ i, FreeZ.evalLin (PL 1)
      (Function.update (ev ⊤ x k) (x i) (D (ev ⊤ x k (x i)))) f =
        ((mu (k i) : ℂ) * cs x f (k + Pi.single i 2)) • e (∑ j, k j + 2) := fun i => by
    have h3 : ∀ v : NFs ℂ ⊤, (fun j => Function.update (ev ⊤ x k) (x i) v (x j)) =
        Function.update (fun j => ev ⊤ x k (x j)) i v := fun v => by
      funext j
      by_cases hj : j = i
      · rw [hj, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne fun h => hj (x.injective h)]
    have h4 : ∀ j, Function.update (ev ⊤ x k) (x i) (e (k i + 2)) (x j) =
        e ((k + Pi.single i 2 : Fin m → ℕ) j) := fun j => by
      by_cases hj : j = i
      · rw [hj, Function.update_self, Pi.add_apply, Pi.single_eq_same]
      · rw [Function.update_of_ne fun h => hj (x.injective h), ev_apply, Pi.add_apply,
          Pi.single_eq_of_ne hj, add_zero]
    rw [hF, h3, ev_apply, D_e, MultilinearMap.map_update_smul, ← h3, ← hF,
      cs_spec ⊤ x hf (isK_add hk i) _ h4, sum_add, smul_smul]
    rfl
  have h4 : ∑ i, ((mu (k i) : ℂ) * cs x f (k + Pi.single i 2)) •
      (e (∑ j, k j + 2) : NFs ℂ ⊤) = (cs x f k * (mu (∑ i, k i) : ℂ)) • e (∑ j, k j + 2) := by
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => (h2 i).symm.trans ?_
    congr
  rw [← Finset.sum_smul] at h4
  have h5 : (e (∑ i, k i + 2) : NFs ℂ ⊤) ≠ 0 := Chain.e_ne_zero (by omega) le_top
  rw [mul_comm]
  exact (smul_left_injective ℂ h5 h4).symm

/-- Lemma 42 (`lem:superder`): if `c_f` vanishes on the level `N + 2`, then it vanishes on the
level `N`. -/
theorem van_pred {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) {N : ℕ}
    (h : Vanishes x f (N + 2)) : Vanishes x f N := by
  rintro k hk rfl
  rcases cases_P hf with ⟨-, rfl⟩ | ⟨hm, -⟩
  · exact cs_zero x k
  · have h1 := level_eq x hf hk
    have h3 : ∀ i, cs x f (k + Pi.single i 2) = 0 := fun i => h _ (isK_add hk i) (sum_add k i)
    simp only [h3, mul_zero, Finset.sum_const_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2
      (mu_spec.2.2 _ (sum_pos' hm fun i => (hk i).1)).ne')

/-- Section 5.1: `μ_{i+j} c(i, j) = μ_i c(i+2, j) + μ_j c(i, j+2)`. -/
theorem mu_const {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    mu (i + j) * cNFs i j = mu i * cNFs (i + 2) j + mu j * cNFs i (j + 2) := by
  have h := D_mul (e i) (e j)
  rw [NFs.e_mul_e ℂ ⊤ hi hj, map_smul, D_e, D_e, D_e, smul_mul_assoc, mul_smul_comm,
    NFs.e_mul_e ℂ ⊤ (by omega) hj, NFs.e_mul_e ℂ ⊤ hi (by omega), smul_smul, smul_smul, smul_smul,
    show i + 2 + j = i + j + 2 by ring, show i + (j + 2) = i + j + 2 by ring, ← add_smul] at h
  have h1 := smul_left_injective ℂ
    (Chain.e_ne_zero (by omega) le_top : (e (i + j + 2) : NFs ℂ ⊤) ≠ 0) h
  rw [mul_comm]
  exact_mod_cast h1

/-! ### Theorem 43 (`thm:superord`), (A) -/

/-- Theorem 43 (`thm:superord`), (A): every monomial of weight greater than `n` is an identity of
`NF^s_n`. -/
theorem thmA_monomial {n : ℕ} (y : (Lab 1).Var) (l : List (Lab 1).Var) (h : n < wt (y :: l)) :
    FreeZ.basis ℂ (PL 1) (y, l) ∈ T n 1 := by
  refine (mem_T n _).2 fun a ha => ?_
  refine (Submodule.mem_bot ℂ).1 ((Submodule.span_le.2 ?_) (value_mem n y l a ha))
  rintro _ ⟨k, hk, rfl⟩
  exact (Submodule.mem_bot ℂ).2 (Chain.e_eq_zero (Or.inr (by exact_mod_cast h.trans_le hk)))

/-- Theorem 43 (`thm:superord`), (A): if `ω > n`, then `f ∈ P_{p,q}` is an identity of `NF^s_n`. -/
theorem thmA_big {n m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (h : n < omega x) : f ∈ T n 1 := by
  refine (mem_T_iff_levels n x hf).2 fun N hN k hk hs => ?_
  have h1 := (level_parity x hk).2
  have h2 : N ≤ n := by exact_mod_cast hN
  omega

theorem omega_mod {m : ℕ} (x : Fin m ↪ (Lab 1).Var) : omega x % 2 = odds x % 2 := by
  have := (omega_eq x).1
  omega

/-- Proof of Theorem 43 (`thm:superord`), (A): if `ω ≤ n`, then `ω ≤ N_q(n)`; and `f` is an identity
of `NF^s_n` iff `c_f` vanishes on the levels `N ≤ n` with `N ≡ q (mod 2)`. -/
theorem thmA_levels {n m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) :
    (omega x ≤ n → omega x ≤ Nq (odds x) n) ∧
      (f ∈ T n 1 ↔ ∀ N ≤ n, N ≡ odds x [MOD 2] → Vanishes x f N) := by
  constructor
  · intro h
    have h1 := omega_mod x
    unfold Nq
    split_ifs with h2
    · exact h
    · have : omega x ≠ n := fun h3 => h2 (by rw [← h3, h1])
      omega
  · rw [mem_T_iff_levels n x hf]
    constructor
    · exact fun h N hN _ => h N (by exact_mod_cast hN)
    · intro h N hN k hk hs
      exact h N (by exact_mod_cast hN) (hs ▸ (level_parity x hk).1) k hk hs

theorem van_sub {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) {N : ℕ}
    (j : ℕ) (h : Vanishes x f (N + 2 * j)) : Vanishes x f N := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih (van_pred x hf h)

/-- Theorem 43 (`thm:superord`), (A): `f ∈ P_{p,q}` is an identity of `NF^s_n` iff `c_f(k) = 0` for
all `k ∈ K(p, q)` with `|k| = N_q(n)`. -/
theorem thmA {n m : ℕ} (hn : 1 ≤ n) (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) :
    f ∈ T n 1 ↔ ∀ k, IsK x k → ∑ i, k i = Nq (odds x) n → cs x f k = 0 := by
  rw [(thmA_levels x hf).2]
  constructor
  · intro h k hk hs
    have h1 := ((Nq_spec hn (odds x) _).2 rfl)
    exact h _ (by omega) h1.2 k hk hs
  · intro h N hN hq
    obtain ⟨j, hj⟩ : ∃ j, Nq (odds x) n = N + 2 * j := by
      unfold Nat.ModEq at hq
      unfold Nq
      split_ifs with h2
      · exact ⟨(n - N) / 2, by omega⟩
      · exact ⟨(n - 1 - N) / 2, by omega⟩
    exact van_sub x hf j (hj ▸ h)

/-- Section 5: `c_w(k)` for `w = [x_{σ(1)} ⋯ x_{σ(m)}]` is the product of structure constants. -/
theorem cs_mono {m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab 1).Var) (σ : Equiv.Perm (Fin m))
    {k : Fin m → ℕ} (hk : IsK x k) :
    cs x (mono x σ) k = ((coefS (List.ofFn fun j => k (σ j)) : ℕ) : ℂ) := by
  exact cs_mono' hm x σ fun i => (hk i).1

theorem codim_zero (n : ℕ∞) (x : Fin 0 ↪ (Lab 1).Var) : codim n x = 0 := by
  have h : Subsingleton (P x) := by
    rw [P, FreeZ.multilin_zero]
    infer_instance
  have : Subsingleton (P x ⧸ (T n 1).submoduleOf (P x)) :=
    (Submodule.mkQ_surjective _).subsingleton
  exact Module.finrank_zero_of_subsingleton

/-- The codimension of `P_{p,q} ∩ T` is the rank of every linear map `φ` with the kernel
`{α : ∑_w α_w w ∈ T}`. -/
theorem codim_range {n : ℕ∞} {m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab 1).Var)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (φ : (Equiv.Perm (Fin m) → ℂ) →ₗ[ℂ] W)
    (hφ : ∀ α : Equiv.Perm (Fin m) → ℂ, ∑ σ, α σ • mono x σ ∈ T n 1 ↔ φ α = 0) :
    codim n x = finrank ℂ (LinearMap.range φ) := by
  obtain ⟨b, hb⟩ := SCyc.mono_basis hm x
  let L : (Equiv.Perm (Fin m) → ℂ) →ₗ[ℂ] (P x ⧸ (T n 1).submoduleOf (P x)) :=
    ((T n 1).submoduleOf (P x)).mkQ ∘ₗ b.equivFun.symm.toLinearMap
  have hL : Function.Surjective L :=
    (Submodule.mkQ_surjective _).comp b.equivFun.symm.surjective
  have hker : LinearMap.ker L = LinearMap.ker φ := by
    ext α
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← hφ]
    refine (Submodule.Quotient.mk_eq_zero _).trans ?_
    change ((b.equivFun.symm α : P x) : (Lab 1).F ℂ) ∈ T n 1 ↔ _
    rw [Basis.equivFun_symm_apply, Submodule.coe_sum]
    simp only [Submodule.coe_smul, hb]
  exact ((L.quotKerEquivOfSurjective hL).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans φ.quotKerEquivRange)).finrank_eq

/-- Theorem 43 (`thm:superord`), (A): the codimension `dim P_{p,q}/(P_{p,q} ∩ T(NF^s_n))` is the
rank of the matrix `(c_w(k))_{|k| = N_q(n), w}`. -/
theorem thmA_rank {n m : ℕ} (hn : 1 ≤ n) (x : Fin m ↪ (Lab 1).Var) :
    codim n x = (levelMatrix x (Nq (odds x) n)).rank := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h : levelMatrix x (Nq (odds x) n) = 0 := by
      ext k σ
      rw [levelMatrix, mono, List.ofFn_zero]
      exact cs_zero x _
    rw [codim_zero, h, Matrix.rank_zero]
  · rw [← Matrix.finrank_range_mulVecLin]
    refine codim_range hm x _ fun α => ?_
    rw [thmA hn x (Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (mono_mem x σ)),
      Matrix.mulVecLin_apply, funext_iff]
    have h : ∀ k, cs x (∑ σ, α σ • mono x σ) k = ∑ σ, cs x (mono x σ) k * α σ := fun k => by
      rw [cs_sum]
      exact Finset.sum_congr rfl fun σ _ => mul_comm _ _
    exact ⟨fun h1 k => (h k.1).symm.trans (h1 k.1 k.2.1 k.2.2),
      fun h1 k hk hs => (h k).trans (h1 ⟨k, hk, hs⟩)⟩

/-! ### Theorem 43 (`thm:superord`), (B) -/

theorem isK_lw {m : ℕ} (x : Fin m ↪ (Lab 1).Var) : IsK x fun i => lw (x i) := fun i => by
  refine ⟨lw_pos _, ?_⟩
  change ((lw (x i) : ℕ) : ZMod 2) = _
  rcases lw_cases (x i) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h', h] <;> rfl

/-- Proof of Theorem 43 (`thm:superord`), (B): if `ω ∈ {n - 1, n}`, then `ω = N_q(n)`; the only
`k ∈ K(p, q)` with `|k| = ω` is `κ = (2, …, 2, 1, …, 1)`. -/
theorem kappa_unique {m : ℕ} (x : Fin m ↪ (Lab 1).Var) :
    (∀ n, 1 ≤ n → omega x = n - 1 ∨ omega x = n → omega x = Nq (odds x) n) ∧
      ∀ k, (IsK x k ∧ ∑ i, k i = omega x) ↔ k = fun i => lw (x i) := by
  constructor
  · intro n hn h
    exact (Nq_spec hn _ _).1 ⟨h, omega_mod x⟩
  · intro k
    constructor
    · rintro ⟨hk, hs⟩
      have h := (Finset.sum_eq_sum_iff_of_le fun i _ => lw_le (hk i).1 (hk i).2).1 hs.symm
      exact funext fun i => (h i (Finset.mem_univ i)).symm
    · rintro rfl
      exact ⟨isK_lw x, rfl⟩

/-- Proof of Theorem 43 (`thm:superord`), (B): `c_w(κ) = 0` for the non-admissible and `c_w(κ) > 0`
for the admissible `w`; there is an admissible `w` in which the odd letters precede the even
ones. -/
theorem kappa_coef {m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab 1).Var) :
    (∀ σ, ¬ AdmPerm x σ → cs x (mono x σ) (fun i => lw (x i)) = 0) ∧
      (∀ σ, AdmPerm x σ → ∃ c : ℕ, 0 < c ∧ cs x (mono x σ) (fun i => lw (x i)) = c) ∧
        (∃ σ : Equiv.Perm (Fin m), ∀ i j, i ≤ j → PL 1 (x (σ i)) = 0 → PL 1 (x (σ j)) = 0) ∧
          ∀ σ : Equiv.Perm (Fin m), (∀ i j, i ≤ j → PL 1 (x (σ i)) = 0 → PL 1 (x (σ j)) = 0) →
            AdmPerm x σ := by
  refine ⟨fun σ hσ => ?_, fun σ hσ => ⟨_, ?_, cs_mono' hm x σ (isK_lw x · |>.1)⟩, ?_, ?_⟩
  · rw [cs, (mem_T ⊤ _).1 (SCyc.supercyc_B_nonadm ⊤ x σ hσ) _ (ev_mem ⊤ x (isK_lw x)), map_zero]
  · refine Sup.coefS_pos ?_ ?_ ?_
    · intro h
      have := congrArg List.length h
      rw [List.length_ofFn, List.length_nil] at this
      omega
    · intro a ha
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 ha
      exact lw_pos _
    · rw [List.map_ofFn]
      have : ((fun k : ℕ => (k : ZMod 2)) ∘ fun j => lw (x (σ j))) = fun j => PL 1 (x (σ j)) :=
        funext fun j => (isK_lw x (σ j)).2
      rw [this]
      exact hσ
  · let g : Fin m → ℕ := fun i => if PL 1 (x i) = 0 then 1 else 0
    refine ⟨Tuple.sort g, fun i j hij h => ?_⟩
    have h1 : g (Tuple.sort g i) ≤ g (Tuple.sort g j) := Tuple.monotone_sort g hij
    by_contra h2
    simp only [g] at h1
    rw [ite_eq_left h, ite_eq_right h2] at h1
    omega
  · intro σ h i hi h0
    have h1 : (List.ofFn fun j => PL 1 (x (σ j))).length = m := List.length_ofFn
    have him : i < m := by omega
    rw [List.getElem?_eq_getElem (by omega), List.getElem_ofFn] at h0
    have h2 : ((List.ofFn fun j => PL 1 (x (σ j))).drop (i + 1)).count 1 = 0 := by
      refine List.count_eq_zero.2 fun h3 => ?_
      obtain ⟨j, hj, h4⟩ := List.mem_iff_getElem.1 h3
      rw [List.length_drop, h1] at hj
      rw [List.getElem_drop, List.getElem_ofFn] at h4
      have h5 := h ⟨i, him⟩ ⟨i + 1 + j, by omega⟩ (Fin.mk_le_mk.2 (by omega))
        (Option.some.inj h0)
      exact one_ne_zero (h4.symm.trans h5)
    rw [h2]
    exact Even.zero

/-- Theorem 43 (`thm:superord`), (B): if `ω ∈ {n - 1, n}`, `ω ≥ 1`, then the non-admissible
monomials are identities of `NF^s_n`, all admissible monomials are proportional modulo `T(NF^s_n)`
with non-zero coefficients, and the codimension is one. -/
theorem thmB {n m : ℕ} (hn : 1 ≤ n) (x : Fin m ↪ (Lab 1).Var) (hω : omega x = n - 1 ∨ omega x = n)
    (h1 : 1 ≤ omega x) :
    (∀ σ, ¬ AdmPerm x σ → mono x σ ∈ T n 1) ∧
      (∀ σ τ, AdmPerm x σ → AdmPerm x τ → ∃ c : ℂ, c ≠ 0 ∧ mono x σ - c • mono x τ ∈ T n 1) ∧
        codim n x = 1 := by
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [omega] at h1
    · exact hm
  obtain ⟨c0, c1, ⟨σ₀, hσ₀⟩, c3⟩ := kappa_coef hm x
  have hN := (kappa_unique x).1 n hn hω
  have key : ∀ f ∈ P x, f ∈ T n 1 ↔ cs x f (fun i => lw (x i)) = 0 := fun f hf => by
    rw [thmA hn x hf, ← hN]
    constructor
    · exact fun h => h _ (isK_lw x) rfl
    · intro h k hk hs
      rw [((kappa_unique x).2 k).1 ⟨hk, hs⟩]
      exact h
  refine ⟨fun σ hσ => SCyc.supercyc_B_nonadm n x σ hσ, fun σ τ hσ hτ => ?_, ?_⟩
  · obtain ⟨a, ha, ha'⟩ := c1 σ hσ
    obtain ⟨b, hb, hb'⟩ := c1 τ hτ
    have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
    refine ⟨a / b, div_ne_zero (Nat.cast_ne_zero.2 ha.ne') hb0, ?_⟩
    rw [key _ (Submodule.sub_mem _ (mono_mem x σ) (Submodule.smul_mem _ _ (mono_mem x τ)))]
    have h2 : ∀ (f g : (Lab 1).F ℂ) (c : ℂ) k, cs x (f - c • g) k = cs x f k - c * cs x g k :=
      fun f g c k => by simp only [cs, map_sub, map_smul, smul_eq_mul]
    rw [h2, ha', hb', div_mul_cancel₀ _ hb0, sub_self]
  · let φ : (Equiv.Perm (Fin m) → ℂ) →ₗ[ℂ] ℂ :=
      Fintype.linearCombination ℂ fun σ => cs x (mono x σ) fun i => lw (x i)
    have hφ : ∀ α, φ α = ∑ σ, α σ * cs x (mono x σ) fun i => lw (x i) := fun α =>
      Fintype.linearCombination_apply ..
    rw [codim_range hm x φ fun α => by
      rw [key _ (Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (mono_mem x σ)), cs_sum, hφ]]
    have hs : LinearMap.range φ = ⊤ := by
      refine LinearMap.range_eq_top.2 (LinearMap.surjective ?_)
      intro h0
      obtain ⟨a, ha, ha'⟩ := c1 σ₀ (c3 σ₀ hσ₀)
      have h2 := hφ (Pi.single σ₀ 1)
      rw [h0, Finset.sum_eq_single σ₀ (fun τ _ hτ => by rw [Pi.single_eq_of_ne hτ, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul, ha'] at h2
      exact ha.ne' (Nat.cast_eq_zero.1 h2.symm)
    rw [hs, finrank_top, Module.finrank_self]

/-- Theorem 43 (`thm:superord`), (B): for `n = 1` and `p = q = 0` we have `ω = 0 = n - 1`, and the
codimension is zero. -/
theorem thmB_empty (x : Fin 0 ↪ (Lab 1).Var) : omega x = 1 - 1 ∧ codim (1 : ℕ) x = 0 := by
  exact ⟨by simp [omega], codim_zero _ x⟩

/-! ### Theorem 43 (`thm:superord`), (C) -/

/-- Proof of Theorem 43 (`thm:superord`), (C): a monomial of weight at least `n + 1` has a right
factor of weight `n + 1` or `n + 2`. -/
theorem right_factor {n : ℕ} (l : List (Lab 1).Var) (h : n + 1 ≤ wt l) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ l₂ ≠ [] ∧ (wt l₂ = n + 1 ∨ wt l₂ = n + 2) := by
  induction l with
  | nil => simp [wt] at h
  | cons z l ih =>
    by_cases h1 : n + 1 ≤ wt l
    · obtain ⟨l₁, l₂, rfl, h2, h3⟩ := ih h1
      exact ⟨z :: l₁, l₂, rfl, h2, h3⟩
    · refine ⟨[], z :: l, rfl, List.cons_ne_nil _ _, ?_⟩
      rw [wt_cons] at h ⊢
      rcases lw_cases z with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega

/-- The right-normed monomial of a list of different variables. -/
theorem list_mono {L : List (Lab 1).Var} (hL : L.Nodup) :
    ∃ (m : ℕ) (x : Fin m ↪ (Lab 1).Var), omega x = wt L ∧
      mono x 1 = rnormList (L.map (FreeZ.var ℂ (PL 1))) := by
  have h : List.ofFn L.get = L := List.ofFn_get L
  refine ⟨L.length, ⟨L.get, List.nodup_iff_injective_get.1 hL⟩, ?_, ?_⟩
  · rw [wt]
    conv_rhs => rw [← h, List.map_ofFn, List.sum_ofFn]
    rfl
  · conv_rhs => rw [← h, List.map_ofFn]
    rfl

theorem supp_iff {n : ℕ} (hn : 1 ≤ n) (z : (Lab 1).Var) :
    ((Lab 1).deg z.1, (Lab 1).par z.1) ∈ Supp (NFs.Gam ℂ (n : ℕ∞) 1) ↔
      ¬ (n = 1 ∧ PL 1 z = 0) := by
  rw [SCyc.mem_supp_iff]
  constructor
  · rintro ⟨k, ⟨h1, -, h2⟩, h3⟩ ⟨rfl, h4⟩
    have h5 : k = 1 := le_antisymm (by exact_mod_cast h3) h1
    subst h5
    exact one_ne_zero (h2.trans h4)
  · intro h
    rcases Sup.zmod2 (PL 1 z) with h0 | h0
    · exact ⟨2, ⟨by omega, Subsingleton.elim _ _, h0.symm⟩, by
        have : 2 ≤ n := by
          by_contra h2
          exact h ⟨by omega, h0⟩
        exact_mod_cast this⟩
    · exact ⟨1, ⟨le_rfl, Subsingleton.elim _ _, h0.symm⟩, by exact_mod_cast hn⟩

theorem trivial_sub {n : ℕ} (hn : 1 ≤ n) {S : Set ((Lab 1).F ℂ)} (hS : n = 1 → xv ℂ 0 0 0 ∈ S) :
    (Lab 1).trivialIds (NFs.Gam ℂ (n : ℕ∞) 1) ⊆ (Lab 1).tIdeal S := by
  classical
  rintro _ ⟨z, hz, rfl⟩
  rw [supp_iff hn, not_not] at hz
  have hz0 : z.1 = ((0 : ZMod 1), (0 : ZMod 2)) := Prod.ext (Subsingleton.elim _ _) hz.2
  let x₀ : (Lab 1).Var := (((0 : ZMod 1), (0 : ZMod 2)), 0)
  obtain ⟨φ, hφ, hφe⟩ := (Lab 1).exists_endo (K := ℂ)
    (fun w => if w = x₀ then FreeZ.var ℂ _ z else FreeZ.var ℂ _ w) fun w => by
      by_cases h : w = x₀
      · rw [ite_eq_left h, h]
        have := (Lab 1).var_mem_comp (K := ℂ) z
        rwa [hz0] at this
      · rw [ite_eq_right h]
        exact (Lab 1).var_mem_comp w
  have h := ((Lab 1).isTIdeal_tIdeal S).stable φ hφ _ ((Lab 1).subset_tIdeal _ (hS hz.1))
  have h1 : φ (xv ℂ 0 0 0) = FreeZ.var ℂ _ z := (hφe x₀).trans (ite_eq_left rfl)
  rwa [h1] at h

theorem genC_subset {n : ℕ} (hn : 1 ≤ n) : genC n ⊆ T n 1 := by
  rintro f ((⟨m, x, σ, h, rfl⟩ | ⟨h, -⟩) | ⟨rfl, rfl⟩)
  · exact thmA_big x (mono_mem x σ) (by omega)
  · exact h
  · exact (Lab 1).trivialIds_subset_TG _ ⟨(((0 : ZMod 1), (0 : ZMod 2)), 0),
      (supp_iff hn _).not.2 (not_not.2 ⟨rfl, rfl⟩), rfl⟩

/-- Theorem 43 (`thm:superord`), (C): `T(NF^s_n)` is generated by the multilinear monomials of the
weights `n + 1` and `n + 2`, by the multilinear identities of weight at most `n` and, if `n = 1`, by
the trivial identity `x`. -/
theorem thmC {n : ℕ} (hn : 1 ≤ n) : T n 1 = (Lab 1).tIdeal (genC n) := by
  have hP := NFs.isZinbielSuperalgebra ℂ (n : ℕ∞)
  have hU := (Lab 1).isTIdeal_tIdeal (genC n)
  refine le_antisymm ?_ ((Lab 1).tIdeal_le ((Lab 1).isTIdeal_TG hP _) (genC_subset hn))
  refine ((Lab 1).TG_eq_tIdeal_nilp hP (NFs.Gam ℂ n 1) (NFs.leftPow_succ_eq_bot ℂ n)).le.trans
    ((Lab 1).tIdeal_le hU (Set.union_subset (trivial_sub hn fun h => Or.inr ⟨h, rfl⟩) ?_))
  rintro f ⟨hf, m, x, -, -, -, hx⟩
  by_cases hω : omega x ≤ n
  · exact (Lab 1).subset_tIdeal _ (Or.inl (Or.inr ⟨hf, m, x, hω, hx⟩))
  · rcases cases_P hx with ⟨-, rfl⟩ | ⟨-, α, rfl⟩
    · exact Submodule.zero_mem _
    · refine Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ ?_
      obtain ⟨l₁, l₂, h1, h2, h3⟩ := right_factor (n := n) (List.ofFn fun j => x (σ j))
        (by rw [(omega_eq x).2.2 σ]; omega)
      have hnd : (l₁ ++ l₂).Nodup := by
        rw [← h1]
        exact List.nodup_ofFn.2 (x.injective.comp σ.injective)
      obtain ⟨m', x', h4, h5⟩ := list_mono (List.nodup_append.1 hnd).2.1
      have h6 : rnormList (l₂.map (FreeZ.var ℂ (PL 1))) ∈ (Lab 1).tIdeal (genC n) :=
        (Lab 1).subset_tIdeal _ (Or.inl (Or.inl ⟨m', x', 1, by rw [h4]; exact h3, h5.symm⟩))
      have h7 : mono x σ = rnormList ((l₁ ++ l₂).map (FreeZ.var ℂ (PL 1))) := by
        rw [← h1, List.map_ofFn]
        rfl
      rw [h7, List.map_append]
      obtain ⟨b, l₂, rfl⟩ := List.exists_cons_of_ne_nil h2
      cases l₁ with
      | nil => exact h6
      | cons a l₁ => exact rnorm_mem_of_tail _ hU.mul_left _ _ _ _ h6

theorem pair {y z : (Lab 1).Var} (h : y ≠ z) : ∃ x : Fin 2 ↪ (Lab 1).Var,
    omega x = lw y + lw z ∧ mono x 1 = FreeZ.var ℂ (PL 1) y * FreeZ.var ℂ (PL 1) z ∧
      mono x (Equiv.swap 0 1) = FreeZ.var ℂ (PL 1) z * FreeZ.var ℂ (PL 1) y := by
  have hinj : Function.Injective ![y, z] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h
    · exact absurd hij.symm h
    · rfl
  refine ⟨⟨![y, z], hinj⟩, ?_, ?_, ?_⟩
  · rw [omega, Fin.sum_univ_two]
    rfl
  · rfl
  · rfl

theorem y_ne : ((((0 : ZMod 1), (1 : ZMod 2)), 0) : (Lab 1).Var) ≠
    (((0 : ZMod 1), (1 : ZMod 2)), 1) := fun h => zero_ne_one (congrArg Prod.snd h)

theorem exists_U1 : ∃ x : Fin 2 ↪ (Lab 1).Var, omega x = 3 ∧ mono x 1 = U1 := by
  obtain ⟨x, h1, h2, -⟩ := pair (y := (((0 : ZMod 1), (0 : ZMod 2)), 0))
    (z := (((0 : ZMod 1), (1 : ZMod 2)), 0))
    fun h => zero_ne_one (congrArg (fun z : (Lab 1).Var => z.1.2) h)
  exact ⟨x, h1, h2⟩

theorem exists_U2 : ∃ x : Fin 2 ↪ (Lab 1).Var, omega x = 2 ∧
    mono x 1 - mono x (Equiv.swap 0 1) = U2 := by
  obtain ⟨x, h1, h2, h3⟩ := pair y_ne
  exact ⟨x, h1, by rw [h2, h3]; rfl⟩

/-- Theorem 43 (`thm:superord`), (C): `T(NF^s_n)` is generated by finitely many multilinear
polynomials of degree at most `n + 1`, and (U1), (U2) are among them. -/
theorem thmC_finite {n : ℕ} (hn : 1 ≤ n) : ∃ S : Set ((Lab 1).F ℂ), S.Finite ∧
    T n 1 = (Lab 1).tIdeal S ∧ U1 ∈ S ∧ U2 ∈ S ∧
      ∀ f ∈ S, ∃ (m : ℕ) (x : Fin m ↪ (Lab 1).Var), m ≤ n + 1 ∧ f ∈ P x := by
  have hP := NFs.isZinbielSuperalgebra ℂ (n : ℕ∞)
  have hT := (Lab 1).isTIdeal_TG hP (NFs.Gam ℂ n 1)
  have hΛ : Function.Injective fun l : (Lab 1).L => ((Lab 1).deg l, (Lab 1).par l) :=
    fun a b h => h
  have hfin : (Supp (NFs.Gam ℂ (n : ℕ∞) 1)).Finite := Set.toFinite _
  have hfg : ∀ p : Σ m : Fin (n + 1 + 1), (Fin m → (Lab 1).L), ∃ S : Set ((Lab 1).F ℂ), S.Finite ∧
      Submodule.span ℂ S = T n 1 ⊓ FreeZ.multilin ℂ _ ((Lab 1).canonEmb p.2) := fun p => by
    have := (Lab 1).finiteDimensional_multilin (K := ℂ) ((Lab 1).canonEmb p.2)
    have : FiniteDimensional ℂ ↥(T n 1 ⊓ FreeZ.multilin ℂ _ ((Lab 1).canonEmb p.2)) :=
      Submodule.finiteDimensional_of_le inf_le_right
    exact Submodule.fg_def.1 ((Submodule.fg_iff_finiteDimensional _).2 inferInstance)
  choose b hbfin hb using hfg
  have h1 := (Lab 1).eq_tIdeal_canon hP (NFs.Gam ℂ n 1) (NFs.leftPow_succ_eq_bot ℂ n) hT le_rfl b
    fun p _ => hb p
  set I := {p : Σ m : Fin (n + 1 + 1), (Fin m → (Lab 1).L) |
    ∀ i, ((Lab 1).deg (p.2 i), (Lab 1).par (p.2 i)) ∈ Supp (NFs.Gam ℂ (n : ℕ∞) 1)}
  obtain ⟨hU1, hU2⟩ := U_mem n
  have hbT : ∀ p, b p ⊆ T n 1 ∧ b p ⊆ P ((Lab 1).canonEmb p.2) := fun p =>
    ⟨fun f hf => ((hb p).le (Submodule.subset_span hf)).1,
      fun f hf => ((hb p).le (Submodule.subset_span hf)).2⟩
  refine ⟨{f | n = 1 ∧ f = xv ℂ 0 0 0} ∪ (⋃ p ∈ I, b p) ∪ {U1, U2}, ?_, ?_, ?_, ?_, ?_⟩
  · have hf0 : {f : (Lab 1).F ℂ | n = 1 ∧ f = xv ℂ 0 0 0} ⊆ {xv ℂ 0 0 0} := fun f hf => hf.2
    exact (((Set.finite_singleton _).subset hf0).union
      (((Lab 1).finite_canon hΛ _ hfin (n + 1)).biUnion fun p _ => hbfin p)).union
      (Set.toFinite _)
  · refine le_antisymm (h1.le.trans ((Lab 1).tIdeal_le ((Lab 1).isTIdeal_tIdeal _)
      (Set.union_subset (trivial_sub hn fun h => Or.inl (Or.inl ⟨h, rfl⟩))
        fun f hf => (Lab 1).subset_tIdeal _ (Or.inl (Or.inr hf)))))
      ((Lab 1).tIdeal_le hT ?_)
    rintro f ((hf | hf) | (rfl | rfl))
    · exact genC_subset hn (Or.inr hf)
    · obtain ⟨p, -, hp⟩ := Set.mem_iUnion₂.1 hf
      exact (hbT p).1 hp
    · exact hU1
    · exact hU2
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · rintro f ((⟨-, rfl⟩ | hf) | (rfl | rfl))
    · exact ⟨1, ⟨fun _ => (((0 : ZMod 1), (0 : ZMod 2)), 0), fun _ _ _ => Subsingleton.elim _ _⟩,
        by omega, FreeZ.basis_mem_wordSpan ((((0 : ZMod 1), (0 : ZMod 2)), 0), []) rfl⟩
    · obtain ⟨p, -, hp⟩ := Set.mem_iUnion₂.1 hf
      exact ⟨p.1, (Lab 1).canonEmb p.2, by omega, (hbT p).2 hp⟩
    · obtain ⟨x, -, hx⟩ := exists_U1
      exact ⟨2, x, by omega, hx ▸ mono_mem x 1⟩
    · obtain ⟨x, -, hx⟩ := exists_U2
      exact ⟨2, x, by omega, hx ▸ Submodule.sub_mem _ (mono_mem x _) (mono_mem x _)⟩

/-- Theorem 43 (`thm:superord`), (C): (U1) and, for `n ≥ 2`, (U2) are among the generators. -/
theorem thmC_U {n : ℕ} (hn : 1 ≤ n) : U1 ∈ genC n ∧ (2 ≤ n → U2 ∈ genC n) := by
  constructor
  · obtain ⟨x, h1, hx⟩ := exists_U1
    by_cases h : 3 ≤ n
    · exact Or.inl (Or.inr ⟨(U_mem n).1, 2, x, by omega, hx ▸ mono_mem x 1⟩)
    · exact Or.inl (Or.inl ⟨2, x, 1, by omega, hx.symm⟩)
  · intro h
    obtain ⟨x, h1, hx⟩ := exists_U2
    exact Or.inl (Or.inr ⟨(U_mem n).2, 2, x, by omega,
      hx ▸ Submodule.sub_mem _ (mono_mem x _) (mono_mem x _)⟩)

/-- Theorem 43 (`thm:superord`), (C), `n = 1`: (U2) is not among the generators, and it is a linear
combination of multilinear monomials of weight `2 = n + 1`. -/
theorem thmC_U_one : U2 ∉ genC 1 ∧ U2 ∈ Submodule.span ℂ {f : (Lab 1).F ℂ |
    ∃ (m : ℕ) (x : Fin m ↪ (Lab 1).Var) (σ : Equiv.Perm (Fin m)),
      omega x = 1 + 1 ∧ f = mono x σ} := by
  classical
  constructor
  · let y₁ : (Lab 1).Var := (((0 : ZMod 1), (1 : ZMod 2)), 0)
    let y₂ : (Lab 1).Var := (((0 : ZMod 1), (1 : ZMod 2)), 1)
    have hU : U2 = FreeZ.basis ℂ (PL 1) (y₁, [y₂]) - FreeZ.basis ℂ (PL 1) (y₂, [y₁]) := by
      rw [FreeZ.basis_eq_rnorm, FreeZ.basis_eq_rnorm]
      rfl
    have h12 : y₁ ≠ y₂ := y_ne
    have hc : FreeZ.coord ℂ (PL 1) (y₂, [y₁]) U2 = -1 := by
      rw [hU, map_sub, FreeZ.coord_basis, FreeZ.coord_basis, ite_eq_left rfl,
        ite_eq_right fun h => h12 (congrArg Prod.fst h), zero_sub]
    rintro ((⟨m, x, σ, h, h'⟩ | ⟨-, m, x, h, h'⟩) | ⟨-, h⟩)
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [omega] at h
      · obtain ⟨y, l, -, hb⟩ := SCyc.mono_eq hm x σ
        rw [h', hb, FreeZ.coord_basis] at hc
        split_ifs at hc <;> norm_num at hc
    · have h1 := FreeZ.coord_of_mem_wordSpan h' (w := (y₂, [y₁])) (by rw [hc]; norm_num)
      have h2 := congrArg Multiset.card h1
      simp only [Multiset.coe_card, List.length_cons, List.length_nil, Multiset.card_map,
        Finset.card_val, Finset.card_univ, Fintype.card_fin] at h2
      have h3 := omega_eq x
      omega
    · rw [h] at hc
      change FreeZ.coord ℂ (PL 1) (y₂, [y₁]) (FreeZ.basis ℂ (PL 1) (_, [])) = -1 at hc
      rw [FreeZ.coord_basis] at hc
      split_ifs at hc <;> norm_num at hc
  · obtain ⟨x, h1, hx⟩ := exists_U2
    rw [← hx]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨2, x, _, h1, rfl⟩)
      (Submodule.subset_span ⟨2, x, _, h1, rfl⟩)

/-! ### Theorem 43 (`thm:superord`), (D) -/

/-- Proof of Theorem 43 (`thm:superord`), (D): `c(2k, 2l) = binom(k+l-1, l)` is the structure
constant of `NF`, and `e_{2a} = 0` in `NF^s_n` iff `a > ⌊n/2⌋` (`a ≥ 1`). -/
theorem thmD_const (n : ℕ) : (∀ k l, 1 ≤ k → 1 ≤ l →
    cNFs (2 * k) (2 * l) = (k + l - 1).choose l ∧ (k + l - 1).choose l = cNF k l) ∧
      ∀ a, 1 ≤ a → ((e (2 * a) : NFs ℂ n) = 0 ↔ n / 2 < a) := by
  refine ⟨fun k l hk hl => ⟨c_even_even k l hk hl, rfl⟩, fun a ha => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra h1
    exact Chain.e_ne_zero (by omega) (by exact_mod_cast (by omega : 2 * a ≤ n)) h
  · exact Chain.e_eq_zero (Or.inr (by exact_mod_cast (by omega : n < 2 * a)))

/-- Theorem 43 (`thm:superord`), (D): the even part `⟨e_2, e_4, …⟩` of `NF^s_n` is a subalgebra, and
it is isomorphic to `NF_{⌊n/2⌋}` via `e_{2a} ↦ e_a` (`NF_0 = 0`). -/
theorem thmD (n : ℕ) :
    NFs.parity ℂ n 0 = Submodule.span ℂ {u : NFs ℂ n | ∃ a : ℕ, 1 ≤ a ∧ u = e (2 * a)} ∧
      (∀ u ∈ NFs.parity ℂ n 0, ∀ v ∈ NFs.parity ℂ n 0, u * v ∈ NFs.parity ℂ n 0) ∧
        ∃ φ : NFs.parity ℂ n 0 ≃ₗ[ℂ] NF ℂ (n / 2 : ℕ),
          (∀ u v w : NFs.parity ℂ n 0, (w : NFs ℂ n) = u * v → φ w = φ u * φ v) ∧
            ∀ (a : ℕ) (u : NFs.parity ℂ n 0), 1 ≤ a → (u : NFs ℂ n) = e (2 * a) → φ u = e a := by
  obtain ⟨ψ, hψ, hψe, hr⟩ := Sup.even_part ℂ n
  have hmem : ∀ u : NFs ℂ n, u ∈ NFs.parity ℂ n 0 ↔ ∃ a, ψ a = u := fun u => by
    rw [← hr]
    rfl
  refine ⟨le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), ?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨j, rfl⟩ := ZMod.natCast_eq_zero_iff_even.1 hk
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [Chain.e_eq_zero (Or.inl rfl)]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨j, hj, by rw [two_mul]⟩
  · rintro _ ⟨a, -, rfl⟩
    exact Submodule.subset_span ⟨2 * a, ZMod.natCast_eq_zero_iff_even.2 (even_two_mul _), rfl⟩
  · intro u hu v hv
    obtain ⟨a, rfl⟩ := (hmem u).1 hu
    obtain ⟨b, rfl⟩ := (hmem v).1 hv
    exact (hmem _).2 ⟨a * b, map_mul ψ a b⟩
  · let E : NF ℂ (n / 2 : ℕ) ≃ₗ[ℂ] NFs.parity ℂ n 0 :=
      (LinearEquiv.ofInjective (ψ : NF ℂ (n / 2 : ℕ) →ₗ[ℂ] NFs ℂ n) hψ).trans
        (LinearEquiv.ofEq _ _ hr)
    have hE : ∀ u, ψ (E.symm u) = u := fun u =>
      congrArg Subtype.val (E.apply_symm_apply u)
    refine ⟨E.symm, fun u v w h => hψ ?_, fun a u _ h => hψ ?_⟩
    · rw [map_mul, hE, hE, hE, h]
    · rw [hE, hψe, h]

/-- The inverse substitution `x_i ↦ x_i`. -/
noncomputable def evB : (Lab 1).F ℂ →ₗ[ℂ] (Cyc.Lab 1).F ℂ :=
  FreeZ.evalLin (PL 1) fun z => FreeZ.var ℂ (Cyc.PL 1) ((0 : ZMod 1), z.2)

theorem evB_evF (g : (Cyc.Lab 1).F ℂ) : evB (evF g) = g := by
  rw [evB, evF, FreeZ.evalLin_evalLin_var]
  have h : (fun z : (Cyc.Lab 1).Var => FreeZ.var ℂ (Cyc.PL 1) ((0 : ZMod 1), z.2)) =
      FreeZ.var ℂ (Cyc.PL 1) := funext fun z =>
    congrArg (FreeZ.var ℂ (Cyc.PL 1)) (Prod.ext (Subsingleton.elim (0 : ZMod 1) z.1) rfl)
  exact (congrArg (fun a => FreeZ.evalLin (Cyc.PL 1) a g) h).trans (FreeZ.evalLin_var g)

/-- Theorem 43 (`thm:superord`), (D): a polynomial in even variables only is an identity of `NF^s_n`
iff it is an identity of `NF_{⌊n/2⌋}`. -/
theorem thmD_poly (n : ℕ) : Function.Injective evF ∧
    LinearMap.range evF = FreeZ.wordSpan ℂ (PL 1) (fun l => ∀ z ∈ l, PL 1 z = 0) ∧
      ∀ g : (Cyc.Lab 1).F ℂ, evF g ∈ T n 1 ↔ g ∈ Cyc.T (n / 2 : ℕ) 1 := by
  classical
  let ν : (Cyc.Lab 1).Var → (Lab 1).Var := fun z => (((0 : ZMod 1), (0 : ZMod 2)), z.2)
  have hb : ∀ y l, evF (FreeZ.basis ℂ (Cyc.PL 1) (y, l)) =
      FreeZ.basis ℂ (PL 1) (ν y, l.map ν) := fun y l => FreeZ.evalLin_basis_var ν y l
  have hev : ∀ (a : (Lab 1).Var → NFs ℂ n) g, FreeZ.evalLin (PL 1) a (evF g) =
      FreeZ.evalLin (Cyc.PL 1) (fun z => a (ν z)) g := fun a g =>
    FreeZ.evalLin_evalLin_var ν a g
  refine ⟨Function.LeftInverse.injective evB_evF, le_antisymm ?_ ?_, fun g => ?_⟩
  · rw [LinearMap.range_eq_map, ← (FreeZ.basis ℂ (Cyc.PL 1)).span_eq, Submodule.map_span_le]
    rintro _ ⟨⟨y, l⟩, rfl⟩
    rw [hb]
    refine FreeZ.basis_mem_wordSpan _ fun z hz => ?_
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 (List.map_cons (f := ν) ▸ hz : z ∈ (y :: l).map ν)
    rfl
  · refine FreeZ.wordSpan_le fun w hw => ?_
    have h1 : ∀ z ∈ w.1 :: w.2, ν ((0 : ZMod 1), z.2) = z := fun z hz =>
      Prod.ext (Prod.ext (Subsingleton.elim _ _) (hw z hz).symm) rfl
    refine ⟨FreeZ.basis ℂ (Cyc.PL 1) (((0 : ZMod 1), w.1.2),
      w.2.map fun z => ((0 : ZMod 1), z.2)), ?_⟩
    rw [hb, h1 _ List.mem_cons_self, List.map_map]
    have h2 : w.2.map (ν ∘ fun z => ((0 : ZMod 1), z.2)) = w.2 :=
      (List.map_congr_left fun z hz => h1 z (List.mem_cons_of_mem _ hz)).trans (List.map_id _)
    rw [h2]
  · obtain ⟨ψ, hψ, -, hr⟩ := Sup.even_part ℂ n
    have hmem : ∀ u : NFs ℂ n, u ∈ NFs.parity ℂ n 0 ↔ ∃ a, ψ a = u := fun u => by
      rw [← hr]
      rfl
    have hψg : ∀ b : (Cyc.Lab 1).Var → NF ℂ (n / 2 : ℕ),
        ψ (FreeZ.evalLin (Cyc.PL 1) b g) = FreeZ.evalLin (Cyc.PL 1) (fun z => ψ (b z)) g :=
      fun b => FreeZ.map_evalLin (ψ : NF ℂ (n / 2 : ℕ) →ₗ[ℂ] NFs ℂ n) (map_mul ψ) b g
    rw [mem_T]
    constructor
    · intro h b _
      refine hψ ?_
      rw [hψg, map_zero, ← h (fun z => if PL 1 z = 0 then ψ (b ((0 : ZMod 1), z.2)) else 0)
        fun z => ?_, hev]
      · refine congrArg (fun a => FreeZ.evalLin (Cyc.PL 1) a g) (funext fun z => ?_)
        have hz : z = ((0 : ZMod 1), z.2) :=
          Prod.ext (Subsingleton.elim (α := ZMod 1) _ _) rfl
        exact (congrArg (fun w => ψ (b w)) hz).trans (ite_eq_left rfl).symm
      · by_cases hz : PL 1 z = 0
        · rw [ite_eq_left hz, hz]
          exact (hmem _).2 ⟨_, rfl⟩
        · rw [ite_eq_right hz]
          exact Submodule.zero_mem _
    · intro h a ha
      rw [hev]
      choose b hb' using fun z => (hmem (a (ν z))).1 (ha (ν z))
      have h1 : (fun z => a (ν z)) = fun z => ψ (b z) := funext fun z => (hb' z).symm
      rw [h1, ← hψg, h b (Cyc.admissible_iff.2 fun z => ?_), map_zero]
      rw [NF.Gam_one]
      exact Submodule.mem_top

end SDer

end ZinbielGradedIdentities
