/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.Codimension

/-!
# A derivation of `NF_∞` and the identities of `NF_n` (Section 4.1)

* `Der.leftPow_eq_span`, `Der.O_eq`: the powers `NF_n^N` and the sets `O_N`;
* `Der.cf`, `Der.eval_eq_cf`: the numbers `c_f(k)`; `Der.mem_T_iff_levels`: identities and levels;
* `Der.D`, `Der.D_mul`, `Der.level_eq`, `Der.vanish_pred`: Lemma 31 (`lem:der`);
* `Der.thmA_iff`, `Der.thmA_rank`: Theorem 32 (`thm:ordinary`), (A);
* `Der.thmB_iff`, `Der.thmB_codim`, `Der.thmB_conjecture`: Theorem 32 (`thm:ordinary`), (B).
-/

open Module MeasureTheory Set Polynomial
open ZinbielGradings (IsGrading IsZinbielSuperalgebra Grading trivialParity IsZinbiel leftPow cNF)

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

namespace Der

open Chain (e)
open IntegralModel (evalWord cw deltaW sPow simplex PModel intMul formalInt)
open Cyc (Lab PL T P mono poly codim)
open Codim (c canon numInv ConjectureFor)

/-! ### The powers of `NF_n` and the order of an element -/

/-- Section 4: `ord(a) = min{i : α_i ≠ 0}` for `0 ≠ a = ∑ α_i e_i`. -/
noncomputable def ord {n : ℕ∞} (a : NF ℂ n) : ℕ :=
  sInf {i | ∃ h : 1 ≤ i ∧ (i : ℕ∞) ≤ n, (Chain.basis ℂ cNF n).repr a ⟨i, h⟩ ≠ 0}

/-- Section 4: `O_N = NF_n^N ∖ NF_n^{N+1}`. -/
def O (n : ℕ∞) (N : ℕ) : Set (NF ℂ n) :=
  {a | a ∈ leftPow ℂ (NF ℂ n) N ∧ a ∉ leftPow ℂ (NF ℂ n) (N + 1)}

/-- Section 4: `NF_n^N = ⟨e_N, …, e_n⟩` (`= ⟨e_N, e_{N+1}, …⟩` for `n = ∞`). -/
theorem leftPow_eq_span (n : ℕ∞) {N : ℕ} (hN : 1 ≤ N) : leftPow ℂ (NF ℂ n) N =
    Submodule.span ℂ {u | ∃ k : ℕ, N ≤ k ∧ (k : ℕ∞) ≤ n ∧ u = e k} := by
  rw [Chain.leftPow_eq_tail cNF_one hN]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨k, hk, rfl⟩
    by_cases h : (k : ℕ∞) ≤ n
    · exact Submodule.subset_span ⟨k, hk, h, rfl⟩
    · rw [Chain.e_eq_zero (Or.inr (not_le.1 h))]
      exact Submodule.zero_mem _
  · rintro _ ⟨k, hk, -, rfl⟩
    exact ⟨k, hk, rfl⟩

/-- Section 4: `O_N = {a ≠ 0 : ord(a) = N}`. -/
theorem O_eq (n : ℕ∞) {N : ℕ} (hN : 1 ≤ N) : O n N = {a | a ≠ 0 ∧ ord a = N} := by
  ext a
  change (a ∈ leftPow ℂ (NF ℂ n) N ∧ a ∉ leftPow ℂ (NF ℂ n) (N + 1)) ↔ a ≠ 0 ∧ ord a = N
  rw [Chain.leftPow_eq_tail cNF_one hN, Chain.leftPow_eq_tail cNF_one (by omega),
    Chain.mem_tail_iff, Chain.mem_tail_iff]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨k, hk⟩ := not_forall.1 h2
    obtain ⟨hk1, hk2⟩ := Classical.not_imp.1 hk
    have hkN : (k : ℕ) = N := by
      by_contra hne
      exact hk2 (h1 k (by omega))
    refine ⟨fun h0 => hk2 (by rw [h0, map_zero, Finsupp.zero_apply]), le_antisymm ?_ ?_⟩
    · have hN' : 1 ≤ N ∧ (N : ℕ∞) ≤ n := by rw [← hkN]; exact k.2
      have hkeq : (⟨N, hN'⟩ : Idx n) = k := Subtype.ext hkN.symm
      exact Nat.sInf_le ⟨hN', by rwa [hkeq]⟩
    · refine le_csInf ⟨k, k.2, hk2⟩ ?_
      rintro i ⟨hi, hi0⟩
      by_contra hlt
      exact hi0 (h1 ⟨i, hi⟩ (not_le.1 hlt))
  · rintro ⟨h0, rfl⟩
    have hne : {i : ℕ | ∃ h : 1 ≤ i ∧ (i : ℕ∞) ≤ n,
        (Chain.basis ℂ cNF n).repr a ⟨i, h⟩ ≠ 0}.Nonempty := by
      by_contra hc
      refine h0 ((Chain.basis ℂ cNF n).repr.map_eq_zero_iff.1 (Finsupp.ext fun i => ?_))
      by_contra hi
      exact hc ⟨i, i.2, hi⟩
    obtain ⟨h1, h2⟩ := Nat.sInf_mem hne
    refine ⟨fun k hk => ?_, fun h => h2 (h ⟨_, h1⟩ (Nat.lt_succ_self _))⟩
    by_contra hk0
    exact Nat.notMem_of_lt_sInf hk ⟨k.2, hk0⟩

/-! ### The numbers `c_f(k)` -/

/-- The substitution `x_i ↦ e_{k_i}`. -/
noncomputable def ev (n : ℕ∞) {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (k : Fin m → ℕ) :
    (Lab 1).Var → NF ℂ n := Function.extend x (fun i => e (k i)) 0

/-- The coefficient of `e_N` in an element of `NF_∞`. -/
noncomputable def coeffN (N : ℕ) : NF ℂ ⊤ →ₗ[ℂ] ℂ :=
  if h : 1 ≤ N then Finsupp.lapply ⟨N, h, le_top⟩ ∘ₗ (Chain.basis ℂ cNF ⊤).repr.toLinearMap else 0

/-- Section 4: the number `c_f(k)` for a multihomogeneous polynomial `f` of multidegree `d`, defined
by `f(e_{k_1}, …, e_{k_m}) = c_f(k) e_{⟨d,k⟩}` in `NF_∞`. -/
noncomputable def cf {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ) (f : (Lab 1).F ℂ)
    (k : Fin m → ℕ) : ℂ := coeffN (∑ i, d i * k i) (FreeZ.evalLin (PL 1) (ev ⊤ x k) f)

/-- The multidegree `d = (d_1, …, d_m)` as a multiset of variables. -/
def mdeg {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ) : Multiset (Lab 1).Var :=
  ∑ i, d i • {x i}

/-- `k_i` as a function of the variable `x_i`. -/
noncomputable def kap {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (k : Fin m → ℕ) : (Lab 1).Var → ℕ :=
  Function.extend x k 0

theorem kap_x {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (k : Fin m → ℕ) (i : Fin m) :
    kap x k (x i) = k i := x.injective.extend_apply _ _ _

theorem ev_x (n : ℕ∞) {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (k : Fin m → ℕ) (i : Fin m) :
    ev n x k (x i) = e (k i) := x.injective.extend_apply _ _ _

theorem ev_eq (n : ℕ∞) {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (k : Fin m → ℕ) (z : (Lab 1).Var) :
    ev n x k z = e (kap x k z) := by
  by_cases hz : ∃ i, x i = z
  · obtain ⟨i, rfl⟩ := hz
    rw [ev_x, kap_x]
  · have h1 : ev n x k z = 0 := Function.extend_apply' _ _ _ hz
    have h2 : kap x k z = 0 := Function.extend_apply' _ _ _ hz
    rw [h1, h2, Chain.e_eq_zero (Or.inl rfl)]

theorem mdeg_sum {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d k : Fin m → ℕ) :
    ((mdeg x d).map (kap x k)).sum = ∑ i, d i * k i := by
  rw [mdeg]
  induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Multiset.map_add, Multiset.sum_add, ih,
      Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton, kap_x,
      smul_eq_mul]

theorem mem_mdeg {m : ℕ} {x : Fin m ↪ (Lab 1).Var} {d : Fin m → ℕ} {z : (Lab 1).Var}
    (h : z ∈ mdeg x d) : ∃ i, x i = z := by
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 h
  exact ⟨i, (Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul hi)).symm⟩

/-- Section 4: every monomial of multidegree `d` maps `(e_{k_1}, …, e_{k_m})` to a multiple of
`e_{⟨d,k⟩}`. -/
theorem monomial_eval (n : ℕ∞) {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d k : Fin m → ℕ)
    (hk : ∀ i, 1 ≤ k i) (y : (Lab 1).Var) (l : List (Lab 1).Var)
    (h : ((y :: l : List _) : Multiset _) = mdeg x d) :
    ∃ a : ℂ, FreeZ.evalLin (PL 1) (ev n x k) (FreeZ.basis ℂ (PL 1) (y, l)) =
      a • e (∑ i, d i * k i) := by
  have hy : ∀ a ∈ kap x k y :: l.map (kap x k), 1 ≤ a := by
    intro a ha
    rw [← List.map_cons] at ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    have hz' : z ∈ mdeg x d := by rw [← h]; exact hz
    obtain ⟨i, rfl⟩ := mem_mdeg hz'
    rw [kap_x]
    exact hk i
  refine ⟨((IntegralModel.cExplicit (kap x k y :: l.map (kap x k)) : ℚ) : ℂ), ?_⟩
  rw [FreeZ.evalLin_basis, ev_eq, List.map_congr_left fun z _ => ev_eq n x k z]
  refine Eq.trans ?_ ((IntegralModel.rnorm_e_eq (K := ℂ) (n := n) _ _ hy).trans ?_)
  · rw [List.map_map]
    rfl
  · congr 2
    rw [← List.map_cons, ← mdeg_sum x d k, ← h, Multiset.map_coe, Multiset.sum_coe]

theorem coeffN_e {N : ℕ} (h : 1 ≤ N) : coeffN N (e N) = 1 := by
  rw [coeffN, dite_eq_left h]
  change (Chain.basis ℂ cNF ⊤).repr (e N) ⟨N, h, le_top⟩ = 1
  rw [Chain.basis_repr_e (K := ℂ) (c := cNF) (⟨N, h, le_top⟩ : Idx ⊤), Finsupp.single_eq_same]

theorem coeffN_smul_e (a : ℂ) (N : ℕ) : coeffN N (a • e N) • (e N : NF ℂ ⊤) = a • e N := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · rw [Chain.e_eq_zero (Or.inl rfl), smul_zero, smul_zero]
  · rw [map_smul, coeffN_e h, smul_eq_mul, mul_one]

theorem trunc_eval (n : ℕ∞) {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (k : Fin m → ℕ) (f : (Lab 1).F ℂ) :
    FreeZ.evalLin (PL 1) (ev n x k) f =
      Chain.trunc ℂ cNF ⊤ n (FreeZ.evalLin (PL 1) (ev ⊤ x k) f) := by
  rw [FreeZ.map_evalLin _ (Chain.trunc_mul le_top)]
  congr 2
  funext z
  rw [ev_eq, ev_eq, Chain.trunc_e le_top]

/-- Section 4: `f(e_{k_1}, …, e_{k_m}) = c_f(k) e_{⟨d,k⟩}` for a multihomogeneous `f` of multidegree
`d`; with the same `c_f(k)` this holds in every `NF_n`. -/
theorem eval_eq_cf (n : ℕ∞) {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ) {f : (Lab 1).F ℂ}
    (hf : f ∈ FreeZ.multi ℂ (PL 1) (mdeg x d)) (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i) :
    FreeZ.evalLin (PL 1) (ev n x k) f = cf x d f k • e (∑ i, d i * k i) := by
  have h1 : FreeZ.multi ℂ (PL 1) (mdeg x d) ≤
      (Submodule.span ℂ {(e (∑ i, d i * k i) : NF ℂ ⊤)}).comap
      (FreeZ.evalLin (PL 1) (ev ⊤ x k)) := FreeZ.wordSpan_le fun w hw => by
    obtain ⟨a, ha⟩ := monomial_eval ⊤ x d k hk w.1 w.2 hw
    exact Submodule.mem_span_singleton.2 ⟨a, ha.symm⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h1 hf)
  have h2 : FreeZ.evalLin (PL 1) (ev ⊤ x k) f = cf x d f k • e (∑ i, d i * k i) := by
    rw [cf, ← ha, coeffN_smul_e]
  rw [trunc_eval, h2, map_smul, Chain.trunc_e le_top]

/-- `c_f(k)` for a multilinear polynomial `f`. -/
noncomputable def cl {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (f : (Lab 1).F ℂ) (k : Fin m → ℕ) : ℂ :=
  cf x (fun _ => 1) f k

/-- Section 4: a multilinear polynomial has the multidegree `(1, …, 1)`, and
`⟨d, k⟩ = |k|`. -/
theorem multilinear_mdeg {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (k : Fin m → ℕ) :
    P x = FreeZ.multi ℂ (PL 1) (mdeg x fun _ => 1) ∧ ∑ i, 1 * k i = ∑ i, k i := by
  refine ⟨?_, by simp only [one_mul]⟩
  have h : mdeg x (fun _ => 1) = Finset.univ.val.map x := by
    rw [mdeg]
    simp only [one_smul]
    change (Finset.univ.val.map ((fun z => ({z} : Multiset (Lab 1).Var)) ∘ x)).sum = _
    rw [← Multiset.map_map, Multiset.sum_map_singleton]
  rw [h]
  rfl

theorem one_le_sum {m : ℕ} (hm : 1 ≤ m) {k : Fin m → ℕ} (hk : ∀ i, 1 ≤ k i) : 1 ≤ ∑ i, k i :=
  (hk ⟨0, by omega⟩).trans
    (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

theorem sum_word_e (n : ℕ∞) {m : ℕ} (hm : 1 ≤ m) (α : Equiv.Perm (Fin m) → ℂ) {k : Fin m → ℕ}
    (hk : ∀ i, 1 ≤ k i) : ∑ σ, α σ • evalWord (List.ofFn fun j => (e (k (σ j)) : NF ℂ n)) =
      (∑ σ, α σ * (cw σ k : ℂ)) • e (∑ i, k i) := by
  simp only [IntegralModel.prop_coef_b hm k hk, smul_smul, ← Finset.sum_smul]

/-- Section 4: `c_f(k) = ∑_w α_w c_w(k)` for `f = ∑_w α_w w`. -/
theorem cl_poly {m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab 1).Var) (α : Equiv.Perm (Fin m) → ℂ)
    {k : Fin m → ℕ} (hk : ∀ i, 1 ≤ k i) : cl x (poly x α) k = ∑ σ, α σ * (cw σ k : ℂ) := by
  rw [cl, cf, Cyc.evalLin_poly]
  simp only [ev_x, one_mul]
  rw [sum_word_e ⊤ hm α hk, map_smul, coeffN_e (one_le_sum hm hk), smul_eq_mul, mul_one]

/-- Section 4: the function `c` vanishes on the level `N`, i.e. `c(k) = 0` for all `k ∈ ℕ^m`,
`k_i ≥ 1`, with `|k| = N`. -/
def Vanishes {m : ℕ} (c : (Fin m → ℕ) → ℂ) (N : ℕ) : Prop :=
  ∀ k : Fin m → ℕ, (∀ i, 1 ≤ k i) → ∑ i, k i = N → c k = 0

/-- A multilinear polynomial of degree `0` is zero; otherwise it is `∑_w α_w w`. -/
theorem cases_P {m : ℕ} {x : Fin m ↪ (Lab 1).Var} {f : (Lab 1).F ℂ} (hf : f ∈ P x) :
    (m = 0 ∧ f = 0) ∨ (1 ≤ m ∧ ∃ α, f = poly x α) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [P, FreeZ.multilin_zero] at hf
    exact Or.inl ⟨rfl, (Submodule.mem_bot ℂ).1 hf⟩
  · obtain ⟨α, h, -⟩ := (Cyc.mem_P_iff hm x f).1 hf
    exact Or.inr ⟨hm, α, h⟩

theorem cl_zero {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (k : Fin m → ℕ) : cl x 0 k = 0 := by
  rw [cl, cf, map_zero, map_zero]

/-- Section 4: a multilinear `f` is an identity of `NF_n` iff `c_f` vanishes on all levels
`N ≤ n`. -/
theorem mem_T_iff_levels (n : ℕ∞) {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ}
    (hf : f ∈ P x) : f ∈ T n 1 ↔ ∀ N : ℕ, (N : ℕ∞) ≤ n → Vanishes (cl x f) N := by
  rcases cases_P hf with ⟨-, rfl⟩ | ⟨hm, α, rfl⟩
  · exact ⟨fun _ N _ k _ _ => cl_zero x k, fun _ => Submodule.zero_mem _⟩
  · rw [Cyc.mem_T_iff_basis hm x (fun _ => 1) (Codim.deg_eq x _)]
    constructor
    · rintro h N hN k hk rfl
      have h1 := h k hk fun _ => Nat.modEq_one
      rw [sum_word_e n hm α hk, ← cl_poly hm x α hk] at h1
      exact (smul_eq_zero.1 h1).resolve_right (Chain.e_ne_zero (one_le_sum hm hk) hN)
    · intro h k hk _
      rw [sum_word_e n hm α hk, ← cl_poly hm x α hk]
      by_cases hN : ((∑ i, k i : ℕ) : ℕ∞) ≤ n
      · rw [h _ hN k hk rfl, zero_smul]
      · rw [Chain.e_eq_zero (Or.inr (not_le.1 hN)), smul_zero]

/-! ### Lemma 31 (`lem:der`) -/

/-- Lemma 31 (`lem:der`): the linear map `D(e_k) = k(k+1) e_{k+1}` of `NF_∞`. -/
noncomputable def D : NF ℂ ⊤ →ₗ[ℂ] NF ℂ ⊤ :=
  (Chain.basis ℂ cNF ⊤).constr ℂ fun k => ((k : ℕ) * ((k : ℕ) + 1) : ℂ) • e ((k : ℕ) + 1)

theorem D_e (k : ℕ) : D (e k) = (k * (k + 1) : ℂ) • e (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Chain.e_eq_zero (Or.inl rfl), map_zero, Nat.cast_zero, zero_mul, zero_smul]
  · have h : (e k : NF ℂ ⊤) = Chain.basis ℂ cNF ⊤ ⟨k, hk, le_top⟩ :=
      Chain.e_eq_basis (K := ℂ) (c := cNF) (⟨k, hk, le_top⟩ : Idx ⊤)
    rw [h, D, Basis.constr_basis]

/-- Proof of Lemma 31 (`lem:der`): `t² (t^k/k!)' = t^{k+1}/(k-1)! = k(k+1) t^{k+1}/(k+1)!`. -/
theorem model_mon {k : ℕ} (hk : 1 ≤ k) :
    (X ^ 2 * derivative (C ((k.factorial : ℂ)⁻¹) * X ^ k) : ℂ[X]) =
      C (((k - 1).factorial : ℂ)⁻¹) * X ^ (k + 1) ∧
    (C (((k - 1).factorial : ℂ)⁻¹) * X ^ (k + 1) : ℂ[X]) =
      C (k * (k + 1) : ℂ) * (C (((k + 1).factorial : ℂ)⁻¹) * X ^ (k + 1)) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hf : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h1 : (k.factorial : ℂ) = k * (k - 1).factorial := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
  constructor
  · rw [derivative_C_mul_X_pow, mul_left_comm, ← pow_add, show 2 + (k - 1) = k + 1 by omega, h1]
    congr 2
    field_simp
  · rw [← mul_assoc, ← C_mul, Nat.factorial_succ, Nat.cast_mul, h1]
    congr 2
    push_cast
    field_simp

/-- Proof of Lemma 31 (`lem:der`): in the model `P` we have `D(g) = t² g'`. -/
theorem D_model (a : NF ℂ ⊤) : PModel.toPoly ℂ (IntegralModel.isoLin ℂ (D a)) =
    X ^ 2 * derivative (PModel.toPoly ℂ (IntegralModel.isoLin ℂ a)) := by
  have h : PModel.toPolyLin ℂ ∘ₗ (IntegralModel.isoLin ℂ).toLinearMap ∘ₗ D =
      LinearMap.mulLeft ℂ (X ^ 2 : ℂ[X]) ∘ₗ derivative ∘ₗ PModel.toPolyLin ℂ ∘ₗ
        (IntegralModel.isoLin ℂ).toLinearMap := by
    refine (Chain.basis ℂ cNF ⊤).ext fun k => ?_
    rw [← Chain.e_eq_basis]
    change PModel.toPoly ℂ (IntegralModel.isoLin ℂ (D (e k))) =
      X ^ 2 * derivative (PModel.toPoly ℂ (IntegralModel.isoLin ℂ (e k)))
    have hk := k.2.1
    rw [D_e, map_smul, IntegralModel.isoLin_e, IntegralModel.isoLin_e, PModel.toPoly_smul,
      PModel.toPoly_mon ℂ (by omega), PModel.toPoly_mon ℂ hk, (model_mon hk).1, (model_mon hk).2,
      smul_eq_C_mul]
  exact LinearMap.congr_fun h a

/-- Proof of Lemma 31 (`lem:der`):
`D(g)·h + g·D(h) = ∫_0^t ((s²g')'h + g's²h') ds = ∫_0^t (s²g'h)' ds = t²g'h = D(g·h)`. -/
theorem model_leibniz (g h : ℂ[X]) :
    intMul ℂ (X ^ 2 * derivative g) h + intMul ℂ g (X ^ 2 * derivative h) =
      formalInt ℂ (derivative (X ^ 2 * derivative g) * h + derivative g * (X ^ 2 * derivative h)) ∧
    formalInt ℂ (derivative (X ^ 2 * derivative g) * h + derivative g * (X ^ 2 * derivative h)) =
      formalInt ℂ (derivative (X ^ 2 * derivative g * h)) ∧
    formalInt ℂ (derivative (X ^ 2 * derivative g * h)) = X ^ 2 * derivative g * h ∧
    X ^ 2 * derivative g * h = X ^ 2 * derivative (intMul ℂ g h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IntegralModel.intMul_apply, IntegralModel.intMul_apply, ← map_add]
  · have h1 : derivative (X ^ 2 * derivative g * h) =
        derivative (X ^ 2 * derivative g) * h + derivative g * (X ^ 2 * derivative h) := by
      rw [derivative_mul (f := X ^ 2 * derivative g)]
      ring
    rw [h1]
  · refine IntegralModel.eq_of_derivative_eq ℂ (IntegralModel.derivative_formalInt ℂ _) ?_
    rw [(IntegralModel.coeff_formalInt ℂ _ 0).1, mul_assoc, pow_two, mul_assoc, coeff_X_mul_zero]
  · rw [IntegralModel.derivative_intMul, mul_assoc]

/-- Lemma 31 (`lem:der`): `D` is a derivation. -/
theorem D_mul (a b : NF ℂ ⊤) : D (a * b) = D a * b + a * D b := by
  refine (IntegralModel.isoLin ℂ).injective (PModel.toPoly_injective ℂ ?_)
  rw [D_model, IntegralModel.isoLin_mul, PModel.toPoly_mul, map_add, PModel.toPoly_add,
    IntegralModel.isoLin_mul, IntegralModel.isoLin_mul, PModel.toPoly_mul, PModel.toPoly_mul,
    D_model, D_model]
  obtain ⟨h1, h2, h3, h4⟩ := model_leibniz (PModel.toPoly ℂ (IntegralModel.isoLin ℂ a))
    (PModel.toPoly ℂ (IntegralModel.isoLin ℂ b))
  rw [h1, h2, h3, h4]

theorem derivation_ofFn {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    (D : A →ₗ[ℂ] A) (hD : ∀ a b, D (a * b) = D a * b + a * D b) {m : ℕ} (b : Fin (m + 1) → A) :
    D (evalWord (List.ofFn b)) = ∑ j, evalWord (List.ofFn (Function.update b j (D (b j)))) := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_one]
    change D (b 0) = Function.update b 0 (D (b 0)) 0
    rw [Function.update_self]
  | succ m ih =>
    have h : ∀ c : Fin (m + 1 + 1) → A,
        evalWord (List.ofFn c) = c 0 * evalWord (List.ofFn fun i => c i.succ) := fun c => by
      rw [List.ofFn_succ, IntegralModel.evalWord_cons_ofFn]
    rw [h, hD, ih, Fin.sum_univ_succ fun j => evalWord (List.ofFn (Function.update b j (D (b j)))),
      h (Function.update b 0 (D (b 0))), Function.update_self, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h, Function.update_of_ne (Fin.succ_ne_zero j).symm]
    congr 3
    funext i
    by_cases hij : i = j
    · rw [hij, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hij, Function.update_of_ne fun h => hij (Fin.succ_injective _ h)]

theorem evalLin_word' {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A] {m : ℕ}
    (a : (Lab 1).Var → A) (y : Fin (m + 1) → (Lab 1).Var) :
    FreeZ.evalLin (PL 1) a (Cyc.word y) = evalWord (List.ofFn fun j => a (y j)) := by
  have : Cyc.word y = FreeZ.basis ℂ (PL 1) (y 0, List.ofFn fun j : Fin m => y j.succ) := by
    rw [FreeZ.basis_eq_rnorm, List.map_ofFn, Cyc.word, List.ofFn_succ]
    rfl
  rw [this, FreeZ.evalLin_basis, List.map_ofFn, List.ofFn_succ]
  rfl

open Classical in
/-- Proof of Lemma 31 (`lem:der`): a derivation of any algebra satisfies
`D(f(a_1, …, a_m)) = ∑_i f(a_1, …, D(a_i), …, a_m)` for every multilinear `f`. -/
theorem derivation_multilinear {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    (D : A →ₗ[ℂ] A) (hD : ∀ a b, D (a * b) = D a * b + a * D b) {m : ℕ}
    (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) (a : (Lab 1).Var → A) :
    D (FreeZ.evalLin (PL 1) a f) =
      ∑ i, FreeZ.evalLin (PL 1) (Function.update a (x i) (D (a (x i)))) f := by
  rcases cases_P hf with ⟨-, rfl⟩ | ⟨hm, α, rfl⟩
  · simp only [map_zero, Finset.sum_const_zero]
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [poly, map_sum, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    rw [mono, evalLin_word', derivation_ofFn D hD, ← Equiv.sum_comp σ fun i =>
      FreeZ.evalLin (PL 1) (Function.update a (x i) (D (a (x i)))) (Cyc.word fun j => x (σ j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [evalLin_word']
    congr 2
    funext l
    by_cases hl : l = j
    · rw [hl, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hl,
        Function.update_of_ne fun h => hl (σ.injective (x.injective h))]

theorem one_le_add {m : ℕ} {k : Fin m → ℕ} (hk : ∀ i, 1 ≤ k i) (i j : Fin m) :
    1 ≤ (k + Pi.single i 1 : Fin m → ℕ) j := by
  rw [Pi.add_apply]; exact (hk j).trans (Nat.le_add_right _ _)

theorem sum_add {m : ℕ} (k : Fin m → ℕ) (i : Fin m) :
    ∑ j, (k + Pi.single i 1 : Fin m → ℕ) j = ∑ j, k j + 1 := by
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib, Finset.sum_pi_single', ite_eq_left (Finset.mem_univ _)]

theorem word_update {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) {k : Fin (m + 1) → ℕ}
    (hk : ∀ i, 1 ≤ k i) (j : Fin (m + 1)) :
    evalWord (List.ofFn (Function.update (fun j => (e (k (σ j)) : NF ℂ ⊤)) j (D (e (k (σ j)))))) =
      ((k (σ j) * (k (σ j) + 1) : ℂ) * (cw σ (k + Pi.single (σ j) 1) : ℂ)) •
        (e (∑ i, k i + 1) : NF ℂ ⊤) := by
  have h3 := IntegralModel.prop_coef_b (Nat.le_add_left 1 m) (n := ⊤) (k + Pi.single (σ j) 1)
    (one_le_add hk _) σ
  have h4 : (Function.update (fun j => (e (k (σ j)) : NF ℂ ⊤)) j (e (k (σ j) + 1))) =
      fun l => e ((k + Pi.single (σ j) 1 : Fin (m + 1) → ℕ) (σ l)) := by
    funext l
    by_cases hl : l = j
    · rw [hl, Function.update_self, Pi.add_apply, Pi.single_eq_same]
    · rw [Function.update_of_ne hl, Pi.add_apply,
        Pi.single_eq_of_ne (fun h => hl (σ.injective h)), add_zero]
  rw [D_e, ← Cyc.mulW_apply, MultilinearMap.map_update_smul, Cyc.mulW_apply, h4, h3, sum_add,
    smul_smul]
  rfl

theorem cw_level {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin m)) {k : Fin m → ℕ}
    (hk : ∀ i, 1 ≤ k i) : ((∑ i, k i : ℕ) * ((∑ i, k i : ℕ) + 1) : ℂ) * (cw σ k : ℂ) =
      ∑ i, (k i * (k i + 1) : ℂ) * (cw σ (k + Pi.single i 1) : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 : ((cw σ k : ℂ) * ((∑ i, k i : ℕ) * ((∑ i, k i : ℕ) + 1) : ℂ)) •
      (e (∑ i, k i + 1) : NF ℂ ⊤) = (∑ j, (k (σ j) * (k (σ j) + 1) : ℂ) *
        (cw σ (k + Pi.single (σ j) 1) : ℂ)) • (e (∑ i, k i + 1) : NF ℂ ⊤) := by
    rw [Finset.sum_smul, ← smul_smul, ← D_e, ← map_smul,
      ← IntegralModel.prop_coef_b (n := ⊤) hm k hk σ,
      derivation_ofFn D D_mul fun j => (e (k (σ j)) : NF ℂ ⊤)]
    exact Finset.sum_congr rfl fun j _ => word_update σ hk j
  have h2 : (e (∑ i, k i + 1) : NF ℂ ⊤) ≠ 0 := Chain.e_ne_zero (Nat.le_add_left 1 _) le_top
  have h4 := smul_left_injective ℂ h2 h1
  refine (mul_comm _ _).trans (h4.trans ?_)
  exact Fintype.sum_equiv σ _ _ fun _ => rfl

/-- Lemma 31 (`lem:der`), (eq:level):
`|k| (|k|+1) c_f(k) = ∑_i k_i (k_i+1) c_f(k + ε_i)`. -/
theorem level_eq {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    {k : Fin m → ℕ} (hk : ∀ i, 1 ≤ k i) :
    ((∑ i, k i : ℕ) * ((∑ i, k i : ℕ) + 1) : ℂ) * cl x f k =
      ∑ i, (k i * (k i + 1) : ℂ) * cl x f (k + Pi.single i 1) := by
  rcases cases_P hf with ⟨-, rfl⟩ | ⟨hm, α, rfl⟩
  · simp only [cl_zero, mul_zero, Finset.sum_const_zero]
  · have hk' : ∀ i j, 1 ≤ (k + Pi.single i 1 : Fin m → ℕ) j := fun i j => by
      rw [Pi.add_apply]; exact (hk j).trans (Nat.le_add_right _ _)
    simp only [cl_poly hm x α hk, cl_poly hm x α (hk' _), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_left_comm, cw_level hm σ hk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- Lemma 31 (`lem:der`): if `c_f` vanishes on the level `N + 1`, then it vanishes on the
level `N`. -/
theorem vanish_pred {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) {N : ℕ}
    (h : Vanishes (cl x f) (N + 1)) : Vanishes (cl x f) N := by
  rintro k hk rfl
  rcases cases_P hf with ⟨-, rfl⟩ | ⟨hm, -⟩
  · exact cl_zero x k
  · have h1 := level_eq x hf hk
    have h3 : ∀ i, cl x f (k + Pi.single i 1) = 0 := fun i => by
      refine h _ (fun j => ?_) ?_
      · rw [Pi.add_apply]; exact (hk j).trans (Nat.le_add_right _ _)
      · simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib, Finset.sum_pi_single', ite_eq_left (Finset.mem_univ _)]
    simp only [h3, mul_zero, Finset.sum_const_zero] at h1
    refine (mul_eq_zero.1 h1).resolve_left ?_
    have h2 := one_le_sum hm hk
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (Nat.cast_add_one_ne_zero _)

/-! ### Theorem 32 (`thm:ordinary`), (A) -/

/-- Proof of Theorem 32 (`thm:ordinary`), (A): if `c_f` vanishes on the level `n`, then it vanishes
on all levels `N ≤ n`. -/
theorem vanish_le {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) {n N : ℕ}
    (hN : N ≤ n) (h : Vanishes (cl x f) n) : Vanishes (cl x f) N := by
  induction n, hN using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (vanish_pred x hf h)

theorem mem_T_iff_level {m n : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) :
    f ∈ T n 1 ↔ Vanishes (cl x f) n := by
  rw [mem_T_iff_levels n x hf]
  exact ⟨fun h => h n le_rfl, fun h N hN => vanish_le x hf (by exact_mod_cast hN) h⟩

/-- Theorem 32 (`thm:ordinary`), (A): a multilinear polynomial `f` of degree `m` is an identity of
`NF_n` iff `f(e_{k_1}, …, e_{k_m}) = 0` in `NF_∞` for all `k_i ≥ 1` with `k_1 + ⋯ + k_m = n`. (For
`m > n` there are no such `k`, and all `f` are identities.) -/
theorem thmA_iff {m n : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) :
    f ∈ T n 1 ↔ ∀ k : Fin m → ℕ, (∀ i, 1 ≤ k i) → ∑ i, k i = n →
      FreeZ.evalLin (PL 1) (ev ⊤ x k) f = 0 := by
  rw [mem_T_iff_level x hf]
  rcases cases_P hf with ⟨-, rfl⟩ | ⟨hm, -⟩
  · exact ⟨fun _ _ _ _ => map_zero _, fun _ k _ _ => cl_zero x k⟩
  · refine forall_congr' fun k => forall_congr' fun hk => forall_congr' fun _ => ?_
    have hf' := hf
    rw [(multilinear_mdeg x k).1] at hf'
    rw [eval_eq_cf ⊤ x _ hf' k hk, (multilinear_mdeg x k).2, smul_eq_zero]
    exact ⟨Or.inl, fun h => h.resolve_right (Chain.e_ne_zero (one_le_sum hm hk) le_top)⟩

/-- The matrix `(c_w(k))_{|k| = n, w}`. -/
noncomputable def levelMatrix (m n : ℕ) :
    Matrix {k : Fin m → ℕ // (∀ i, 1 ≤ k i) ∧ ∑ i, k i = n} (Equiv.Perm (Fin m)) ℝ :=
  fun k σ => cw σ k.1

theorem codim_rank {m : ℕ} (hm : 1 ≤ m) (n : ℕ∞) (x : Fin m ↪ (Lab 1).Var) {ι : Type*}
    (A : Matrix ι (Equiv.Perm (Fin m)) ℝ)
    (h : ∀ α, poly x α ∈ T n 1 ↔ ∀ k, ∑ σ, α σ * (A k σ : ℂ) = 0) : codim n x = A.rank := by
  let φ : (Equiv.Perm (Fin m) → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun α k => ∑ σ, α σ * (A k σ : ℂ)
      map_add' := fun α β => funext fun k => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c α => funext fun k => by simp [Finset.mul_sum, mul_assoc] }
  have hφ : ∀ α, poly x α ∈ T n 1 ↔ φ α = 0 := fun α => by
    rw [h, funext_iff]
    rfl
  rw [Cyc.codim_eq_finrank_range hm x φ hφ]
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h3 : finrank ℂ (LinearMap.ker φ) = finrank ℝ (LinearMap.ker A.mulVecLin) := by
    refine Cyc.finrank_complexification _ _ fun α => ?_
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply, funext_iff, funext_iff, funext_iff, ← forall_and]
    exact forall_congr' fun k => Cyc.sum_ofReal_eq_zero_iff α _
  rw [finrank_fintype_fun_eq_card] at h1 h2
  rw [← Matrix.finrank_range_mulVecLin]
  omega

/-- Theorem 32 (`thm:ordinary`), (A): `c_m(NF_n)` is the rank of the matrix
`(c_w(k))_{|k| = n, w}`. -/
theorem thmA_rank {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : c m n = (levelMatrix m n).rank := by
  refine codim_rank hm n (canon m) _ fun α => ?_
  rw [mem_T_iff_level _ (Cyc.poly_mem hm _ α)]
  exact ⟨fun h k => (cl_poly hm _ α k.2.1).symm.trans (h k.1 k.2.1 k.2.2),
    fun h k hk hs => (cl_poly hm _ α hk).trans (h ⟨k, hk, hs⟩)⟩

/-- Proof of Theorem 32 (`thm:ordinary`), (A): the rows of the matrix are the functionals
`f ↦ c_f(k)`, `|k| = n`. -/
theorem levelMatrix_row {m n : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab 1).Var)
    (k : {k : Fin m → ℕ // (∀ i, 1 ≤ k i) ∧ ∑ i, k i = n}) (α : Equiv.Perm (Fin m) → ℂ) :
    cl x (poly x α) k.1 = ∑ σ, α σ * (levelMatrix m n k σ : ℂ) := cl_poly hm x α k.2.1

/-- Proof of Theorem 32 (`thm:ordinary`), (C): `T(NF_n)`, `1 ≤ n < ∞`, is generated by its
multilinear elements of degrees `2, …, n + 1`. -/
theorem T_generated {n : ℕ} (hn : 1 ≤ n) : T n 1 = (Lab 1).tIdeal
    {f | f ∈ T n 1 ∧ ∃ (m : ℕ) (x : Fin m ↪ (Lab 1).Var), 2 ≤ m ∧ m ≤ n + 1 ∧ f ∈ P x} := by
  have hT := (Lab 1).isTIdeal_TG (NF.isZinbielSuperalgebra ℂ n) (NF.Gam ℂ n 1)
  refine le_antisymm ((Codim.T_eq_tIdeal n).le.trans ((Lab 1).tIdeal_le
    ((Lab 1).isTIdeal_tIdeal _) ?_)) ((Lab 1).tIdeal_le hT fun f hf => hf.1)
  rintro f ⟨hfT, m, x, hm, hfx⟩
  by_cases h2 : 2 ≤ m
  · exact (Lab 1).subset_tIdeal _ ⟨hfT, m, x, h2, hm, hfx⟩
  · have h0 : f = 0 := by
      obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · rw [P, FreeZ.multilin_zero] at hfx
        exact (Submodule.mem_bot ℂ).1 hfx
      · refine (Lab 1).eq_zero_of_multilin_one _ hfx hfT ?_
        rw [Cyc.Gam_supp le_rfl (by exact_mod_cast hn)]
        rfl
    rw [h0]
    exact Submodule.zero_mem _

/-- Proof of Theorem 32 (`thm:ordinary`), (C): all monomials of degree `n + 1` are identities of
`NF_n`. -/
theorem monomial_mem_T (n : ℕ) (y : (Lab 1).Var) (l : List (Lab 1).Var) (hl : l.length = n) :
    FreeZ.basis ℂ (PL 1) (y, l) ∈ T n 1 := by
  rw [FreeZ.basis_eq_rnorm]
  exact (Lab 1).rnorm_mem_TG _ (NF.leftPow_succ_eq_bot ℂ n) y l (by rw [hl])

/-! ### Theorem 32 (`thm:ordinary`), (B) -/

/-- The position of `x_i` in the right-normed monomial `w = [x_{σ(1)} ⋯ x_{σ(m)}]`. -/
def pos {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) : ℕ := σ.symm i + 1

/-- Proof of Theorem 32 (`thm:ordinary`), (B): the vector `v_w = (m + 1 - pos_w(x_i))_i`. -/
def v {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) : ℂ := m + 1 - pos σ i

/-- Proof of Theorem 32 (`thm:ordinary`), (B): `L_i(f) = ∑_w α_w (m + 1 - pos_w(x_i))`. -/
noncomputable def L {m : ℕ} (i : Fin m) : (Equiv.Perm (Fin m) → ℂ) →ₗ[ℂ] ℂ :=
  Fintype.linearCombination ℂ fun σ => v σ i

theorem L_apply {m : ℕ} (i : Fin m) (α : Equiv.Perm (Fin m) → ℂ) :
    L i α = ∑ σ, α σ * (m + 1 - pos σ i) := by
  rw [L, Fintype.linearCombination_apply]
  rfl

/-- Proof of Theorem 32 (`thm:ordinary`), (B): the vectors `k` with `|k| = m + 1` are
`(1, …, 1) + ε_i`. -/
theorem level_succ_iff {m : ℕ} (k : Fin m → ℕ) : ((∀ i, 1 ≤ k i) ∧ ∑ i, k i = m + 1) ↔
    ∃ i, k = (fun _ => 1) + Pi.single i 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ∑ i, (k i - 1) = 1 := by
      have : ∑ i, k i = ∑ i, (k i - 1) + ∑ _i : Fin m, 1 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by have := h1 i; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
      omega
    obtain ⟨i, hi⟩ : ∃ i, k i - 1 ≠ 0 := by
      by_contra! h
      simp [h] at h3
    have h4 : k i - 1 + ∑ j ∈ Finset.univ.erase i, (k j - 1) = ∑ j, (k j - 1) :=
      Finset.add_sum_erase Finset.univ (fun i => k i - 1) (Finset.mem_univ i)
    have h5 : ∑ j ∈ Finset.univ.erase i, (k j - 1) = 0 := by
      omega
    refine ⟨i, funext fun j => ?_⟩
    rw [Pi.add_apply]
    by_cases hj : j = i
    · rw [hj, Pi.single_eq_same]
      have := h1 i
      omega
    · rw [Pi.single_eq_of_ne hj]
      have := Finset.sum_eq_zero_iff.1 h5 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
      have := h1 j
      omega
  · rintro ⟨i, rfl⟩
    refine ⟨fun j => ?_, ?_⟩
    · rw [Pi.add_apply]; omega
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, Finset.sum_pi_single', ite_eq_left (Finset.mem_univ _)]
      simp

theorem prod_suf {m : ℕ} (p : Fin m) :
    (∏ j : Fin m, (m - j + if j ≤ p then 1 else 0)) * (m - p) = (m + 1).factorial := by
  have h0 : ∀ m : ℕ, ∏ j : Fin m, (m - (j : ℕ)) = m.factorial := fun m => by
    rw [Fin.prod_univ_eq_prod_range (fun j => m - j) m, ← Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_self]
  induction m with
  | zero => exact p.elim0
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    refine Fin.cases ?_ (fun q => ?_) p
    · have h1 : ∀ j : Fin m, (m + 1 - (j.succ : ℕ) + if j.succ ≤ (0 : Fin (m + 1)) then 1 else 0) =
          m - j := fun j => by
        rw [ite_eq_right (not_le.2 (Fin.succ_pos j)), Fin.val_succ]
        omega
      simp only [h1]
      rw [h0, ite_eq_left le_rfl, Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      simp only [Fin.val_zero, Nat.sub_zero]
      ring
    · have h1 : ∀ j : Fin m, (m + 1 - (j.succ : ℕ) + if j.succ ≤ q.succ then 1 else 0) =
          m - j + if j ≤ q then 1 else 0 := fun j => by
        simp only [Fin.succ_le_succ_iff, Fin.val_succ]
        omega
      simp only [h1]
      rw [ite_eq_left (Fin.zero_le _), Nat.factorial_succ (m + 1), ← ih q]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
      rw [show m + 1 - (q + 1 : ℕ) = m - q by omega]
      ring

theorem suf_level {m : ℕ} (p j : Fin m) : IntegralModel.sufSum
    (fun l => ((fun _ => 1) + Pi.single p 1 : Fin m → ℕ) l) j = m - j + if j ≤ p then 1 else 0 := by
  rw [IntegralModel.sufSum]
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib, Finset.sum_pi_single']
  congr 1
  · rw [Finset.sum_const, smul_eq_mul, mul_one, ← Fin.card_Ici]
    congr 1
    ext i
    simp
  · simp

theorem one_le_level {m : ℕ} (i j : Fin m) : 1 ≤ ((fun _ => 1) + Pi.single i 1 : Fin m → ℕ) j :=
  Nat.le_add_right _ _

theorem sum_level {m : ℕ} (i : Fin m) :
    ∑ j, ((fun _ => 1) + Pi.single i 1 : Fin m → ℕ) j = m + 1 :=
  ((level_succ_iff _).2 ⟨i, rfl⟩).2

theorem prod_level {m : ℕ} (i : Fin m) :
    ∏ j, ((((fun _ => 1) + Pi.single i 1 : Fin m → ℕ) j - 1).factorial : ℝ) = 1 :=
  Finset.prod_eq_one fun j _ => by
    by_cases h : j = i
    · rw [h, Pi.add_apply, Pi.single_eq_same]; simp
    · rw [Pi.add_apply, Pi.single_eq_of_ne h]; simp

theorem cw_level_one {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    cw σ ((fun _ => 1) + Pi.single i 1) = (m : ℝ) + 1 - pos σ i := by
  have hp : (fun j => ((fun _ => 1) + Pi.single i 1 : Fin m → ℕ) (σ j)) =
      fun l => ((fun _ => 1) + Pi.single (σ.symm i) 1 : Fin m → ℕ) l := by
    funext j
    rw [Pi.add_apply, Pi.add_apply]
    congr 1
    by_cases h : σ j = i
    · rw [h, Pi.single_eq_same, ← h, σ.symm_apply_apply, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (by rw [h', σ.apply_symm_apply])]
  rw [IntegralModel.cw_eq σ _ (one_le_level i), sum_level, prod_level, div_one, hp]
  simp only [suf_level]
  rw [Finset.prod_inv_distrib, ← Nat.cast_prod, ← prod_suf (σ.symm i), Nat.cast_mul, mul_comm,
    ← mul_assoc, inv_mul_cancel₀, one_mul, Nat.cast_sub (σ.symm i).isLt.le, pos]
  · push_cast
    ring
  · refine Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
    have := j.isLt
    omega

/-- Proof of Theorem 32 (`thm:ordinary`), (B): if `x_i` occupies the position `p` in `w`, then
`∫_{Δ_w} s_i ds = ∫_{1>u_1>⋯>u_m>0} u_p du = (m+1-p)/(m+1)!`. -/
theorem integral_coord {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    ∫ s in deltaW σ, s i = ∫ u in simplex 1 m, u (σ.symm i) ∧
    ∫ u in simplex 1 m, u (σ.symm i) = ((m : ℝ) + 1 - pos σ i) / (m + 1).factorial := by
  have h1 : ∫ s in deltaW σ, s i = ∫ u in simplex 1 m, u (σ.symm i) :=
    IntegralModel.integral_deltaW σ fun s => s i
  refine ⟨h1, ?_⟩
  have h2 := cw_level_one σ i
  have h3 : ∀ s : Fin m → ℝ, sPow ((fun _ => 1) + Pi.single i 1) s = s i := fun s => by
    rw [sPow, Finset.prod_eq_single i (fun j _ hj => by
        rw [Pi.add_apply, Pi.single_eq_of_ne hj]; simp)
      (fun h => absurd (Finset.mem_univ i) h), Pi.add_apply, Pi.single_eq_same]
    simp
  rw [cw, sum_level, prod_level, div_one] at h2
  simp only [h3] at h2
  rw [← h1, ← h2, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]

/-- Proof of Theorem 32 (`thm:ordinary`), (B): `c_f((1, …, 1) + ε_i) = L_i(f)`. -/
theorem cl_eq_L {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (α : Equiv.Perm (Fin m) → ℂ) (i : Fin m) :
    cl x (poly x α) ((fun _ => 1) + Pi.single i 1) = L i α := by
  rw [cl_poly (by have := i.isLt; omega) x α (one_le_level i), L_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [cw_level_one]
  push_cast
  rfl

/-- Proof of Theorem 32 (`thm:ordinary`), (B): `f` is an identity of `NF_{m+1}` iff
`L_1(f) = ⋯ = L_m(f) = 0`. -/
theorem mem_T_iff_L {m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab 1).Var) (α : Equiv.Perm (Fin m) → ℂ) :
    poly x α ∈ T ((m + 1 : ℕ) : ℕ∞) 1 ↔ ∀ i, L i α = 0 := by
  rw [mem_T_iff_level x (Cyc.poly_mem hm x α)]
  constructor
  · intro h i
    rw [← cl_eq_L x]
    exact h _ (one_le_level i) (sum_level i)
  · intro h k hk hs
    obtain ⟨i, rfl⟩ := (level_succ_iff k).1 ⟨hk, hs⟩
    rw [cl_eq_L, h]

theorem sum_v_aux {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ∑ i, ((m : ℂ) + 1 - pos σ i) = (m * (m + 1) / 2 : ℂ) := by
  have h : ∀ m : ℕ, ∑ j : Fin m, ((j : ℕ) : ℂ) = m * (m - 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      push_cast
      ring
  simp only [pos]
  rw [Equiv.sum_comp σ.symm fun j : Fin m => (m : ℂ) + 1 - ((j + 1 : ℕ) : ℂ)]
  push_cast
  rw [show ∑ j : Fin m, ((m : ℂ) + 1 - ((j : ℕ) + 1)) = ∑ j : Fin m, ((m : ℂ) - (j : ℕ)) from
    Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_sub_distrib, h, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Proof of Theorem 32 (`thm:ordinary`), (B): `∑_i L_i(f) = m(m+1)/2 ∑_w α_w`. -/
theorem sum_L {m : ℕ} (α : Equiv.Perm (Fin m) → ℂ) :
    ∑ i, L i α = (m * (m + 1) / 2 : ℂ) * ∑ σ, α σ := by
  simp only [L_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum, sum_v_aux, mul_comm]

/-- Theorem 32 (`thm:ordinary`), (B), for all `n ≥ 2`: for `m = n - 1` a multilinear polynomial
`∑_w α_w w` is an identity of `NF_n` iff `∑_w α_w pos_w(x_i) = 0` for all `i` and
`∑_w α_w = 0`. -/
theorem thmB_iff {m n : ℕ} (hn : 2 ≤ n) (hm : m = n - 1) (x : Fin m ↪ (Lab 1).Var)
    (α : Equiv.Perm (Fin m) → ℂ) :
    poly x α ∈ T n 1 ↔ (∀ i, ∑ σ, α σ * (pos σ i : ℂ) = 0) ∧ ∑ σ, α σ = 0 := by
  obtain rfl : n = m + 1 := by omega
  have hm1 : 1 ≤ m := by omega
  rw [mem_T_iff_L hm1]
  have h1 : ∀ i, L i α = (m + 1 : ℂ) * ∑ σ, α σ - ∑ σ, α σ * (pos σ i : ℂ) := fun i => by
    rw [L_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  constructor
  · intro h
    have h2 := sum_L α
    simp only [h, Finset.sum_const_zero] at h2
    have h3 : ∑ σ, α σ = 0 := by
      refine (mul_eq_zero.1 h2.symm).resolve_left ?_
      have h4 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have h5 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      exact div_ne_zero (mul_ne_zero h4 h5) two_ne_zero
    refine ⟨fun i => ?_, h3⟩
    have h4 := h1 i
    rw [h, h3, mul_zero, zero_sub] at h4
    exact neg_eq_zero.1 h4.symm
  · rintro ⟨h2, h3⟩ i
    rw [h1, h2, h3, mul_zero, sub_zero]

theorem L_single {m : ℕ} (i : Fin m) (σ : Equiv.Perm (Fin m)) : L i (Pi.single σ 1) = v σ i := by
  rw [L, Fintype.linearCombination_apply_single, one_smul]

theorem sum_smul_L {m : ℕ} (g : Fin m → ℂ) :
    ∑ i, g i • L i = (0 : (Equiv.Perm (Fin m) → ℂ) →ₗ[ℂ] ℂ) ↔ ∀ σ, ∑ i, g i * v σ i = 0 := by
  constructor
  · intro h σ
    have := LinearMap.congr_fun h (Pi.single σ 1)
    rw [LinearMap.sum_apply] at this
    simpa only [LinearMap.smul_apply, L_single, smul_eq_mul, LinearMap.zero_apply] using this
  · intro h
    refine LinearMap.pi_ext' fun σ => LinearMap.ext_ring ?_
    change (∑ i, g i • L i) (Pi.single σ 1) = 0
    rw [LinearMap.sum_apply, ← h σ]
    exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.smul_apply, L_single, smul_eq_mul]

/-- Proof of Theorem 32 (`thm:ordinary`), (B): `L_1, …, L_m` are linearly independent iff the
vectors `v_w` span `ℂ^m`. -/
theorem independent_iff_span (m : ℕ) : LinearIndependent ℂ (fun i : Fin m => L i) ↔
    Submodule.span ℂ (Set.range (v : Equiv.Perm (Fin m) → Fin m → ℂ)) = ⊤ := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h
    by_contra hne
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have h1 : ∀ z, φ z = ∑ i, φ (Pi.single i 1) * z i := fun z => by
      have hz : z = ∑ i, z i • (Pi.single i 1 : Fin m → ℂ) := pi_eq_sum_univ' z
      conv_lhs => rw [hz]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have h2 := h (fun i => φ (Pi.single i 1)) ((sum_smul_L _).2 fun σ => by
      rw [← h1]
      exact hle (Submodule.subset_span ⟨σ, rfl⟩))
    refine hφ (LinearMap.ext fun z => ?_)
    rw [h1, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [h2 i, zero_mul]
  · intro h g hg i
    rw [sum_smul_L] at hg
    have hle : Submodule.span ℂ (Set.range (v : Equiv.Perm (Fin m) → Fin m → ℂ)) ≤
        LinearMap.ker (Fintype.linearCombination ℂ g) := Submodule.span_le.2 (by
      rintro _ ⟨σ, rfl⟩
      change Fintype.linearCombination ℂ g (v σ) = 0
      rw [Fintype.linearCombination_apply, ← hg σ]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm])
    rw [h] at hle
    have h1 : Fintype.linearCombination ℂ g (Pi.single i 1) = 0 := hle Submodule.mem_top
    rwa [Fintype.linearCombination_apply_single, one_smul] at h1

/-- Proof of Theorem 32 (`thm:ordinary`), (B): swapping two neighbouring letters `x_i`, `x_j` of `w`
changes `v_w` by `ε_j - ε_i`. -/
theorem v_swap {m : ℕ} (σ : Equiv.Perm (Fin m)) (j : ℕ) (hj : j + 1 < m) :
    v (σ * Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩) - v σ =
      Pi.single (σ ⟨j + 1, hj⟩) 1 - Pi.single (σ ⟨j, by omega⟩) 1 := by
  have hj0 : j < m := by omega
  funext i
  obtain ⟨q, rfl⟩ := σ.surjective i
  have h1 : (σ * Equiv.swap (⟨j, hj0⟩ : Fin m) ⟨j + 1, hj⟩).symm (σ q) =
      Equiv.swap (⟨j, hj0⟩ : Fin m) ⟨j + 1, hj⟩ q := by
    rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_self]
  rw [Pi.sub_apply, Pi.sub_apply, v, v, pos, pos, h1, σ.symm_apply_apply]
  have hne : (⟨j, hj0⟩ : Fin m) ≠ ⟨j + 1, hj⟩ := fun h => by
    have := congrArg Fin.val h
    simp at this
  by_cases ha : q = ⟨j, hj0⟩
  · rw [ha]
    rw [Equiv.swap_apply_left, Pi.single_eq_same, Pi.single_eq_of_ne fun h => hne (σ.injective h)]
    push_cast
    ring
  · by_cases hb : q = ⟨j + 1, hj⟩
    · rw [hb]
      rw [Equiv.swap_apply_right, Pi.single_eq_same,
        Pi.single_eq_of_ne fun h => hne (σ.injective h).symm]
      push_cast
      ring
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb, Pi.single_eq_of_ne fun h => hb (σ.injective h),
        Pi.single_eq_of_ne fun h => ha (σ.injective h)]
      ring

/-- The vectors `v_{w'} - v_w`, where `w'` is obtained from `w` by swapping two neighbouring
letters. -/
def dif (m : ℕ) : Set (Fin m → ℂ) := {u | ∃ (σ : Equiv.Perm (Fin m)) (j : ℕ) (hj : j + 1 < m),
  u = v (σ * Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩) - v σ}

theorem single_sub_mem {m : ℕ} (a b : Fin m) :
    (Pi.single b 1 - Pi.single a 1 : Fin m → ℂ) ∈ Submodule.span ℂ (dif m) := by
  by_cases hab : a = b
  · rw [hab, sub_self]; exact Submodule.zero_mem _
  · have hm : 0 + 1 < m := by
      by_contra h
      refine hab (Fin.ext ?_)
      have := a.isLt
      have := b.isLt
      omega
    let p0 : Fin m := ⟨0, by omega⟩
    let p1 : Fin m := ⟨0 + 1, hm⟩
    have h01 : p0 ≠ p1 := fun h => by
      have := congrArg Fin.val h
      simp [p0, p1] at this
    let τ : Equiv.Perm (Fin m) := Equiv.swap p0 a
    have hτ : τ p0 = a := Equiv.swap_apply_left _ _
    let σ : Equiv.Perm (Fin m) := τ * Equiv.swap p1 (τ.symm b)
    have h1 : σ p1 = b := by
      change τ (Equiv.swap p1 (τ.symm b) p1) = b
      rw [Equiv.swap_apply_left, τ.apply_symm_apply]
    have h0 : σ p0 = a := by
      change τ (Equiv.swap p1 (τ.symm b) p0) = a
      rw [Equiv.swap_apply_of_ne_of_ne h01 fun h => hab (by
        rw [← hτ, h, τ.apply_symm_apply]), hτ]
    have h2 := v_swap σ 0 hm
    rw [show σ ⟨0 + 1, hm⟩ = b from h1, show σ ⟨0, by omega⟩ = a from h0] at h2
    rw [← h2]
    exact Submodule.subset_span ⟨σ, 0, hm, rfl⟩

theorem mem_dif_of_sum {m : ℕ} {z : Fin m → ℂ} (h : ∑ i, z i = 0) :
    z ∈ Submodule.span ℂ (dif m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Subsingleton.elim z 0]; exact Submodule.zero_mem _
  · have h1 : z = ∑ i, z i • (Pi.single i 1 - Pi.single ⟨0, hm⟩ 1 : Fin m → ℂ) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul, h, zero_smul, sub_zero]
      exact pi_eq_sum_univ' z
    rw [h1]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (single_sub_mem _ _)

/-- Proof of Theorem 32 (`thm:ordinary`), (B): the differences `v_{w'} - v_w`, where `w'` is
obtained from `w` by swapping two neighbouring letters, span the hyperplane `∑_i z_i = 0`. -/
theorem span_differences (m : ℕ) (z : Fin m → ℂ) :
    z ∈ Submodule.span ℂ {u | ∃ (σ : Equiv.Perm (Fin m)) (j : ℕ) (hj : j + 1 < m),
      u = v (σ * Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩) - v σ} ↔ ∑ i, z i = 0 := by
  refine ⟨fun h => ?_, mem_dif_of_sum⟩
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨σ, j, hj, rfl⟩ := hu
    simp only [Pi.sub_apply, v]
    rw [Finset.sum_sub_distrib, sum_v_aux, sum_v_aux, sub_self]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib, hx, hy, add_zero]
  | smul c x _ hx =>
    simp only [Pi.smul_apply]
    rw [← Finset.smul_sum, hx, smul_zero]

/-- Proof of Theorem 32 (`thm:ordinary`), (B): the sum of the coordinates of `v_w` is
`m(m+1)/2`. -/
theorem sum_v {m : ℕ} (σ : Equiv.Perm (Fin m)) : ∑ i, v σ i = (m * (m + 1) / 2 : ℂ) := sum_v_aux σ

/-- Proof of Theorem 32 (`thm:ordinary`), (B): the vectors `v_w` span `ℂ^m`. -/
theorem span_v (m : ℕ) :
    Submodule.span ℂ (Set.range (v : Equiv.Perm (Fin m) → Fin m → ℂ)) = ⊤ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Subsingleton.elim _ _
  refine eq_top_iff.2 fun z _ => ?_
  have hle : Submodule.span ℂ (dif m) ≤
      Submodule.span ℂ (Set.range (v : Equiv.Perm (Fin m) → Fin m → ℂ)) := Submodule.span_le.2 (by
    rintro _ ⟨σ, j, hj, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩))
  have h4 : (m * (m + 1) / 2 : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 (by omega))
    (by exact_mod_cast Nat.succ_ne_zero m)) two_ne_zero
  set c : ℂ := (∑ i, z i) / (m * (m + 1) / 2 : ℂ)
  have h1 : z - c • v 1 ∈ Submodule.span ℂ (dif m) := mem_dif_of_sum (by
    simp only [Pi.sub_apply, Pi.smul_apply]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, sum_v, smul_eq_mul, div_mul_cancel₀ _ h4,
      sub_self])
  have h2 := Submodule.add_mem _ (hle h1) (Submodule.smul_mem _ c
    (Submodule.subset_span ⟨(1 : Equiv.Perm (Fin m)), rfl⟩))
  rwa [sub_add_cancel] at h2

/-- The transposition of the neighbouring positions `j` and `j + 1`. -/
def adj {m : ℕ} (j : Fin m) : Equiv.Perm (Fin (m + 1)) := Equiv.swap j.castSucc j.succ

theorem adj_order {m : ℕ} (j : Fin m) {a b : Fin (m + 1)} (hab : a < b) (h : adj j b ≤ adj j a) :
    a = j.castSucc ∧ b = j.succ := by
  have hj : (j.castSucc : ℕ) = j := rfl
  have hj' : (j.succ : ℕ) = j + 1 := rfl
  have hv : ∀ c : Fin (m + 1), ((adj j c : Fin (m + 1)) : ℕ) =
      if (c : ℕ) = (j : ℕ) then (j : ℕ) + 1
        else if (c : ℕ) = (j : ℕ) + 1 then (j : ℕ) else c := fun c => by
    rw [adj, Equiv.swap_apply_def]
    simp only [Fin.ext_iff, hj, hj']
    split_ifs <;> rfl
  rw [Fin.le_def, hv, hv] at h
  rw [Fin.lt_def] at hab
  rw [Fin.ext_iff, Fin.ext_iff, hj, hj']
  split_ifs at h <;> omega

theorem inv_adj {m : ℕ} (j : Fin m) : Codim.inv (adj j) ≤ 1 := by
  refine Finset.card_le_one.2 fun p hp q hq => ?_
  have h1 := (Finset.mem_filter.1 hp).2
  have h2 := (Finset.mem_filter.1 hq).2
  obtain ⟨a1, b1⟩ := adj_order j h1.1 h1.2.le
  obtain ⟨a2, b2⟩ := adj_order j h2.1 h2.2.le
  exact Prod.ext (a1.trans a2.symm) (b1.trans b2.symm)

theorem perm_eq_one {m : ℕ} {σ : Equiv.Perm (Fin m)} (hs : StrictMono σ) : σ = 1 := by
  have h1 : (σ : Fin m → Fin m) = id :=
    (StrictMono.range_inj_of_wellFoundedLT hs strictMono_id).1 (by
      rw [σ.surjective.range_eq, Set.range_id])
  exact Equiv.ext fun i => congrFun h1 i

theorem eq_adj {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))} (h : Codim.inv σ ≤ 1) (h1 : σ ≠ 1) :
    ∃ j : Fin m, σ = adj j := by
  obtain ⟨j, hj⟩ : ∃ j : Fin m, ¬ σ j.castSucc < σ j.succ := by
    by_contra! hc
    exact h1 (perm_eq_one (Fin.strictMono_iff_lt_succ.2 hc))
  have hlt : j.castSucc < j.succ := Fin.castSucc_lt_succ
  have hj' : σ j.succ < σ j.castSucc :=
    lt_of_le_of_ne (not_lt.1 hj) fun h => hlt.ne' (σ.injective h)
  have huniq : ∀ a b, a < b → ¬ (a = j.castSucc ∧ b = j.succ) → σ a < σ b := by
    intro a b hab hne
    by_contra hc
    have hc' : σ b < σ a := lt_of_le_of_ne (not_lt.1 hc) fun h => hab.ne' (σ.injective h)
    have := Finset.card_le_one.1 h (a, b) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, hc'⟩)
      (j.castSucc, j.succ) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hj'⟩)
    exact hne ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  refine ⟨j, ?_⟩
  have hs : StrictMono (σ * adj j) := fun a b hab => by
    change σ (adj j a) < σ (adj j b)
    by_cases hc : a = j.castSucc ∧ b = j.succ
    · rw [hc.1, hc.2, adj, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hj'
    · have h2 : adj j a < adj j b := by
        by_contra h3
        exact hc (adj_order j hab (not_lt.1 h3))
      refine huniq _ _ h2 fun h3 => ?_
      have ha : a = j.succ := by
        have := congrArg (adj j) h3.1
        rwa [adj, Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      have hb : b = j.castSucc := by
        have := congrArg (adj j) h3.2
        rwa [adj, Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      rw [ha, hb] at hab
      exact absurd hab (not_lt.2 hlt.le)
  have h2 := perm_eq_one hs
  rw [mul_eq_one_iff_eq_inv] at h2
  rw [h2, adj, Equiv.swap_inv]

/-- Proof of Theorem 32 (`thm:ordinary`), (B): `#{σ ∈ S_m : inv(σ) ≤ 1} = m` for `m ≥ 1`. -/
theorem numInv_one {m : ℕ} (hm : 1 ≤ m) : numInv m 1 = m := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hinj : Function.Injective (adj : Fin m → Equiv.Perm (Fin (m + 1))) := fun i j h => by
    have h1 : adj j i.castSucc = i.succ := by rw [← h]; exact Equiv.swap_apply_left _ _
    have h2 : adj j i.succ = i.castSucc := by rw [← h]; exact Equiv.swap_apply_right _ _
    have h3 := adj_order j (Fin.castSucc_lt_succ (i := i)) (by
      rw [h1, h2]; exact (Fin.castSucc_lt_succ (i := i)).le)
    exact Fin.castSucc_injective _ h3.1
  have hne : ∀ j : Fin m, adj j ≠ 1 := fun j h => by
    have h1 : adj j j.castSucc = j.succ := Equiv.swap_apply_left _ _
    rw [h] at h1
    exact (Fin.castSucc_lt_succ (i := j)).ne h1
  have h : (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) => Codim.inv σ ≤ 1) =
      insert 1 (Finset.univ.image adj) := by
    ext σ
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨-, h⟩
      by_cases h1 : σ = 1
      · exact Or.inl h1
      · obtain ⟨j, rfl⟩ := eq_adj h h1
        exact Or.inr ⟨j, Finset.mem_univ _, rfl⟩
    · rintro (rfl | ⟨j, -, rfl⟩)
      · refine ⟨Finset.mem_univ _, (Nat.le_of_eq (Finset.card_eq_zero.2 ?_)).trans zero_le_one⟩
        exact Finset.filter_eq_empty_iff.2 fun p _ h => absurd h.1 (not_lt.2 h.2.le)
      · exact ⟨Finset.mem_univ _, inv_adj j⟩
  rw [numInv, h, Finset.card_insert_of_notMem (by
    rw [Finset.mem_image]
    rintro ⟨j, -, hj⟩
    exact hne j hj), Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Theorem 32 (`thm:ordinary`), (B), for all `n ≥ 2`: `c_{n-1}(NF_n) = n - 1`. -/
theorem thmB_codim {n : ℕ} (hn : 2 ≤ n) : c (n - 1) n = n - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [Nat.add_sub_cancel]
  change codim _ (canon m) = m
  rw [Cyc.codim_eq_finrank_range hm (canon m) (LinearMap.pi fun i : Fin m => L i) fun α => by
    rw [mem_T_iff_L hm, funext_iff]; rfl]
  have h : LinearMap.range (LinearMap.pi fun i : Fin m => L i) = ⊤ := by
    rw [eq_top_iff, ← span_v m, Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    exact ⟨Pi.single σ 1, funext fun i => L_single i σ⟩
  rw [h, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Theorem 32 (`thm:ordinary`), (B): the statement of Conjecture 18 (`conj:cod`) holds for
`m ∈ {n - 1, n}`, `m ≥ 1`. -/
theorem thmB_conjecture {m n : ℕ} (hm : 1 ≤ m) (h : m = n - 1 ∨ m = n) : ConjectureFor m n := by
  rcases h with rfl | rfl
  · rw [ConjectureFor, thmB_codim (by omega), show n - (n - 1) = 1 by omega, numInv_one hm]
  · exact Codim.conjecture_self hm

end Der

end ZinbielGradedIdentities
