/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.IntegralModel

/-!
# Integrals over simplices (Section 1.4, Proposition 7)

All integrals are taken over subsets of `ℝ^m = Fin m → ℝ` with respect to the Lebesgue measure
`volume`.

* `simplex t m = {u : t > u_1 > ⋯ > u_m > 0}`, `deltaW σ = Δ_w`;
* Proposition 7 (prop:coef): the integral formula for right-normed monomials in `P`, the
  coefficients `c_w(k) = |k|!/∏(k_i-1)! ∫_{Δ_w} s^{k-1} ds`, and the steps of its proof.
-/

open MeasureTheory Set Polynomial
open ZinbielGradings (cNF)

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

open Chain (e)

namespace IntegralModel

/-! ### Definitions -/

/-- `{u ∈ ℝ^m : t > u_1 > u_2 > ⋯ > u_m > 0}`. -/
def simplex (t : ℝ) (m : ℕ) : Set (Fin m → ℝ) := {u | (∀ i, u i ∈ Ioo 0 t) ∧ StrictAnti u}

/-- `Δ_w = {s ∈ (0,1)^m : s_{σ(1)} > s_{σ(2)} > ⋯ > s_{σ(m)}}` for `w = [x_{σ(1)} ⋯ x_{σ(m)}]`. -/
def deltaW {m : ℕ} (σ : Equiv.Perm (Fin m)) : Set (Fin m → ℝ) :=
  {s | (∀ i, s i ∈ Ioo 0 1) ∧ StrictAnti (s ∘ σ)}

/-- `s^{k-1} = s_1^{k_1-1} ⋯ s_m^{k_m-1}`. -/
def sPow {m : ℕ} (k : Fin m → ℕ) (s : Fin m → ℝ) : ℝ := ∏ i, s i ^ (k i - 1)

/-- `c_w(k) = |k|! / ∏_i (k_i-1)! · ∫_{Δ_w} s^{k-1} ds`. -/
noncomputable def cw {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : Fin m → ℕ) : ℝ :=
  ((∑ i, k i).factorial : ℝ) / (∏ i, ((k i - 1).factorial : ℝ)) * ∫ s in deltaW σ, sPow k s

/-- The sum `k_j + k_{j+1} + ⋯ + k_m`. -/
def sufSum {m : ℕ} (k : Fin m → ℕ) (j : Fin m) : ℕ := ∑ i ∈ Finset.univ.filter (fun i => j ≤ i), k i

/-- The polynomial `g_1 · (g_2 · (⋯ (g_m · 1)))` (the iterated product `f · g = ∫_0^t f' g`). -/
noncomputable def wordPoly (K : Type*) [Field K] : {m : ℕ} → (Fin m → K[X]) → K[X]
  | 0, _ => 1
  | _ + 1, g => intMul K (g 0) (wordPoly K fun i => g i.succ)

/-- The notation `t > u_1 > ⋯ > u_m > 0` of the paper (`m ≥ 1`) describes `simplex t m`. -/
theorem mem_simplex_iff_chain {t : ℝ} {m : ℕ} (u : Fin (m + 1) → ℝ) :
    u ∈ simplex t (m + 1) ↔
      u 0 < t ∧ (∀ i : Fin m, u i.succ < u i.castSucc) ∧ 0 < u (Fin.last m) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(h1 0).2, fun i => h2 Fin.castSucc_lt_succ, (h1 _).1⟩
  · rintro ⟨h0, h1, h2⟩
    have hA : StrictAnti u := Fin.strictAnti_iff_succ_lt.2 h1
    exact ⟨fun i => ⟨h2.trans_le (hA.antitone (Fin.le_last i)),
      (hA.antitone (Fin.zero_le i)).trans_lt h0⟩, hA⟩

/-! ### The integral over a simplex -/

theorem simplex_zero (t : ℝ) : simplex t 0 = univ := by
  ext
  simp only [simplex, mem_ofPred_eq, mem_univ, iff_true]
  exact ⟨fun i => i.elim0, fun a => a.elim0⟩

theorem mem_simplex_succ {t : ℝ} {m : ℕ} (u : Fin (m + 1) → ℝ) :
    u ∈ simplex t (m + 1) ↔ u 0 ∈ Ioo 0 t ∧ (fun i => u i.succ) ∈ simplex (u 0) m := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1 0, fun i => ⟨(h1 i.succ).1, h2 (Fin.succ_pos i)⟩, fun a b hab => h2 ?_⟩
    exact Fin.succ_lt_succ_iff.2 hab
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun i => ?_, fun a b hab => ?_⟩
    · refine Fin.cases h0 (fun j => ⟨(h1 j).1, (h1 j).2.trans h0.2⟩) i
    · induction b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero a)
      | succ j =>
        induction a using Fin.cases with
        | zero => exact (h1 j).2
        | succ i => exact h2 (Fin.succ_lt_succ_iff.1 hab)

theorem measurableSet_simplex (t : ℝ) (m : ℕ) : MeasurableSet (simplex t m) := by
  have : simplex t m = (⋂ i, {u : Fin m → ℝ | 0 < u i}) ∩ (⋂ i, {u | u i < t}) ∩
      ⋂ i, ⋂ j, {u | i < j → u j < u i} := by
    ext u
    simp only [simplex, StrictAnti, mem_Ioo, mem_ofPred_eq, mem_inter_iff, mem_iInter, forall_and]
  rw [this]
  refine ((MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const (measurable_pi_apply i)).inter
    (MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply i) measurable_const)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
  by_cases h : i < j
  · simpa only [h, true_implies] using
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  · simp only [h, false_implies, ofPred_true, MeasurableSet.univ]

theorem integrableOn_simplex {m : ℕ} {F : (Fin m → ℝ) → ℂ} (hF : Continuous F) (t : ℝ) :
    IntegrableOn F (simplex t m) :=
  (hF.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
    fun _ hu i _ => Ioo_subset_Icc_self (hu.1 i)

theorem continuous_eval_ofReal (p : ℂ[X]) : Continuous fun x : ℝ => p.eval (x : ℂ) :=
  p.continuous.comp Complex.continuous_ofReal

/-- `∫_0^t p(u) du = (∫_0^t p)(t)` for a complex polynomial `p` and `t ≥ 0`. -/
theorem setIntegral_Ioo_eval (p : ℂ[X]) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Ioo 0 t, p.eval (x : ℂ) = (formalInt ℂ p).eval (t : ℂ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => (formalInt ℂ p).eval (x : ℂ))
      (fun x _ => by
        have := ((formalInt ℂ p).hasDerivAt (x : ℂ)).comp_ofReal
        rwa [derivative_formalInt] at this)
      ((continuous_eval_ofReal p).intervalIntegrable _ _)]
  simp only [Complex.ofReal_zero, ← coeff_zero_eq_eval_zero, (coeff_formalInt ℂ p 0).1, sub_zero]

/-- Proof of Proposition 7 (induction on `m`): for any complex polynomials `g_1, …, g_m` and
`t ≥ 0`, `∫_{t>u_1>⋯>u_m>0} g'_1(u_1) ⋯ g'_m(u_m) du = (g_1 · (g_2 · (⋯ (g_m · 1))))(t)`. -/
theorem integral_simplex_eq {m : ℕ} (g : Fin m → ℂ[X]) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in simplex t m, ∏ i, (derivative (g i)).eval (u i : ℂ) = (wordPoly ℂ g).eval (t : ℂ) := by
  induction m generalizing t with
  | zero =>
    rw [simplex_zero, Measure.restrict_univ, wordPoly, eval_one]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const]
    rw [volume_pi, Measure.pi_of_empty]
    simp
  | succ m ih =>
    set F : (Fin (m + 1) → ℝ) → ℂ := fun u => ∏ i, (derivative (g i)).eval (u i : ℂ) with hFdef
    set F' : (Fin m → ℝ) → ℂ := fun v => ∏ i, (derivative (g i.succ)).eval (v i : ℂ) with hF'def
    set h : ℝ → ℂ := fun x => (derivative (g 0)).eval (x : ℂ) with hhdef
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hE : MeasurePreserving E volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    have hE0 : ∀ x v, E.symm (x, v) 0 = x := fun x v => by
      simp [E, MeasurableEquiv.piFinSuccAbove]
    have hEs : ∀ x v (j : Fin m), E.symm (x, v) j.succ = v j := fun x v j => by
      simp [E, MeasurableEquiv.piFinSuccAbove]
    have hS := measurableSet_simplex t (m + 1)
    have hcont : Continuous F := continuous_finsetProd _ fun i _ =>
      (continuous_eval_ofReal _).comp (continuous_apply i)
    have hin : ∀ x v, (simplex t (m + 1)).indicator F (E.symm (x, v)) =
        (Ioo 0 t).indicator h x * (simplex x m).indicator F' v := by
      intro x v
      have htail : (fun i : Fin m => E.symm (x, v) i.succ) = v := funext (hEs x v)
      have hmem : E.symm (x, v) ∈ simplex t (m + 1) ↔ x ∈ Ioo 0 t ∧ v ∈ simplex x m := by
        rw [mem_simplex_succ, hE0, htail]
      by_cases hx : x ∈ Ioo 0 t
      · by_cases hv : v ∈ simplex x m
        · rw [indicator_of_mem (hmem.2 ⟨hx, hv⟩), indicator_of_mem hx, indicator_of_mem hv]
          simp only [hFdef, hF'def, hhdef, Fin.prod_univ_succ, hE0, hEs]
        · rw [indicator_of_notMem (fun h' => hv (hmem.1 h').2), indicator_of_notMem hv, mul_zero]
      · rw [indicator_of_notMem (fun h' => hx (hmem.1 h').1), indicator_of_notMem hx, zero_mul]
    have hInt : Integrable (fun p : ℝ × (Fin m → ℝ) => (simplex t (m + 1)).indicator F (E.symm p))
        (volume.prod volume) :=
      (hE.symm.integrable_comp_emb E.symm.measurableEmbedding).2
        ((integrable_indicator_iff hS).2 (integrableOn_simplex hcont t))
    rw [← integral_indicator hS, ← hE.symm.integral_comp', Measure.volume_eq_prod,
      integral_prod _ hInt]
    simp only [hin, integral_const_mul, integral_indicator (measurableSet_simplex _ m)]
    rw [show (fun x => (Ioo 0 t).indicator h x * ∫ v in simplex x m, F' v) =
        (Ioo 0 t).indicator (fun x => h x * ∫ v in simplex x m, F' v) from
        funext fun x => by by_cases hx : x ∈ Ioo 0 t <;> simp [hx],
      integral_indicator measurableSet_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun x : ℝ =>
        (derivative (g 0) * wordPoly ℂ fun i => g i.succ).eval (x : ℂ)) (fun x hx => by
          simp only [hhdef, hF'def, eval_mul]
          rw [ih _ (le_of_lt hx.1)]),
      setIntegral_Ioo_eval _ ht]
    rfl

/-! ### Algebraic lemmas -/

theorem sufSum_zero {m : ℕ} (a : Fin (m + 1) → ℕ) : sufSum a 0 = ∑ i, a i := by
  simp [sufSum]

theorem sufSum_succ {m : ℕ} (a : Fin (m + 1) → ℕ) (j : Fin m) :
    sufSum a j.succ = sufSum (fun i => a i.succ) j := by
  simp only [sufSum, Finset.sum_filter, Fin.sum_univ_succ, Fin.succ_le_succ_iff,
    ite_eq_right_iff.2 (fun h => absurd h (not_le.2 (Fin.succ_pos j))), zero_add]

variable {K : Type*} [Field K] [CharZero K]

theorem wordPoly_C_mul_X_pow {m : ℕ} (c : Fin m → K) (a : Fin m → ℕ) :
    wordPoly K (fun j => C (c j) * X ^ (a j)) =
      C ((∏ j, (c j * a j)) * ∏ j, ((sufSum a j : ℕ) : K)⁻¹) * X ^ (∑ j, a j) := by
  induction m with
  | zero => simp [wordPoly]
  | succ m ih =>
    rw [wordPoly, ih (fun j => c j.succ) (fun j => a j.succ), ← smul_eq_C_mul, ← smul_eq_C_mul,
      LinearMap.map_smul₂, map_smul, intMul_X_pow, smul_smul, smul_eq_C_mul, ← mul_assoc, ← C_mul,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ, sufSum_zero, Fin.sum_univ_succ]
    simp only [sufSum_succ]
    congr 2
    push_cast
    ring

theorem intMul_one {g : K[X]} (hg : g ∈ polyP K) : intMul K g 1 = g :=
  eq_of_derivative_eq K (by rw [derivative_intMul, mul_one])
    (by rw [intMul_apply, (coeff_formalInt K _ 0).1, X_dvd_iff.1 hg])

omit [CharZero K] in
theorem evalWord_cons_ofFn {A : Type*} [NonUnitalNonAssocRing A] {m : ℕ} (a : A)
    (g : Fin (m + 1) → A) : evalWord (a :: List.ofFn g) = a * evalWord (List.ofFn g) := by
  rw [List.ofFn_succ]
  rfl

theorem toPoly_evalWord {m : ℕ} (f : Fin (m + 1) → PModel K) :
    PModel.toPoly K (evalWord (List.ofFn f)) = wordPoly K fun i => PModel.toPoly K (f i) := by
  induction m with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero]
    change PModel.toPoly K (f 0) = intMul K (PModel.toPoly K (f 0)) 1
    rw [intMul_one (PModel.X_dvd_toPoly K _)]
  | succ m ih =>
    rw [List.ofFn_succ, evalWord_cons_ofFn, PModel.toPoly_mul, ih]
    rfl

theorem tails_prod_ofFn {m : ℕ} (b : Fin m → ℕ) :
    ((List.ofFn b).tails.dropLast.map fun s => ((s.sum : ℕ) : ℚ)⁻¹).prod =
      ∏ j, ((sufSum b j : ℕ) : ℚ)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have htails : (List.ofFn b).tails.dropLast =
        List.ofFn b :: (List.ofFn fun i => b i.succ).tails.dropLast := by
      rw [List.ofFn_succ, List.tails_cons]
      exact List.dropLast_cons_of_ne_nil (by cases (List.ofFn fun i => b i.succ) <;> simp)
    rw [htails, List.map_cons, List.prod_cons, ih, Fin.prod_univ_succ, sufSum_zero, List.sum_ofFn]
    simp only [sufSum_succ]

theorem cExplicit_ofFn {m : ℕ} (a : Fin (m + 1) → ℕ) (ha : ∀ i, 1 ≤ a i) :
    cExplicit (List.ofFn a) =
      ((∑ i, a i).factorial : ℚ) / (∏ i, ((a i - 1).factorial : ℚ)) *
        ∏ j, ((sufSum a j : ℕ) : ℚ)⁻¹ := by
  have hL : List.ofFn a = a 0 :: List.ofFn fun i => a i.succ := List.ofFn_succ
  rw [hL]
  simp only [cExplicit]
  rw [← hL, tails_prod_ofFn, List.sum_ofFn, List.map_ofFn, List.prod_ofFn,
    Fin.prod_univ_succ (fun j =>
    ((sufSum a j : ℕ) : ℚ)⁻¹), sufSum_zero]
  simp only [sufSum_succ, Function.comp_apply]
  have hpos : 1 ≤ ∑ i, a i := le_trans (ha 0) (Finset.single_le_sum (fun i _ => Nat.zero_le _)
    (Finset.mem_univ 0))
  rw [← Nat.mul_factorial_pred (show ∑ i, a i ≠ 0 by omega)]
  have h0 : ((∑ i, a i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show ∑ i, a i ≠ 0 by omega)
  have hP : (∏ i, ((a i - 1).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by positivity
  have h0' : (∑ i, (a i : ℚ)) ≠ 0 := by exact_mod_cast h0
  push_cast
  field_simp

variable {n : ℕ∞}

theorem evalWord_ofFn_e {m : ℕ} (a : Fin (m + 1) → ℕ) (ha : ∀ i, 1 ≤ a i) :
    evalWord (List.ofFn fun j => (e (a j) : NF K n)) =
      (cExplicit (List.ofFn a) : K) • e (∑ j, a j) := by
  have hL : List.ofFn a = a 0 :: List.ofFn fun i => a i.succ := List.ofFn_succ
  have ha' : ∀ x ∈ a 0 :: List.ofFn fun i => a i.succ, 1 ≤ x := by
    rw [← hL]
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ha i
  rw [List.ofFn_succ]
  change rnorm _ _ = _
  rw [show (List.ofFn fun i : Fin m => (e (a i.succ) : NF K n)) =
      (List.ofFn fun i => a i.succ).map fun x => (e x : NF K n) by rw [List.map_ofFn]; rfl,
    rnorm_e_eq _ _ ha', ← hL, List.sum_ofFn]

/-- Proof of Proposition 7, second step:
`∫_{1>s_1>⋯>s_m>0} s^{k-1} ds = ∏_{j=1}^m (k_j + ⋯ + k_m)^{-1}`. -/
theorem integral_simplex_one {m : ℕ} (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i) :
    ∫ s in simplex 1 m, sPow k s = ∏ j, ((sufSum k j : ℕ) : ℝ)⁻¹ := by
  have h := integral_simplex_eq (fun j => C ((k j : ℂ)⁻¹) * X ^ (k j)) (t := 1) zero_le_one
  have hd : ∀ j, derivative (C ((k j : ℂ)⁻¹) * X ^ (k j)) = X ^ (k j - 1) := by
    intro j
    rw [derivative_C_mul_X_pow, inv_mul_cancel₀ (by exact_mod_cast (show k j ≠ 0 by
      have := hk j; omega)), C_1, one_mul]
  have h1 : ∀ j, (k j : ℂ)⁻¹ * (k j : ℂ) = 1 := fun j =>
    inv_mul_cancel₀ (by exact_mod_cast (show k j ≠ 0 by have := hk j; omega))
  simp only [hd, wordPoly_C_mul_X_pow, h1, Finset.prod_const_one, one_mul, eval_pow, eval_X,
    eval_C, eval_mul, Complex.ofReal_one, one_pow, mul_one] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [sPow, Complex.ofReal_prod, Complex.ofReal_pow, h]
  push_cast
  rfl

/-! ### The domains `Δ_w` -/

theorem measurableSet_deltaW {m : ℕ} (σ : Equiv.Perm (Fin m)) : MeasurableSet (deltaW σ) := by
  have : deltaW σ = (fun s : Fin m → ℝ => fun j => s (σ j)) ⁻¹' simplex 1 m := by
    ext s
    simp only [deltaW, simplex, mem_preimage, mem_ofPred_eq]
    exact and_congr ⟨fun h j => h (σ j), fun h i => by simpa using h (σ.symm i)⟩ Iff.rfl
  rw [this]
  exact (measurable_pi_iff.2 fun j => measurable_pi_apply (σ j)) (measurableSet_simplex 1 m)

/-- The change of variables `v = s ∘ σ` maps `Δ_w` onto `{1 > v_1 > ⋯ > v_m > 0}`. -/
theorem integral_deltaW {m : ℕ} (σ : Equiv.Perm (Fin m)) (F : (Fin m → ℝ) → ℝ) :
    ∫ s in deltaW σ, F s = ∫ v in simplex 1 m, F fun i => v (σ.symm i) := by
  let L := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ
  have hL : MeasurePreserving L volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) σ
  have hLv : ∀ v, L v = fun i => v (σ.symm i) := fun v => by
    funext i
    simp [L, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hmem : ∀ v, L v ∈ deltaW σ ↔ v ∈ simplex 1 m := fun v => by
    rw [hLv]
    simp only [deltaW, simplex, mem_ofPred_eq]
    refine and_congr ⟨fun h j => by simpa using h (σ j), fun h i => h (σ.symm i)⟩ ?_
    have : ((fun i => v (σ.symm i)) ∘ σ) = v := funext fun j => by simp
    rw [this]
  rw [← integral_indicator (measurableSet_deltaW σ), ← hL.integral_comp',
    ← integral_indicator (measurableSet_simplex 1 m)]
  congr 1
  funext v
  by_cases hv : v ∈ simplex 1 m
  · rw [indicator_of_mem ((hmem v).2 hv), indicator_of_mem hv, hLv]
  · rw [indicator_of_notMem (fun h => hv ((hmem v).1 h)), indicator_of_notMem hv]

theorem integral_deltaW_sPow {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i) :
    ∫ s in deltaW σ, sPow k s = ∏ j, ((sufSum (fun j => k (σ j)) j : ℕ) : ℝ)⁻¹ := by
  rw [integral_deltaW, ← integral_simplex_one (fun j => k (σ j)) (fun j => hk _)]
  congr 1
  funext v
  simp only [sPow]
  rw [← Equiv.prod_comp σ (fun i => v (σ.symm i) ^ (k i - 1))]
  simp

theorem cw_eq {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i) :
    cw σ k = ((∑ i, k i).factorial : ℝ) / (∏ i, ((k i - 1).factorial : ℝ)) *
      ∏ j, ((sufSum (fun j => k (σ j)) j : ℕ) : ℝ)⁻¹ := by
  rw [cw, integral_deltaW_sPow σ k hk]

/-! ### Proposition 7 (prop:coef) -/

/-- Proposition 7 (prop:coef), first formula: for `f_1, …, f_m ∈ P` and `t ≥ 0`,
`[f_{σ(1)} ⋯ f_{σ(m)}](t) = ∫_{t>u_1>⋯>u_m>0} f'_{σ(1)}(u_1) ⋯ f'_{σ(m)}(u_m) du`. -/
theorem prop_coef_a {m : ℕ} (hm : 1 ≤ m) (f : Fin m → PModel ℂ) (σ : Equiv.Perm (Fin m))
    {t : ℝ} (ht : 0 ≤ t) :
    (PModel.toPoly ℂ (evalWord (List.ofFn fun i => f (σ i)))).eval (t : ℂ) =
      ∫ u in simplex t m, ∏ i, (derivative (PModel.toPoly ℂ (f (σ i)))).eval (u i : ℂ) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [toPoly_evalWord (fun i => f (σ i))]
  exact (integral_simplex_eq _ ht).symm

/-- Proposition 7 (prop:coef): the first formula fails for `t < 0` (`m = 1`, `f_1 = t`,
`t = -1`), where the domain of integration is empty. -/
theorem prop_coef_a_neg :
    ∃ (f : Fin 1 → PModel ℂ) (t : ℝ), t < 0 ∧
      (PModel.toPoly ℂ (evalWord (List.ofFn fun i => f ((Equiv.refl _) i)))).eval (t : ℂ) ≠
        ∫ u in simplex t 1, ∏ i, (derivative (PModel.toPoly ℂ (f ((Equiv.refl _) i)))).eval
          (u i : ℂ) := by
  refine ⟨fun _ => PModel.mon ℂ 1, -1, by norm_num, ?_⟩
  have hS : simplex (-1) 1 = ∅ := by
    ext u
    simp only [simplex, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro h
    have := h 0
    simp only [mem_Ioo] at this
    linarith [this.1, this.2]
  rw [hS, Measure.restrict_empty, integral_zero_measure]
  change (PModel.toPoly ℂ (PModel.mon ℂ 1)).eval _ ≠ 0
  rw [PModel.toPoly_mon ℂ le_rfl]
  simp

/-- Proposition 7 (prop:coef), "Explicitly": `c_w(k)` is given by the explicit formula; for
`w = [x_1 ⋯ x_m]` (`σ = 1`) this is the formula
`(|k|-1)!/∏(k_i-1)! · ∏_{j=2}^m 1/(k_j+⋯+k_m)`. -/
theorem cw_eq_cExplicit {m : ℕ} (hm : 1 ≤ m) (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i)
    (σ : Equiv.Perm (Fin m)) : cw σ k = (cExplicit (List.ofFn fun j => k (σ j)) : ℝ) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [cw_eq σ k hk, cExplicit_ofFn (fun j => k (σ j)) (fun j => hk _), Equiv.sum_comp σ k,
    Equiv.prod_comp σ (fun i => ((k i - 1).factorial : ℚ))]
  push_cast
  rfl

/-- Proposition 7 (prop:coef), second formula: in `NF_n` (`1 ≤ n ≤ ∞`, with `e_{|k|} = 0` for
`|k| > n`), `w(e_{k_1}, …, e_{k_m}) = c_w(k) e_{|k|}` with
`c_w(k) = |k|!/∏(k_i-1)! ∫_{Δ_w} s^{k-1} ds`. -/
theorem prop_coef_b {m : ℕ} (hm : 1 ≤ m) {n : ℕ∞} (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i)
    (σ : Equiv.Perm (Fin m)) :
    evalWord (List.ofFn fun j => (e (k (σ j)) : NF ℂ n)) = (cw σ k : ℂ) • e (∑ i, k i) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [evalWord_ofFn_e (fun j => k (σ j)) (fun j => hk _), cw_eq_cExplicit hm k hk,
    Equiv.sum_comp σ k, Complex.ofReal_ratCast]

/-- Proof of Proposition 7, first step: for `f_i = t^{k_i}/k_i!`, the substitution
`u_j = t s_{σ(j)}` gives
`[f_{σ(1)} ⋯ f_{σ(m)}](t) = t^{|k|} ∫_{Δ_w} ∏_i s_i^{k_i-1}/(k_i-1)! ds`. -/
theorem prop_coef_p1 {m : ℕ} (hm : 1 ≤ m) (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i)
    (σ : Equiv.Perm (Fin m)) (t : ℝ) :
    (PModel.toPoly ℂ (evalWord (List.ofFn fun j => PModel.mon ℂ (k (σ j))))).eval (t : ℂ) =
      (t : ℂ) ^ (∑ i, k i) *
        ((∫ s in deltaW σ, ∏ i, s i ^ (k i - 1) / ((k i - 1).factorial : ℝ) : ℝ) : ℂ) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hmon : (fun j => PModel.toPoly ℂ (PModel.mon ℂ (k (σ j)))) =
      fun j => C (((k (σ j)).factorial : ℂ)⁻¹) * X ^ (k (σ j)) :=
    funext fun j => PModel.toPoly_mon ℂ (hk _)
  have hint : (fun s : Fin (m' + 1) → ℝ => ∏ i, s i ^ (k i - 1) / ((k i - 1).factorial : ℝ)) =
      fun s => (∏ i, ((k i - 1).factorial : ℝ)⁻¹) * sPow k s := funext fun s => by
    simp only [sPow, div_eq_mul_inv, Finset.prod_mul_distrib]
    ring
  rw [toPoly_evalWord, hmon, wordPoly_C_mul_X_pow, hint, integral_const_mul,
    integral_deltaW_sPow σ k hk, Equiv.sum_comp σ k]
  have hfac : ∀ j, ((k (σ j)).factorial : ℂ)⁻¹ * (k (σ j) : ℂ) =
      (((k (σ j) - 1).factorial : ℂ))⁻¹ := by
    intro j
    rw [← Nat.mul_factorial_pred (show k (σ j) ≠ 0 by have := hk (σ j); omega), Nat.cast_mul,
      mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (show k (σ j) ≠ 0 by
        have := hk (σ j); omega)), one_mul]
  simp only [hfac, eval_mul, eval_C, eval_pow, eval_X]
  rw [Equiv.prod_comp σ (fun i => (((k i - 1).factorial : ℂ))⁻¹)]
  push_cast
  ring

/-- Proof of Proposition 7, first step: `t^{|k|} = |k|! e_{|k|}` under `NF_∞ ≅ P`. -/
theorem prop_coef_p1_scale {N : ℕ} (hN : 1 ≤ N) :
    PModel.toPoly ℂ (isoLin ℂ ((N.factorial : ℂ) • e N)) = X ^ N := by
  rw [map_smul, isoLin_e, PModel.toPoly_smul, PModel.toPoly_mon ℂ hN, smul_eq_C_mul, ← mul_assoc,
    ← C_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)), C_1, one_mul]

end IntegralModel

end ZinbielGradedIdentities
