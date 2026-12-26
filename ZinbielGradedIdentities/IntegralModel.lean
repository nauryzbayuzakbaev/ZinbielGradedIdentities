/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.NullFiliform

/-!
# The integral model of the null-filiform algebras (Section 1.4, formal part)

`P = t K[t]` with the product `f · g = ∫_0^t f'(s) g(s) ds`, where the integral of a polynomial is
the formal one, `∫_0^t s^k ds = t^{k+1}/(k+1)`.

* Proposition 6 (prop:model): `(P, ·)` is a Zinbiel algebra, `e_k ↦ t^k/k!` is an isomorphism
  `NF_∞ ≅ P`, and `NF_n ≅ P / t^{n+1} K[t]`.
* Proposition 7 (prop:coef), the explicit formula for `c_w(k)`, `w = [x_1 x_2 ⋯ x_m]`, and its
  positivity; the values of all right-normed monomials on basis vectors; formula (eq:ratio).

The field is any field of characteristic zero; the case `K = ℂ` of the paper is a special case.
-/

open Polynomial Module
open ZinbielGradings (IsZinbiel cNF)

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

open Chain (e)

namespace IntegralModel

variable (K : Type*) [Field K]

/-! ### The formal integral and the product -/

/-- The formal integral `p ↦ ∫_0^t p(s) ds`, given on monomials by
`∫_0^t s^k ds = t^{k+1}/(k+1)`. -/
noncomputable def formalInt : K[X] →ₗ[K] K[X] :=
  (basisMonomials K).constr K fun k => C ((k + 1 : K)⁻¹) * X ^ (k + 1)

/-- Section 1.4: `∫_0^t s^k ds = t^{k+1}/(k+1)`. -/
theorem formalInt_X_pow (k : ℕ) : formalInt K (X ^ k) = C ((k + 1 : K)⁻¹) * X ^ (k + 1) := by
  have h : (X ^ k : K[X]) = basisMonomials K k := by rw [coe_basisMonomials, X_pow_eq_monomial]
  rw [h, formalInt, Basis.constr_basis]

theorem formalInt_C_mul_X_pow (c : K) (k : ℕ) :
    formalInt K (C c * X ^ k) = C (c * (k + 1 : K)⁻¹) * X ^ (k + 1) := by
  rw [← smul_eq_C_mul, map_smul, formalInt_X_pow, smul_eq_C_mul, ← mul_assoc, ← C_mul]

/-- The coefficients of the formal integral. -/
theorem coeff_formalInt (p : K[X]) (d : ℕ) :
    (formalInt K p).coeff 0 = 0 ∧ (formalInt K p).coeff (d + 1) = p.coeff d * (d + 1 : K)⁻¹ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, coeff_add, hp.1, hq.1, hp.2, hq.2, add_zero, add_mul, and_self]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, formalInt_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
      coeff_C_mul_X_pow]
    refine ⟨ite_eq_right_iff.2 (fun h => by omega), ?_⟩
    by_cases h : d = k
    · subst h
      simp
    · rw [ite_eq_right_iff.2 (fun h' => by omega), ite_eq_right_iff.2 (fun h' => absurd h' h),
        zero_mul]

theorem X_dvd_formalInt (p : K[X]) : X ∣ formalInt K p :=
  X_dvd_iff.2 (coeff_formalInt K p 0).1

theorem X_pow_dvd_formalInt {p : K[X]} {m : ℕ} (h : X ^ m ∣ p) : X ^ (m + 1) ∣ formalInt K p := by
  rw [X_pow_dvd_iff] at h ⊢
  intro d hd
  rcases d with _ | d
  · exact (coeff_formalInt K p 0).1
  · rw [(coeff_formalInt K p d).2, h d (by omega), zero_mul]

/-- The product `f · g = ∫_0^t f'(s) g(s) ds` on `K[t]`. -/
noncomputable def intMul : K[X] →ₗ[K] K[X] →ₗ[K] K[X] :=
  ((LinearMap.mul K K[X]).comp (derivative : K[X] →ₗ[K] K[X])).compr₂ (formalInt K)

theorem intMul_apply (f g : K[X]) : intMul K f g = formalInt K (derivative f * g) := rfl

/-- `P = t K[t]`. -/
def polyP : Submodule K K[X] where
  carrier := {p | X ∣ p}
  add_mem' := dvd_add
  zero_mem' := dvd_zero X
  smul_mem' c p hp := by
    rw [smul_eq_C_mul]
    exact hp.mul_left _

/-- The algebra `(P, ·)`. -/
def PModel : Type _ := ↥(polyP K)

namespace PModel

noncomputable instance : AddCommGroup (PModel K) := inferInstanceAs (AddCommGroup ↥(polyP K))
noncomputable instance : Module K (PModel K) := inferInstanceAs (Module K ↥(polyP K))

/-- The polynomial underlying an element of `P`. -/
noncomputable def toPoly (f : PModel K) : K[X] := Subtype.val (p := fun p => p ∈ polyP K) f

/-- `toPoly` as a linear map. -/
noncomputable def toPolyLin : PModel K →ₗ[K] K[X] := (polyP K).subtype

theorem toPolyLin_apply (f : PModel K) : toPolyLin K f = toPoly K f := rfl

theorem toPoly_injective : Function.Injective (toPoly K) := Subtype.val_injective

theorem X_dvd_toPoly (f : PModel K) : X ∣ toPoly K f := f.2

theorem intMul_mem (f g : K[X]) : intMul K f g ∈ polyP K := by
  exact X_dvd_formalInt K _

/-- The product of `P` as a bilinear map. -/
noncomputable def mulLin : PModel K →ₗ[K] PModel K →ₗ[K] PModel K where
  toFun f := ((intMul K (toPoly K f)).comp (toPolyLin K)).codRestrict (polyP K)
    fun g => intMul_mem K _ _
  map_add' f g := LinearMap.ext fun h => Subtype.ext (by
    change intMul K (toPoly K f + toPoly K g) (toPoly K h) =
      intMul K (toPoly K f) (toPoly K h) + intMul K (toPoly K g) (toPoly K h)
    exact LinearMap.map_add₂ _ _ _ _)
  map_smul' c f := LinearMap.ext fun h => Subtype.ext (by
    change intMul K (c • toPoly K f) (toPoly K h) = c • intMul K (toPoly K f) (toPoly K h)
    exact LinearMap.map_smul₂ _ _ _ _)

noncomputable instance : NonUnitalNonAssocRing (PModel K) where
  __ := (inferInstance : AddCommGroup (PModel K))
  mul x y := mulLin K x y
  left_distrib x y z := map_add (mulLin K x) y z
  right_distrib x y z := LinearMap.map_add₂ (mulLin K) x y z
  zero_mul x := LinearMap.map_zero₂ (mulLin K) x
  mul_zero x := map_zero (mulLin K x)

instance : IsScalarTower K (PModel K) (PModel K) :=
  ⟨fun a x y => LinearMap.map_smul₂ (mulLin K) a x y⟩
instance : SMulCommClass K (PModel K) (PModel K) :=
  ⟨fun a x y => (map_smul (mulLin K x) a y).symm⟩

theorem toPoly_mul (f g : PModel K) : toPoly K (f * g) = intMul K (toPoly K f) (toPoly K g) :=
  rfl

theorem toPoly_add (f g : PModel K) : toPoly K (f + g) = toPoly K f + toPoly K g := rfl

theorem toPoly_smul (c : K) (f : PModel K) : toPoly K (c • f) = c • toPoly K f := rfl

/-- The element `t^k/k!` of `P` (and `0` for `k = 0`). -/
noncomputable def mon (k : ℕ) : PModel K :=
  if h : 1 ≤ k then (show PModel K from ⟨C ((k.factorial : K)⁻¹) * X ^ k, by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact (dvd_pow_self X (Nat.succ_ne_zero j)).mul_left _⟩) else 0

theorem toPoly_mon {k : ℕ} (hk : 1 ≤ k) : toPoly K (mon K k) = C ((k.factorial : K)⁻¹) * X ^ k := by
  rw [mon, dite_eq_left_of_eq_true (eq_true hk)]
  rfl

/-- The space `t^{n+1} K[t]` inside `P`. -/
def tail (n : ℕ) : Submodule K (PModel K) where
  carrier := {f | X ^ (n + 1) ∣ toPoly K f}
  add_mem' ha hb := dvd_add ha hb
  zero_mem' := dvd_zero _
  smul_mem' c f hf := by
    change X ^ (n + 1) ∣ c • toPoly K f
    rw [smul_eq_C_mul]
    exact hf.mul_left _

end PModel

/-! ### Proposition 6 (prop:model) -/

section Prop6

variable [CharZero K]

theorem derivative_formalInt (p : K[X]) : derivative (formalInt K p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, formalInt_C_mul_X_pow, derivative_C_mul_X_pow]
    congr 1
    have hk : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [C_inj, Nat.cast_add, Nat.cast_one, mul_assoc, inv_mul_cancel₀ hk, mul_one]

/-- A polynomial is determined by its derivative and its constant term. -/
theorem eq_of_derivative_eq {p q : K[X]} (hd : derivative p = derivative q)
    (h0 : p.coeff 0 = q.coeff 0) : p = q := by
  have h : derivative (p - q) = 0 := by rw [map_sub, hd, sub_self]
  have := eq_C_of_derivative_eq_zero h
  rw [coeff_sub, h0, sub_self, C_0, sub_eq_zero] at this
  exact this

/-- Proof of Proposition 6: `(f · g)' = f' g`. -/
theorem derivative_intMul (f g : K[X]) : derivative (intMul K f g) = derivative f * g := by
  exact derivative_formalInt K _

/-- Proof of Proposition 6: `g · h + h · g = g h` (the ordinary product) for `g, h ∈ P`; it suffices
that `g ∈ P`. -/
theorem intMul_add_intMul {g : K[X]} (hg : g ∈ polyP K) (h : K[X]) :
    intMul K g h + intMul K h g = g * h := by
  refine eq_of_derivative_eq K ?_ ?_
  · rw [map_add, derivative_intMul, derivative_intMul, derivative_mul]
    ring
  · rw [coeff_add, intMul_apply, intMul_apply, (coeff_formalInt K _ 0).1, (coeff_formalInt K _ 0).1,
      add_zero, mul_coeff_zero,
      X_dvd_iff.1 hg, zero_mul]

/-- Proof of Proposition 6: `(f · g) · h = ∫_0^t f' g h = f · (g h)`. -/
theorem intMul_intMul (f g h : K[X]) :
    intMul K (intMul K f g) h = formalInt K (derivative f * g * h) ∧
      formalInt K (derivative f * g * h) = intMul K f (g * h) := by
  refine ⟨?_, ?_⟩
  · rw [intMul_apply, derivative_intMul]
  · rw [intMul_apply, mul_assoc]

/-- Proposition 6 (prop:model), first claim: `(P, ·)` is a Zinbiel algebra. -/
theorem PModel.isZinbiel : IsZinbiel (PModel K) := by
  intro a b c
  apply PModel.toPoly_injective K
  rw [PModel.toPoly_add, PModel.toPoly_mul, PModel.toPoly_mul, PModel.toPoly_mul,
    PModel.toPoly_mul, PModel.toPoly_mul, PModel.toPoly_mul, ← map_add,
    intMul_add_intMul K (PModel.X_dvd_toPoly K b) (PModel.toPoly K c),
    (intMul_intMul K _ _ _).1, (intMul_intMul K _ _ _).2]

/-- Proof of Proposition 6: `t^i/i! · t^j/j! = ∫_0^t s^{i-1}/(i-1)! · s^j/j! ds
= t^{i+j}/((i+j)(i-1)! j!) = binom(i+j-1, j) t^{i+j}/(i+j)!`. -/
theorem intMul_monomials {i : ℕ} (hi : 1 ≤ i) (j : ℕ) :
    intMul K (C ((i.factorial : K)⁻¹) * X ^ i) (C ((j.factorial : K)⁻¹) * X ^ j) =
        formalInt K (C (((i - 1).factorial : K)⁻¹) * X ^ (i - 1) *
          (C ((j.factorial : K)⁻¹) * X ^ j)) ∧
      formalInt K (C (((i - 1).factorial : K)⁻¹) * X ^ (i - 1) *
          (C ((j.factorial : K)⁻¹) * X ^ j)) =
        C ((((i + j : ℕ) : K) * (i - 1).factorial * j.factorial)⁻¹) * X ^ (i + j) ∧
      C ((((i + j : ℕ) : K) * (i - 1).factorial * j.factorial)⁻¹) * X ^ (i + j) =
        C (((i + j - 1).choose j : K) * ((i + j).factorial : K)⁻¹) * X ^ (i + j) := by
  have hi0 : i ≠ 0 := by omega
  have hfi : (i.factorial : K) = i * (i - 1).factorial := by
    rw [← Nat.mul_factorial_pred hi0, Nat.cast_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [intMul_apply, derivative_C_mul_X_pow]
    congr 3
    have : (i : K) ≠ 0 := by exact_mod_cast hi0
    rw [hfi, mul_inv]
    congr 1
    field_simp
  · rw [mul_mul_mul_comm, ← C_mul, ← pow_add, formalInt_C_mul_X_pow,
      show i - 1 + j + 1 = i + j by omega]
    congr 2
    rw [show ((i - 1 + j : ℕ) : K) + 1 = ((i + j : ℕ) : K) by
      push_cast [Nat.cast_sub (by omega : 1 ≤ i)]; ring]
    rw [mul_inv, mul_inv]
    ring
  · congr 2
    have hc := Nat.choose_mul_factorial_mul_factorial (show j ≤ i + j - 1 by omega)
    rw [show i + j - 1 - j = i - 1 by omega] at hc
    have hf : ((i + j : ℕ) : K) * ((i + j - 1).factorial : K) = ((i + j).factorial : K) := by
      rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega)]
    rw [← hf, ← hc]
    push_cast
    have h1 : ((i + j : ℕ) : K) ≠ 0 := by exact_mod_cast (show i + j ≠ 0 by omega)
    have h2 : ((i + j - 1).choose j : K) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h3 : ((i - 1).factorial : K) ≠ 0 := by positivity
    have h4 : (j.factorial : K) ≠ 0 := by positivity
    field_simp

/-- Proof of Proposition 6: `deg (f · g) = deg f + deg g` for `f ∈ P`. -/
theorem degree_intMul {f : K[X]} (hf : f ∈ polyP K) (g : K[X]) :
    (intMul K f g).degree = f.degree + g.degree := by
  by_cases hf0 : f = 0
  · simp [hf0]
  by_cases hg0 : g = 0
  · simp [hg0, intMul_apply]
  have hfd : f.natDegree ≠ 0 := by
    intro h
    apply hf0
    rw [eq_C_of_natDegree_eq_zero h, X_dvd_iff.1 hf, C_0]
  have hf' : derivative f ≠ 0 := derivative_ne_zero.2 hfd
  have hprod : derivative f * g ≠ 0 := mul_ne_zero hf' hg0
  have hr : derivative (intMul K f g) ≠ 0 := by rwa [derivative_intMul]
  have hrd : (intMul K f g).natDegree ≠ 0 := derivative_ne_zero.1 hr
  have hr0 : intMul K f g ≠ 0 := fun h => hr (by rw [h, map_zero])
  have key : (intMul K f g).natDegree - 1 = f.natDegree - 1 + g.natDegree := by
    rw [← natDegree_derivative, derivative_intMul, natDegree_mul hf' hg0, natDegree_derivative]
  rw [degree_eq_natDegree hr0, degree_eq_natDegree hf0, degree_eq_natDegree hg0,
    show (intMul K f g).natDegree = f.natDegree + g.natDegree by omega]
  rfl

/-- Proof of Proposition 6: the product of monomials, `t^i · t^j = i/(i+j) t^{i+j}`. -/
theorem intMul_X_pow (i j : ℕ) :
    intMul K (X ^ i) (X ^ j) = C ((i : K) / (i + j : ℕ)) * X ^ (i + j) := by
  rw [intMul_apply, derivative_X_pow]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [mul_assoc, ← pow_add, formalInt_C_mul_X_pow, show i - 1 + j + 1 = i + j by omega,
      div_eq_mul_inv]
    congr 3
    push_cast
    rw [Nat.cast_sub hi]
    ring

omit [CharZero K] in
/-- Proof of Proposition 6: `t^{n+1} K[t]` is an ideal of `P`. -/
theorem PModel.isIdeal_tail (n : ℕ) : IsIdeal (PModel.tail K n) := by
  intro x y hy
  have hy' : X ^ (n + 1) ∣ PModel.toPoly K y := hy
  refine ⟨?_, ?_⟩
  · change X ^ (n + 1) ∣ intMul K (PModel.toPoly K x) (PModel.toPoly K y)
    exact (pow_dvd_pow X (Nat.le_succ _)).trans (X_pow_dvd_formalInt K (hy'.mul_left _))
  · change X ^ (n + 1) ∣ intMul K (PModel.toPoly K y) (PModel.toPoly K x)
    have hd : X ^ n ∣ derivative (PModel.toPoly K y) := by
      rw [X_pow_dvd_iff] at hy' ⊢
      intro d hd
      rw [coeff_derivative, hy' (d + 1) (by omega), zero_mul]
    have := mul_dvd_mul hd (PModel.X_dvd_toPoly K x)
    rw [← pow_succ] at this
    exact (pow_dvd_pow X (Nat.le_succ _)).trans (X_pow_dvd_formalInt K this)

namespace PModel

omit [CharZero K] in
theorem toPoly_sum {ι : Type*} (s : Finset ι) (f : ι → PModel K) :
    toPoly K (∑ i ∈ s, f i) = ∑ i ∈ s, toPoly K (f i) := map_sum (toPolyLin K) f s

omit [CharZero K] in
theorem one_le_of_mem_support (f : PModel K) {k : ℕ} (hk : k ∈ (toPoly K f).support) : 1 ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · exact absurd (X_dvd_iff.1 (X_dvd_toPoly K f)) (mem_support_iff.1 hk)
  · exact h

/-- Every element of `P` is a combination of the `t^k/k!` for `k` in its support. -/
theorem mem_of_mon (f : PModel K) (U : Submodule K (PModel K))
    (h : ∀ k ∈ (toPoly K f).support, mon K k ∈ U) : f ∈ U := by
  have hf : f = ∑ k ∈ (toPoly K f).support, ((toPoly K f).coeff k * k.factorial) • mon K k := by
    apply toPoly_injective K
    rw [toPoly_sum]
    conv_lhs => rw [as_sum_support_C_mul_X_pow (toPoly K f)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [toPoly_smul, toPoly_mon K (one_le_of_mem_support K f hk), smul_eq_C_mul, ← mul_assoc,
      ← C_mul, mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)), mul_one]
  rw [hf]
  exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (h k hk)

theorem linearIndependent_mon : LinearIndependent K fun k : Idx ⊤ => mon K k := by
  apply LinearIndependent.of_comp (toPolyLin K)
  have h1 : LinearIndependent K fun k : Idx ⊤ => (basisMonomials K) k :=
    (basisMonomials K).linearIndependent.comp _ Subtype.val_injective
  have h2 := h1.units_smul fun k => Units.mk0 ((k.1.factorial : K)⁻¹)
    (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))
  convert h2 using 1
  funext k
  rw [Function.comp_apply, toPolyLin_apply, toPoly_mon K k.2.1, Pi.smul_apply', Units.smul_def,
    Units.val_mk0, coe_basisMonomials, smul_eq_C_mul]
  simp only [X_pow_eq_monomial]

theorem span_mon : ⊤ ≤ Submodule.span K (Set.range fun k : Idx ⊤ => mon K k) := fun f _ =>
  mem_of_mon K f _ fun k hk =>
    Submodule.subset_span ⟨⟨k, one_le_of_mem_support K f hk, le_top⟩, rfl⟩

/-- The basis `t^k/k!`, `k ≥ 1`, of `P`. -/
noncomputable def basisP : Basis (Idx ⊤) K (PModel K) :=
  Basis.mk (linearIndependent_mon K) (span_mon K)

theorem mon_mul_mon {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    mon K i * mon K j = ((i + j - 1).choose j : K) • mon K (i + j) := by
  apply toPoly_injective K
  rw [toPoly_mul, toPoly_mon K hi, toPoly_mon K hj, toPoly_smul, toPoly_mon K (by omega),
    (intMul_monomials K hi j).1, (intMul_monomials K hi j).2.1, (intMul_monomials K hi j).2.2,
    smul_eq_C_mul, ← mul_assoc, ← C_mul]

end PModel

/-- The linear isomorphism `e_k ↦ t^k/k!`. -/
noncomputable def isoLin : NF K ⊤ ≃ₗ[K] PModel K :=
  (Chain.basis K cNF ⊤).equiv (PModel.basisP K) (Equiv.refl _)

theorem isoLin_e (k : ℕ) : isoLin K (e k) = PModel.mon K k := by
  by_cases hk : 1 ≤ k
  · rw [show (e k : NF K ⊤) = Chain.basis K cNF ⊤ ⟨k, hk, le_top⟩ from
      Chain.e_eq_basis (K := K) (c := cNF) (⟨k, hk, le_top⟩ : Idx ⊤), isoLin,
      Basis.equiv_apply, Equiv.refl_apply, PModel.basisP, Basis.mk_apply]
  · rw [Chain.e_eq_zero (Or.inl (by omega)), map_zero, PModel.mon,
      dite_eq_right_iff.2 fun h => absurd h hk]

theorem isoLin_mul (x y : NF K ⊤) : isoLin K (x * y) = isoLin K x * isoLin K y := by
  have : (Chain.mulLin K cNF ⊤).compr₂ (isoLin K).toLinearMap =
      (PModel.mulLin K).compl₁₂ (isoLin K).toLinearMap (isoLin K).toLinearMap := by
    refine Chain.bilin_ext fun i j hi hj => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap]
    rw [← Chain.mul_def]
    change isoLin K (e i * e j) = isoLin K (e i) * isoLin K (e j)
    rw [NF.e_mul_e K ⊤ hi hj, map_smul, isoLin_e, isoLin_e, isoLin_e]
    exact (PModel.mon_mul_mon K hi hj).symm
  exact LinearMap.congr_fun₂ this x y

/-- The isomorphism `NF_∞ ≅ P` of Proposition 6. -/
noncomputable def isoNF : NF K ⊤ ≃ₐ[K] PModel K :=
  { isoLin K with map_mul' := isoLin_mul K, map_smul' := (isoLin K).map_smul }

theorem isoLin_symm_mul (x y : PModel K) :
    (isoLin K).symm (x * y) = (isoLin K).symm x * (isoLin K).symm y :=
  (isoLin K).injective (by rw [isoLin_mul, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])

theorem map_tail (n : ℕ) :
    (Chain.tail K cNF ⊤ (n + 1)).map
        ((isoLin K : NF K ⊤ ≃ₗ[K] PModel K) : NF K ⊤ →ₗ[K] PModel K) =
      PModel.tail K n := by
  rw [Chain.tail, Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    change X ^ (n + 1) ∣ PModel.toPoly K (isoLin K (e k))
    rw [isoLin_e, PModel.toPoly_mon K (by omega)]
    exact (pow_dvd_pow X hk).mul_left _
  · intro f hf
    refine PModel.mem_of_mon K f _ fun k hk =>
      Submodule.subset_span ⟨e k, ⟨k, ?_, rfl⟩, isoLin_e K k⟩
    by_contra hlt
    exact mem_support_iff.1 hk (X_pow_dvd_iff.1 hf k (by omega))

/-- Proposition 6 (prop:model), second claim: the map `e_k ↦ t^k/k!` is an isomorphism
`NF_∞ → P`. -/
theorem exists_iso_NF :
    ∃ φ : NF K ⊤ ≃ₐ[K] PModel K, ∀ k, 1 ≤ k →
      PModel.toPoly K (φ (e k)) = C ((k.factorial : K)⁻¹) * X ^ k := by
  exact ⟨isoNF K, fun k hk => by
    change PModel.toPoly K (isoLin K (e k)) = _
    rw [isoLin_e, PModel.toPoly_mon K hk]⟩

/-- Proposition 6 (prop:model), third claim: `NF_n ≅ P / t^{n+1} K[t]`: the linear isomorphism
`ψ` maps the class of `t^k/k!` to `e_k` and is multiplicative. -/
theorem exists_quotient_iso_NF (n : ℕ) :
    ∃ ψ : (PModel K ⧸ PModel.tail K n) ≃ₗ[K] NF K n,
      (∀ k, 1 ≤ k → ψ (Submodule.Quotient.mk (PModel.mon K k)) = e k) ∧
      ∀ x y, ψ (Submodule.Quotient.mk (x * y)) =
        ψ (Submodule.Quotient.mk x) * ψ (Submodule.Quotient.mk y) := by
  let ψ₀ : PModel K →ₗ[K] NF K n :=
    (Chain.trunc K cNF ⊤ n).comp ((isoLin K).symm : PModel K →ₗ[K] NF K ⊤)
  have hsurj : Function.Surjective ψ₀ :=
    (Chain.trunc_surjective le_top).comp (isoLin K).symm.surjective
  have hker : PModel.tail K n = LinearMap.ker ψ₀ := by
    ext x
    rw [← map_tail, LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker,
      Chain.ker_trunc (K := K) (c := cNF) n, Submodule.mem_map_equiv]
    rfl
  let ψ := (Submodule.quotEquivOfEq _ _ hker).trans (ψ₀.quotKerEquivOfSurjective hsurj)
  have hψ : ∀ x, ψ (Submodule.Quotient.mk x) = ψ₀ x := fun x => rfl
  refine ⟨ψ, fun k _ => ?_, fun x y => ?_⟩
  · rw [hψ]
    change Chain.trunc K cNF ⊤ n ((isoLin K).symm (PModel.mon K k)) = e k
    rw [(isoLin K).symm_apply_eq.2 (isoLin_e K k).symm, Chain.trunc_e le_top]
  · rw [hψ, hψ, hψ]
    change Chain.trunc K cNF ⊤ n ((isoLin K).symm (x * y)) =
      Chain.trunc K cNF ⊤ n ((isoLin K).symm x) * Chain.trunc K cNF ⊤ n ((isoLin K).symm y)
    rw [isoLin_symm_mul, Chain.trunc_mul le_top]

end Prop6

/-- Proposition 6 (prop:model) over `ℂ`. -/
theorem prop_model_complex :
    IsZinbiel (PModel ℂ) ∧
    (∃ φ : NF ℂ ⊤ ≃ₐ[ℂ] PModel ℂ, ∀ k, 1 ≤ k →
      PModel.toPoly ℂ (φ (e k)) = C ((k.factorial : ℂ)⁻¹) * X ^ k) ∧
    ∀ n : ℕ, ∃ ψ : (PModel ℂ ⧸ PModel.tail ℂ n) ≃ₗ[ℂ] NF ℂ n,
      (∀ k, 1 ≤ k → ψ (Submodule.Quotient.mk (PModel.mon ℂ k)) = e k) ∧
      ∀ x y, ψ (Submodule.Quotient.mk (x * y)) =
        ψ (Submodule.Quotient.mk x) * ψ (Submodule.Quotient.mk y) :=
  ⟨PModel.isZinbiel ℂ, exists_iso_NF ℂ, exists_quotient_iso_NF ℂ⟩

/-! ### Proposition 7 (prop:coef): the explicit formula -/

/-- The explicit coefficient of Proposition 7 for `w = [x_1 x_2 ⋯ x_m]` and
`k = [k_1, …, k_m]`: `(|k|-1)! / ∏_i (k_i-1)! · ∏_{j=2}^m 1/(k_j + ⋯ + k_m)`. -/
noncomputable def cExplicit : List ℕ → ℚ
  | [] => 0
  | k₁ :: ks => (((k₁ :: ks).sum - 1).factorial : ℚ) /
      ((k₁ :: ks).map fun a => ((a - 1).factorial : ℚ)).prod *
      (ks.tails.dropLast.map fun s => ((s.sum : ℕ) : ℚ)⁻¹).prod

/-- The value of a right-normed monomial `[y_1 y_2 ⋯ y_m]` (and `0` for `m = 0`). -/
def evalWord {A : Type*} [NonUnitalNonAssocRing A] : List A → A
  | [] => 0
  | a :: l => rnorm a l

variable {K}
variable [CharZero K] {n : ℕ∞}

theorem cExplicit_single (k : ℕ) : cExplicit [k] = 1 := by
  simp [cExplicit, Nat.factorial_ne_zero]

theorem cExplicit_cons {k₁ b : ℕ} (ks : List ℕ) (h₁ : 1 ≤ k₁) (hb : 1 ≤ b) :
    cExplicit (k₁ :: b :: ks) =
      cExplicit (b :: ks) * ((k₁ + (b :: ks).sum - 1).choose (b :: ks).sum : ℚ) := by
  have htails : (b :: ks).tails.dropLast = (b :: ks) :: ks.tails.dropLast := by
    rw [List.tails_cons]
    exact List.dropLast_cons_of_ne_nil (by cases ks <;> simp)
  have hP : 0 < (ks.map fun a => ((a - 1).factorial : ℚ)).prod :=
    List.prod_pos fun a ha => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 ha
      positivity
  simp only [cExplicit, htails, List.map_cons, List.prod_cons, List.sum_cons]
  have hS1 : 1 ≤ b + ks.sum := by omega
  generalize b + ks.sum = S at hS1 ⊢
  generalize (ks.map fun a => ((a - 1).factorial : ℚ)).prod = P at hP ⊢
  have hc := Nat.choose_mul_factorial_mul_factorial (show S ≤ k₁ + S - 1 by omega)
  rw [show k₁ + S - 1 - S = k₁ - 1 by omega, ← Nat.mul_factorial_pred (show S ≠ 0 by omega)] at hc
  rw [← hc]
  have hS0 : (S : ℚ) ≠ 0 := by exact_mod_cast (show S ≠ 0 by omega)
  have h3 : ((k₁ - 1).factorial : ℚ) ≠ 0 := by positivity
  have h4 : ((b - 1).factorial : ℚ) ≠ 0 := by positivity
  have h5 : ((S - 1).factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Proposition 7 (prop:coef), explicit formula: in `NF_n` (`1 ≤ n ≤ ∞`, with `e_{|k|} = 0` for
`|k| > n`), `[e_{k_1} e_{k_2} ⋯ e_{k_m}] = c_w(k) e_{|k|}` with the explicit `c_w(k)`. -/
theorem rnorm_e_eq (k₁ : ℕ) (ks : List ℕ) (hk : ∀ a ∈ k₁ :: ks, 1 ≤ a) :
    rnorm (e k₁ : NF K n) (ks.map fun a => (e a : NF K n)) =
      ((cExplicit (k₁ :: ks) : ℚ) : K) • (e (k₁ :: ks).sum : NF K n) := by
  induction ks generalizing k₁ with
  | nil =>
    rw [List.map_nil, rnorm_nil, cExplicit_single, Rat.cast_one, one_smul, List.sum_singleton]
  | cons b ks ih =>
    have h₁ : 1 ≤ k₁ := hk k₁ (by simp)
    have hb : 1 ≤ b := hk b (by simp)
    have ih' := ih b fun a ha => hk a (List.mem_cons_of_mem _ ha)
    have hS : 1 ≤ (b :: ks).sum := by rw [List.sum_cons]; omega
    have hsum : (k₁ :: b :: ks).sum = k₁ + (b :: ks).sum := List.sum_cons
    rw [List.map_cons, rnorm_cons, ih', mul_smul_comm, NF.e_mul_e K n h₁ hS, smul_smul,
      cExplicit_cons ks h₁ hb, hsum, Rat.cast_mul, Rat.cast_natCast]

/-- Proposition 7 (prop:coef): the explicit `c_w(k)` is positive. -/
theorem cExplicit_pos (k₁ : ℕ) (ks : List ℕ) (hk : ∀ a ∈ k₁ :: ks, 1 ≤ a) :
    0 < cExplicit (k₁ :: ks) := by
  induction ks generalizing k₁ with
  | nil => simp [cExplicit_single]
  | cons b ks ih =>
    have h₁ : 1 ≤ k₁ := hk k₁ (by simp)
    have hb : 1 ≤ b := hk b (by simp)
    have hS : 1 ≤ (b :: ks).sum := by rw [List.sum_cons]; omega
    rw [cExplicit_cons ks h₁ hb]
    exact mul_pos (ih b fun a ha => hk a (List.mem_cons_of_mem _ ha))
      (by exact_mod_cast Nat.choose_pos (by omega))

/-- Section 1.4, after Proposition 7: every right-normed monomial
`w = [x_{σ(1)} ⋯ x_{σ(m)}]` takes a positive multiple of `e_{|k|}` as its value on
`x_i = e_{k_i}`. -/
theorem evalWord_e_pos {m : ℕ} (hm : 1 ≤ m) (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i)
    (σ : Equiv.Perm (Fin m)) :
    ∃ c : ℚ, 0 < c ∧
      evalWord (List.ofFn fun i => (e (k (σ i)) : NF K n)) = (c : K) • e (∑ i, k i) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hL : (List.ofFn fun i => k (σ i)) = k (σ 0) :: List.ofFn fun i : Fin m' => k (σ i.succ) :=
    List.ofFn_succ
  have hk' : ∀ a ∈ k (σ 0) :: List.ofFn fun i : Fin m' => k (σ i.succ), 1 ≤ a := by
    intro a ha
    rw [← hL, List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    exact hk _
  refine ⟨cExplicit (k (σ 0) :: List.ofFn fun i : Fin m' => k (σ i.succ)),
    cExplicit_pos _ _ hk', ?_⟩
  rw [List.ofFn_succ]
  change rnorm _ _ = _
  rw [show (List.ofFn fun i : Fin m' => (e (k (σ i.succ)) : NF K n)) =
      (List.ofFn fun i : Fin m' => k (σ i.succ)).map fun a => (e a : NF K n) from
      by rw [List.map_ofFn]; rfl, rnorm_e_eq _ _ hk', ← hL, List.sum_ofFn, Equiv.sum_comp σ k]

/-- Section 1.4, (eq:ratio): for `m = 2`, `c_{[x_1x_2]}(k) = binom(k_1+k_2-1, k_2)`. -/
theorem cExplicit_two {k₁ k₂ : ℕ} (h₁ : 1 ≤ k₁) (h₂ : 1 ≤ k₂) :
    cExplicit [k₁, k₂] = ((k₁ + k₂ - 1).choose k₂ : ℚ) := by
  rw [cExplicit_cons [] h₁ h₂, cExplicit_single, one_mul, List.sum_singleton]

omit [CharZero K] in
/-- Section 1.4, (eq:ratio): the values of `[x_1 x_2]` and `[x_2 x_1]` on `x_1 = e_{k_1}`,
`x_2 = e_{k_2}`. -/
theorem e_mul_e_two (k₁ k₂ : ℕ) (h₁ : 1 ≤ k₁) (h₂ : 1 ≤ k₂) :
    (e k₁ : NF K n) * e k₂ = ((k₁ + k₂ - 1).choose k₂ : K) • e (k₁ + k₂) ∧
      (e k₂ : NF K n) * e k₁ = ((k₁ + k₂ - 1).choose k₁ : K) • e (k₁ + k₂) := by
  exact ⟨NF.e_mul_e K n h₁ h₂, by rw [NF.e_mul_e K n h₂ h₁, add_comm k₂ k₁]⟩

omit [CharZero K] in
theorem mul_choose_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a : ℚ) * (a + b - 1).choose a =
      ((a + b - 1).factorial : ℚ) / ((a - 1).factorial * (b - 1).factorial) := by
  have hc := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + b - 1 by omega)
  rw [show a + b - 1 - a = b - 1 by omega, ← Nat.mul_factorial_pred (show a ≠ 0 by omega)] at hc
  rw [← hc]
  have h3 : ((a - 1).factorial : ℚ) ≠ 0 := by positivity
  have h4 : ((b - 1).factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

omit [CharZero K] in
/-- Section 1.4, (eq:ratio): `k_2 c_{[x_1x_2]}(k) = k_1 c_{[x_2x_1]}(k)
= (k_1+k_2-1)!/((k_1-1)!(k_2-1)!)`. -/
theorem eq_ratio {k₁ k₂ : ℕ} (h₁ : 1 ≤ k₁) (h₂ : 1 ≤ k₂) :
    (k₂ : ℚ) * (k₁ + k₂ - 1).choose k₂ = k₁ * (k₁ + k₂ - 1).choose k₁ ∧
      (k₁ : ℚ) * (k₁ + k₂ - 1).choose k₁ =
        ((k₁ + k₂ - 1).factorial : ℚ) / ((k₁ - 1).factorial * (k₂ - 1).factorial) := by
  refine ⟨?_, mul_choose_eq h₁ h₂⟩
  rw [mul_choose_eq h₁ h₂, show k₁ + k₂ - 1 = k₂ + k₁ - 1 by omega, mul_choose_eq h₂ h₁, mul_comm
    ((k₂ - 1).factorial : ℚ)]

/-- Proposition 7 (prop:coef), explicit formula, over `ℂ`. -/
theorem rnorm_e_eq_complex {n : ℕ∞} (k₁ : ℕ) (ks : List ℕ) (hk : ∀ a ∈ k₁ :: ks, 1 ≤ a) :
    rnorm (e k₁ : NF ℂ n) (ks.map fun a => (e a : NF ℂ n)) =
      ((cExplicit (k₁ :: ks) : ℚ) : ℂ) • (e (k₁ :: ks).sum : NF ℂ n) ∧ 0 < cExplicit (k₁ :: ks) :=
  ⟨rnorm_e_eq k₁ ks hk, cExplicit_pos k₁ ks hk⟩

end IntegralModel

end ZinbielGradedIdentities
