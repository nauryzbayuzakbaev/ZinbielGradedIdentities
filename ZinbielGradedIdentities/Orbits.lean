/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.Derivation

/-!
# The orbits of the automorphism group of `NF_n` (Lemma 36 (`lem:orbits`))

* `Im.rd`: the map `g ↦ g (mod t^{n+1})` from the power series without constant term to
  `NF_n ≅ P / t^{n+1} ℂ[t]`, where `e_k = t^k/k!`;
* `Im.psi_mul`, `Im.exists_compInv`, `Im.psi_aut`: the automorphisms `ψ_φ(g) = g ∘ φ`;
* `Im.exists_root`, `Im.psi_e`: the choice `φ = t (N! c (1+h))^{1/N}`;
* `Im.orbits`: Lemma 36.
-/

open Module Finset PowerSeries

namespace ZinbielGradedIdentities

namespace Im

open Chain (e)
open Der (O ord)
open ZinbielGradings (cNF leftPow)

/-! ### Truncated power series -/

/-- Proof of Lemma 36 (`lem:orbits`): the class modulo `t^{n+1}` of a power series
`g = ∑ g_k t^k` without constant term as an element of `NF_n`: `∑_{k=1}^n k! g_k e_k`. -/
noncomputable def rd (n : ℕ) : ℂ⟦X⟧ →ₗ[ℂ] NF ℂ n :=
  ∑ k ∈ Icc 1 n, ((k.factorial : ℂ) • PowerSeries.coeff k).smulRight (e k)

/-- The representative `∑ α_k t^k/k!` of the element `∑ α_k e_k`. -/
noncomputable def md (n : ℕ) : NF ℂ n →ₗ[ℂ] ℂ⟦X⟧ :=
  (Chain.basis ℂ cNF n).constr ℂ fun k => ((k : ℕ).factorial : ℂ)⁻¹ • (X : ℂ⟦X⟧) ^ (k : ℕ)

/-- The product `g · h = ∫_0^t g'(s) h(s) ds` of formal power series. -/
noncomputable def pmul (g h : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  PowerSeries.mk fun k => PowerSeries.coeff (k - 1) (PowerSeries.derivative g * h) / (k : ℂ)

/-- Proof of Lemma 36 (`lem:orbits`): `ψ_φ(g) = g ∘ φ` modulo `t^{n+1}`. -/
noncomputable def psi (n : ℕ) (φ : ℂ⟦X⟧) (a : NF ℂ n) : NF ℂ n := rd n ((md n a).subst φ)

theorem rd_apply (n : ℕ) (g : ℂ⟦X⟧) :
    rd n g = ∑ k ∈ Icc 1 n, ((k.factorial : ℂ) * PowerSeries.coeff k g) • e k := by
  rw [rd, LinearMap.sum_apply]
  rfl

theorem repr_e (n k : ℕ) (i : Idx n) :
    (Chain.basis ℂ cNF n).repr (e k) i = if k = i then 1 else 0 := by
  by_cases h : 1 ≤ k ∧ (k : ℕ∞) ≤ n
  · have h1 := Chain.basis_repr_e (K := ℂ) (c := cNF) (⟨k, h⟩ : Idx n)
    change (Chain.basis ℂ cNF n).repr (e k) = _ at h1
    rw [h1, Finsupp.single_apply]
    exact ite_congr (propext ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩)
      (fun _ => rfl) fun _ => rfl
  · have h0 : (e k : NF ℂ n) = 0 := dite_eq_right h
    rw [h0, map_zero, ite_eq_right]
    · rfl
    · rintro rfl
      exact h i.property

theorem idx_mem {n : ℕ} (i : Idx n) : (i : ℕ) ∈ Icc 1 n :=
  Finset.mem_Icc.2 ⟨i.property.1, by exact_mod_cast i.property.2⟩

theorem repr_rd (n : ℕ) (g : ℂ⟦X⟧) (i : Idx n) : (Chain.basis ℂ cNF n).repr (rd n g) i =
    ((i : ℕ).factorial : ℂ) * PowerSeries.coeff (i : ℕ) g := by
  rw [rd_apply, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single (i : ℕ)]
  · rw [map_smul, Finsupp.smul_apply, repr_e, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro k _ hk
    rw [map_smul, Finsupp.smul_apply, repr_e, ite_eq_right hk, smul_zero]
  · exact fun h => absurd (idx_mem i) h

theorem rd_eq_iff (n : ℕ) (g h : ℂ⟦X⟧) : rd n g = rd n h ↔
    ∀ k, 1 ≤ k → k ≤ n → PowerSeries.coeff k g = PowerSeries.coeff k h := by
  constructor
  · intro h1 k hk hkn
    have h2 := repr_rd n g ⟨k, hk, by exact_mod_cast hkn⟩
    rw [h1, repr_rd] at h2
    exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)) h2).symm
  · intro h1
    refine (Chain.basis ℂ cNF n).repr.injective (Finsupp.ext fun i => ?_)
    rw [repr_rd, repr_rd, h1 i i.property.1 (Finset.mem_Icc.1 (idx_mem i)).2]

theorem rd_mon (n : ℕ) {k : ℕ} (_ : 1 ≤ k) :
    rd n ((k.factorial : ℂ)⁻¹ • (PowerSeries.X : ℂ⟦X⟧) ^ k) = e k := by
  refine (Chain.basis ℂ cNF n).repr.injective (Finsupp.ext fun i => ?_)
  rw [repr_rd, repr_e, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow]
  by_cases h : k = i
  · rw [ite_eq_left h, ite_eq_left h.symm, ← h, smul_eq_mul, mul_one,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), smul_zero, mul_zero]

theorem md_e (n : ℕ) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    md n (e k) = (k.factorial : ℂ)⁻¹ • (PowerSeries.X : ℂ⟦X⟧) ^ k := by
  have h := Chain.e_eq_basis (K := ℂ) (c := cNF) (⟨k, hk, by exact_mod_cast hkn⟩ : Idx n)
  change (e k : NF ℂ n) = _ at h
  rw [h, md, Basis.constr_basis]

theorem rd_md (n : ℕ) (a : NF ℂ n) : rd n (md n a) = a := by
  have h : rd n ∘ₗ md n = LinearMap.id := (Chain.basis ℂ cNF n).ext fun i => by
    rw [← Chain.e_eq_basis, LinearMap.comp_apply,
      md_e n i.property.1 (Finset.mem_Icc.1 (idx_mem i)).2, rd_mon n i.property.1]
    rfl
  exact LinearMap.congr_fun h a

theorem cc_md (n : ℕ) (a : NF ℂ n) : constantCoeff (md n a) = 0 := by
  have h : (PowerSeries.coeff 0 : ℂ⟦X⟧ →ₗ[ℂ] ℂ) ∘ₗ md n = 0 :=
    (Chain.basis ℂ cNF n).ext fun i => by
      rw [← Chain.e_eq_basis, LinearMap.comp_apply,
        md_e n i.property.1 (Finset.mem_Icc.1 (idx_mem i)).2, map_smul, PowerSeries.coeff_X_pow,
        ite_eq_right (by have := i.property.1; omega), smul_zero]
      rfl
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact LinearMap.congr_fun h a

theorem fact_choose {i j : ℕ} (hi : 1 ≤ i) :
    ((i.factorial : ℂ) * (j.factorial : ℂ)) * ((i + j - 1).choose j : ℂ) =
      ((i + j - 1).factorial : ℂ) * i := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  have h := Nat.add_choose_mul_factorial_mul_factorial p j
  rw [show p + 1 + j - 1 = p + j by omega, ← h, Nat.factorial_succ]
  push_cast
  ring

theorem rd_pmul (n : ℕ) (g h : ℂ⟦X⟧) (hh : constantCoeff h = 0) :
    rd n (pmul g h) = rd n g * rd n h := by
  refine (Chain.basis ℂ cNF n).repr.injective (Finsupp.ext fun m => ?_)
  have hm := idx_mem m
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hm
  let F : ℕ × ℕ → ℂ := fun p => (((m : ℕ) - 1).factorial : ℂ) *
    (p.1 * PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 h)
  have hR : (Chain.basis ℂ cNF n).repr (rd n g * rd n h) m =
      ∑ p ∈ (Icc 1 n ×ˢ Icc 1 n).filter (fun p : ℕ × ℕ => p.1 + p.2 = (m : ℕ)), F p := by
    rw [Finset.sum_filter, Finset.sum_product, rd_apply, rd_apply, Finset.sum_mul, map_sum,
      Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi1 := (Finset.mem_Icc.1 hi).1
    rw [smul_mul_smul_comm, NF.e_mul_e ℂ n hi1 (Finset.mem_Icc.1 hj).1, smul_smul, map_smul,
      Finsupp.smul_apply, repr_e]
    change _ = if i + j = (m : ℕ) then F (i, j) else 0
    by_cases hij : i + j = (m : ℕ)
    · rw [ite_eq_left hij, ite_eq_left hij, smul_eq_mul, mul_one]
      have h1 := fact_choose (j := j) hi1
      change _ = (((m : ℕ) - 1).factorial : ℂ) * _
      rw [← hij]
      linear_combination (PowerSeries.coeff i g * PowerSeries.coeff j h) * h1
    · rw [ite_eq_right hij, ite_eq_right hij, smul_zero]
  rw [hR, repr_rd, pmul, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  have hL : ((m : ℕ).factorial : ℂ) * ((∑ p ∈ antidiagonal ((m : ℕ) - 1),
      PowerSeries.coeff p.1 (PowerSeries.derivative g) * PowerSeries.coeff p.2 h) / ((m : ℕ) : ℂ)) =
      ∑ p ∈ (antidiagonal ((m : ℕ) - 1)).filter (fun p => p.2 ≠ 0), F (p.1 + 1, p.2) := by
    rw [Finset.sum_filter_of_ne]
    · have h1 : ((m : ℕ).factorial : ℂ) = (m : ℕ) * (((m : ℕ) - 1).factorial : ℂ) := by
        rw [← Nat.mul_factorial_pred (by omega), Nat.cast_mul]
      have h2 : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [h1, mul_div_assoc', mul_assoc, mul_div_cancel_left₀ _ h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [PowerSeries.coeff_derivative]
      change _ = _ * (((p.1 + 1 : ℕ) : ℂ) * _ * _)
      push_cast
      ring
    · intro p _ hp h0
      refine hp ?_
      change _ * (_ * _ * PowerSeries.coeff p.2 h) = 0
      rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hh, mul_zero, mul_zero]
  rw [hL]
  refine Finset.sum_nbij' (fun p => (p.1 + 1, p.2)) (fun p => (p.1 - 1, p.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p, q⟩ hp
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product,
      Finset.mem_Icc] at hp ⊢
    omega
  · rintro ⟨p, q⟩ hp
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product,
      Finset.mem_Icc] at hp ⊢
    omega
  · rintro ⟨p, q⟩ _
    rfl
  · rintro ⟨p, q⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    exact Prod.ext (by change p - 1 + 1 = p; omega) rfl
  · exact fun _ _ => rfl

/-- Proof of Lemma 36 (`lem:orbits`): the model `NF_n ≅ P / t^{n+1} ℂ[t]` for power series:
`t^k/k! ↦ e_k`, two series without constant term have the same class iff their coefficients at
`t, …, t^n` coincide, and the product is `g · h = ∫ g' h`. -/
theorem model (n : ℕ) :
    (∀ k, 1 ≤ k → rd n ((k.factorial : ℂ)⁻¹ • (X : ℂ⟦X⟧) ^ k) = e k) ∧
      (∀ g h : ℂ⟦X⟧, rd n g = rd n h ↔
        ∀ k, 1 ≤ k → k ≤ n → PowerSeries.coeff k g = PowerSeries.coeff k h) ∧
      (∀ a, rd n (md n a) = a ∧ constantCoeff (md n a) = 0) ∧
      ∀ g h : ℂ⟦X⟧, constantCoeff g = 0 → constantCoeff h = 0 →
        rd n (pmul g h) = rd n g * rd n h :=
    ⟨fun _ hk => rd_mon n hk, rd_eq_iff n, fun a => ⟨rd_md n a, cc_md n a⟩,
    fun g h _ hh => rd_pmul n g h hh⟩

theorem deriv_pmul (g h : ℂ⟦X⟧) :
    PowerSeries.derivative (pmul g h) = PowerSeries.derivative g * h := by
  ext k
  have h2 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
  rw [PowerSeries.coeff_derivative, pmul, PowerSeries.coeff_mk, Nat.add_sub_cancel]
  push_cast
  exact div_mul_cancel₀ _ h2

theorem cc_pmul (g h : ℂ⟦X⟧) : constantCoeff (pmul g h) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, pmul, PowerSeries.coeff_mk, Nat.cast_zero,
    div_zero]

theorem hs {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) : HasSubst φ :=
  HasSubst.of_constantCoeff_zero' hφ

theorem cc_subst {φ g : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (hg : constantCoeff g = 0) :
    constantCoeff (g.subst φ : ℂ⟦X⟧) = 0 :=
  constantCoeff_subst_eq_zero hφ g hg

/-- Proof of Lemma 36 (`lem:orbits`): both `ψ_φ(g·h)` and `ψ_φ(g)·ψ_φ(h)` have zero constant term
and the derivative `g'(φ) φ' h(φ)`; hence they are equal. -/
theorem psi_mul {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (g h : ℂ⟦X⟧) :
    (constantCoeff ((pmul g h).subst φ : ℂ⟦X⟧) = 0 ∧
      constantCoeff (pmul (g.subst φ) (h.subst φ)) = 0) ∧
    (PowerSeries.derivative ((pmul g h).subst φ : ℂ⟦X⟧) =
        (PowerSeries.derivative g).subst φ * PowerSeries.derivative φ * h.subst φ ∧
      PowerSeries.derivative (pmul (g.subst φ) (h.subst φ)) =
        (PowerSeries.derivative g).subst φ * PowerSeries.derivative φ * h.subst φ) ∧
    ((pmul g h).subst φ : ℂ⟦X⟧) = pmul (g.subst φ) (h.subst φ) := by
  have h1 : PowerSeries.derivative ((pmul g h).subst φ : ℂ⟦X⟧) =
      (PowerSeries.derivative g).subst φ * PowerSeries.derivative φ * h.subst φ := by
    rw [derivative_subst (hs hφ), deriv_pmul, subst_mul (hs hφ)]
    ring
  have h2 : PowerSeries.derivative (pmul (g.subst φ) (h.subst φ) : ℂ⟦X⟧) =
      (PowerSeries.derivative g).subst φ * PowerSeries.derivative φ * h.subst φ := by
    rw [deriv_pmul, derivative_subst (hs hφ)]
  have h3 := cc_subst hφ (cc_pmul g h)
  have h4 := cc_pmul (g.subst φ) (h.subst φ)
  exact ⟨⟨h3, h4⟩, ⟨h1, h2⟩, derivative.ext (h1.trans h2.symm) (h3.trans h4.symm)⟩

/-- Proof of Lemma 36 (`lem:orbits`): `φ ∈ tℂ⟦t⟧` with `φ'(0) ≠ 0` has a compositional inverse. -/
theorem exists_compInv {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ ≠ 0) :
    ∃ χ : ℂ⟦X⟧, constantCoeff χ = 0 ∧ (χ.subst φ : ℂ⟦X⟧) = X ∧ (φ.subst χ : ℂ⟦X⟧) = X :=
    ⟨φ.substInvOfIsUnit (isUnit_iff_ne_zero.2 h1), constantCoeff_substInvOfIsUnit _ _,
    subst_substInvOfIsUnit_left _ hφ _, subst_substInvOfIsUnit_right _ hφ _⟩

theorem X_dvd {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) : PowerSeries.X ∣ φ :=
  PowerSeries.X_dvd_iff.2 hφ

theorem rd_subst_congr (n : ℕ) {φ g h : ℂ⟦X⟧} (hφ : constantCoeff φ = 0)
    (hg : constantCoeff g = 0) (hh : constantCoeff h = 0) (hgh : rd n g = rd n h) :
    rd n (g.subst φ) = rd n (h.subst φ) := by
  have h1 : (PowerSeries.X : ℂ⟦X⟧) ^ (n + 1) ∣ g - h := by
    refine PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_
    rw [map_sub, sub_eq_zero]
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hg, hh]
    · exact (rd_eq_iff n g h).1 hgh k h0 (by omega)
  obtain ⟨r, hr⟩ := h1
  have h2 : (PowerSeries.X : ℂ⟦X⟧) ^ (n + 1) ∣ g.subst φ - h.subst φ := by
    rw [← subst_sub (hs hφ), hr, subst_mul (hs hφ), subst_pow (hs hφ), subst_X (hs hφ)]
    exact (pow_dvd_pow_of_dvd (X_dvd hφ) _).mul_right _
  refine (rd_eq_iff n _ _).2 fun k _ hk => ?_
  have h3 := PowerSeries.X_pow_dvd_iff.1 h2 k (by omega)
  rwa [map_sub, sub_eq_zero] at h3

theorem psi_rd (n : ℕ) {φ g : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (hg : constantCoeff g = 0) :
    psi n φ (rd n g) = rd n (g.subst φ) :=
  rd_subst_congr n hφ (cc_md n _) hg (rd_md n _)

theorem psi_mult (n : ℕ) {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (a b : NF ℂ n) :
    psi n φ (a * b) = psi n φ a * psi n φ b := by
  have h1 : a * b = rd n (pmul (md n a) (md n b)) := by
    rw [rd_pmul n _ _ (cc_md n b), rd_md, rd_md]
  rw [h1, psi_rd n hφ (cc_pmul _ _), (psi_mul hφ _ _).2.2,
    rd_pmul n _ _ (cc_subst hφ (cc_md n b))]
  rfl

theorem psi_inv (n : ℕ) {φ χ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (hχ : constantCoeff χ = 0)
    (h : (φ.subst χ : ℂ⟦X⟧) = PowerSeries.X) (a : NF ℂ n) : psi n χ (psi n φ a) = a := by
  have h1 : psi n φ a = rd n ((md n a).subst φ) := rfl
  rw [h1, psi_rd n hχ (cc_subst hφ (cc_md n a)), subst_comp_subst_apply (hs hφ) (hs hχ), h,
    X_subst, rd_md]

/-- `ψ_φ` as a linear map. -/
noncomputable def psiL (n : ℕ) {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) : NF ℂ n →ₗ[ℂ] NF ℂ n where
  toFun := psi n φ
  map_add' a b := by rw [psi, map_add, subst_add (hs hφ), map_add]; rfl
  map_smul' c a := by rw [psi, map_smul, subst_smul (hs hφ), map_smul]; rfl

/-- `ψ_φ` as an automorphism. -/
noncomputable def psiE (n : ℕ) {φ χ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (hχ : constantCoeff χ = 0)
    (h : (φ.subst χ : ℂ⟦X⟧) = PowerSeries.X) (h' : (χ.subst φ : ℂ⟦X⟧) = PowerSeries.X) :
    NF ℂ n ≃ₐ[ℂ] NF ℂ n :=
  { psiL n hφ with
    invFun := psi n χ
    left_inv := psi_inv n hφ hχ h
    right_inv := psi_inv n hχ hφ h'
    map_mul' := psi_mult n hφ
    map_smul' := (psiL n hφ).map_smul }

/-- Proof of Lemma 36 (`lem:orbits`): `ψ_φ` is an automorphism of `NF_n`, and `ψ_φ(g) = g ∘ φ` for
every representative `g`. -/
theorem psi_aut (n : ℕ) {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ ≠ 0) :
    ∃ ψ : NF ℂ n ≃ₐ[ℂ] NF ℂ n, (∀ a, ψ a = psi n φ a) ∧
      ∀ g : ℂ⟦X⟧, constantCoeff g = 0 → ψ (rd n g) = rd n (g.subst φ) := by
  obtain ⟨χ, hχ, h2, h3⟩ := exists_compInv hφ h1
  exact ⟨psiE n hφ hχ h3 h2, fun a => rfl, fun g hg => psi_rd n hφ hg⟩

theorem aut_leftPow_le {n : ℕ} (ψ : NF ℂ n ≃ₐ[ℂ] NF ℂ n) {N : ℕ} (hN : 1 ≤ N) {a : NF ℂ n}
    (ha : a ∈ leftPow ℂ (NF ℂ n) N) : ψ a ∈ leftPow ℂ (NF ℂ n) N := by
  let ψL : NF ℂ n →ₗ[ℂ] NF ℂ n :=
    { toFun := ψ, map_add' := map_add ψ, map_smul' := map_smul ψ }
  have h : ∀ M, 1 ≤ M → leftPow ℂ (NF ℂ n) M ≤ (leftPow ℂ (NF ℂ n) M).comap ψL := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => exact fun _ _ => Submodule.mem_top
    | succ k hk ih =>
      rw [ZinbielGradings.leftPow_succ hk]
      refine Submodule.map₂_le.2 fun x _ y hy => ?_
      change ψ (x * y) ∈ Submodule.map₂ (LinearMap.mul ℂ (NF ℂ n)) ⊤ (leftPow ℂ (NF ℂ n) k)
      rw [map_mul]
      exact Submodule.apply_mem_map₂ _ Submodule.mem_top (ih hy)
  exact h N hN ha

/-- Proof of Lemma 36 (`lem:orbits`): automorphisms preserve the ideals `NF_n^N`, hence the
sets `O_N`. -/
theorem aut_leftPow {n : ℕ} (ψ : NF ℂ n ≃ₐ[ℂ] NF ℂ n) {N : ℕ} (hN : 1 ≤ N) (a : NF ℂ n) :
    (ψ a ∈ leftPow ℂ (NF ℂ n) N ↔ a ∈ leftPow ℂ (NF ℂ n) N) ∧ (ψ a ∈ O n N ↔ a ∈ O n N) := by
  have h : ∀ M, 1 ≤ M → (ψ a ∈ leftPow ℂ (NF ℂ n) M ↔ a ∈ leftPow ℂ (NF ℂ n) M) := fun M hM =>
    ⟨fun h => by
      have h1 := aut_leftPow_le ψ.symm hM h
      rwa [AlgEquiv.symm_apply_apply] at h1, aut_leftPow_le ψ hM⟩
  exact ⟨h N hN, and_congr (h N hN) (not_congr (h (N + 1) (by omega)))⟩

theorem rd_mem_O_iff {n N : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n) (g : ℂ⟦X⟧) : rd n g ∈ O n N ↔
    (∀ k, 1 ≤ k → k < N → PowerSeries.coeff k g = 0) ∧ PowerSeries.coeff N g ≠ 0 := by
  have hf : ∀ k : ℕ, (k.factorial : ℂ) ≠ 0 := fun k => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  change (rd n g ∈ leftPow ℂ (NF ℂ n) N ∧ rd n g ∉ leftPow ℂ (NF ℂ n) (N + 1)) ↔ _
  rw [Chain.leftPow_eq_tail cNF_one hN, Chain.leftPow_eq_tail cNF_one (by omega),
    Chain.mem_tail_iff, Chain.mem_tail_iff]
  have h1 : ∀ M, (∀ k : Idx n, (k : ℕ) < M → (Chain.basis ℂ cNF n).repr (rd n g) k = 0) ↔
      ∀ k, 1 ≤ k → k ≤ n → k < M → PowerSeries.coeff k g = 0 := fun M => by
    constructor
    · intro h k hk hkn hkM
      have h2 := h ⟨k, hk, by exact_mod_cast hkn⟩ hkM
      rw [repr_rd] at h2
      exact (mul_eq_zero.1 h2).resolve_left (hf k)
    · intro h k hk
      rw [repr_rd, h k k.property.1 (Finset.mem_Icc.1 (idx_mem k)).2 hk, mul_zero]
  rw [h1, h1]
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨fun k hk hkN => h2 k hk (by omega) hkN, fun h4 => h3 fun k hk hkn hkN => ?_⟩
    rcases Nat.lt_or_ge k N with h5 | h5
    · exact h2 k hk hkn h5
    · rwa [show k = N by omega]
  · rintro ⟨h2, h3⟩
    exact ⟨fun k hk _ hkN => h2 k hk hkN, fun h4 => h3 (h4 N hN hNn (Nat.lt_succ_self N))⟩

theorem coeff_X_mul (N : ℕ) (r : ℂ⟦X⟧) :
    (∀ k, k < N → PowerSeries.coeff k (PowerSeries.X ^ N * r) = 0) ∧
      PowerSeries.coeff N (PowerSeries.X ^ N * r) = constantCoeff r := by
  refine ⟨fun k hk => PowerSeries.X_pow_dvd_iff.1 (dvd_mul_right _ _) k hk, ?_⟩
  have h := PowerSeries.coeff_X_pow_mul r N 0
  rwa [zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h

theorem rd_mem_O {n N : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n) {r : ℂ⟦X⟧} (hr : constantCoeff r ≠ 0) :
    rd n (PowerSeries.X ^ N * r) ∈ O n N :=
  (rd_mem_O_iff hN hNn _).2 ⟨fun k _ hk => (coeff_X_mul N r).1 k hk, by rwa [(coeff_X_mul N r).2]⟩

theorem rd_eq_zero {n N : ℕ} (hNn : n < N) (r : ℂ⟦X⟧) : rd n (PowerSeries.X ^ N * r) = 0 := by
  rw [← map_zero (rd n), rd_eq_iff]
  intro k _ hk
  rw [(coeff_X_mul N r).1 k (by omega), map_zero]

theorem O_form {n N : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n) {v : NF ℂ n} (hv : v ∈ O n N) :
    ∃ r : ℂ⟦X⟧, constantCoeff r ≠ 0 ∧ v = rd n (PowerSeries.X ^ N * r) := by
  rw [← rd_md n v, rd_mem_O_iff hN hNn] at hv
  have h1 : (PowerSeries.X : ℂ⟦X⟧) ^ N ∣ md n v := PowerSeries.X_pow_dvd_iff.2 fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, cc_md]
    · exact hv.1 k h0 hk
  obtain ⟨r, hr⟩ := h1
  refine ⟨r, ?_, by rw [← hr, rd_md]⟩
  have h2 := hv.2
  rwa [hr, (coeff_X_mul N r).2] at h2

/-- Proof of Lemma 36 (`lem:orbits`): `v ∈ O_N` iff `v = c t^N (1 + h)` with `c ≠ 0` and
`h ∈ tℂ⟦t⟧`. -/
theorem mem_O_iff {n N : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n) (v : NF ℂ n) : v ∈ O n N ↔
    ∃ (c : ℂ) (h : ℂ⟦X⟧), c ≠ 0 ∧ constantCoeff h = 0 ∧ v = rd n (c • (X ^ N * (1 + h))) := by
  constructor
  · intro hv
    obtain ⟨r, hr, rfl⟩ := O_form hN hNn hv
    refine ⟨constantCoeff r, (constantCoeff r)⁻¹ • r - 1, hr, ?_, ?_⟩
    · rw [map_sub, map_one, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C,
        inv_mul_cancel₀ hr, sub_self]
    · rw [add_sub_cancel, mul_smul_comm, smul_smul, mul_inv_cancel₀ hr, one_smul]
  · rintro ⟨c, h, hc, hh, rfl⟩
    rw [← mul_smul_comm]
    refine rd_mem_O hN hNn ?_
    rw [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C, map_add, map_one, hh,
      add_zero, mul_one]
    exact hc

/-- Proof of Lemma 36 (`lem:orbits`): the power series `φ = t (N! c (1+h))^{1/N}` with
`φ'(0) ≠ 0`. -/
theorem exists_root {N : ℕ} (hN : 1 ≤ N) {c : ℂ} (hc : c ≠ 0) {h : ℂ⟦X⟧}
    (hh : constantCoeff h = 0) :
    ∃ φ u : ℂ⟦X⟧, φ = X * u ∧ u ^ N = ((N.factorial : ℂ) * c) • (1 + h) ∧ constantCoeff φ = 0 ∧
      PowerSeries.coeff 1 φ ≠ 0 := by
  let b : ℂ⟦X⟧ := PowerSeries.binomialSeries ℂ ((N : ℚ)⁻¹)
  have hN0 : N ≠ 0 := by omega
  have hb : b ^ N = 1 + PowerSeries.X := by
    have h1 : ∀ k : ℕ, b ^ k = PowerSeries.binomialSeries ℂ ((k : ℚ) * (N : ℚ)⁻¹) := fun k => by
      induction k with
      | zero => rw [pow_zero, Nat.cast_zero, zero_mul, binomialSeries_zero]
      | succ k ih =>
        rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, binomialSeries_add]
    have h2 := binomialSeries_nat (R := ℚ) (A := ℂ) 1
    rw [Nat.cast_one, pow_one] at h2
    rw [h1, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN0), h2]
  have hf : (N.factorial : ℂ) * c ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)) hc
  obtain ⟨s, hs'⟩ := IsAlgClosed.exists_pow_nat_eq ((N.factorial : ℂ) * c) (n := N) (by omega)
  have hu : (s • (b.subst h : ℂ⟦X⟧)) ^ N = ((N.factorial : ℂ) * c) • (1 + h) := by
    have h3 : ((1 + PowerSeries.X : ℂ⟦X⟧).subst h : ℂ⟦X⟧) = 1 + h := by
      rw [subst_add (hs hh), subst_X (hs hh), ← coe_substAlgHom (hs hh), map_one]
    rw [smul_pow, hs', ← subst_pow (hs hh), hb, h3]
  refine ⟨_, _, rfl, hu, ?_, ?_⟩
  · rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]
  · intro h0
    have h4 := PowerSeries.coeff_succ_X_mul 0 (s • (b.subst h : ℂ⟦X⟧))
    rw [zero_add, h0, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h4
    have h5 := congrArg constantCoeff hu
    rw [map_pow, ← h4, zero_pow (by omega), PowerSeries.smul_eq_C_mul, map_mul,
      PowerSeries.constantCoeff_C, map_add, map_one, hh, add_zero, mul_one] at h5
    exact hf h5.symm

/-- Proof of Lemma 36 (`lem:orbits`): `ψ_φ(t^N/N!) = v` for `v = c t^N (1 + h)` and
`φ = t (N! c (1+h))^{1/N}`. -/
theorem psi_e {n N : ℕ} (hN : 1 ≤ N) {c : ℂ} {h u : ℂ⟦X⟧}
    (hu : u ^ N = ((N.factorial : ℂ) * c) • (1 + h)) :
    psi n (X * u) (e N) = rd n (c • (X ^ N * (1 + h))) := by
  have hφ : constantCoeff (PowerSeries.X * u : ℂ⟦X⟧) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have hN0 : constantCoeff ((N.factorial : ℂ)⁻¹ • (PowerSeries.X : ℂ⟦X⟧) ^ N) = 0 := by
    rw [PowerSeries.smul_eq_C_mul, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega), mul_zero]
  rw [← rd_mon n hN, psi_rd n hφ hN0, subst_smul (hs hφ), subst_pow (hs hφ), subst_X (hs hφ),
    mul_pow, hu, mul_smul_comm, smul_smul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)), one_mul]

theorem e_mem_O {n N : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n) : (e N : NF ℂ n) ∈ O n N := by
  rw [Der.O_eq n hN]
  have h0 : (e N : NF ℂ n) ≠ 0 := Chain.e_ne_zero hN (by exact_mod_cast hNn)
  have h1 : (e N : NF ℂ n) ∈ {a : NF ℂ n | a ≠ 0 ∧ ord a = N} := by
    rw [← Der.O_eq n hN]
    constructor
    · rw [Chain.leftPow_eq_tail cNF_one hN]
      exact Chain.e_mem_tail le_rfl
    · rw [Chain.leftPow_eq_tail cNF_one (by omega), Chain.mem_tail_iff]
      intro h
      have h2 := h ⟨N, hN, by exact_mod_cast hNn⟩ (Nat.lt_succ_self N)
      rw [repr_e, ite_eq_left rfl] at h2
      exact one_ne_zero h2
  exact h1

/-- A non-zero element belongs to `O_N` with `N = ord(a)`, `1 ≤ N ≤ n`. -/
theorem mem_O_ord {n : ℕ} {a : NF ℂ n} (ha : a ≠ 0) :
    1 ≤ ord a ∧ ord a ≤ n ∧ a ∈ O n (ord a) := by
  have h : {i : ℕ | ∃ h : 1 ≤ i ∧ (i : ℕ∞) ≤ n,
      (Chain.basis ℂ cNF n).repr a ⟨i, h⟩ ≠ 0}.Nonempty := by
    by_contra hc
    refine ha ((Chain.basis ℂ cNF n).repr.map_eq_zero_iff.1 (Finsupp.ext fun i => ?_))
    by_contra hi
    exact hc ⟨i, i.property, hi⟩
  obtain ⟨h1, -⟩ := Nat.sInf_mem h
  have h2 : 1 ≤ ord a := h1.1
  have h3 : ((ord a : ℕ) : ℕ∞) ≤ n := h1.2
  refine ⟨h2, by exact_mod_cast h3, ?_⟩
  rw [Der.O_eq n h2]
  exact ⟨ha, rfl⟩

/-- Proof of Lemma 36 (`lem:orbits`): every element of `O_N` lies in the orbit of `e_N`. -/
theorem exists_aut {n N : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n) {v : NF ℂ n} (hv : v ∈ O n N) :
    ∃ ψ : NF ℂ n ≃ₐ[ℂ] NF ℂ n, ψ (e N) = v := by
  obtain ⟨c, h, hc, hh, rfl⟩ := (mem_O_iff hN hNn v).1 hv
  obtain ⟨φ, u, rfl, hu, h0, h1⟩ := exists_root hN hc hh
  obtain ⟨ψ, hψ, -⟩ := psi_aut n h0 h1
  exact ⟨ψ, by rw [hψ, psi_e hN hu]⟩

theorem orbit_eq {n N : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n) {a : NF ℂ n} (ha : a ∈ O n N) :
    {b | ∃ ψ : NF ℂ n ≃ₐ[ℂ] NF ℂ n, ψ a = b} = O n N := by
  ext b
  constructor
  · rintro ⟨ψ, rfl⟩
    exact (aut_leftPow ψ hN a).2.2 ha
  · intro hb
    obtain ⟨ψ₁, h1⟩ := exists_aut hN hNn ha
    obtain ⟨ψ₂, h2⟩ := exists_aut hN hNn hb
    refine ⟨ψ₁.symm.trans ψ₂, ?_⟩
    rw [AlgEquiv.trans_apply, ← h1, AlgEquiv.symm_apply_apply, h2]

theorem ne_zero_of_mem_O {n N : ℕ} {a : NF ℂ n} (ha : a ∈ O n N) : a ≠ 0 := by
  rintro rfl
  exact ha.2 (Submodule.zero_mem _)

/-- Lemma 36 (`lem:orbits`): for `1 ≤ n < ∞` the sets `O_1, …, O_n` are the orbits of the
automorphism group of `NF_n` on `NF_n ∖ {0}`. -/
theorem orbits (n : ℕ) :
    {S : Set (NF ℂ n) | ∃ a, a ≠ 0 ∧ S = {b | ∃ ψ : NF ℂ n ≃ₐ[ℂ] NF ℂ n, ψ a = b}} =
      {S | ∃ N, 1 ≤ N ∧ N ≤ n ∧ S = O n N} := by
  ext S
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨h1, h2, h3⟩ := mem_O_ord ha
    exact ⟨ord a, h1, h2, orbit_eq h1 h2 h3⟩
  · rintro ⟨N, h1, h2, rfl⟩
    exact ⟨e N, Chain.e_ne_zero h1 (by exact_mod_cast h2), (orbit_eq h1 h2 (e_mem_O h1 h2)).symm⟩

/-- Lemma 36 (`lem:orbits`): the sets `O_1, …, O_n` are non-empty, pairwise disjoint, and their
union is `NF_n ∖ {0}`. -/
theorem orbits_partition (n : ℕ) :
    (∀ N, 1 ≤ N → N ≤ n → (e N : NF ℂ n) ∈ O n N) ∧
      (∀ N N', 1 ≤ N → 1 ≤ N' → N ≠ N' → Disjoint (O n N) (O n N')) ∧
      ⋃ N ∈ Set.Icc 1 n, O n N = {a : NF ℂ n | a ≠ 0} := by
  refine ⟨fun N h1 h2 => e_mem_O h1 h2, fun N N' h1 h2 h => ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro a ha hb
    rw [Der.O_eq n h1] at ha
    rw [Der.O_eq n h2] at hb
    exact h (ha.2.symm.trans hb.2)
  · ext a
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨N, -, ha⟩
      exact ne_zero_of_mem_O ha
    · intro ha
      obtain ⟨h1, h2, h3⟩ := mem_O_ord ha
      exact ⟨ord a, ⟨h1, h2⟩, h3⟩

end Im

end ZinbielGradedIdentities
