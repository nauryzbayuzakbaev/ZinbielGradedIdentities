/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.MultihomImages
import ZinbielGradedIdentities.RelFreeRankOne

/-!
# Images of polynomials in the infinite-dimensional case (Proposition 41 (`prop:imagesinf`))

* `Inf.Hat`: the completion of `NF_∞`, the space of the formal series `∑_{k ≥ 1} α_k e_k`;
  `Inf.hat_model`: the isomorphism with `t ℂ⟦t⟧`;
* `Inf.orbits`, `Inf.thmA`, `Inf.thmB`, `Inf.thmC`, `Inf.mhA`, …: Proposition 41, (A);
* `Inf.B_span`, `Inf.B_dense`, `Inf.B_equal`: Proposition 41, (B);
* `Inf.nonneg_image`, `Inf.comm_image`: the examples after Proposition 41.
-/

open Module Finset

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

namespace Inf

open Chain (e)
open Der (cl cf mdeg)
open Cyc (Lab PL T P poly)
open Codim (canon)
open RF (co)
open ZinbielGradings (cNF leftPow)
open _root_.ZinbielGradedIdentities.Small (X)
open Im (Nf hc mind circ cpow One lin pmul)

/-! ### The completion -/

/-- The sequences `(α_k)_{k ≥ 1}` (with the convention `α_0 = 0`). -/
def hatS : Submodule ℂ (ℕ → ℂ) := LinearMap.ker (LinearMap.proj 0)

/-- Section 4.3: the completion of `NF_∞`, the space of the formal series `∑_{k ≥ 1} α_k e_k`. -/
def Hat : Type := hatS

noncomputable instance : AddCommGroup Hat := inferInstanceAs (AddCommGroup hatS)

noncomputable instance : Module ℂ Hat := inferInstanceAs (Module ℂ hatS)

/-- The coefficient `α_k` of the series `∑ α_k e_k`. -/
def cH (k : ℕ) : Hat →ₗ[ℂ] ℂ := (LinearMap.proj k).comp hatS.subtype

theorem cH_zero (a : Hat) : cH 0 a = 0 := a.2

theorem hat_ext {a b : Hat} (h : ∀ k, cH k a = cH k b) : a = b := Subtype.ext (funext h)

/-- The series with the coefficients `α_k`, `k ≥ 1`. -/
noncomputable def ser (α : ℕ → ℂ) : Hat :=
  ⟨fun k => if k = 0 then 0 else α k, by
    change (if (0 : ℕ) = 0 then (0 : ℂ) else α 0) = 0
    exact ite_eq_left rfl⟩

theorem cH_ser (α : ℕ → ℂ) (k : ℕ) : cH k (ser α) = if k = 0 then 0 else α k := rfl

/-- Section 4.3: the product of formal series: the coefficient of `e_N` in the product of
`∑ α_i e_i` and `∑ β_j e_j` is `∑_{i+j=N} binom(i+j-1, j) α_i β_j`. -/
noncomputable instance : Mul Hat :=
  ⟨fun a b => ser fun N => ∑ p ∈ antidiagonal N, ((N - 1).choose p.2 : ℂ) * (cH p.1 a * cH p.2 b)⟩

theorem cH_mul (N : ℕ) (a b : Hat) : cH N (a * b) =
    ∑ p ∈ antidiagonal N, ((N - 1).choose p.2 : ℂ) * (cH p.1 a * cH p.2 b) := by
  change (if N = 0 then (0 : ℂ) else _) = _
  split_ifs with h
  · subst h
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    have h1 : p.1 = 0 := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      omega
    rw [h1, cH_zero, zero_mul, mul_zero]
  · rfl

noncomputable instance : NonUnitalNonAssocRing Hat :=
  { (inferInstance : AddCommGroup Hat), (inferInstance : Mul Hat) with
    left_distrib := fun a b c => hat_ext fun N => by
      simp only [map_add, cH_mul, mul_add, Finset.sum_add_distrib]
    right_distrib := fun a b c => hat_ext fun N => by
      simp only [map_add, cH_mul, add_mul, mul_add, Finset.sum_add_distrib]
    zero_mul := fun a => hat_ext fun N => by
      simp only [map_zero, cH_mul, zero_mul, mul_zero, Finset.sum_const_zero]
    mul_zero := fun a => hat_ext fun N => by
      simp only [map_zero, cH_mul, mul_zero, Finset.sum_const_zero] }

noncomputable instance : IsScalarTower ℂ Hat Hat :=
  ⟨fun c a b => hat_ext fun N => by
    simp only [smul_eq_mul, map_smul, cH_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring⟩

noncomputable instance : SMulCommClass ℂ Hat Hat :=
  ⟨fun c a b => hat_ext fun N => by
    simp only [smul_eq_mul, map_smul, cH_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring⟩

/-- The basis vector `e_k` as a series (`e_0 = 0`). -/
noncomputable def eH (k : ℕ) : Hat := ser (Pi.single k 1)

/-- Section 4.3: the space of the series of order at least `N`. -/
noncomputable def Fil (N : ℕ) : Submodule ℂ Hat := ⨅ k ∈ Finset.range N, LinearMap.ker (cH k)

/-- Section 4.3: `O_N`, the set of the series of order `N`. -/
noncomputable def OH (N : ℕ) : Set Hat := {a | a ∈ Fil N ∧ a ∉ Fil (N + 1)}

/-- The order of a series. -/
noncomputable def ordH (a : Hat) : ℕ := sInf {k | cH k a ≠ 0}

/-- The map `NF_∞ → Hat`, `∑ α_k e_k ↦ ∑ α_k e_k`. -/
noncomputable def incl : NF ℂ ⊤ →ₗ[ℂ] Hat where
  toFun a := ser fun k => co ⊤ k a
  map_add' a b := hat_ext fun k => by
    simp only [map_add, cH_ser]
    split_ifs
    · exact (add_zero 0).symm
    · rfl
  map_smul' c a := hat_ext fun k => by
    simp only [map_smul, cH_ser, RingHom.id_apply]
    split_ifs
    · exact (smul_zero c).symm
    · rfl

/-- The topology on a space with a decreasing filtration `F_0 ⊇ F_1 ⊇ ⋯` in which the sets `u + F_M`
form a basis of the neighbourhoods of `u` (the `t`-adic topology for the filtration by the
order). -/
@[instance_reducible]
def adic {V : Type*} [AddCommGroup V] [Module ℂ V] (F : ℕ → Submodule ℂ V) (hF : Antitone F) :
    TopologicalSpace V where
  IsOpen U := ∀ u ∈ U, ∃ M, ∀ v, v - u ∈ F M → v ∈ U
  isOpen_univ := fun _ _ => ⟨0, fun _ _ => trivial⟩
  isOpen_inter := fun U W hU hW u hu => by
    obtain ⟨M, hM⟩ := hU u hu.1
    obtain ⟨K, hK⟩ := hW u hu.2
    exact ⟨max M K, fun v hv => ⟨hM v (hF (le_max_left _ _) hv), hK v (hF (le_max_right _ _) hv)⟩⟩
  isOpen_sUnion := fun s hs u ⟨U, hU, hu⟩ => by
    obtain ⟨M, hM⟩ := hs U hU u hu
    exact ⟨M, fun v hv => ⟨U, hU, hM v hv⟩⟩

theorem Fil_anti : Antitone Fil := fun M N h => by
  refine le_iInf₂ fun k hk => ?_
  exact iInf₂_le k (Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le h))

/-- The powers of `NF_∞` form a decreasing filtration. -/
theorem pow_anti : Antitone fun N => leftPow ℂ (NF ℂ ⊤) (N + 1) := fun M N h => by
  change leftPow ℂ (NF ℂ ⊤) (N + 1) ≤ leftPow ℂ (NF ℂ ⊤) (M + 1)
  rw [Chain.leftPow_eq_tail cNF_one (by omega), Chain.leftPow_eq_tail cNF_one (by omega)]
  exact RF.tail_mono (by omega)

theorem mem_Fil {N : ℕ} {a : Hat} : a ∈ Fil N ↔ ∀ k < N, cH k a = 0 := by
  simp only [Fil, Submodule.mem_iInf, Finset.mem_range, LinearMap.mem_ker]

theorem mem_OH {N : ℕ} {a : Hat} : a ∈ OH N ↔ (∀ k < N, cH k a = 0) ∧ cH N a ≠ 0 := by
  change (a ∈ Fil N ∧ a ∉ Fil (N + 1)) ↔ _
  rw [mem_Fil, mem_Fil]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h3 => h2 fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h4 | rfl
    · exact h1 k h4
    · exact h3
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h3 => h2 (h3 N (Nat.lt_succ_self N))⟩

theorem cH_eH (k j : ℕ) (hk : 1 ≤ k) : cH j (eH k) = if j = k then 1 else 0 := by
  rw [eH, cH_ser, Pi.single_apply]
  split_ifs <;> first | rfl | omega

theorem mul_Fil {N : ℕ} {a b : Hat} (h : a ∈ Fil N ∨ b ∈ Fil N) : a * b ∈ Fil N := by
  rw [mem_Fil]
  intro k hk
  rw [cH_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rcases h with h | h
  · rw [mem_Fil.1 h p.1 (by omega), zero_mul, mul_zero]
  · rw [mem_Fil.1 h p.2 (by omega), mul_zero, mul_zero]

theorem cH_trunc (a : Hat) (M j : ℕ) :
    cH j (∑ k ∈ Icc 1 M, cH k a • eH k) = if j ≤ M then cH j a else 0 := by
  rw [map_sum]
  have h : ∀ k ∈ Icc 1 M, cH j (cH k a • eH k) = if j = k then cH k a else 0 := fun k hk => by
    rw [map_smul, cH_eH k j (Finset.mem_Icc.1 hk).1, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  simp only [Finset.mem_Icc]
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · rw [cH_zero]
    split_ifs <;> rfl
  · exact ite_congr (propext ⟨fun h => h.2, fun h => ⟨h0, h⟩⟩) (fun _ => rfl) fun _ => rfl

theorem trunc_mem (a : Hat) (M : ℕ) : a - ∑ k ∈ Icc 1 M, cH k a • eH k ∈ Fil (M + 1) := by
  rw [mem_Fil]
  intro k hk
  rw [map_sub, cH_trunc, ite_eq_left (by omega), sub_self]

/-- The series `∑ α_k t^k/k!`. -/
noncomputable def toP : Hat →ₗ[ℂ] PowerSeries ℂ where
  toFun a := PowerSeries.mk fun k => ((k.factorial : ℂ)⁻¹) * cH k a
  map_add' a b := by
    ext k
    simp only [map_add, PowerSeries.coeff_mk, mul_add]
  map_smul' c a := by
    ext k
    simp only [map_smul, PowerSeries.coeff_mk, smul_eq_mul, RingHom.id_apply]
    ring

theorem coeff_toP (k : ℕ) (a : Hat) :
    PowerSeries.coeff k (toP a) = ((k.factorial : ℂ)⁻¹) * cH k a :=
  PowerSeries.coeff_mk k fun k => ((k.factorial : ℂ)⁻¹) * cH k a

theorem fact_ne (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)

theorem toP_inj : Function.Injective toP := fun a b h => hat_ext fun k => by
  have h1 := congrArg (PowerSeries.coeff k) h
  rw [coeff_toP, coeff_toP] at h1
  exact mul_left_cancel₀ (inv_ne_zero (fact_ne k)) h1

theorem cc_toP (a : Hat) : PowerSeries.constantCoeff (toP a) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_toP, cH_zero, mul_zero]

/-- The element of the completion which corresponds to a power series. -/
noncomputable def ofP (g : PowerSeries ℂ) : Hat :=
  ser fun k => (k.factorial : ℂ) * PowerSeries.coeff k g

theorem toP_ofP {g : PowerSeries ℂ} (hg : PowerSeries.constantCoeff g = 0) : toP (ofP g) = g := by
  ext k
  rw [coeff_toP, ofP, cH_ser]
  split_ifs with h
  · subst h
    rw [mul_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg]
  · rw [← mul_assoc, inv_mul_cancel₀ (fact_ne k), one_mul]

theorem ofP_toP (a : Hat) : ofP (toP a) = a := toP_inj (toP_ofP (cc_toP a))

theorem toP_eH {k : ℕ} (hk : 1 ≤ k) :
    toP (eH k) = ((k.factorial : ℂ)⁻¹) • (PowerSeries.X : PowerSeries ℂ) ^ k := by
  ext j
  rw [coeff_toP, cH_eH k j hk, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul]
  by_cases h : j = k
  · rw [h]
  · rw [ite_eq_right h, mul_zero, mul_zero]

theorem toP_mul (a b : Hat) : toP (a * b) = pmul (toP a) (toP b) := by
  ext N
  rw [coeff_toP, cH_mul, pmul, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [cH_zero]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map, Nat.add_sub_cancel]
  simp only [cH_zero, zero_mul, mul_zero, zero_add]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [PowerSeries.coeff_derivative, coeff_toP, coeff_toP]
  change _ * (((M.choose p.2 : ℕ) : ℂ) * (cH (p.1 + 1) a * cH p.2 b)) = _
  have h2 := Im.fact_choose (i := p.1 + 1) (j := p.2) (by omega)
  rw [show p.1 + 1 + p.2 - 1 = M by omega] at h2
  have h3 : ((M + 1).factorial : ℂ) = (M + 1) * (M.factorial : ℂ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have h4 : ((M : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero M
  have h5 := fact_ne M
  have h6 := fact_ne (p.1 + 1)
  have h7 := fact_ne p.2
  rw [h3]
  push_cast at h2 ⊢
  field_simp
  linear_combination (cH (p.1 + 1) a * cH p.2 b) * h2

/-- The projection of the completion onto `NF_n`. -/
noncomputable def pn (n : ℕ) : Hat →ₗ[ℂ] NF ℂ n := Im.rd n ∘ₗ toP

theorem pn_mul (n : ℕ) (a b : Hat) : pn n (a * b) = pn n a * pn n b := by
  change Im.rd n (toP (a * b)) = Im.rd n (toP a) * Im.rd n (toP b)
  rw [toP_mul, Im.rd_pmul n _ _ (cc_toP b)]

theorem pn_eq {n : ℕ} {a b : Hat} (h : pn n a = pn n b) {k : ℕ} (hk : k ≤ n) :
    cH k a = cH k b := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · rw [cH_zero, cH_zero]
  · have h1 := (Im.rd_eq_iff n _ _).1 h k h0 hk
    rw [coeff_toP, coeff_toP] at h1
    exact mul_left_cancel₀ (inv_ne_zero (fact_ne k)) h1

theorem pn_mem_O {n N : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n) (a : Hat) :
    pn n a ∈ Der.O n N ↔ a ∈ OH N := by
  change Im.rd n (toP a) ∈ _ ↔ _
  rw [Im.rd_mem_O_iff hN hNn, mem_OH]
  have h1 : ∀ k, PowerSeries.coeff k (toP a) = 0 ↔ cH k a = 0 := fun k => by
    rw [coeff_toP, mul_eq_zero, or_iff_right (inv_ne_zero (fact_ne k))]
  rw [Ne, h1]
  refine and_congr_left fun _ => ⟨fun h k hk => ?_, fun h k _ hk => (h1 k).2 (h k hk)⟩
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · exact cH_zero a
  · exact (h1 k).1 (h k h0 hk)

theorem pn_surj (n : ℕ) (b : NF ℂ n) : pn n (ofP (Im.md n b)) = b := by
  change Im.rd n (toP _) = b
  rw [toP_ofP (Im.cc_md n b), Im.rd_md]

/-- Section 4.3: the product extends the product of `NF_∞`, it is compatible with the filtration by
the order, and it is the only bilinear product with these properties. -/
theorem hat_product :
    (∀ i j, 1 ≤ i → 1 ≤ j → eH i * eH j = ((i + j - 1).choose j : ℂ) • eH (i + j)) ∧
      (∀ N a b, a ∈ Fil N ∨ b ∈ Fil N → a * b ∈ Fil N) ∧
        (∀ (a : Hat) (M : ℕ), a - ∑ k ∈ Icc 1 M, cH k a • eH k ∈ Fil (M + 1)) ∧
          ∀ B : Hat →ₗ[ℂ] Hat →ₗ[ℂ] Hat, (∀ i j, 1 ≤ i → 1 ≤ j → B (eH i) (eH j) = eH i * eH j) →
            (∀ N, ∃ M, ∀ a b, a ∈ Fil M ∨ b ∈ Fil M → B a b ∈ Fil N) → ∀ a b, B a b = a * b := by
  have h1 : ∀ i j, 1 ≤ i → 1 ≤ j →
      eH i * eH j = ((i + j - 1).choose j : ℂ) • eH (i + j) := fun i j hi hj => by
    refine hat_ext fun N => ?_
    rw [cH_mul, map_smul, cH_eH _ N (by omega)]
    by_cases h : N = i + j
    · subst h
      rw [Finset.sum_eq_single (i, j)]
      · simp only [cH_eH i i hi, cH_eH j j hj, ite_true, mul_one, smul_eq_mul]
      · rintro ⟨p, q⟩ hp hne
        have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        have h2 : p ≠ i := fun h2 => hne (Prod.ext h2 (by simp only at h1 ⊢; omega))
        rw [cH_eH i p hi, ite_eq_right h2, zero_mul, mul_zero]
      · exact fun h => absurd
          (Finset.HasAntidiagonal.mem_antidiagonal.2 (rfl : (i, j).1 + (i, j).2 = i + j)) h
    · rw [ite_eq_right h, smul_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rw [cH_eH i _ hi, cH_eH j _ hj]
      by_cases h2 : p.1 = i
      · rw [ite_eq_right (by omega : p.2 ≠ j), mul_zero, mul_zero]
      · rw [ite_eq_right h2, zero_mul, mul_zero]
  refine ⟨h1, fun N a b h => mul_Fil h, trunc_mem, fun B hB hc a b => hat_ext fun N => ?_⟩
  obtain ⟨M, hM⟩ := hc (N + 1)
  let K := max M (N + 1)
  let t : Hat → Hat := fun a => ∑ k ∈ Icc 1 K, cH k a • eH k
  have ht : ∀ a, a - t a ∈ Fil (K + 1) := fun a => trunc_mem a K
  have hM' : ∀ a, a - t a ∈ Fil M := fun a =>
    Fil_anti ((le_max_left M (N + 1)).trans (Nat.le_succ _)) (ht a)
  have hN' : ∀ a, a - t a ∈ Fil (N + 1) := fun a =>
    Fil_anti ((le_max_right M (N + 1)).trans (Nat.le_succ _)) (ht a)
  have h2 : B (t a) (t b) = t a * t b := by
    simp only [t, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    refine Finset.sum_congr rfl fun i hi => congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
    rw [hB _ _ (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hi).1]
  have h3 : B a b - a * b = B (a - t a) b + B (t a) (b - t b) - ((a - t a) * b +
      t a * (b - t b)) := by
    simp only [map_sub, LinearMap.sub_apply, sub_mul, mul_sub, h2]
    abel
  have h4 : B a b - a * b ∈ Fil (N + 1) := by
    rw [h3]
    exact Submodule.sub_mem _
      (Submodule.add_mem _ (hM _ _ (Or.inl (hM' a))) (hM _ _ (Or.inr (hM' b))))
      (Submodule.add_mem _ (mul_Fil (Or.inl (hN' a))) (mul_Fil (Or.inr (hN' b))))
  have h5 := mem_Fil.1 h4 N (Nat.lt_succ_self N)
  rwa [map_sub, sub_eq_zero] at h5

theorem cH_incl (k : ℕ) (a : NF ℂ ⊤) : cH k (incl a) = co ⊤ k a := by
  change (if k = 0 then (0 : ℂ) else co ⊤ k a) = _
  split_ifs with h
  · rw [h, Im.co_zero, LinearMap.zero_apply]
  · rfl

theorem co_top_e {k : ℕ} (hk : 1 ≤ k) (j : ℕ) : co ⊤ j (e k) = if j = k then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · rw [Im.co_zero, LinearMap.zero_apply, ite_eq_right (by omega)]
  · have h : co ⊤ j (e k) = (Chain.basis ℂ cNF ⊤).repr (e k) ⟨j, h0, le_top⟩ := by
      rw [co, dite_eq_left ⟨h0, le_top⟩]
      rfl
    have h1 := Chain.basis_repr_e (K := ℂ) (c := cNF) (⟨k, hk, le_top⟩ : Idx ⊤)
    change (Chain.basis ℂ cNF ⊤).repr (e k) = _ at h1
    rw [h, h1, Finsupp.single_apply]
    exact ite_congr (propext ⟨fun h => (congrArg Subtype.val h).symm, fun h => Subtype.ext h.symm⟩)
      (fun _ => rfl) fun _ => rfl

theorem incl_e {k : ℕ} (hk : 1 ≤ k) : incl (e k) = eH k := hat_ext fun j => by
  rw [cH_incl, co_top_e hk, cH_eH k j hk]

/-- Section 4.3: `NF_∞` is a subalgebra of its completion. -/
theorem incl_hom : Function.Injective incl ∧ (∀ a b, incl (a * b) = incl a * incl b) ∧
    ∀ k, 1 ≤ k → incl (e k) = eH k := by
  refine ⟨fun a b h => (Chain.basis ℂ cNF ⊤).repr.injective (Finsupp.ext fun i => ?_), ?_,
    fun k hk => incl_e hk⟩
  · have h1 := congrArg (cH (i : ℕ)) h
    rw [cH_incl, cH_incl, co, dite_eq_left i.property] at h1
    exact h1
  · have h : (LinearMap.mul ℂ (NF ℂ ⊤)).compr₂ incl =
        (LinearMap.mul ℂ Hat).compl₁₂ incl incl := by
      refine Chain.bilin_ext fun i j hi hj => ?_
      change incl (e i * e j) = incl (e i) * incl (e j)
      rw [NF.e_mul_e ℂ ⊤ hi hj, map_smul, incl_e hi, incl_e hj, incl_e (by omega),
        hat_product.1 i j hi hj]
    exact fun a b => LinearMap.congr_fun (LinearMap.congr_fun h a) b

/-- Section 4.3: the completion is a Zinbiel algebra. -/
theorem hat_zinbiel : ZinbielGradings.IsZinbiel Hat := by
  intro a b c
  refine hat_ext fun N => pn_eq (n := N) ?_ le_rfl
  rw [map_add, pn_mul, pn_mul, pn_mul, pn_mul, pn_mul, pn_mul]
  exact NF.isZinbiel ℂ N _ _ _

/-- Section 4.3: the completion is isomorphic to `t ℂ⟦t⟧` with the product `f·g = ∫_0^t f'g`,
`e_k ↦ t^k/k!`, and `Fil N` corresponds to the series of order at least `N`. -/
theorem hat_model : ∃ Φ : Hat →ₗ[ℂ] PowerSeries ℂ, Function.Injective Φ ∧
    (Set.range Φ = {g | PowerSeries.constantCoeff g = 0}) ∧
      (∀ k, 1 ≤ k → Φ (eH k) = ((k.factorial : ℂ)⁻¹) • (PowerSeries.X : PowerSeries ℂ) ^ k) ∧
        (∀ a b, Φ (a * b) = pmul (Φ a) (Φ b)) ∧
          ∀ N a, a ∈ Fil N ↔ (PowerSeries.X : PowerSeries ℂ) ^ N ∣ Φ a := by
  refine ⟨toP, toP_inj, ?_, fun k hk => toP_eH hk, toP_mul, fun N a => ?_⟩
  · ext g
    constructor
    · rintro ⟨a, rfl⟩
      exact cc_toP a
    · exact fun hg => ⟨ofP g, toP_ofP hg⟩
  · rw [mem_Fil, PowerSeries.X_pow_dvd_iff]
    refine forall₂_congr fun k _ => ?_
    rw [coeff_toP, mul_eq_zero, or_iff_right (inv_ne_zero (fact_ne k))]

/-- Section 4.3: the space of the series of order at least `N` is an ideal; it is the `N`-th power
of the algebra. -/
theorem Fil_ideal {N : ℕ} (hN : 1 ≤ N) : IsIdeal (Fil N) ∧ leftPow ℂ Hat N = Fil N := by
  refine ⟨fun x y hy => ⟨mul_Fil (Or.inr hy), mul_Fil (Or.inl hy)⟩, ?_⟩
  induction N, hN using Nat.le_induction with
  | base =>
    refine (eq_top_iff.2 fun a _ => mem_Fil.2 fun k hk => ?_).symm
    rw [show k = 0 by omega, cH_zero]
  | succ N hN ih =>
    rw [ZinbielGradings.leftPow_succ hN, ih]
    refine le_antisymm (Submodule.map₂_le.2 fun a _ b hb => mem_Fil.2 fun k hk => ?_) fun a ha => ?_
    · change cH k (a * b) = 0
      rw [cH_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rcases Nat.eq_zero_or_pos p.1 with h2 | h2
      · rw [h2, cH_zero, zero_mul, mul_zero]
      · rw [mem_Fil.1 hb p.2 (by omega), mul_zero, mul_zero]
    · have h1 : a = eH 1 * ser fun k => cH (k + 1) a := by
        refine hat_ext fun k => ?_
        rw [cH_mul]
        rcases Nat.lt_or_ge k 2 with h2 | h2
        · rw [mem_Fil.1 ha k (by omega), Finset.sum_eq_zero]
          intro p hp
          have h3 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          rw [cH_eH 1 _ le_rfl, cH_ser]
          by_cases h4 : p.1 = 1
          · rw [ite_eq_left (by omega : p.2 = 0), mul_zero, mul_zero]
          · rw [ite_eq_right h4, zero_mul, mul_zero]
        · rw [Finset.sum_eq_single (1, k - 1)]
          · rw [cH_eH 1 _ le_rfl, cH_ser, ite_eq_left rfl, ite_eq_right (by simp only; omega),
              Nat.choose_self, Nat.cast_one, one_mul, one_mul, Nat.sub_add_cancel (by omega)]
          · rintro ⟨p, q⟩ hp hne
            have h3 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
            have h4 : p ≠ 1 := fun h4 => hne (Prod.ext h4 (by simp only at h3 ⊢; omega))
            rw [cH_eH 1 p le_rfl, ite_eq_right h4, zero_mul, mul_zero]
          · exact fun h => absurd
              (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp only; omega)) h
      rw [h1]
      refine Submodule.apply_mem_map₂ (LinearMap.mul ℂ Hat) Submodule.mem_top
        (mem_Fil.2 fun k hk => ?_)
      rw [cH_ser]
      split_ifs
      · rfl
      · exact mem_Fil.1 ha (k + 1) (by omega)

/-- Section 4.3: `O_N = {a ≠ 0 : ord(a) = N}`. -/
theorem OH_eq (N : ℕ) : OH N = {a | a ≠ 0 ∧ ordH a = N} := by
  ext a
  rw [mem_OH, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h2 (by rw [h, map_zero]), le_antisymm (Nat.sInf_le h2) ?_⟩
    refine le_csInf ⟨N, h2⟩ fun k hk => ?_
    by_contra h3
    exact hk (h1 k (by omega))
  · rintro ⟨h1, rfl⟩
    have h2 : {k | cH k a ≠ 0}.Nonempty := by
      by_contra h3
      refine h1 (hat_ext fun k => ?_)
      rw [map_zero]
      by_contra h4
      exact h3 ⟨k, h4⟩
    refine ⟨fun k hk => ?_, Nat.sInf_mem h2⟩
    by_contra h3
    exact absurd (Nat.sInf_le h3) (not_le.2 hk)

/-! ### Proposition 41 (`prop:imagesinf`), (A): the orbits -/

theorem mem_OH_ord {a : Hat} (ha : a ≠ 0) : 1 ≤ ordH a ∧ a ∈ OH (ordH a) := by
  have h : a ∈ OH (ordH a) := by
    rw [OH_eq]
    exact ⟨ha, rfl⟩
  refine ⟨?_, h⟩
  by_contra h1
  have h2 := (mem_OH.1 h).2
  rw [show ordH a = 0 by omega, cH_zero] at h2
  exact h2 rfl

theorem ne_zero_of_OH {N : ℕ} {a : Hat} (h : a ∈ OH N) : a ≠ 0 := by
  rw [OH_eq] at h
  exact h.1

theorem OH_unique {N M : ℕ} {a : Hat} (h1 : a ∈ OH N) (h2 : a ∈ OH M) : N = M := by
  rw [OH_eq] at h1 h2
  exact h1.2.symm.trans h2.2

theorem eH_mem {N : ℕ} (hN : 1 ≤ N) : eH N ∈ OH N := by
  rw [mem_OH]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [cH_eH N k hN, ite_eq_right (by omega)]
  · rw [cH_eH N N hN, ite_eq_left rfl]
    exact one_ne_zero

/-- The substitution `g ↦ g ∘ φ`. -/
noncomputable def sb (φ : PowerSeries ℂ) (a : Hat) : Hat := ofP ((toP a).subst φ)

theorem toP_sb {φ : PowerSeries ℂ} (hφ : PowerSeries.constantCoeff φ = 0) (a : Hat) :
    toP (sb φ a) = (toP a).subst φ := toP_ofP (Im.cc_subst hφ (cc_toP a))

theorem sb_inv {φ χ : PowerSeries ℂ} (hφ : PowerSeries.constantCoeff φ = 0)
    (hχ : PowerSeries.constantCoeff χ = 0) (h : (φ.subst χ : PowerSeries ℂ) = PowerSeries.X)
    (a : Hat) : sb χ (sb φ a) = a := toP_inj (by
  rw [toP_sb hχ, toP_sb hφ, PowerSeries.subst_comp_subst_apply (Im.hs hφ) (Im.hs hχ), h,
    PowerSeries.X_subst])

theorem exists_sb {φ : PowerSeries ℂ} (hφ : PowerSeries.constantCoeff φ = 0)
    (h1 : PowerSeries.coeff 1 φ ≠ 0) :
    ∃ ψ : Hat ≃ₐ[ℂ] Hat, ∀ a, toP (ψ a) = (toP a).subst φ := by
  obtain ⟨χ, hχ, h2, h3⟩ := Im.exists_compInv hφ h1
  exact ⟨{ toFun := sb φ
           invFun := sb χ
           left_inv := sb_inv hφ hχ h3
           right_inv := sb_inv hχ hφ h2
           map_mul' := fun a b => toP_inj (by
             rw [toP_sb hφ, toP_mul, toP_mul, toP_sb hφ, toP_sb hφ, (Im.psi_mul hφ _ _).2.2])
           map_add' := fun a b => toP_inj (by
             rw [toP_sb hφ, map_add, map_add, toP_sb hφ, toP_sb hφ,
               PowerSeries.subst_add (Im.hs hφ)])
           map_smul' := fun c a => toP_inj (by
             rw [toP_sb hφ, map_smul, map_smul, toP_sb hφ, PowerSeries.subst_smul (Im.hs hφ)]) },
    fun a => toP_sb hφ a⟩

/-- Proof of Proposition 41 (`prop:imagesinf`), (A): for `φ ∈ t ℂ⟦t⟧` with `φ'(0) ≠ 0` the map
`g ↦ g ∘ φ` is an automorphism of the completion, and every series of order `N` is the image of
`e_N` under such an automorphism. -/
theorem subst_aut : ∃ Φ : Hat →ₗ[ℂ] PowerSeries ℂ, Function.Injective Φ ∧
    (∀ k, 1 ≤ k → Φ (eH k) = ((k.factorial : ℂ)⁻¹) • (PowerSeries.X : PowerSeries ℂ) ^ k) ∧
      (∀ φ : PowerSeries ℂ, PowerSeries.constantCoeff φ = 0 → PowerSeries.coeff 1 φ ≠ 0 →
        ∃ ψ : Hat ≃ₐ[ℂ] Hat, ∀ a, Φ (ψ a) = (Φ a).subst φ) ∧
        ∀ N, 1 ≤ N → ∀ v ∈ OH N, ∃ φ : PowerSeries ℂ, PowerSeries.constantCoeff φ = 0 ∧
          PowerSeries.coeff 1 φ ≠ 0 ∧ ∃ ψ : Hat ≃ₐ[ℂ] Hat, (∀ a, Φ (ψ a) = (Φ a).subst φ) ∧
            ψ (eH N) = v := by
  refine ⟨toP, toP_inj, fun k hk => toP_eH hk, fun φ h0 h1 => exists_sb h0 h1, fun N hN v hv => ?_⟩
  rw [mem_OH] at hv
  have h1 : (PowerSeries.X : PowerSeries ℂ) ^ N ∣ toP v :=
    PowerSeries.X_pow_dvd_iff.2 fun k hk => by
    rw [coeff_toP, hv.1 k hk, mul_zero]
  obtain ⟨r, hr⟩ := h1
  have hc : PowerSeries.constantCoeff r ≠ 0 := by
    rw [← (Im.coeff_X_mul N r).2, ← hr, coeff_toP]
    exact mul_ne_zero (inv_ne_zero (fact_ne N)) hv.2
  have hh : PowerSeries.constantCoeff ((PowerSeries.constantCoeff r)⁻¹ • r - 1) = 0 := by
    rw [map_sub, map_one, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C,
      inv_mul_cancel₀ hc, sub_self]
  obtain ⟨φ, u, rfl, hu, h2, h3⟩ := Im.exists_root hN hc hh
  obtain ⟨ψ, hψ⟩ := exists_sb h2 h3
  refine ⟨_, h2, h3, ψ, hψ, toP_inj ?_⟩
  rw [hψ, toP_eH hN, PowerSeries.subst_smul (Im.hs h2), PowerSeries.subst_pow (Im.hs h2),
    PowerSeries.subst_X (Im.hs h2), mul_pow, hu, hr, add_sub_cancel, smul_smul, mul_assoc,
    mul_inv_cancel₀ hc, mul_one, mul_smul_comm, smul_smul, inv_mul_cancel₀ (fact_ne N), one_smul]

theorem aut_Fil_le (ψ : Hat ≃ₐ[ℂ] Hat) {N : ℕ} (hN : 1 ≤ N) {a : Hat} (ha : a ∈ Fil N) :
    ψ a ∈ Fil N := by
  let ψL : Hat →ₗ[ℂ] Hat := { toFun := ψ, map_add' := map_add ψ, map_smul' := map_smul ψ }
  have h : ∀ M, 1 ≤ M → leftPow ℂ Hat M ≤ (leftPow ℂ Hat M).comap ψL := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => exact fun _ _ => Submodule.mem_top
    | succ k hk ih =>
      rw [ZinbielGradings.leftPow_succ hk]
      refine Submodule.map₂_le.2 fun x _ y hy => ?_
      change ψ (x * y) ∈ Submodule.map₂ (LinearMap.mul ℂ Hat) ⊤ (leftPow ℂ Hat k)
      rw [map_mul]
      exact Submodule.apply_mem_map₂ _ Submodule.mem_top (ih hy)
  rw [← (Fil_ideal hN).2] at ha ⊢
  exact h N hN ha

theorem aut_OH (ψ : Hat ≃ₐ[ℂ] Hat) {N : ℕ} (hN : 1 ≤ N) {a : Hat} (ha : a ∈ OH N) : ψ a ∈ OH N := by
  refine ⟨aut_Fil_le ψ hN ha.1, fun h => ha.2 ?_⟩
  have h1 := aut_Fil_le ψ.symm (by omega) h
  rwa [AlgEquiv.symm_apply_apply] at h1

theorem exists_aut {N : ℕ} (hN : 1 ≤ N) {v : Hat} (hv : v ∈ OH N) :
    ∃ ψ : Hat ≃ₐ[ℂ] Hat, ψ (eH N) = v := by
  obtain ⟨_, _, _, _, h⟩ := subst_aut
  obtain ⟨-, -, -, ψ, -, h1⟩ := h N hN v hv
  exact ⟨ψ, h1⟩

theorem orbit_eq {N : ℕ} (hN : 1 ≤ N) {a : Hat} (ha : a ∈ OH N) :
    {b | ∃ ψ : Hat ≃ₐ[ℂ] Hat, ψ a = b} = OH N := by
  ext b
  constructor
  · rintro ⟨ψ, rfl⟩
    exact aut_OH ψ hN ha
  · intro hb
    obtain ⟨ψ₁, h1⟩ := exists_aut hN ha
    obtain ⟨ψ₂, h2⟩ := exists_aut hN hb
    refine ⟨ψ₁.symm.trans ψ₂, ?_⟩
    rw [AlgEquiv.trans_apply, ← h1, AlgEquiv.symm_apply_apply, h2]

/-- Proposition 41 (`prop:imagesinf`), (A), Lemma 36 for the completion: the sets `O_1, O_2, …` are
the orbits of the automorphism group on the set of non-zero elements. -/
theorem orbits : {S : Set Hat | ∃ a, a ≠ 0 ∧ S = {b | ∃ ψ : Hat ≃ₐ[ℂ] Hat, ψ a = b}} =
    {S | ∃ N, 1 ≤ N ∧ S = OH N} := by
  ext S
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨h1, h2⟩ := mem_OH_ord ha
    exact ⟨ordH a, h1, orbit_eq h1 h2⟩
  · rintro ⟨N, h1, rfl⟩
    exact ⟨eH N, ne_zero_of_OH (eH_mem h1), (orbit_eq h1 (eH_mem h1)).symm⟩

/-! ### Proposition 41 (`prop:imagesinf`), (A): Theorem 37 -/

/-- The image of a polynomial on the completion. -/
def img (f : (Lab 1).F ℂ) : Set Hat :=
  {v | ∃ a : (Lab 1).Var → Hat, FreeZ.evalLin (PL 1) a f = v}

/-- The set `S(f)` for the completion. -/
def S (f : (Lab 1).F ℂ) : Set ℕ := {N | ∃ v ∈ img f, v ≠ 0 ∧ ordH v = N}

/-- The image of a polynomial on `NF_∞`. -/
def imgT (f : (Lab 1).F ℂ) : Set (NF ℂ ⊤) :=
  {v | ∃ a : (Lab 1).Var → NF ℂ ⊤, FreeZ.evalLin (PL 1) a f = v}

theorem map_eval {A B : Type*} [NonUnitalNonAssocRing A] [Module ℂ A] [NonUnitalNonAssocRing B]
    [Module ℂ B] (ψ : A →ₗ[ℂ] B) (hψ : ∀ a b, ψ (a * b) = ψ a * ψ b) (a : (Lab 1).Var → A)
    (f : (Lab 1).F ℂ) :
    ψ (FreeZ.evalLin (PL 1) a f) = FreeZ.evalLin (PL 1) (fun z => ψ (a z)) f := by
  have h1 : ∀ (b : A) (l : List A), ψ (rnorm b l) = rnorm (ψ b) (l.map ψ) := fun b l => by
    induction l generalizing b with
    | nil => rfl
    | cons c l ih => rw [List.map_cons, rnorm_cons, rnorm_cons, hψ, ih]
  have h : ψ ∘ₗ FreeZ.evalLin (PL 1) a = FreeZ.evalLin (PL 1) fun z => ψ (a z) :=
    (FreeZ.basis ℂ (PL 1)).ext fun w => by
      change ψ (FreeZ.evalLin (PL 1) a (FreeZ.basis ℂ (PL 1) (w.1, w.2))) =
        FreeZ.evalLin (PL 1) (fun z => ψ (a z)) (FreeZ.basis ℂ (PL 1) (w.1, w.2))
      rw [FreeZ.evalLin_basis, FreeZ.evalLin_basis, h1, List.map_map]
      rfl
  exact LinearMap.congr_fun h f

theorem map_cpow {A B : Type*} [NonUnitalNonAssocRing A] [Module ℂ A] [NonUnitalNonAssocRing B]
    [Module ℂ B] (ψ : A →ₗ[ℂ] B) (hψ : ∀ a b, ψ (a * b) = ψ a * ψ b) (a : A) (k : ℕ) :
    ψ (cpow a (k + 1)) = cpow (ψ a) (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ψ (a * cpow a (k + 1) + cpow a (k + 1) * a) =
      ψ a * cpow (ψ a) (k + 1) + cpow (ψ a) (k + 1) * ψ a
    rw [map_add, hψ, hψ, ih]

/-- An automorphism as a linear map. -/
def lm (ψ : Hat ≃ₐ[ℂ] Hat) : Hat →ₗ[ℂ] Hat where
  toFun := ψ
  map_add' := map_add ψ
  map_smul' := map_smul ψ

theorem pn_eval (n : ℕ) (a : (Lab 1).Var → Hat) (f : (Lab 1).F ℂ) :
    pn n (FreeZ.evalLin (PL 1) a f) = FreeZ.evalLin (PL 1) (fun z => pn n (a z)) f :=
  map_eval (pn n) (pn_mul n) a f

theorem incl_eval (a : (Lab 1).Var → NF ℂ ⊤) (f : (Lab 1).F ℂ) :
    incl (FreeZ.evalLin (PL 1) a f) = FreeZ.evalLin (PL 1) (fun z => incl (a z)) f :=
  map_eval incl incl_hom.2.1 a f

theorem exists_lift {n : ℕ} (b : (Lab 1).Var → NF ℂ n) :
    ∃ a : (Lab 1).Var → Hat, ∀ f : (Lab 1).F ℂ, pn n (FreeZ.evalLin (PL 1) a f) =
      FreeZ.evalLin (PL 1) b f :=
  ⟨fun z => ofP (Im.md n (b z)), fun f => by
    have h : (fun z => pn n (ofP (Im.md n (b z)))) = b := funext fun z => pn_surj n (b z)
    exact (pn_eval n (fun z => ofP (Im.md n (b z))) f).trans (by rw [h])⟩

theorem notMem_mono {f : (Lab 1).F ℂ} {N M : ℕ} (h : N ≤ M) (hN : f ∉ T N 1) : f ∉ T M 1 := by
  intro hM
  refine hN ((Cyc.mem_T_one_iff _ _).2 fun b => ?_)
  obtain ⟨a, ha⟩ := exists_lift b
  have h1 : pn M (FreeZ.evalLin (PL 1) a f) = pn M 0 := by
    rw [pn_eval, (Cyc.mem_T_one_iff _ _).1 hM, map_zero]
  rw [← ha, ← map_zero (pn N)]
  refine (Im.rd_eq_iff N _ _).2 fun k _ hk => ?_
  rw [coeff_toP, coeff_toP, pn_eq h1 (hk.trans h)]

/-- Proof of Proposition 41 (`prop:imagesinf`), (A): a non-zero polynomial is not an identity of
`NF_∞`, hence not of the completion; if it is multilinear, then `N(f) < ∞`. -/
theorem not_identity {f : (Lab 1).F ℂ} (h0 : f ≠ 0) :
    (∃ a : (Lab 1).Var → NF ℂ ⊤, FreeZ.evalLin (PL 1) a f ≠ 0) ∧
      (∃ a : (Lab 1).Var → Hat, FreeZ.evalLin (PL 1) a f ≠ 0) ∧ ∃ N : ℕ, 1 ≤ N ∧ f ∉ T N 1 := by
  have h1 : ∃ a : (Lab 1).Var → NF ℂ ⊤, FreeZ.evalLin (PL 1) a f ≠ 0 := by
    by_contra h
    refine h0 ?_
    have h2 : f ∈ T ⊤ 1 := (Cyc.mem_T_one_iff _ _).2 fun a => by
      by_contra h3
      exact h ⟨a, h3⟩
    rw [RF.inf_no_identities] at h2
    exact (Submodule.mem_bot ℂ).1 h2
  obtain ⟨a, ha⟩ := h1
  have h2 : FreeZ.evalLin (PL 1) (fun z => incl (a z)) f ≠ 0 := by
    rw [← incl_eval]
    exact fun h => ha (incl_hom.1 (h.trans (map_zero incl).symm))
  refine ⟨⟨a, ha⟩, ⟨_, h2⟩, ?_⟩
  obtain ⟨h3, h4⟩ := mem_OH_ord h2
  refine ⟨_, h3, fun h5 => ?_⟩
  have h6 := (pn_mem_O h3 le_rfl _).2 h4
  rw [pn_eval, (Cyc.mem_T_one_iff _ _).1 h5] at h6
  exact Im.ne_zero_of_mem_O h6 rfl

theorem mem_S {f : (Lab 1).F ℂ} {N : ℕ} :
    N ∈ S f ↔ 1 ≤ N ∧ ∃ a : (Lab 1).Var → Hat, FreeZ.evalLin (PL 1) a f ∈ OH N := by
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, h0, rfl⟩
    obtain ⟨h1, h2⟩ := mem_OH_ord h0
    exact ⟨h1, a, h2⟩
  · rintro ⟨-, a, ha⟩
    rw [OH_eq] at ha
    exact ⟨_, ⟨a, rfl⟩, ha.1, ha.2⟩

theorem S_iff {f : (Lab 1).F ℂ} {N n : ℕ} (h : N ≤ n) : N ∈ S f ↔ N ∈ Im.S n f := by
  rw [mem_S]
  constructor
  · rintro ⟨hN, a, ha⟩
    rw [← pn_mem_O hN h, pn_eval] at ha
    exact Im.mem_S_of_O hN ⟨_, rfl⟩ ha
  · intro hS
    obtain ⟨hN, -, b, hb⟩ := Im.S_exists hS
    obtain ⟨a, ha⟩ := exists_lift b
    refine ⟨hN, a, ?_⟩
    rwa [← pn_mem_O hN h, ha]

theorem mem_un {S : Set ℕ} {v : Hat} :
    v ∈ ({0} ∪ ⋃ N ∈ S, OH N : Set Hat) ↔ v = 0 ∨ ∃ N ∈ S, v ∈ OH N := by
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]

theorem zero_mem_img (f : (Lab 1).F ℂ) : (0 : Hat) ∈ img f := by
  refine ⟨fun _ => 0, ?_⟩
  have h := map_eval (0 : Hat →ₗ[ℂ] Hat) (fun a b => (mul_zero _).symm) (fun _ => 0) f
  exact h.symm

theorem Fil_union (N₀ : ℕ) : (Fil N₀ : Set Hat) = {0} ∪ ⋃ N ∈ Set.Ici N₀, OH N := by
  ext a
  rw [mem_un]
  constructor
  · intro ha
    by_cases h0 : a = 0
    · exact Or.inl h0
    · obtain ⟨-, h4⟩ := mem_OH_ord h0
      refine Or.inr ⟨ordH a, ?_, h4⟩
      by_contra h5
      exact h4.2 (Fil_anti (by rw [Set.mem_Ici] at h5; omega) ha)
  · rintro (rfl | ⟨N, hN, ha⟩)
    · exact Submodule.zero_mem _
    · exact Fil_anti hN ha.1

/-- Proposition 41 (`prop:imagesinf`), (A), Theorem 37 (A) for the completion:
`f(A) = {0} ∪ ⋃_{N ∈ S(f)} O_N`. -/
theorem thmA (f : (Lab 1).F ℂ) : img f = {0} ∪ (⋃ N ∈ S f, OH N) ∧ S f ⊆ Set.Ici 1 := by
  refine ⟨?_, fun N hN => (mem_S.1 hN).1⟩
  ext v
  rw [mem_un]
  constructor
  · intro hv
    by_cases h0 : v = 0
    · exact Or.inl h0
    · exact Or.inr ⟨ordH v, ⟨v, hv, h0, rfl⟩, (mem_OH_ord h0).2⟩
  · rintro (rfl | ⟨N, hN, hv⟩)
    · exact zero_mem_img f
    · obtain ⟨h1, a, ha⟩ := mem_S.1 hN
      rw [← orbit_eq h1 ha] at hv
      obtain ⟨ψ, rfl⟩ := hv
      exact ⟨fun z => ψ (a z), (map_eval (lm ψ) (map_mul ψ) a f).symm⟩

/-- Proposition 41 (`prop:imagesinf`), (A), Theorem 37 (A) for the completion: `f(A)` is a vector
space iff `S(f) = ∅` or `S(f) = {N_0, N_0 + 1, …}`. -/
theorem thmA_space (f : (Lab 1).F ℂ) :
    (∃ U : Submodule ℂ Hat, (U : Set Hat) = img f) ↔
      S f = ∅ ∨ ∃ N₀, 1 ≤ N₀ ∧ S f = Set.Ici N₀ := by
  have hS := (thmA f).2
  rw [(thmA f).1]
  constructor
  · rintro ⟨U, hU⟩
    by_cases h0 : S f = ∅
    · exact Or.inl h0
    · have hm := Nat.sInf_mem (Set.ne_empty_iff_nonempty.1 h0)
      have hN1 : 1 ≤ sInf (S f) := hS hm
      refine Or.inr ⟨sInf (S f), hN1, Set.Subset.antisymm (fun N hN => Nat.sInf_le hN)
        fun N hN => ?_⟩
      by_contra h1
      have h2 : sInf (S f) < N := lt_of_le_of_ne hN fun h => h1 (h ▸ hm)
      have h3 := eH_mem hN1
      have h4 := eH_mem (hN1.trans h2.le)
      have h5 : eH (sInf (S f)) + eH N ∈ OH (sInf (S f)) := by
        have h6 := Fil_anti (show sInf (S f) + 1 ≤ N from h2) h4.1
        refine ⟨Submodule.add_mem _ h3.1 (Fil_anti (Nat.le_succ _) h6), fun h7 => h3.2 ?_⟩
        have h8 := Submodule.sub_mem _ h7 h6
        rwa [add_sub_cancel_right] at h8
      have h6 : ∀ v ∈ OH (sInf (S f)), v ∈ U := fun v hv => by
        change v ∈ (U : Set Hat)
        rw [hU, mem_un]
        exact Or.inr ⟨_, hm, hv⟩
      have h7 : eH N ∈ (U : Set Hat) := by
        have h8 := U.sub_mem (h6 _ h5) (h6 _ h3)
        rwa [add_sub_cancel_left] at h8
      rw [hU, mem_un] at h7
      rcases h7 with h7 | ⟨M, hM, h7⟩
      · exact ne_zero_of_OH h4 h7
      · exact h1 (OH_unique h7 h4 ▸ hM)
  · rintro (h | ⟨N₀, -, h⟩)
    · refine ⟨⊥, ?_⟩
      ext a
      rw [mem_un, h]
      simp
    · exact ⟨Fil N₀, by rw [h, Fil_union]⟩

/-- Proposition 41 (`prop:imagesinf`), (A), Theorem 37 (A) for the completion: if
`S(f) = {N_0, N_0 + 1, …}`, then `f(A)` is the ideal of the series of order at least `N_0`. -/
theorem thmA_ideal (f : (Lab 1).F ℂ) :
    (∀ N₀, 1 ≤ N₀ → S f = Set.Ici N₀ → img f = Fil N₀) ∧ (S f = ∅ → img f = {0}) := by
  constructor
  · intro N₀ _ h
    rw [(thmA f).1, h, Fil_union]
  · intro h
    rw [(thmA f).1, h]
    ext a
    rw [mem_un]
    simp

/-- Proof of Proposition 41 (`prop:imagesinf`), (A): `N(f) = min{|k| : c_f(k) ≠ 0}`, `m ≤ N(f)`, and
`c_f` does not vanish on any level `N ≥ N(f)`. -/
theorem levels {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) (h0 : f ≠ 0) :
    IsLeast {N | ∃ k : Fin m → ℕ, (∀ i, 1 ≤ k i) ∧ cl x f k ≠ 0 ∧ ∑ i, k i = N} (Nf f) ∧
      IsLeast {N : ℕ | 1 ≤ N ∧ f ∉ T N 1} (Nf f) ∧ m ≤ Nf f ∧
        ∀ N, Nf f ≤ N → ∃ k : Fin m → ℕ, (∀ i, 1 ≤ k i) ∧ ∑ i, k i = N ∧ cl x f k ≠ 0 := by
  obtain ⟨-, -, n, -, hn⟩ := not_identity h0
  obtain ⟨h1, h2, h3, -, h5⟩ := Im.thmB x hf hn
  refine ⟨h1, h2, h3, fun N hN => ?_⟩
  have h6 : f ∉ T N 1 := fun h6 => absurd ((h5 N).1 h6) (not_lt.2 hN)
  obtain ⟨k, h7, h8, h9⟩ := (Im.notMem_iff x hf N).1 h6
  exact ⟨k, h7, h9, h8⟩

/-- Proposition 41 (`prop:imagesinf`), (A), Theorem 37 (B) for the completion: for a non-zero
multilinear `f`, the image `f(A)` is the space of the series of order at least `N(f)`. -/
theorem thmB {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) (h0 : f ≠ 0) :
    img f = Fil (Nf f) ∧ S f = Set.Ici (Nf f) := by
  have h1 := levels x hf h0
  obtain ⟨-, -, n, -, hn⟩ := not_identity h0
  have hS : S f = Set.Ici (Nf f) := by
    ext N
    have h2 := (Im.thmB_image x hf (notMem_mono (le_max_left n N) hn)).2.2
    rw [S_iff (le_max_right n N), h2]
    exact ⟨fun h => h.1, fun h => ⟨h, le_max_right n N⟩⟩
  exact ⟨(thmA_ideal f).1 _ h1.2.1.1.1 hS, hS⟩

/-- Proposition 41 (`prop:imagesinf`), (A): the image of every multilinear polynomial on the
completion is a vector space. -/
theorem thmB_space {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) :
    ∃ U : Submodule ℂ Hat, (U : Set Hat) = img f := by
  by_cases h0 : f = 0
  · refine ⟨⊥, ?_⟩
    ext v
    constructor
    · intro h
      rw [(Submodule.mem_bot ℂ).1 h]
      exact zero_mem_img f
    · rintro ⟨a, rfl⟩
      rw [h0, map_zero]
      exact Submodule.zero_mem _
  · exact ⟨_, (thmB x hf h0).1.symm⟩

theorem mem_adic {V : Type*} [AddCommGroup V] [Module ℂ V] {F : ℕ → Submodule ℂ V}
    (hF : Antitone F) {s : Set V} {v : V} :
    v ∈ @closure V (adic F hF) s ↔ ∀ M, ∃ w ∈ s, w - v ∈ F M := by
  let _ := adic F hF
  rw [mem_closure_iff]
  constructor
  · intro h M
    have h1 : IsOpen {w | w - v ∈ F M} := fun u hu => ⟨M, fun w hw => by
      change w - v ∈ F M
      have h2 := Submodule.add_mem _ hw hu
      rwa [sub_add_sub_cancel] at h2⟩
    obtain ⟨w, hw, hs⟩ := h _ h1 (by
      change v - v ∈ F M
      rw [sub_self]
      exact Submodule.zero_mem _)
    exact ⟨w, hs, hw⟩
  · intro h U hU hv
    obtain ⟨M, hM⟩ := hU v hv
    obtain ⟨w, hs, hw⟩ := h M
    exact ⟨w, hM w hw, hs⟩

/-- Proposition 41 (`prop:imagesinf`), (A): the space of the series of order at least `N` consists
of the series `∑_{k ≥ N} α_k e_k`; it is the closure of the linear span of `e_N, e_{N+1}, …`. -/
theorem Fil_series {N : ℕ} (hN : 1 ≤ N) :
    (Fil N : Set Hat) = {a | ∃ α : ℕ → ℂ, (∀ k < N, α k = 0) ∧ a = ser α} ∧
      (Fil N : Set Hat) = @closure Hat (adic Fil Fil_anti)
        (Submodule.span ℂ {u | ∃ k, N ≤ k ∧ u = eH k} : Set Hat) := by
  constructor
  · ext a
    constructor
    · intro ha
      refine ⟨fun k => cH k a, mem_Fil.1 ha, hat_ext fun k => ?_⟩
      rw [cH_ser]
      split_ifs with h
      · rw [h, cH_zero]
      · rfl
    · rintro ⟨α, h, rfl⟩
      refine mem_Fil.2 fun k hk => ?_
      rw [cH_ser, h k hk]
      split_ifs <;> rfl
  · ext a
    rw [mem_adic]
    constructor
    · intro ha M
      refine ⟨∑ k ∈ Icc 1 M, cH k a • eH k, Submodule.sum_mem _ fun k _ => ?_, ?_⟩
      · by_cases h : N ≤ k
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, h, rfl⟩)
        · rw [mem_Fil.1 ha k (not_le.1 h), zero_smul]
          exact Submodule.zero_mem _
      · rw [← neg_sub]
        exact Submodule.neg_mem _ (Fil_anti (Nat.le_succ M) (trunc_mem a M))
    · intro h
      obtain ⟨w, hw, h1⟩ := h N
      have h2 : Submodule.span ℂ {u | ∃ k, N ≤ k ∧ u = eH k} ≤ Fil N := Submodule.span_le.2 (by
        rintro _ ⟨k, hk, rfl⟩
        exact Fil_anti hk (eH_mem (hN.trans hk)).1)
      have h3 := Submodule.sub_mem _ (h2 hw) h1
      rwa [sub_sub_cancel] at h3

/-- The linear span of `e_N, e_{N+1}, …` is smaller than the space of the series of order at least
`N`. -/
theorem Fil_ne_span (N : ℕ) : Submodule.span ℂ {u | ∃ k, N ≤ k ∧ u = eH k} ≠ Fil N := by
  intro h
  have h1 : ser (fun k => if k < N then 0 else 1) ∈ Fil N := mem_Fil.2 fun k hk => by
    rw [cH_ser, ite_eq_left hk]
    split_ifs <;> rfl
  rw [← h] at h1
  have h2 : ∀ a ∈ Submodule.span ℂ {u | ∃ k, N ≤ k ∧ u = eH k}, ∃ M, ∀ k, M ≤ k → cH k a = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨k, -, rfl⟩ := hu
      refine ⟨k + 1, fun j hj => ?_⟩
      rw [eH, cH_ser, Pi.single_eq_of_ne (by omega)]
      split_ifs <;> rfl
    | zero => exact ⟨0, fun k _ => map_zero _⟩
    | add u v _ _ hu hv =>
      obtain ⟨M, hM⟩ := hu
      obtain ⟨K, hK⟩ := hv
      refine ⟨max M K, fun k hk => ?_⟩
      rw [map_add, hM k ((le_max_left _ _).trans hk), hK k ((le_max_right _ _).trans hk), add_zero]
    | smul c u _ hu =>
      obtain ⟨M, hM⟩ := hu
      refine ⟨M, fun k hk => ?_⟩
      rw [map_smul, hM k hk, smul_zero]
  obtain ⟨M, hM⟩ := h2 _ h1
  have h3 := hM (M + N + 1) (by omega)
  rw [cH_ser, ite_eq_right (by omega), ite_eq_right (by omega)] at h3
  exact one_ne_zero h3

/-- Proposition 41 (`prop:imagesinf`), (A): for a non-zero multilinear `f`, the image `f(A)` is
larger than the linear span of `e_{N(f)}, e_{N(f)+1}, …`. -/
theorem img_ne_span {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (h0 : f ≠ 0) :
    img f ≠ (Submodule.span ℂ {u | ∃ k, Nf f ≤ k ∧ u = eH k} : Set Hat) := by
  rw [(thmB x hf h0).1]
  exact fun h => Fil_ne_span (Nf f) (SetLike.coe_injective h).symm

theorem cpow_OH {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) {a : Hat} (ha : a ∈ OH k) :
    cpow a d ∈ OH (d * k) := by
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
  rw [← pn_mem_O (Nat.mul_pos hd hk) le_rfl, map_cpow (pn _) (pn_mul _)]
  exact (Im.cpow_ord hd hk ((pn_mem_O hk (Nat.le_mul_of_pos_left k hd) a).2 ha)).1 le_rfl

theorem cpow_zero {d : ℕ} (hd : 1 ≤ d) : cpow (0 : Hat) d = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
  exact (map_cpow (0 : Hat →ₗ[ℂ] Hat) (fun a b => (mul_zero _).symm) 0 j).symm

/-- Proposition 41 (`prop:imagesinf`), (A), Theorem 37 (C) for the completion:
`f(A) = {a^{∘ d}} = {0} ∪ ⋃_{d ∣ N} O_N`. -/
theorem thmC {z : (Lab 1).Var} {f : (Lab 1).F ℂ} (hf : f ∈ One z) (h0 : f ≠ 0) :
    img f = {v | ∃ a : Hat, v = cpow a (mind f)} ∧
      img f = {0} ∪ (⋃ N ∈ {N | 1 ≤ N ∧ mind f ∣ N}, OH N) ∧
        S f = {N | 1 ≤ N ∧ mind f ∣ N} ∧
          (∀ a b : Hat, circ a b = circ b a) ∧
            ∀ a b c : Hat, circ (circ a b) c = circ a (circ b c) := by
  have hd := (Im.C_poly hf h0).1
  have hS : S f = {N | 1 ≤ N ∧ mind f ∣ N} := by
    ext N
    rw [S_iff le_rfl, (Im.thmC N hf h0).2.2]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, le_rfl, h.2⟩⟩
  have h1 : img f = {0} ∪ (⋃ N ∈ {N | 1 ≤ N ∧ mind f ∣ N}, OH N) := by
    rw [← hS]
    exact (thmA f).1
  refine ⟨?_, h1, hS, (Im.circ_assoc_comm hat_zinbiel).1, (Im.circ_assoc_comm hat_zinbiel).2⟩
  ext v
  rw [h1, mem_un]
  constructor
  · rintro (rfl | ⟨N, ⟨hN, k, rfl⟩, hv⟩)
    · exact ⟨0, (cpow_zero hd).symm⟩
    · have hk : 1 ≤ k := Nat.pos_of_mul_pos_left hN
      rw [← orbit_eq hN (cpow_OH hd hk (eH_mem hk))] at hv
      obtain ⟨ψ, rfl⟩ := hv
      obtain ⟨j, hj⟩ : ∃ j, mind f = j + 1 := ⟨mind f - 1, by omega⟩
      refine ⟨ψ (eH k), ?_⟩
      rw [hj]
      exact map_cpow (lm ψ) (map_mul ψ) _ j
  · rintro ⟨a, rfl⟩
    by_cases ha : a = 0
    · rw [ha]
      exact Or.inl (cpow_zero hd)
    · obtain ⟨h2, h3⟩ := mem_OH_ord ha
      exact Or.inr ⟨_, ⟨Nat.mul_pos hd h2, dvd_mul_right _ _⟩, cpow_OH hd h2 h3⟩

/-- Proposition 41 (`prop:imagesinf`), (A), Theorem 37 (C) for the completion: `f(A)` is a vector
space iff `d = 1` (the condition `d ≥ n` is impossible for `n = ∞`). -/
theorem thmC_space {z : (Lab 1).Var} {f : (Lab 1).F ℂ} (hf : f ∈ One z) (h0 : f ≠ 0) :
    (∃ U : Submodule ℂ Hat, (U : Set Hat) = img f) ↔ mind f = 1 := by
  have hd := (Im.C_poly hf h0).1
  rw [thmA_space, (thmC hf h0).2.2.1]
  constructor
  · rintro (h | ⟨N₀, h1, h⟩)
    · have h2 : mind f ∈ {N | 1 ≤ N ∧ mind f ∣ N} := ⟨hd, dvd_rfl⟩
      rw [h] at h2
      exact absurd h2 (Set.notMem_empty _)
    · have h2 : N₀ ∈ {N | 1 ≤ N ∧ mind f ∣ N} := by
        rw [h]
        exact Set.mem_Ici.2 le_rfl
      have h3 : N₀ + 1 ∈ {N | 1 ≤ N ∧ mind f ∣ N} := by
        rw [h]
        exact Set.mem_Ici.2 (Nat.le_succ _)
      exact Nat.dvd_one.1 ((Nat.dvd_add_right h2.2).1 h3.2)
  · intro h
    refine Or.inr ⟨1, le_rfl, ?_⟩
    ext N
    rw [h]
    exact ⟨fun h => h.1, fun h => ⟨h, one_dvd N⟩⟩

/-! ### Proposition 41 (`prop:imagesinf`), (A): Theorem 39 -/

theorem lin_ne {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ)
    (y : (Σ i, Fin (d i)) ↪ (Lab 1).Var) {f : (Lab 1).F ℂ}
    (hf : f ∈ FreeZ.multi ℂ (PL 1) (mdeg x d)) (h0 : f ≠ 0) : lin x d y f ≠ 0 := by
  obtain ⟨-, -, n, -, hn⟩ := not_identity h0
  intro h
  refine Im.lin_notMem x d y hf hn ?_
  rw [h]
  exact Submodule.zero_mem _

theorem lin_least {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ)
    (y : (Σ i, Fin (d i)) ↪ (Lab 1).Var) {f : (Lab 1).F ℂ}
    (hf : f ∈ FreeZ.multi ℂ (PL 1) (mdeg x d)) (h0 : f ≠ 0) :
    1 ≤ Nf (lin x d y f) ∧ IsLeast (S f) (Nf (lin x d y f)) := by
  obtain ⟨-, -, n, -, hn⟩ := not_identity h0
  refine ⟨(levels (Im.row d y) (Im.lin_mem x d y f) (lin_ne x d y hf h0)).2.1.1.1, ?_,
    fun N hN => ?_⟩
  · have h1 := (Im.mhA x d y hf hn).2.2.2.1
    exact (S_iff (Im.S_subset n f h1).2).2 h1
  · exact (Im.mhA x d y hf (notMem_mono (le_max_left n N) hn)).2.2.2.2
      ((S_iff (le_max_right n N)).1 hN)

/-- Proposition 41 (`prop:imagesinf`), (A), Theorem 39 (A) for the completion. -/
theorem mhA {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ)
    (y : (Σ i, Fin (d i)) ↪ (Lab 1).Var) {f : (Lab 1).F ℂ}
    (hf : f ∈ FreeZ.multi ℂ (PL 1) (mdeg x d)) (h0 : f ≠ 0) :
    img f ⊆ Fil (Nf (lin x d y f)) ∧
      Submodule.span ℂ (img f) = Fil (Nf (lin x d y f)) ∧
        OH (Nf (lin x d y f)) ⊆ img f ∧ IsLeast (S f) (Nf (lin x d y f)) := by
  obtain ⟨h1, h2⟩ := lin_least x d y hf h0
  have hsub : img f ⊆ Fil (Nf (lin x d y f)) := by
    rw [(thmA f).1]
    intro v hv
    rw [mem_un] at hv
    rcases hv with rfl | ⟨N, hN, hv⟩
    · exact Submodule.zero_mem _
    · exact Fil_anti (h2.2 hN) hv.1
  refine ⟨hsub, le_antisymm (Submodule.span_le.2 hsub) fun v hv => ?_, fun v hv => ?_, h2⟩
  · have h3 : v ∈ img (lin x d y f) := by
      rw [(thmB (Im.row d y) (Im.lin_mem x d y f) (lin_ne x d y hf h0)).1]
      exact hv
    obtain ⟨b, rfl⟩ := h3
    rw [Im.lin_polar x d y hf b]
    exact Submodule.sum_mem _ fun ε _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rw [(thmA f).1, mem_un]
    exact Or.inr ⟨_, h2.1, hv⟩

/-- Proposition 41 (`prop:imagesinf`), (A), Theorem 39 (B) for the completion. -/
theorem mhB {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ) {f : (Lab 1).F ℂ}
    (hf : f ∈ FreeZ.multi ℂ (PL 1) (mdeg x d)) :
    {N | ∃ k : Fin m → ℕ, (∀ i, 1 ≤ k i) ∧ cf x d f k ≠ 0 ∧ N = ∑ i, d i * k i} ⊆ S f := by
  rintro N ⟨k, h1, h2, h3⟩
  exact (S_iff le_rfl).2 (Im.mhB N x d hf ⟨k, h1, h2, h3.ge, h3⟩)

/-- Proposition 41 (`prop:imagesinf`), (A), Theorem 39 (C) for the completion. -/
theorem mhC (f : (Lab 1).F ℂ) {N r : ℕ} (hN : N ∈ S f) (hr : 1 ≤ r) : r * N ∈ S f := by
  exact (S_iff le_rfl).2 (Im.mhC f ((S_iff (Nat.le_mul_of_pos_left N hr)).1 hN) hr le_rfl)

/-- Proposition 41 (`prop:imagesinf`), (A), Theorem 39 (D) for the completion. -/
theorem mhD {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ)
    (y : (Σ i, Fin (d i)) ↪ (Lab 1).Var) {f : (Lab 1).F ℂ}
    (hf : f ∈ FreeZ.multi ℂ (PL 1) (mdeg x d)) (h0 : f ≠ 0) :
    ((∃ U : Submodule ℂ Hat, (U : Set Hat) = img f) ↔ Set.Ici (Nf (lin x d y f)) ⊆ S f) ∧
      (Set.Ici (Nf (lin x d y f)) ⊆ S f → img f = Fil (Nf (lin x d y f))) ∧
        ((∀ N, Nf (lin x d y f) ≤ N → ∃ k : Fin m → ℕ, (∀ i, 1 ≤ k i) ∧ ∑ i, d i * k i = N ∧
          cf x d f k ≠ 0) → ∃ U : Submodule ℂ Hat, (U : Set Hat) = img f) := by
  obtain ⟨h1, h2⟩ := lin_least x d y hf h0
  have h3 : Set.Ici (Nf (lin x d y f)) ⊆ S f → S f = Set.Ici (Nf (lin x d y f)) := fun h =>
    Set.Subset.antisymm (fun N hN => h2.2 hN) h
  have h4 : (∃ U : Submodule ℂ Hat, (U : Set Hat) = img f) ↔ Set.Ici (Nf (lin x d y f)) ⊆ S f := by
    rw [thmA_space]
    constructor
    · rintro (h | ⟨N₀, -, h⟩)
      · have h5 := h2.1
        rw [h] at h5
        exact absurd h5 (Set.notMem_empty _)
      · intro N hN
        have h5 := h2.1
        rw [h] at h5 ⊢
        exact Set.mem_Ici.2 (le_trans (Set.mem_Ici.1 h5) (Set.mem_Ici.1 hN))
    · exact fun h => Or.inr ⟨_, h1, h3 h⟩
  refine ⟨h4, fun h => (thmA_ideal f).1 _ h1 (h3 h), fun h => h4.2 fun N hN => mhB x d hf ?_⟩
  obtain ⟨k, h5, h6, h7⟩ := h N hN
  exact ⟨k, h5, h7, h6.symm⟩

/-! ### Proposition 41 (`prop:imagesinf`), (B) -/

theorem mem_pow {N : ℕ} (hN : 1 ≤ N) (v : NF ℂ ⊤) : v ∈ leftPow ℂ (NF ℂ ⊤) N ↔ incl v ∈ Fil N := by
  rw [Chain.leftPow_eq_tail cNF_one hN, Chain.mem_tail_iff, mem_Fil]
  constructor
  · intro h k hk
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · exact cH_zero _
    · rw [cH_incl, co, dite_eq_left ⟨h0, le_top⟩]
      exact h ⟨k, h0, le_top⟩ hk
  · intro h k hk
    have h1 := h k hk
    rw [cH_incl, co, dite_eq_left k.property] at h1
    exact h1

theorem eval_level {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    {k : Fin m → ℕ} (hk : ∀ i, 1 ≤ k i) :
    FreeZ.evalLin (PL 1) (Der.ev ⊤ x k) f = cl x f k • e (∑ i, k i) := by
  have h7 := Der.multilinear_mdeg x k
  have h8 := Der.eval_eq_cf ⊤ x (fun _ => 1) (h7.1 ▸ hf) k hk
  rw [h7.2] at h8
  exact h8

/-- Proposition 41 (`prop:imagesinf`), (B): `f(NF_∞) ⊆ NF_∞^{N(f)}`, the image contains a non-zero
multiple of `e_N` for every `N ≥ N(f)`, and it spans `NF_∞^{N(f)}`. -/
theorem B_span {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) (h0 : f ≠ 0) :
    imgT f ⊆ leftPow ℂ (NF ℂ ⊤) (Nf f) ∧
      (∀ N, Nf f ≤ N → ∃ c : ℂ, c ≠ 0 ∧ c • (e N : NF ℂ ⊤) ∈ imgT f) ∧
        Submodule.span ℂ (imgT f) = leftPow ℂ (NF ℂ ⊤) (Nf f) := by
  have h1 := levels x hf h0
  have hN : 1 ≤ Nf f := h1.2.1.1.1
  have h2 : imgT f ⊆ leftPow ℂ (NF ℂ ⊤) (Nf f) := by
    rintro _ ⟨a, rfl⟩
    refine (mem_pow hN _).2 ?_
    have h3 : incl (FreeZ.evalLin (PL 1) a f) ∈ img f := ⟨_, (incl_eval a f).symm⟩
    rw [(thmB x hf h0).1] at h3
    exact h3
  have h3 : ∀ N, Nf f ≤ N → ∃ c : ℂ, c ≠ 0 ∧ c • (e N : NF ℂ ⊤) ∈ imgT f := fun N h => by
    obtain ⟨k, h4, h5, h6⟩ := h1.2.2.2 N h
    exact ⟨_, h6, _, h5 ▸ eval_level x hf h4⟩
  refine ⟨h2, h3, le_antisymm (Submodule.span_le.2 h2) ?_⟩
  rw [Der.leftPow_eq_span ⊤ hN, Submodule.span_le]
  rintro _ ⟨N, h4, -, rfl⟩
  obtain ⟨c, hc, h5⟩ := h3 N h4
  exact (Submodule.smul_mem_iff _ hc).1 (Submodule.subset_span h5)

/-- Proof of Proposition 41 (`prop:imagesinf`), (B): if the series `b_i` agree with `a_i` up to the
degree `M`, then `f(b_1, …, b_m) - f(a_1, …, a_m)` has order greater than `M`. -/
theorem trunc_close (f : (Lab 1).F ℂ) (M : ℕ) (a b : (Lab 1).Var → Hat)
    (h : ∀ z, a z - b z ∈ Fil (M + 1)) :
    FreeZ.evalLin (PL 1) a f - FreeZ.evalLin (PL 1) b f ∈ Fil (M + 1) := by
  have h1 : (fun z => pn M (a z)) = fun z => pn M (b z) := funext fun z =>
    (Im.rd_eq_iff M _ _).2 fun k _ hk => by
      have h2 := mem_Fil.1 (h z) k (by omega)
      rw [map_sub, sub_eq_zero] at h2
      rw [coeff_toP, coeff_toP, h2]
  have h2 : pn M (FreeZ.evalLin (PL 1) a f) = pn M (FreeZ.evalLin (PL 1) b f) := by
    rw [pn_eval, pn_eval, h1]
  refine mem_Fil.2 fun k hk => ?_
  rw [map_sub, pn_eq h2 (by omega), sub_self]

/-- Proposition 41 (`prop:imagesinf`), (B): `f(NF_∞)` is dense in `NF_∞^{N(f)}` with respect to the
`t`-adic topology. -/
theorem B_dense {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) (h0 : f ≠ 0) :
    @closure (NF ℂ ⊤) (adic (fun N => leftPow ℂ (NF ℂ ⊤) (N + 1)) pow_anti) (imgT f) =
      leftPow ℂ (NF ℂ ⊤) (Nf f) := by
  have hN : 1 ≤ Nf f := (levels x hf h0).2.1.1.1
  ext v
  rw [mem_adic]
  constructor
  · intro h
    obtain ⟨w, hw, h1⟩ := h (Nf f)
    have h2 := (mem_pow hN _).1 ((B_span x hf h0).1 hw)
    have h3 := Fil_anti (Nat.le_succ _) ((mem_pow (by omega) _).1 h1)
    refine (mem_pow hN _).2 ?_
    have h4 := Submodule.sub_mem _ h2 h3
    rwa [← map_sub, sub_sub_cancel] at h4
  · intro hv M
    have h1 : incl v ∈ img f := by
      rw [(thmB x hf h0).1]
      exact (mem_pow hN v).1 hv
    obtain ⟨a, ha⟩ := h1
    let b : (Lab 1).Var → NF ℂ ⊤ := fun z => ∑ k ∈ Icc 1 M, cH k (a z) • e k
    have hb : ∀ z, incl (b z) = ∑ k ∈ Icc 1 M, cH k (a z) • eH k := fun z => by
      rw [map_sum]
      exact Finset.sum_congr rfl fun k hk => by rw [map_smul, incl_e (Finset.mem_Icc.1 hk).1]
    refine ⟨_, ⟨b, rfl⟩, (mem_pow (by omega) _).2 ?_⟩
    rw [map_sub, incl_eval, ← ha]
    refine trunc_close f M _ _ fun z => ?_
    rw [hb, ← neg_sub]
    exact Submodule.neg_mem _ (trunc_mem (a z) M)

/-- Proof of Proposition 41 (`prop:imagesinf`), (B): the map `a ↦ f(…, a, …)` (`e_{k_l}` in the
place of `x_l`, `l ≠ i`, and `a` in the place of `x_i`) is linear, and it maps `e_j` to
`c_f(k) e_{j + K'}` with `k_i = j`. -/
theorem B_linear {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) (i : Fin m)
    (k : Fin m → ℕ) (hk : ∀ l, 1 ≤ k l) : ∃ L : NF ℂ ⊤ →ₗ[ℂ] NF ℂ ⊤,
      (∀ a : (Lab 1).Var → NF ℂ ⊤, (∀ l, l ≠ i → a (x l) = e (k l)) →
        FreeZ.evalLin (PL 1) a f = L (a (x i))) ∧
        ∀ j, 1 ≤ j → L (e j) =
          cl x f (Function.update k i j) • e (j + ∑ l ∈ Finset.univ.erase i, k l) := by
  rcases Der.cases_P hf with ⟨rfl, -⟩ | ⟨hm, β, rfl⟩
  · exact i.elim0
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  let F : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (m' + 1) => NF ℂ ⊤) (NF ℂ ⊤) :=
    ∑ σ, β σ • (Cyc.mulW ⊤ m').domDomCongr σ
  have hF : ∀ b, F b = ∑ σ, β σ • IntegralModel.evalWord (List.ofFn fun j => b (σ j)) :=
    fun b => by
      simp only [F, sum_apply, smul_apply, MultilinearMap.domDomCongr_apply, Cyc.mulW_apply]
  refine ⟨F.toLinearMap (fun l => e (k l)) i, fun a ha => ?_, fun j hj => ?_⟩
  · rw [Cyc.evalLin_poly, ← hF fun l => a (x l)]
    refine congrArg F (funext fun l => ?_)
    by_cases h : l = i
    · subst h
      rw [Function.update_self]
    · rw [Function.update_of_ne h, ha l h]
  · have hk1 : ∀ l, 1 ≤ Function.update k i j l := fun l => by
      by_cases h : l = i
      · subst h
        rwa [Function.update_self]
      · rw [Function.update_of_ne h]
        exact hk l
    have h1 : F.toLinearMap (fun l => e (k l)) i (e j) =
        F fun l => e (Function.update k i j l) := by
      refine congrArg F (funext fun l => ?_)
      by_cases h : l = i
      · subst h
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne h, Function.update_of_ne h]
    have h2 : ∑ l, Function.update k i j l = j + ∑ l ∈ Finset.univ.erase i, k l := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      exact congrArg _ (Finset.sum_congr rfl fun l hl =>
        Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _)
    rw [h1, hF, Der.sum_word_e ⊤ hm β hk1, ← Der.cl_poly hm x β hk1, h2]

/-- Proposition 41 (`prop:imagesinf`), (B): if there are an index `i` and fixed values `k_l ≥ 1`,
`l ≠ i`, with `K' = ∑_{l ≠ i} k_l < N(f)`, such that `c_f(k) ≠ 0` whenever `k_i ≥ N(f) - K'`, then
`f(NF_∞) = NF_∞^{N(f)}`. -/
theorem B_equal {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) (h0 : f ≠ 0)
    (i : Fin m) (k : Fin m → ℕ) (hk : ∀ l, 1 ≤ k l)
    (hK : ∑ l ∈ Finset.univ.erase i, k l < Nf f)
    (hc : ∀ j, Nf f - ∑ l ∈ Finset.univ.erase i, k l ≤ j → cl x f (Function.update k i j) ≠ 0) :
    imgT f = leftPow ℂ (NF ℂ ⊤) (Nf f) := by
  have hN : 1 ≤ Nf f := (levels x hf h0).2.1.1.1
  obtain ⟨L, h1, h2⟩ := B_linear x hf i k hk
  refine Set.Subset.antisymm (B_span x hf h0).1 fun v hv => ?_
  have h3 : leftPow ℂ (NF ℂ ⊤) (Nf f) ≤ LinearMap.range L := by
    rw [Der.leftPow_eq_span ⊤ hN, Submodule.span_le]
    rintro _ ⟨N, h4, -, rfl⟩
    have h5 := h2 (N - ∑ l ∈ Finset.univ.erase i, k l) (by omega)
    have h6 := hc (N - ∑ l ∈ Finset.univ.erase i, k l) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h5
    refine (Submodule.smul_mem_iff _ h6).1 ?_
    rw [← h5]
    exact ⟨_, rfl⟩
  obtain ⟨u, rfl⟩ := h3 hv
  let b : Fin m → NF ℂ ⊤ := Function.update (fun l => e (k l)) i u
  refine ⟨Function.extend x b 0, ?_⟩
  rw [h1 _ fun l hl => ?_, x.injective.extend_apply]
  · exact congrArg L (Function.update_self i u fun l => e (k l))
  · rw [x.injective.extend_apply]
    exact Function.update_of_ne hl _ _

/-! ### The examples after Proposition 41 -/

/-- Section 4.3: if all the coefficients of a multilinear `f = ∑_w α_w w ≠ 0` are non-negative, then
`c_f(k) > 0` for all `k`, and `f(NF_∞) = NF_∞^m`. -/
theorem nonneg_image {m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab 1).Var)
    (α : Equiv.Perm (Fin m) → ℝ) (hα : ∀ σ, 0 ≤ α σ) (h0 : poly x (fun σ => (α σ : ℂ)) ≠ 0) :
    (∀ k : Fin m → ℕ, (∀ i, 1 ≤ k i) →
      ∃ r : ℝ, 0 < r ∧ cl x (poly x fun σ => (α σ : ℂ)) k = (r : ℂ)) ∧
      imgT (poly x fun σ => (α σ : ℂ)) = leftPow ℂ (NF ℂ ⊤) m := by
  have h1 : ∀ k : Fin m → ℕ, (∀ i, 1 ≤ k i) →
      ∃ r : ℝ, 0 < r ∧ cl x (poly x fun σ => (α σ : ℂ)) k = (r : ℂ) := fun k hk => by
    refine ⟨∑ σ, α σ * IntegralModel.cw σ k, ?_, ?_⟩
    · obtain ⟨σ, hσ⟩ : ∃ σ, α σ ≠ 0 := by
        by_contra h
        refine h0 (Finset.sum_eq_zero fun σ _ => ?_)
        have h2 : α σ = 0 := by
          by_contra h3
          exact h ⟨σ, h3⟩
        change ((α σ : ℝ) : ℂ) • _ = _
        rw [h2, Complex.ofReal_zero, zero_smul]
      exact Finset.sum_pos' (fun σ _ => mul_nonneg (hα σ) (Cyc.cw_pos σ k hk).le)
        ⟨σ, Finset.mem_univ σ, mul_pos (lt_of_le_of_ne (hα σ) hσ.symm) (Cyc.cw_pos σ k hk)⟩
    · rw [Der.cl_poly hm x _ hk]
      push_cast
      rfl
  have hc : ∀ k : Fin m → ℕ, (∀ i, 1 ≤ k i) → cl x (poly x fun σ => (α σ : ℂ)) k ≠ 0 :=
      fun k hk => by
    obtain ⟨r, hr, h2⟩ := h1 k hk
    rw [h2]
    exact Complex.ofReal_ne_zero.2 hr.ne'
  refine ⟨h1, ?_⟩
  have hf := Cyc.poly_mem hm x fun σ => (α σ : ℂ)
  obtain ⟨h2, -, h3, -⟩ := levels x hf h0
  have h4 : Nf (poly x fun σ => (α σ : ℂ)) = m := le_antisymm
    (h2.2 ⟨fun _ => 1, fun _ => le_rfl, hc _ fun _ => le_rfl, by simp⟩) h3
  have h5 := B_equal x hf h0 ⟨0, hm⟩ (fun _ => 1) (fun _ => le_rfl) (by
    rw [h4, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    omega) fun j hj => hc _ fun l => by
      by_cases h : l = ⟨0, hm⟩
      · subst h
        rw [Function.update_self]
        rw [h4, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one] at hj
        omega
      · rw [Function.update_of_ne h]
  rwa [h4] at h5

theorem comm_choose {j k : ℕ} (hj : 1 ≤ j) :
    ((j + k - 1).choose j : ℂ) * j = ((j + k - 1).choose k : ℂ) * k := by
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
  have h := Nat.choose_succ_right_eq (p + k) p
  rw [Nat.add_sub_cancel_left, Nat.choose_symm_add] at h
  rw [show p + 1 + k - 1 = p + k by omega]
  exact_mod_cast h

theorem comm_cl {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    cl (canon 2) (X 0 * X 1 - X 1 * X 0) ![j, k] = ((j + k - 1).choose k : ℂ) * (1 - k / j) := by
  have hk1 : ∀ i, 1 ≤ (![j, k] : Fin 2 → ℕ) i := fun i => by fin_cases i <;> assumption
  have h1 := eval_level (canon 2) Im.comm_mem_P hk1
  have h2 := Der.ev_x ⊤ (canon 2) ![j, k] 0
  have h3 := Der.ev_x ⊤ (canon 2) ![j, k] 1
  change Der.ev ⊤ (canon 2) ![j, k] (Im.vr 0) = e j at h2
  change Der.ev ⊤ (canon 2) ![j, k] (Im.vr 1) = e k at h3
  have h4 : ∑ i, (![j, k] : Fin 2 → ℕ) i = j + k := Fin.sum_univ_two _
  rw [map_sub, Cyc.evalLin_mul', Cyc.evalLin_mul', Im.eval_X, Im.eval_X, h2, h3,
    NF.e_mul_e ℂ ⊤ hj hk, NF.e_mul_e ℂ ⊤ hk hj, h4, Nat.add_comm k j, ← sub_smul] at h1
  have h5 := smul_left_injective ℂ (Chain.e_ne_zero (K := ℂ) (c := cNF) (n := ⊤)
    (show 1 ≤ j + k by omega) le_top) h1
  have h6 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h7 := comm_choose (k := k) hj
  rw [← h5]
  field_simp
  linear_combination -h7

theorem comm_cl_zero {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    cl (canon 2) (X 0 * X 1 - X 1 * X 0) ![j, k] = 0 ↔ j = k := by
  have h6 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h7 : ((j + k - 1).choose k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  rw [comm_cl hj hk, mul_eq_zero, or_iff_right h7, sub_eq_zero, eq_div_iff h6, one_mul]
  exact Nat.cast_inj

/-- Section 4.3: for the commutator, `c_f(j, k) = binom(j+k-1, k) (1 - k/j)`, which vanishes only
for `j = k`, and `f(NF_∞) = NF_∞^3`. -/
theorem comm_image :
    (∀ j k : ℕ, 1 ≤ j → 1 ≤ k → cl (canon 2) (X 0 * X 1 - X 1 * X 0) ![j, k] =
      ((j + k - 1).choose k : ℂ) * (1 - k / j) ∧
      (cl (canon 2) (X 0 * X 1 - X 1 * X 0) ![j, k] = 0 ↔ j = k)) ∧
      imgT (X 0 * X 1 - X 1 * X 0) = leftPow ℂ (NF ℂ ⊤) 3 := by
  refine ⟨fun j k hj hk => ⟨comm_cl hj hk, comm_cl_zero hj hk⟩, ?_⟩
  have h12 : cl (canon 2) (X 0 * X 1 - X 1 * X 0) ![1, 2] ≠ 0 := fun h =>
    absurd ((comm_cl_zero le_rfl (by norm_num)).1 h) (by norm_num)
  have h0 : X 0 * X 1 - X 1 * X 0 ≠ 0 := fun h => h12 (by rw [h, Der.cl_zero])
  obtain ⟨h2, -, h3, -⟩ := levels (canon 2) Im.comm_mem_P h0
  have h4 : Nf (X 0 * X 1 - X 1 * X 0) = 3 := by
    refine le_antisymm (h2.2 ⟨![1, 2], fun i => by fin_cases i <;> norm_num, h12, rfl⟩) ?_
    by_contra h5
    obtain ⟨k, h6, h7, h8⟩ := h2.1
    rw [Fin.sum_univ_two] at h8
    have h9 := h6 0
    have h10 := h6 1
    have h11 : k = ![1, 1] := funext fun i => by
      fin_cases i
      · change k 0 = 1
        omega
      · change k 1 = 1
        omega
    rw [h11] at h7
    exact h7 ((comm_cl_zero le_rfl le_rfl).2 rfl)
  have hs : ∑ l ∈ Finset.univ.erase (0 : Fin 2), (![1, 1] : Fin 2 → ℕ) l = 1 := rfl
  have h5 := B_equal (canon 2) Im.comm_mem_P h0 0 ![1, 1]
    (fun i => by fin_cases i <;> exact le_rfl) (by rw [h4, hs]; norm_num) fun j hj => by
      rw [h4, hs] at hj
      have h6 : Function.update (![1, 1] : Fin 2 → ℕ) 0 j = ![j, 1] := funext fun i => by
        fin_cases i <;> rfl
      rw [h6]
      exact fun h => absurd ((comm_cl_zero (by omega) le_rfl).1 h) (by omega)
  rwa [h4] at h5

end Inf

end ZinbielGradedIdentities
