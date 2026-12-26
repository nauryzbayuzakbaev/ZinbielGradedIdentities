/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.Cyclic

/-!
# The standard polynomials on `NF_n` (Section 2.2)

* `Std.vdm_zeros`, `Std.vdm_ne_zero`, `Std.vdm_sign`: Lemma 16 (`lem:vdm`), the generalized
  Vandermonde determinant; `Std.vdm_pos`: its sign;
* `Std.St`, `Std.thm_St`, `Std.thm_St_trivial`: Theorem 17 (`thm:St`);
* `Std.St_e_ne_zero_iff`, `Std.Alt_eq_span`, `Std.Alt_inf_T`: the alternating part of the
  multilinear components.
-/

open Module MeasureTheory Set
open ZinbielGradings (IsGrading IsZinbielSuperalgebra Grading trivialParity IsZinbiel)

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

namespace Std

open Chain (e)
open IntegralModel (evalWord cw deltaW sPow simplex)
open Cyc (Lab PL deg T P word mono poly)

/-! ### Definitions -/

/-- The generalized Vandermonde matrix `(z_i^{λ_j})`, with real exponents. -/
noncomputable def vdm {m : ℕ} (z l : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => z i ^ l j

/-- The region `z_1 > z_2 > ⋯ > z_m > 0`. -/
def region (m : ℕ) : Set (Fin m → ℝ) := {z | StrictAnti z ∧ ∀ i, 0 < z i}

/-- Section 2.2: the standard polynomial
`St_m(x_1, …, x_m) = ∑_σ sgn(σ) [x_{σ(1)} x_{σ(2)} ⋯ x_{σ(m)}]`. -/
noncomputable def St {d m : ℕ} (x : Fin m ↪ (Lab d).Var) : (Lab d).F ℂ :=
  ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) • mono x σ

/-- The action of `τ ∈ S_m` on polynomials by the permutation `x_i ↦ x_{τ(i)}` of the variables. -/
noncomputable def act {d m : ℕ} (x : Fin m ↪ (Lab d).Var) (τ : Equiv.Perm (Fin m)) :
    (Lab d).F ℂ →ₗ[ℂ] (Lab d).F ℂ :=
  FreeZ.evalLin (PL d) fun z => FreeZ.var ℂ (PL d) (τ.viaEmbedding x z)

/-- The alternating part of `P_m(x_1, …, x_m)`: the elements `f` with `τ f = sgn(τ) f`. -/
noncomputable def Alt {d m : ℕ} (x : Fin m ↪ (Lab d).Var) : Submodule ℂ ((Lab d).F ℂ) :=
  P x ⊓ ⨅ τ : Equiv.Perm (Fin m),
    LinearMap.ker (act x τ - ((Equiv.Perm.sign τ : ℤ) : ℂ) • LinearMap.id)

/-! ### Lemma 16 (`lem:vdm`) -/

/-- The induction step of Lemma 16 with Rolle's theorem: `F(z) = ∑_j c_j z^{λ_j}` with `m` positive
zeros is zero. -/
theorem vdm_core {m : ℕ} {l : Fin m → ℝ} (hl : Function.Injective l) {c z : Fin m → ℝ}
    (hz : StrictMono z) (hz0 : ∀ i, 0 < z i) (h : ∀ i, ∑ j, c j * z i ^ l j = 0) : c = 0 := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have hG0 : ∀ i, ∑ j, c j * z i ^ (l j - l 0) = 0 := fun i => by
      have : ∑ j, c j * z i ^ (l j - l 0) = (∑ j, c j * z i ^ l j) / z i ^ l 0 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by rw [Real.rpow_sub (hz0 i), mul_div_assoc]
      rw [this, h, zero_div]
    have hder : ∀ t : ℝ, 0 < t → HasDerivAt (fun t : ℝ => ∑ j, c j * t ^ (l j - l 0))
        (∑ j, c j * ((l j - l 0) * t ^ (l j - l 0 - 1))) t := fun t ht =>
      HasDerivAt.fun_sum fun j _ =>
        (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (c j)
    have hroll : ∀ i : Fin m, ∃ w ∈ Ioo (z i.castSucc) (z i.succ),
        ∑ j, c j * ((l j - l 0) * w ^ (l j - l 0 - 1)) = 0 := fun i =>
      exists_hasDerivAt_eq_zero (hz i.castSucc_lt_succ)
        (fun t ht => (hder t ((hz0 _).trans_le ht.1)).continuousAt.continuousWithinAt)
        ((hG0 _).trans (hG0 _).symm) (fun t ht => hder t ((hz0 _).trans ht.1))
    choose w hw hw0 using hroll
    have hwm : StrictMono w := fun i j hij => ((hw i).2.trans_le
      (hz.monotone (show i.succ ≤ j.castSucc from Fin.succ_le_castSucc_iff.2 hij))).trans (hw j).1
    have hc' := ih (l := fun j => l j.succ - l 0 - 1) (c := fun j => c j.succ * (l j.succ - l 0))
      (z := w) (fun a b hab => Fin.succ_injective _ (hl (by simpa using hab))) hwm
      (fun i => (hz0 _).trans (hw i).1) fun i => by
        have := hw0 i
        rw [Fin.sum_univ_succ, sub_self, zero_mul, mul_zero, zero_add] at this
        simpa only [mul_assoc] using this
    have hs : ∀ j : Fin m, c j.succ = 0 := fun j =>
      (mul_eq_zero.1 (congrFun hc' j)).resolve_right
        (sub_ne_zero.2 fun h => Fin.succ_ne_zero j (hl h))
    have h0 : c 0 = 0 := by
      have := hG0 0
      rw [Fin.sum_univ_succ] at this
      simpa [hs] using this
    exact funext fun j => Fin.cases h0 hs j

theorem vdm_ne_zero' {m : ℕ} {l : Fin m → ℝ} (hl : Function.Injective l) {z : Fin m → ℝ}
    (hz : StrictMono z) (hz0 : ∀ i, 0 < z i) : (vdm z l).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine hv (vdm_core hl hz hz0 fun i => ?_)
  have := congrFun h0 i
  rw [Matrix.mulVec, dotProduct] at this
  simpa only [vdm, Matrix.of_apply, mul_comm, Pi.zero_apply] using this

/-- Proof of Lemma 16 (`lem:vdm`): a function `F(z) = ∑_j c_j z^{λ_j}` with `(c_1, …, c_m) ≠ 0` has
at most `m - 1` positive zeros. -/
theorem vdm_zeros {m : ℕ} {l : Fin m → ℝ} (hl : StrictMono l) {c : Fin m → ℝ} (hc : c ≠ 0) :
    {z : ℝ | 0 < z ∧ ∑ j, c j * z ^ l j = 0}.encard + 1 ≤ m := by
  by_contra hcon
  have h1 : (m : ℕ∞) ≤ {z : ℝ | 0 < z ∧ ∑ j, c j * z ^ l j = 0}.encard :=
    Order.le_of_lt_add_one (not_le.1 hcon)
  obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq h1
  have hfin : t.Finite := Set.finite_of_encard_eq_coe ht
  have hcard : hfin.toFinset.card = m := by
    rw [hfin.encard_eq_coe_toFinset_card] at ht
    exact_mod_cast ht
  have hmem : ∀ i, hfin.toFinset.orderEmbOfFin hcard i ∈ t := fun i =>
    hfin.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ hcard i)
  exact hc (vdm_core hl.injective (z := hfin.toFinset.orderEmbOfFin hcard)
    (OrderEmbedding.strictMono _) (fun i => (hts (hmem i)).1) fun i => (hts (hmem i)).2)

/-- Lemma 16 (`lem:vdm`): `det(z_i^{λ_j}) ≠ 0` for `λ_1 < ⋯ < λ_m`, `z_1 > ⋯ > z_m > 0`. -/
theorem vdm_ne_zero {m : ℕ} {l : Fin m → ℝ} (hl : StrictMono l) {z : Fin m → ℝ}
    (hz : z ∈ region m) : (vdm z l).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine hv (vdm_core hl.injective (z := z ∘ Fin.rev)
    (fun i j hij => hz.1 (Fin.rev_lt_rev.2 hij)) (fun i => hz.2 _) fun i => ?_)
  have := congrFun h0 i.rev
  rw [Matrix.mulVec, dotProduct] at this
  simpa only [vdm, Matrix.of_apply, mul_comm, Pi.zero_apply, Function.comp_apply] using this

/-- Proof of Lemma 16 (`lem:vdm`): the region is connected and the determinant is continuous. -/
theorem region_connected (m : ℕ) (l : Fin m → ℝ) :
    IsConnected (region m) ∧ ContinuousOn (fun z => (vdm z l).det) (region m) := by
  refine ⟨⟨⟨fun i => (m : ℝ) - i, fun i j hij => ?_, fun i => ?_⟩, Convex.isPreconnected ?_⟩, ?_⟩
  · exact sub_lt_sub_left (Nat.cast_lt.2 hij) _
  · exact sub_pos.2 (Nat.cast_lt.2 i.2)
  · have key : ∀ {a b p q p' q' : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → p < p' → q < q' →
        a * p + b * q < a * p' + b * q' := by
      intro a b p q p' q' ha hb hab hp hq
      rcases ha.eq_or_lt with rfl | ha
      · rw [zero_add] at hab
        subst hab
        linarith
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp ha)
          (mul_le_mul_of_nonneg_left hq.le hb)
    intro z hz w hw a b ha hb hab
    refine ⟨fun i j hij => key ha hb hab (hz.1 hij) (hw.1 hij), fun i => ?_⟩
    have := key ha hb hab (hz.2 i) (hw.2 i)
    simpa using this
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact ((continuous_apply i).comp continuous_subtypeVal).rpow_const
      fun z => Or.inl (z.2.2 i).ne'

/-- Lemma 16 (`lem:vdm`): the determinant has constant sign on the region. -/
theorem vdm_sign {m : ℕ} {l : Fin m → ℝ} (hl : StrictMono l) :
    (∀ z ∈ region m, 0 < (vdm z l).det) ∨ ∀ z ∈ region m, (vdm z l).det < 0 := by
  by_contra! hcon
  obtain ⟨⟨z, hz, h1⟩, w, hw, h2⟩ := hcon
  obtain ⟨hc, hd⟩ := region_connected m l
  obtain ⟨u, hu, h0⟩ := hc.isPreconnected.intermediate_value hz hw hd ⟨h1, h2⟩
  exact vdm_ne_zero hl hu h0

/-- The generalized Vandermonde determinant is positive for `0 < z_1 < ⋯ < z_m` and
`λ_1 < ⋯ < λ_m`. -/
theorem vdm_pos {m : ℕ} {z l : Fin m → ℝ} (hz : StrictMono z) (hz0 : ∀ i, 0 < z i)
    (hl : StrictMono l) : 0 < (vdm z l).det := by
  let L : ℝ → Fin m → ℝ := fun t j => (1 - t) * l j + t * (j : ℕ)
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono (L t) := by
    intro t ht i j hij
    have h1 := hl hij
    have h2 : ((i : ℕ) : ℝ) < (j : ℕ) := Nat.cast_lt.2 hij
    change (1 - t) * l i + t * (i : ℕ) < (1 - t) * l j + t * (j : ℕ)
    rcases ht.1.eq_or_lt with rfl | h0
    · linarith
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 ht.2))
        (mul_lt_mul_of_pos_left h2 h0)
  have hcont : Continuous fun t => (vdm z (L t)).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact Continuous.rpow continuous_const (by fun_prop) fun t => Or.inl (hz0 i).ne'
  have h1 : 0 < (vdm z (L 1)).det := by
    have : vdm z (L 1) = Matrix.vandermonde z := by
      ext i j
      simp [vdm, L, Matrix.vandermonde_apply]
    rw [this, Matrix.det_vandermonde]
    exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
      sub_pos.2 (hz (Finset.mem_Ioi.1 hj))
  have h0 : L 0 = l := funext fun j => by simp [L]
  by_contra hneg
  rw [← h0] at hneg
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    ⟨not_lt.1 hneg, h1.le⟩
  exact vdm_ne_zero' (hL t ht).injective hz hz0 h

/-! ### Theorem 17 (`thm:St`) -/

/-- Proof of Theorem 17 (`thm:St`): the change of variables `z_j = s_{σ(j)}` gives
`∫_{Δ_{w_σ}} ∏_i s_i^{k_i-1} ds = ∫_Δ ∏_j z_j^{k_{σ(j)}-1} dz`. -/
theorem integral_change {m : ℕ} (k : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    ∫ s in deltaW σ, sPow k s = ∫ z in simplex 1 m, ∏ j, z j ^ (k (σ j) - 1) := by
  rw [IntegralModel.integral_deltaW]
  congr 1
  funext v
  rw [sPow, ← Equiv.prod_comp σ (fun i => v (σ.symm i) ^ (k i - 1))]
  simp

theorem integrableOn_simplex {m : ℕ} {F : (Fin m → ℝ) → ℝ} (hF : Continuous F) :
    IntegrableOn F (simplex 1 m) :=
  (hF.continuousOn.integrableOn_compact (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := 1))).mono_set
    fun _ hs => ⟨fun i => (hs.1 i).1.le, fun i => (hs.1 i).2.le⟩

/-- Proof of Theorem 17 (`thm:St`):
`∑_σ sgn(σ) ∫_{Δ_{w_σ}} s^{k-1} ds = ∫_Δ det(z_j^{k_l-1}) dz`. -/
theorem sum_sign_integral {m : ℕ} (k : Fin m → ℕ) :
    ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∫ s in deltaW σ, sPow k s =
      ∫ z in simplex 1 m, (Matrix.of fun j l : Fin m => z j ^ (k l - 1)).det := by
  simp only [integral_change, ← integral_const_mul]
  have hint : ∀ σ : Equiv.Perm (Fin m), IntegrableOn (fun z : Fin m → ℝ =>
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j, z j ^ (k (σ j) - 1)) (simplex 1 m) := fun σ =>
    integrableOn_simplex (by fun_prop)
  rw [← integral_finsetSum _ fun σ _ => hint σ]
  congr 1
  funext z
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- Proof of Theorem 17 (`thm:St`): if two of the `k_l` coincide, the determinant vanishes
identically. -/
theorem det_eq_zero {m : ℕ} {k : Fin m → ℕ} (hk : ¬ Function.Injective k) (z : Fin m → ℝ) :
    (Matrix.of fun j l : Fin m => z j ^ (k l - 1)).det = 0 := by
  simp only [Function.Injective, not_forall] at hk
  obtain ⟨i, j, hij, hne⟩ := hk
  exact Matrix.det_zero_of_column_eq hne fun a => by simp [hij]

/-- Proof of Theorem 17 (`thm:St`): if the `k_l` are pairwise distinct, the determinant has constant
sign and does not vanish on `Δ`. -/
theorem det_sign {m : ℕ} {k : Fin m → ℕ} (hk1 : ∀ i, 1 ≤ k i) (hk : Function.Injective k) :
    (∀ z ∈ simplex 1 m, 0 < (Matrix.of fun j l : Fin m => z j ^ (k l - 1)).det) ∨
      ∀ z ∈ simplex 1 m, (Matrix.of fun j l : Fin m => z j ^ (k l - 1)).det < 0 := by
  have hs : StrictMono (k ∘ Tuple.sort k) :=
    (Tuple.monotone_sort k).strictMono_of_injective (hk.comp (Tuple.sort k).injective)
  have hl : StrictMono fun i => ((k (Tuple.sort k i) - 1 : ℕ) : ℝ) := fun i j hij => by
    have h1 : k (Tuple.sort k i) < k (Tuple.sort k j) := hs hij
    have h2 := hk1 (Tuple.sort k i)
    exact Nat.cast_lt.2 (by omega)
  have hreg : ∀ z ∈ simplex 1 m, z ∈ region m := fun z hz => ⟨hz.2, fun i => (hz.1 i).1⟩
  have hdet : ∀ z : Fin m → ℝ, (vdm z fun i => ((k (Tuple.sort k i) - 1 : ℕ) : ℝ)).det =
      ((Equiv.Perm.sign (Tuple.sort k) : ℤ) : ℝ) *
        (Matrix.of fun j l : Fin m => z j ^ (k l - 1)).det := fun z => by
    rw [← Matrix.det_permute']
    congr 1
    ext i j
    simp [vdm]
  have hv := vdm_sign hl
  simp only [hdet] at hv
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Tuple.sort k)) with h | h <;>
    simp only [h, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
      Left.neg_pos_iff, Left.neg_neg_iff] at hv
  · exact hv.imp (fun h z hz => h z (hreg z hz)) fun h z hz => h z (hreg z hz)
  · exact hv.symm.imp (fun h z hz => h z (hreg z hz)) fun h z hz => h z (hreg z hz)

theorem volume_simplex_pos (m : ℕ) : 0 < volume (simplex 1 m) := by
  have h1 : deltaW (1 : Equiv.Perm (Fin m)) = simplex 1 m := rfl
  have h := Cyc.cw_one (1 : Equiv.Perm (Fin m))
  rw [h.1, h1] at h
  refine pos_iff_ne_zero.2 fun h0 => ?_
  rw [measureReal_def, h0] at h
  simp at h

theorem integral_simplex_pos {m : ℕ} {F : (Fin m → ℝ) → ℝ} (hF : Continuous F)
    (h : ∀ z ∈ simplex 1 m, 0 < F z) : 0 < ∫ z in simplex 1 m, F z := by
  have hmeas := IntegralModel.measurableSet_simplex 1 m
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun z hz => (h z hz).le))
    (integrableOn_simplex hF),
    inter_eq_self_of_subset_right fun z hz => Function.mem_support.2 (h z hz).ne']
  exact volume_simplex_pos m

/-- Proof of Theorem 17 (`thm:St`): the integral is non-zero iff the `k_l` are pairwise distinct. -/
theorem integral_det_ne_zero_iff {m : ℕ} {k : Fin m → ℕ} (hk1 : ∀ i, 1 ≤ k i) :
    ∫ z in simplex 1 m, (Matrix.of fun j l : Fin m => z j ^ (k l - 1)).det ≠ 0 ↔
      Function.Injective k := by
  constructor
  · intro h
    by_contra hk
    refine h ?_
    simp only [det_eq_zero hk, integral_zero]
  · intro hk
    have hc : Continuous fun z : Fin m → ℝ =>
        (Matrix.of fun j l : Fin m => z j ^ (k l - 1)).det :=
      Continuous.matrix_det (continuous_matrix fun i j => (continuous_apply i).pow _)
    rcases det_sign hk1 hk with h | h
    · exact (integral_simplex_pos hc h).ne'
    · have := integral_simplex_pos hc.neg fun z hz => neg_pos.2 (h z hz)
      simp only [Pi.neg_apply, integral_neg] at this
      exact (neg_pos.1 this).ne

theorem St_eq_poly {d m : ℕ} (x : Fin m ↪ (Lab d).Var) :
    St x = poly x fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ) := rfl

theorem sum_sign_ne_zero_iff {m : ℕ} {k : Fin m → ℕ} (hk1 : ∀ i, 1 ≤ k i) :
    ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ((∫ s in deltaW σ, sPow k s : ℝ) : ℂ) ≠ 0 ↔ Function.Injective k := by
  rw [← integral_det_ne_zero_iff hk1, ← sum_sign_integral, ← Complex.ofReal_ne_zero]
  push_cast
  rfl

/-- Proof of Theorem 17 (`thm:St`): `St_m` is a graded identity iff `K_n(r, …, r)` contains no `k`
with pairwise distinct entries. -/
theorem St_mem_iff_Kn {n : ℕ∞} {d m r : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var)
    (hx : ∀ i, deg (x i) = r) :
    St x ∈ T n d ↔ ∀ k ∈ Cyc.Kn n d fun _ : Fin m => r, ¬ Function.Injective k := by
  rw [St_eq_poly, Cyc.moment hm x _ hx]
  exact forall₂_congr fun k hk => by rw [← sum_sign_ne_zero_iff hk.1, not_not]

theorem sum_range_le {m : ℕ} {q : Fin m → ℕ} (hq : Function.Injective q) :
    ∑ i ∈ Finset.range m, i ≤ ∑ i, q i := by
  have hs : StrictMono (q ∘ Tuple.sort q) :=
    (Tuple.monotone_sort q).strictMono_of_injective (hq.comp (Tuple.sort q).injective)
  have hle : ∀ (j : ℕ) (hj : j < m), j ≤ q (Tuple.sort q ⟨j, hj⟩) := by
    intro j
    induction j with
    | zero => exact fun _ => Nat.zero_le _
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : q (Tuple.sort q ⟨j, by omega⟩) < q (Tuple.sort q ⟨j + 1, hj⟩) :=
        hs (Fin.mk_lt_mk.2 (Nat.lt_succ_self j))
      omega
  rw [← Equiv.sum_comp (Tuple.sort q) q, ← Fin.sum_univ_eq_sum_range (fun i => i) m]
  exact Finset.sum_le_sum fun i _ => hle i i.2

theorem sum_progression (d r m : ℕ) :
    ∑ i ∈ Finset.range m, (r + i * d) = m * r + d * m.choose 2 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.sum_mul,
    Finset.sum_range_id, Nat.choose_two_right, mul_comm d]

/-- Proof of Theorem 17 (`thm:St`): the smallest value of `|k|` for pairwise distinct
`k_i ∈ {r, r + d, r + 2d, …}` is `r + (r + d) + ⋯ + (r + (m-1)d) = mr + d binom(m, 2)`. -/
theorem isLeast_sum (d r m : ℕ) (hd : 1 ≤ d) :
    IsLeast {N : ℕ | ∃ k : Fin m → ℕ, Function.Injective k ∧ (∀ i, ∃ q, k i = r + q * d) ∧
      N = ∑ i, k i} (m * r + d * m.choose 2) ∧
    ∑ i ∈ Finset.range m, (r + i * d) = m * r + d * m.choose 2 := by
  refine ⟨⟨⟨fun i => r + i * d, fun i j h => ?_, fun i => ⟨i, rfl⟩, ?_⟩, ?_⟩,
    sum_progression d r m⟩
  · exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h))
  · rw [Fin.sum_univ_eq_sum_range (fun i => r + i * d) m, sum_progression]
  · rintro _ ⟨k, hk, hq, rfl⟩
    choose q hq using hq
    have hqi : Function.Injective q := fun i j h => hk (by rw [hq, hq, h])
    have h1 := sum_range_le hqi
    rw [Finset.sum_range_id, ← Nat.choose_two_right] at h1
    simp only [hq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.sum_mul]
    rw [mul_comm d]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right d h1) _

/-- Theorem 17 (`thm:St`): for `1 ≤ r ≤ d` the polynomial `St_m` in variables of degree `r̄` is a
graded identity of `NF_n` with the grading `Γ(d)` iff `mr + d m(m-1)/2 > n`. -/
theorem thm_St {n : ℕ∞} {d m r : ℕ} (hm : 1 ≤ m) (h1 : 1 ≤ r) (h2 : r ≤ d)
    (x : Fin m ↪ (Lab d).Var) (hx : ∀ i, deg (x i) = r) :
    St x ∈ T n d ↔ n < ((m * r + d * (m * (m - 1) / 2) : ℕ) : ℕ∞) := by
  have hd : 1 ≤ d := h1.trans h2
  obtain ⟨⟨hmem, hmin⟩, -⟩ := isLeast_sum d r m hd
  rw [St_mem_iff_Kn hm x hx, ← Nat.choose_two_right]
  constructor
  · intro h
    by_contra hle
    obtain ⟨k, hk, hq, hs⟩ := hmem
    refine h k ⟨fun i => ?_, fun i => ?_, ?_⟩ hk
    · obtain ⟨q, hq⟩ := hq i
      exact hq ▸ h1.trans (Nat.le_add_right _ _)
    · obtain ⟨q, hq⟩ := hq i
      rw [hq]
      exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).2 (by simp) |>.symm
    · rw [← hs]
      exact not_lt.1 hle
  · intro h k hk hinj
    refine absurd (h.trans_le (Nat.cast_le.2 (hmin ⟨k, hinj, fun i => ?_, rfl⟩)))
      (not_lt.2 hk.2.2)
    have hle := Cyc.rep_le h2 (hk.1 i) (hk.2.1 i)
    obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).1 (hk.2.1 i).symm
    exact ⟨q, by rw [mul_comm] at hq; omega⟩

/-- Theorem 17 (`thm:St`), "in particular": `NF_n` satisfies the standard identity `St_m` (with
respect to the trivial grading) iff `m(m+1)/2 > n`. -/
theorem thm_St_trivial {n : ℕ∞} {m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab 1).Var) :
    St x ∈ T n 1 ↔ n < ((m * (m + 1) / 2 : ℕ) : ℕ∞) := by
  rw [thm_St (r := 1) hm le_rfl le_rfl x fun _ => Subsingleton.elim _ _]
  have := Nat.triangle_succ m
  rw [Nat.add_sub_cancel, mul_comm] at this
  rw [this, mul_one, one_mul, add_comm]

/-- Theorem 17 (`thm:St`): the representative `r` of the degree has to be taken in `{1, …, d}`: for
`n = 3`, `d = 2`, `m = 1` and `r = 5` (so `r̄ = 1̄`) one has `mr + d m(m-1)/2 > n`, but `St_1 = x_1`
is not a graded identity. -/
theorem thm_St_range : ∃ x : Fin 1 ↪ (Lab 2).Var, (∀ i, deg (x i) = (5 : ℕ)) ∧
    (((3 : ℕ) : ℕ∞) < ((1 * 5 + 2 * (1 * (1 - 1) / 2) : ℕ) : ℕ∞)) ∧
      St x ∉ T ((3 : ℕ) : ℕ∞) 2 := by
  refine ⟨⟨fun _ => (((5 : ℕ) : ZMod 2), 0), fun _ _ _ => Subsingleton.elim _ _⟩, fun _ => rfl,
    Nat.cast_lt.2 (by norm_num), fun h => ?_⟩
  have := (thm_St (r := 1) le_rfl le_rfl (by norm_num) _ fun _ => by
    change ((5 : ℕ) : ZMod 2) = ((1 : ℕ) : ZMod 2)
    decide).1 h
  exact absurd (Nat.cast_lt.1 this) (by norm_num)

/-! ### The alternating part -/

/-- Section 2.2, after Theorem 17: the alternating sum detects pairwise distinct basis vectors:
`St_m(e_{k_1}, …, e_{k_m}) ≠ 0` iff the `k_i` are pairwise distinct and `|k| ≤ n`. -/
theorem St_e_ne_zero_iff {n : ℕ∞} {m : ℕ} (hm : 1 ≤ m) {k : Fin m → ℕ} (hk : ∀ i, 1 ≤ k i) :
    ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
        evalWord (List.ofFn fun j => (e (k (σ j)) : NF ℂ n)) ≠ 0 ↔
      Function.Injective k ∧ ((∑ i, k i : ℕ) : ℕ∞) ≤ n := by
  rw [Cyc.poly_e hm _ k hk, smul_ne_zero_iff, mul_ne_zero_iff, Cyc.e_ne_zero_iff hm k hk,
    sum_sign_ne_zero_iff hk]
  exact and_congr_left fun _ => and_iff_right (Cyc.coef_ne_zero k)

theorem word_succ {d m : ℕ} (y : Fin (m + 1) → (Lab d).Var) :
    word y = FreeZ.basis ℂ (PL d) (y 0, List.ofFn fun j : Fin m => y j.succ) := by
  rw [FreeZ.basis_eq_rnorm, List.map_ofFn, word, List.ofFn_succ]
  rfl

/-- The action of `S_m` on the multilinear monomials: `τ [x_{σ(1)} ⋯ x_{σ(m)}] =
[x_{τσ(1)} ⋯ x_{τσ(m)}]`. -/
theorem act_mono {d m : ℕ} (x : Fin m ↪ (Lab d).Var) (τ σ : Equiv.Perm (Fin m)) :
    act x τ (mono x σ) = mono x (τ * σ) := by
  cases m with
  | zero =>
    have h : ∀ ρ : Equiv.Perm (Fin 0), mono x ρ = 0 := fun ρ => by
      simp only [mono, word, List.ofFn_zero]
      rfl
    rw [h, h, map_zero]
  | succ m =>
    rw [mono, mono, word_succ, word_succ, act, FreeZ.evalLin_basis_var, List.map_ofFn,
      Equiv.Perm.viaEmbedding_apply]
    congr 3
    exact funext fun j => Equiv.Perm.viaEmbedding_apply _ _ _

/-- Section 2.2, after Theorem 17: the alternating part of `P_m(x_1, …, x_m)` is spanned by
`St_m ≠ 0`. -/
theorem Alt_eq_span {d m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var) :
    Alt x = Submodule.span ℂ {St x} ∧ St x ≠ 0 := by
  have hsign : ∀ σ τ : Equiv.Perm (Fin m), (((Equiv.Perm.sign (τ⁻¹ * σ) : ℤ) : ℂ)) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) := fun σ τ => by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
    push_cast
    rfl
  have hact : ∀ (τ : Equiv.Perm (Fin m)) (α : Equiv.Perm (Fin m) → ℂ),
      act x τ (poly x α) = poly x fun σ => α (τ⁻¹ * σ) := fun τ α => by
    rw [poly, map_sum, poly, ← Equiv.sum_comp (Equiv.mulLeft τ) fun σ => α (τ⁻¹ * σ) • mono x σ]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_smul, act_mono]
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  have hsm : ∀ (c : ℂ) (α : Equiv.Perm (Fin m) → ℂ), c • poly x α = poly x fun σ => c * α σ :=
    fun c α => by simp only [poly, Finset.smul_sum, smul_smul]
  have hmem : ∀ f, f ∈ Alt x ↔ f ∈ P x ∧ ∀ τ : Equiv.Perm (Fin m),
      act x τ f = ((Equiv.Perm.sign τ : ℤ) : ℂ) • f := fun f => by
    simp only [Alt, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  refine ⟨le_antisymm ?_ ?_, fun h => ?_⟩
  · intro f hf
    obtain ⟨hfP, hfτ⟩ := (hmem f).1 hf
    obtain ⟨α, h, -⟩ := (Cyc.mem_P_iff hm x f).1 hfP
    have h : f = poly x α := h
    subst h
    refine Submodule.mem_span_singleton.2 ⟨α 1, ?_⟩
    rw [St_eq_poly, hsm]
    congr 1
    funext τ
    have h1 := hfτ τ
    rw [hact, hsm] at h1
    have h2 := congrFun (Cyc.poly_injective hm x h1) τ
    simp only [inv_mul_cancel] at h2
    rw [h2, mul_right_comm, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_mul]
  · rw [Submodule.span_singleton_le_iff_mem, hmem]
    refine ⟨Cyc.poly_mem hm x _, fun τ => ?_⟩
    rw [St_eq_poly, hact, hsm]
    simp only [hsign]
  · have h0 : poly x 0 = 0 := by simp [poly]
    have := congrFun (Cyc.poly_injective hm x ((St_eq_poly x).symm.trans (h.trans h0.symm))) 1
    simp at this

/-- Section 2.2, after Theorem 17: the graded identities in the alternating part of the multilinear
component in variables of the same degree `r̄`: all of it if `mr + d m(m-1)/2 > n`, and only zero
otherwise. -/
theorem Alt_inf_T {n : ℕ∞} {d m r : ℕ} (hm : 1 ≤ m) (h1 : 1 ≤ r) (h2 : r ≤ d)
    (x : Fin m ↪ (Lab d).Var) (hx : ∀ i, deg (x i) = r) :
    (n < ((m * r + d * (m * (m - 1) / 2) : ℕ) : ℕ∞) → Alt x ≤ T n d) ∧
      (((m * r + d * (m * (m - 1) / 2) : ℕ) : ℕ∞) ≤ n → Alt x ⊓ T n d = ⊥) := by
  have hA := (Alt_eq_span hm x).1
  constructor
  · intro h
    rw [hA, Submodule.span_singleton_le_iff_mem]
    exact (thm_St hm h1 h2 x hx).2 h
  · intro h
    rw [hA, eq_bot_iff]
    rintro f ⟨hf, hfT⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
    by_cases hc : c = 0
    · rw [hc, zero_smul]
      exact Submodule.zero_mem _
    · exact absurd ((thm_St hm h1 h2 x hx).1 ((Submodule.smul_mem_iff _ hc).1 hfT))
        (not_lt.2 h)

end Std

end ZinbielGradedIdentities
