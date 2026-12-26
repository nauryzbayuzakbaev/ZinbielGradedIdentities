/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.SuperCyclic

/-!
# The model of `NF^s_∞` with an odd variable (Section 3.3)

* `SMod.SModel`: the superalgebra `𝓔 ⊕ 𝓞`, `𝓔 = u K[u]`, `𝓞 = θ K[u]`;
* Proposition 26 (`prop:supermodel`): `NF^s_∞ ≅ 𝓔 ⊕ 𝓞`;
* Lemma 27 (`lem:blocks`): the blocks of an admissible monomial, and the block structure `β(w)`;
* Proposition 28 (`prop:blockvalue`): the values of admissible monomials as integrals.
-/

open Polynomial Module MeasureTheory
open ZinbielGradings (IsGrading IsSuperalgebra IsZinbielSuperalgebra Grading koszulSign cNFs)

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

namespace SMod

open Chain (e)
open IntegralModel (PModel formalInt simplex wordPoly polyP)
open Sup (Adm)

/-! ### The superalgebra `𝓔 ⊕ 𝓞` -/

section Model

variable (K : Type*) [Field K]

/-- Section 3.3: the space `𝓔 ⊕ 𝓞`, where `𝓔 = u K[u]` and `𝓞 = θ K[u]`; the pair `(f, g)` is the
element `f + θ g`. -/
def SModel : Type _ := PModel K × K[X]

noncomputable instance : AddCommGroup (SModel K) := inferInstanceAs (AddCommGroup (PModel K × K[X]))
noncomputable instance : Module K (SModel K) := inferInstanceAs (Module K (PModel K × K[X]))

/-- The element `f` of `𝓔`. -/
noncomputable def ofE (f : PModel K) : SModel K := (f, 0)

/-- The element `θ g` of `𝓞`. -/
noncomputable def ofO (g : K[X]) : SModel K := (0, g)

/-- `∫_0^u p` as an element of `𝓔`. -/
noncomputable def intE : K[X] →ₗ[K] PModel K :=
  (formalInt K).codRestrict (polyP K) (IntegralModel.X_dvd_formalInt K)

/-- Section 3.3: the product of `𝓔 ⊕ 𝓞`:
`(f + θ g)(f' + θ g') = (∫_0^u (df/du) f' + ∫_0^u g g') + θ g f'`. -/
noncomputable instance : NonUnitalNonAssocRing (SModel K) where
  __ := (inferInstance : AddCommGroup (SModel K))
  mul x y := (x.1 * y.1 + intE K (x.2 * y.2), x.2 * PModel.toPoly K y.1)
  left_distrib x y z := Prod.ext
    (by
      change x.1 * (y.1 + z.1) + intE K (x.2 * (y.2 + z.2)) =
        (x.1 * y.1 + intE K (x.2 * y.2)) + (x.1 * z.1 + intE K (x.2 * z.2))
      rw [mul_add, mul_add, map_add]; abel)
    (mul_add x.2 (PModel.toPoly K y.1) (PModel.toPoly K z.1))
  right_distrib x y z := Prod.ext
    (by
      change (x.1 + y.1) * z.1 + intE K ((x.2 + y.2) * z.2) =
        (x.1 * z.1 + intE K (x.2 * z.2)) + (y.1 * z.1 + intE K (y.2 * z.2))
      rw [add_mul, add_mul, map_add]; abel)
    (add_mul x.2 y.2 (PModel.toPoly K z.1))
  zero_mul x := Prod.ext
    (by
      change (0 : PModel K) * x.1 + intE K ((0 : K[X]) * x.2) = 0
      rw [zero_mul, zero_mul, map_zero, add_zero])
    (zero_mul (PModel.toPoly K x.1))
  mul_zero x := Prod.ext
    (by
      change x.1 * (0 : PModel K) + intE K (x.2 * (0 : K[X])) = 0
      rw [mul_zero, mul_zero, map_zero, add_zero])
    (mul_zero x.2)

theorem mul_def (x y : SModel K) :
    x * y = (x.1 * y.1 + intE K (x.2 * y.2), x.2 * PModel.toPoly K y.1) := rfl

instance : IsScalarTower K (SModel K) (SModel K) := ⟨fun a x y => Prod.ext
  (by
    change (a • x.1) * y.1 + intE K ((a • x.2) * y.2) = a • (x.1 * y.1 + intE K (x.2 * y.2))
    rw [smul_mul_assoc, smul_mul_assoc, map_smul, smul_add])
  (smul_mul_assoc a x.2 (PModel.toPoly K y.1))⟩

instance : SMulCommClass K (SModel K) (SModel K) := ⟨fun a x y => Prod.ext
  (by
    change a • (x.1 * y.1 + intE K (x.2 * y.2)) = x.1 * (a • y.1) + intE K (x.2 * (a • y.2))
    rw [mul_smul_comm, mul_smul_comm, map_smul, smul_add])
  (mul_smul_comm a x.2 (PModel.toPoly K y.1)).symm⟩

/-- The parity of `𝓔 ⊕ 𝓞`: the even part is `𝓔`, the odd part is `𝓞`. -/
def parity (p : ZMod 2) : Submodule K (SModel K) where
  carrier := {x | (p = 0 → x.2 = 0) ∧ (p = 1 → x.1 = 0)}
  add_mem' {x y} hx hy := ⟨fun h => by
      change x.2 + y.2 = 0
      rw [hx.1 h, hy.1 h, add_zero], fun h => by
      change x.1 + y.1 = 0
      rw [hx.2 h, hy.2 h, add_zero]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' c x hx := ⟨fun h => by
      change c • x.2 = 0
      rw [hx.1 h, smul_zero], fun h => by
      change c • x.1 = 0
      rw [hx.2 h, smul_zero]⟩

/-- Section 3.3: the four products in `𝓔 ⊕ 𝓞`: `f · g = ∫_0^u (df/du) g`, `(θ f) · g = θ f g`,
`f · (θ g) = 0`, `(θ f) · (θ g) = ∫_0^u f g`. -/
theorem products (f g : PModel K) (p q : K[X]) :
    ofE K f * ofE K g = ofE K (f * g) ∧
      PModel.toPoly K (f * g) = formalInt K (derivative (PModel.toPoly K f) * PModel.toPoly K g) ∧
      ofO K p * ofE K g = ofO K (p * PModel.toPoly K g) ∧
      ofE K f * ofO K q = 0 ∧
      ofO K p * ofO K q = ofE K (intE K (p * q)) ∧
      PModel.toPoly K (intE K (p * q)) = formalInt K (p * q) := by
  refine ⟨Prod.ext ?_ (zero_mul _), rfl, Prod.ext ?_ rfl, Prod.ext ?_ (zero_mul _),
    Prod.ext ?_ (mul_zero _), rfl⟩
  · change f * g + intE K (0 * 0) = f * g
    rw [zero_mul, map_zero, add_zero]
  · change (0 : PModel K) * g + intE K (p * 0) = 0
    rw [zero_mul, mul_zero, map_zero, add_zero]
  · change f * (0 : PModel K) + intE K (0 * q) = 0
    rw [zero_mul, mul_zero, map_zero, add_zero]
  · change (0 : PModel K) * 0 + intE K (p * q) = intE K (p * q)
    rw [zero_mul, zero_add]

/-! ### Proposition 26 (`prop:supermodel`) -/

variable [CharZero K]

omit [CharZero K] in
theorem ofE_smul (c : K) (f : PModel K) : ofE K (c • f) = c • ofE K f :=
  Prod.ext rfl (smul_zero c).symm

omit [CharZero K] in
theorem ofO_smul (c : K) (g : K[X]) : ofO K (c • g) = c • ofO K g :=
  Prod.ext (smul_zero c).symm rfl

theorem choose_div (k l : ℕ) : ((k.factorial : K)⁻¹ * (l.factorial : K)⁻¹) =
    ((k + l).choose l : K) * ((k + l).factorial : K)⁻¹ := by
  have h : ((k + l).choose l * k.factorial * l.factorial : ℕ) = (k + l).factorial :=
    Nat.add_choose_mul_factorial_mul_factorial k l
  have h1 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : (l.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : ((k + l).choose l : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  rw [← h]
  push_cast
  field_simp

/-- Proof of Proposition 26 (`prop:supermodel`): the four types of products of the elements `u^k/k!`
and `θ u^k/k!`. -/
theorem product_types (k l : ℕ) :
    (1 ≤ k → 1 ≤ l → ofE K (PModel.mon K k) * ofE K (PModel.mon K l) =
      ((k + l - 1).choose l : K) • ofE K (PModel.mon K (k + l))) ∧
    (1 ≤ l → ofO K (C ((k.factorial : K)⁻¹) * X ^ k) * ofE K (PModel.mon K l) =
      ((k + l).choose k : K) • ofO K (C (((k + l).factorial : K)⁻¹) * X ^ (k + l))) ∧
    (1 ≤ k → ofE K (PModel.mon K k) * ofO K (C ((l.factorial : K)⁻¹) * X ^ l) = 0) ∧
    ofO K (C ((k.factorial : K)⁻¹) * X ^ k) * ofO K (C ((l.factorial : K)⁻¹) * X ^ l) =
      ((k + l).choose l : K) • ofE K (PModel.mon K (k + l + 1)) ∧
    formalInt K (C ((k.factorial : K)⁻¹) * X ^ k * (C ((l.factorial : K)⁻¹) * X ^ l)) =
      C ((((k + l + 1 : ℕ) : K) * k.factorial * l.factorial)⁻¹) * X ^ (k + l + 1) := by
  have hprod : C ((k.factorial : K)⁻¹) * X ^ k * (C ((l.factorial : K)⁻¹) * X ^ l) =
      C ((k.factorial : K)⁻¹ * (l.factorial : K)⁻¹) * X ^ (k + l) := by
    rw [C_mul, pow_add]; ring
  have hint : formalInt K (C ((k.factorial : K)⁻¹) * X ^ k * (C ((l.factorial : K)⁻¹) * X ^ l)) =
      C ((((k + l + 1 : ℕ) : K) * k.factorial * l.factorial)⁻¹) * X ^ (k + l + 1) := by
    rw [hprod, IntegralModel.formalInt_C_mul_X_pow]
    congr 2
    push_cast
    rw [mul_inv, mul_inv]
    ring
  refine ⟨fun hk hl => ?_, fun hl => ?_, fun _ => (products K _ 0 0 _).2.2.2.1, ?_, hint⟩
  · rw [(products K _ _ 0 0).1, PModel.mon_mul_mon K hk hl, ofE_smul]
  · rw [(products K 0 _ _ 0).2.2.1, PModel.toPoly_mon K hl, hprod, choose_div, Nat.choose_symm_add,
      ← ofO_smul, smul_eq_C_mul, ← mul_assoc, ← C_mul]
  · rw [(products K 0 0 _ _).2.2.2.2.1, ← ofE_smul]
    congr 1
    apply PModel.toPoly_injective K
    rw [(products K 0 0 _ _).2.2.2.2.2, hprod, IntegralModel.formalInt_C_mul_X_pow, choose_div,
      PModel.toPoly_smul, PModel.toPoly_mon K (by omega), smul_eq_C_mul, ← mul_assoc, ← C_mul,
      Nat.factorial_succ (k + l)]
    congr 2
    push_cast
    rw [mul_inv]
    ring

/-- The indices: `a ≥ 1` corresponds to `2a`, and `a ≥ 0` to `2a + 1`. -/
def idxEquiv : Idx ⊤ ⊕ ℕ ≃ Idx ⊤ where
  toFun := Sum.elim (fun a => ⟨2 * a.1, by have := a.2.1; omega, le_top⟩)
    fun a => ⟨2 * a + 1, by omega, le_top⟩
  invFun k := if h : k.1 % 2 = 0 then .inl ⟨k.1 / 2, by have := k.2.1; omega, le_top⟩
    else .inr (k.1 / 2)
  left_inv := by
    rintro (a | a)
    · simp
    · have : ¬ (2 * a + 1) % 2 = 0 := by omega
      refine (dite_eq_right this).trans ?_
      exact congrArg Sum.inr (show (2 * a + 1) / 2 = a by omega)
  right_inv k := by
    apply Subtype.ext
    by_cases h : k.1 % 2 = 0
    · simp only [h, dite_true, Sum.elim_inl]
      omega
    · simp only [h, dite_false, Sum.elim_inr]
      omega

/-- The basis `u^a/a!`, `θ u^a/a!` of `𝓔 ⊕ 𝓞`, indexed by the disjoint union. -/
noncomputable def basisS₀ : Basis (Idx ⊤ ⊕ ℕ) K (PModel K × K[X]) :=
  (PModel.basisP K).prod ((basisMonomials K).unitsSMul fun k =>
    Units.mk0 ((k.factorial : K)⁻¹) (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))))

/-- The basis `u^a/a!`, `θ u^a/a!` of `𝓔 ⊕ 𝓞`. -/
noncomputable def basisS : Basis (Idx ⊤) K (SModel K) :=
  (show Basis (Idx ⊤ ⊕ ℕ) K (SModel K) from basisS₀ K).reindex idxEquiv

theorem basisS_apply (i : Idx ⊤ ⊕ ℕ) : basisS K (idxEquiv i) = basisS₀ K i :=
  (Basis.reindex_apply _ _ _).trans (congrArg _ (Equiv.symm_apply_apply _ _))

/-- The linear isomorphism of Proposition 26 (`prop:supermodel`). -/
noncomputable def isoLin : NFs K ⊤ ≃ₗ[K] SModel K :=
  (Chain.basis K cNFs ⊤).equiv (basisS K) (Equiv.refl _)

theorem isoLin_even {a : ℕ} (ha : 1 ≤ a) : isoLin K (e (2 * a)) = ofE K (PModel.mon K a) := by
  have h : idxEquiv (.inl ⟨a, ha, le_top⟩) = ⟨2 * a, by omega, le_top⟩ := rfl
  rw [show (e (2 * a) : NFs K ⊤) = Chain.basis K cNFs ⊤ ⟨2 * a, by omega, le_top⟩ from
      Chain.e_eq_basis (⟨2 * a, by omega, le_top⟩ : Idx ⊤), isoLin, Basis.equiv_apply,
    Equiv.refl_apply, ← h, basisS_apply]
  refine (Basis.prod_apply _ _ _).trans ?_
  change ((PModel.basisP K) ⟨a, ha, le_top⟩, (0 : K[X])) = _
  rw [PModel.basisP, Basis.mk_apply]
  rfl

theorem isoLin_odd (a : ℕ) :
    isoLin K (e (2 * a + 1)) = ofO K (C ((a.factorial : K)⁻¹) * X ^ a) := by
  have h : idxEquiv (.inr a) = ⟨2 * a + 1, by omega, le_top⟩ := rfl
  rw [show (e (2 * a + 1) : NFs K ⊤) = Chain.basis K cNFs ⊤ ⟨2 * a + 1, by omega, le_top⟩ from
      Chain.e_eq_basis (⟨2 * a + 1, by omega, le_top⟩ : Idx ⊤), isoLin, Basis.equiv_apply,
    Equiv.refl_apply, ← h, basisS_apply]
  refine (Basis.prod_apply _ _ _).trans ?_
  change ((0 : PModel K), (basisMonomials K).unitsSMul _ a) = _
  refine Prod.ext rfl ?_
  change (basisMonomials K).unitsSMul _ a = C ((a.factorial : K)⁻¹) * X ^ a
  rw [Basis.unitsSMul_apply, coe_basisMonomials, C_mul_X_pow_eq_monomial]
  change (a.factorial : K)⁻¹ • monomial a (1 : K) = _
  rw [smul_monomial, smul_eq_mul, mul_one]

theorem isoLin_mul (x y : NFs K ⊤) : isoLin K (x * y) = isoLin K x * isoLin K y := by
  have : (Chain.mulLin K cNFs ⊤).compr₂ (isoLin K).toLinearMap =
      (LinearMap.mul K (SModel K)).compl₁₂ (isoLin K).toLinearMap (isoLin K).toLinearMap := by
    refine Chain.bilin_ext fun i j hi hj => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.mul_apply']
    rw [← Chain.mul_def]
    change isoLin K ((e i : NFs K ⊤) * e j) = _
    rw [NFs.e_mul_e K ⊤ hi hj, map_smul]
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩ <;> rcases Nat.even_or_odd' j with ⟨l, rfl | rfl⟩
    · have hk : 1 ≤ k := by omega
      have hl : 1 ≤ l := by omega
      rw [c_even_even k l hk hl, isoLin_even K hk, isoLin_even K hl,
        (product_types K k l).1 hk hl, ← mul_add, isoLin_even K (by omega)]
    · have hk : 1 ≤ k := by omega
      rw [c_even_odd k l hk, Nat.cast_zero, zero_smul, isoLin_even K hk, isoLin_odd,
        (product_types K k l).2.2.1 hk]
    · have hl : 1 ≤ l := by omega
      rw [c_odd_even k l hl, isoLin_odd, isoLin_even K hl, (product_types K k l).2.1 hl,
        show 2 * k + 1 + 2 * l = 2 * (k + l) + 1 by ring, isoLin_odd]
    · rw [c_odd_odd k l, isoLin_odd, isoLin_odd, (product_types K k l).2.2.2.1,
        show 2 * k + 1 + (2 * l + 1) = 2 * (k + l + 1) by ring, isoLin_even K (by omega)]
  exact LinearMap.congr_fun₂ this x y

/-- The isomorphism of Proposition 26 (`prop:supermodel`). -/
noncomputable def iso : NFs K ⊤ ≃ₐ[K] SModel K :=
  { isoLin K with map_mul' := isoLin_mul K, map_smul' := (isoLin K).map_smul }

theorem iso_mem {p : ZMod 2} {x : NFs K ⊤} (hx : x ∈ NFs.parity K ⊤ p) :
    isoLin K x ∈ parity K p := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul c x _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    rcases Nat.even_or_odd' k with ⟨a, rfl | rfl⟩
    · have hp : p = 0 := hk.symm.trans (ZMod.natCast_eq_zero_iff_even.2 (even_two_mul a))
      subst hp
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · rw [mul_zero, Chain.e_eq_zero (Or.inl rfl), map_zero]
        exact Submodule.zero_mem _
      · rw [isoLin_even K ha]
        exact ⟨fun _ => rfl, fun h => absurd h zero_ne_one⟩
    · have hp : p = 1 := hk.symm.trans (ZMod.natCast_eq_one_iff_odd.2 (odd_two_mul_add_one a))
      subst hp
      rw [isoLin_odd]
      exact ⟨fun h => absurd h one_ne_zero, fun _ => rfl⟩

omit [CharZero K] in
theorem exists_parts (x : NFs K ⊤) :
    ∃ x₀ ∈ NFs.parity K ⊤ 0, ∃ x₁ ∈ NFs.parity K ⊤ 1, x = x₀ + x₁ := by
  have hx : x ∈ Submodule.span K {x | ∃ k : ℕ, 1 ≤ k ∧ x = (e k : NFs K ⊤)} := by
    rw [show Submodule.span K {x | ∃ k : ℕ, 1 ≤ k ∧ x = (e k : NFs K ⊤)} = ⊤ from
      Chain.span_e_eq_top]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, (add_zero 0).symm⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h1
    obtain ⟨c, hc, d, hd, rfl⟩ := h2
    exact ⟨a + c, Submodule.add_mem _ ha hc, b + d, Submodule.add_mem _ hb hd,
      add_add_add_comm a b c d⟩
  | smul c x _ h1 =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h1
    exact ⟨c • a, Submodule.smul_mem _ _ ha, c • b, Submodule.smul_mem _ _ hb, smul_add c a b⟩
  | mem x hx =>
    obtain ⟨k, -, rfl⟩ := hx
    have hk : (e k : NFs K ⊤) ∈ NFs.parity K ⊤ (k : ZMod 2) := Chain.e_mem_superParity k
    rcases Nat.even_or_odd k with h | h
    · rw [ZMod.natCast_eq_zero_iff_even.2 h] at hk
      exact ⟨_, hk, 0, Submodule.zero_mem _, (add_zero _).symm⟩
    · rw [ZMod.natCast_eq_one_iff_odd.2 h] at hk
      exact ⟨0, Submodule.zero_mem _, _, hk, (zero_add _).symm⟩

theorem iso_mem_iff (p : ZMod 2) (x : NFs K ⊤) :
    isoLin K x ∈ parity K p ↔ x ∈ NFs.parity K ⊤ p := by
  refine ⟨fun h => ?_, iso_mem K⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_parts K x
  have ha' : (isoLin K a).2 = 0 := (iso_mem K ha).1 rfl
  have hb' : (isoLin K b).1 = 0 := (iso_mem K hb).2 rfl
  rw [map_add] at h
  rcases Sup.zmod2 p with rfl | rfl
  · have h1 : (isoLin K a).2 + (isoLin K b).2 = 0 := h.1 rfl
    rw [ha', zero_add] at h1
    have h2 : b = 0 := (isoLin K).map_eq_zero_iff.1 (Prod.ext hb' h1)
    rwa [h2, add_zero]
  · have h1 : (isoLin K a).1 + (isoLin K b).1 = 0 := h.2 rfl
    rw [hb', add_zero] at h1
    have h2 : a = 0 := (isoLin K).map_eq_zero_iff.1 (Prod.ext h1 ha')
    rwa [h2, zero_add]

/-- Proposition 26 (`prop:supermodel`): `e_{2a} ↦ u^a/a!` (`a ≥ 1`), `e_{2a+1} ↦ θ u^a/a!`
(`a ≥ 0`) is an isomorphism of the superalgebra `NF^s_∞` onto `𝓔 ⊕ 𝓞`. -/
theorem prop_supermodel : ∃ φ : NFs K ⊤ ≃ₐ[K] SModel K,
    (∀ a, 1 ≤ a → φ (e (2 * a)) = ofE K (PModel.mon K a) ∧
      PModel.toPoly K (PModel.mon K a) = C ((a.factorial : K)⁻¹) * X ^ a) ∧
    (∀ a, φ (e (2 * a + 1)) = ofO K (C ((a.factorial : K)⁻¹) * X ^ a)) ∧
    ∀ p x, φ x ∈ parity K p ↔ x ∈ NFs.parity K ⊤ p :=
  ⟨iso K, fun _ ha => ⟨isoLin_even K ha, PModel.toPoly_mon K ha⟩, isoLin_odd K, iso_mem_iff K⟩

/-- Proposition 26 (`prop:supermodel`): `𝓔 ⊕ 𝓞` is a Zinbiel superalgebra. -/
theorem isZinbielSuperalgebra : IsZinbielSuperalgebra (parity K) := by
  have hP := NFs.isZinbielSuperalgebra K ⊤
  have hsurj : ∀ y, ∃ x, isoLin K x = y := (isoLin K).surjective
  refine ⟨?_, ?_⟩
  · have h := (transport (NFs.Gam K ⊤ 2) (iso K) (iso_mem_iff K)).isGrading
    have he : (transport (NFs.Gam K ⊤ 2) (iso K) (iso_mem_iff K)).comp = parity K := by
      funext p
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact iso_mem K hx
      · intro hy
        obtain ⟨x, rfl⟩ := hsurj y
        exact ⟨x, (iso_mem_iff K p x).1 hy, rfl⟩
    rwa [he] at h
  · intro i j k x y z hx hy hz
    obtain ⟨x, rfl⟩ := hsurj x
    obtain ⟨y, rfl⟩ := hsurj y
    obtain ⟨z, rfl⟩ := hsurj z
    have h := hP.zinbiel ((iso_mem_iff K i x).1 hx) ((iso_mem_iff K j y).1 hy)
      ((iso_mem_iff K k z).1 hz)
    have h' := congrArg (isoLin K) h
    rwa [map_add, map_zsmul, isoLin_mul, isoLin_mul, isoLin_mul, isoLin_mul, isoLin_mul,
      isoLin_mul] at h'

omit [CharZero K] in
/-- Proof of Proposition 26 (`prop:supermodel`): `NF^s_∞` is a Zinbiel superalgebra. -/
theorem NFs_top_isZinbielSuperalgebra : IsZinbielSuperalgebra (NFs.parity K ⊤) :=
  NFs.isZinbielSuperalgebra K ⊤

end Model

/-- Proposition 26 (`prop:supermodel`) over `ℂ`. -/
theorem prop_supermodel_complex : IsZinbielSuperalgebra (parity ℂ) ∧
    ∃ φ : NFs ℂ ⊤ ≃ₐ[ℂ] SModel ℂ,
      (∀ a, 1 ≤ a → φ (e (2 * a)) = ofE ℂ (PModel.mon ℂ a)) ∧
      (∀ a, φ (e (2 * a + 1)) = ofO ℂ (C ((a.factorial : ℂ)⁻¹) * X ^ a)) ∧
      ∀ p x, φ x ∈ parity ℂ p ↔ x ∈ NFs.parity ℂ ⊤ p := by
  obtain ⟨φ, h1, h2, h3⟩ := prop_supermodel ℂ
  exact ⟨isZinbielSuperalgebra ℂ, φ, fun a ha => (h1 a ha).1, h2, h3⟩

/-! ### Lemma 27 (`lem:blocks`) -/

section Blocks

variable {Y : Type*}

/-- A block: a letter `y`, or a pair `(y, y')` of adjacent letters. -/
abbrev Blk (Y : Type*) : Type _ := Y ⊕ (Y × Y)

/-- The letters of a block. -/
def Blk.letters : Blk Y → List Y
  | .inl y => [y]
  | .inr q => [q.1, q.2]

/-- A block is an even letter or a pair of odd letters. -/
def Blk.Ok (par : Y → ZMod 2) : Blk Y → Prop
  | .inl y => par y = 0
  | .inr q => par q.1 = 1 ∧ par q.2 = 1

/-- The word with the leading letter `o` (possibly absent) and the blocks `bs`. -/
def word (o : Option Y) (bs : List (Blk Y)) : List Y := o.toList ++ bs.flatMap Blk.letters

/-- The leading letter is odd, every block is an even letter or a pair of odd letters. -/
def IsStr (par : Y → ZMod 2) (o : Option Y) (bs : List (Blk Y)) : Prop :=
  (∀ y ∈ o, par y = 1) ∧ ∀ b ∈ bs, Blk.Ok par b

/-- Proof of Lemma 27 (`lem:blocks`): `o_{2t} = o_{2t-1} - 1`: if the letter `y_j` is odd, `j > 1`,
and the number of odd letters after it is even, then `y_{j-1}` is odd (here the positions are
counted from zero, `j = i + 1`); after `y_{j-1}` there is an odd number of odd letters. -/
theorem pair_adjacent {ps : List (ZMod 2)} (h : Adm ps) {i : ℕ} (hi : ps[i + 1]? = some 1)
    (he : Even ((ps.drop (i + 2)).count 1)) :
    ps[i]? = some 1 ∧ Odd ((ps.drop (i + 1)).count 1) := by
  have hi1 : i + 1 < ps.length := (List.getElem?_eq_some_iff.1 hi).1
  have hd : ps.drop (i + 1) = 1 :: ps.drop (i + 2) := by
    rw [List.drop_eq_getElem_cons hi1, (List.getElem?_eq_some_iff.1 hi).2]
  have hodd : Odd ((ps.drop (i + 1)).count 1) := by
    rw [hd, List.count_cons_self]
    exact he.add_one
  refine ⟨?_, hodd⟩
  have hi0 : i < ps.length := by omega
  rw [List.getElem?_eq_getElem hi0]
  rcases Sup.zmod2 ps[i] with h0 | h0
  · exact absurd (h i hi1 (by rw [List.getElem?_eq_getElem hi0, h0])) (Nat.not_even_iff_odd.2 hodd)
  · rw [h0]

theorem count_blocks {par : Y → ZMod 2} {bs : List (Blk Y)} (h : ∀ b ∈ bs, Blk.Ok par b) :
    Even (((bs.flatMap Blk.letters).map par).count 1) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have h1 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hb := h b (List.mem_cons_self ..)
    rw [List.flatMap_cons, List.map_append, List.count_append]
    refine Even.add ?_ h1
    rcases b with y | ⟨y, z⟩
    · have : par y = 0 := hb
      simp [Blk.letters, this]
    · obtain ⟨h1, h2⟩ : par y = 1 ∧ par z = 1 := hb
      simp [Blk.letters, h1, h2]

theorem adm_blocks {par : Y → ZMod 2} {bs : List (Blk Y)} (h : ∀ b ∈ bs, Blk.Ok par b) :
    Adm ((bs.flatMap Blk.letters).map par) := by
  induction bs with
  | nil => exact Sup.adm_nil
  | cons b bs ih =>
    have hbs : ∀ b ∈ bs, Blk.Ok par b := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hb := h b (List.mem_cons_self ..)
    rcases b with y | ⟨y, z⟩
    · exact Sup.adm_cons.2 ⟨fun _ => count_blocks hbs, ih hbs⟩
    · obtain ⟨h1, h2⟩ : par y = 1 ∧ par z = 1 := hb
      exact Sup.adm_cons.2 ⟨fun h => absurd (h1.symm.trans h) one_ne_zero,
        Sup.adm_cons.2 ⟨fun h => absurd (h2.symm.trans h) one_ne_zero, ih hbs⟩⟩

theorem lead_iff {par : Y → ZMod 2} {o : Option Y} {bs : List (Blk Y)}
    (h : IsStr par o bs) : o.isSome ↔ Odd (((word o bs).map par).count 1) := by
  have h1 := count_blocks h.2
  cases o with
  | none =>
    rw [show word none bs = bs.flatMap Blk.letters from rfl]
    simpa using h1
  | some y =>
    have hy : par y = 1 := h.1 y rfl
    rw [show word (some y) bs = y :: bs.flatMap Blk.letters from rfl, List.map_cons, hy,
      List.count_cons_self]
    simpa using h1.add_one

/-- Lemma 27 (`lem:blocks`): a monomial is admissible iff it is a leading odd letter (possibly
absent) followed by a sequence of blocks, each block being either an even letter or a pair of
adjacent odd letters. -/
theorem lem_blocks (par : Y → ZMod 2) (w : List Y) :
    Adm (w.map par) ↔ ∃ o bs, IsStr par o bs ∧ w = word o bs := by
  constructor
  · intro h
    induction w with
    | nil => exact ⟨none, [], ⟨fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩, rfl⟩
    | cons y w ih =>
      obtain ⟨h1, h2⟩ := Sup.adm_cons.1 h
      obtain ⟨o, bs, hs, rfl⟩ := ih h2
      rcases Sup.zmod2 (par y) with hy | hy
      · have ho : o = none := by
          have := (lead_iff hs).not.2 (Nat.not_odd_iff_even.2 (h1 hy))
          simpa using this
        subst ho
        exact ⟨none, .inl y :: bs, ⟨fun _ h => absurd h (by simp), fun b hb => by
          rcases List.mem_cons.1 hb with rfl | hb
          · exact hy
          · exact hs.2 b hb⟩, rfl⟩
      · cases o with
        | none =>
          exact ⟨some y, bs, ⟨fun z hz => by cases hz; exact hy, hs.2⟩, rfl⟩
        | some z =>
          exact ⟨none, .inr (y, z) :: bs, ⟨fun _ h => absurd h (by simp), fun b hb => by
            rcases List.mem_cons.1 hb with rfl | hb
            · exact ⟨hy, hs.1 z rfl⟩
            · exact hs.2 b hb⟩, rfl⟩
  · rintro ⟨o, bs, hs, rfl⟩
    cases o with
    | none => exact adm_blocks hs.2
    | some y =>
      have hy : par y = 1 := hs.1 y rfl
      exact Sup.adm_cons.2 ⟨fun h => absurd (hy.symm.trans h) one_ne_zero, adm_blocks hs.2⟩

/-- Lemma 27 (`lem:blocks`): the leading odd letter is present iff the number of odd letters is
odd. -/
theorem lem_blocks_lead {par : Y → ZMod 2} {o : Option Y} {bs : List (Blk Y)}
    (h : IsStr par o bs) : o.isSome ↔ Odd (((word o bs).map par).count 1) := lead_iff h

theorem flat_unique {par : Y → ZMod 2} {bs bs' : List (Blk Y)}
    (h : ∀ b ∈ bs, Blk.Ok par b) (h' : ∀ b ∈ bs', Blk.Ok par b)
    (he : bs.flatMap Blk.letters = bs'.flatMap Blk.letters) : bs = bs' := by
  induction bs generalizing bs' with
  | nil =>
    cases bs' with
    | nil => rfl
    | cons b bs' => rcases b with y | ⟨y, z⟩ <;> simp [Blk.letters] at he
  | cons b bs ih =>
    have hbs : ∀ b ∈ bs, Blk.Ok par b := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hb := h b (List.mem_cons_self ..)
    cases bs' with
    | nil => rcases b with y | ⟨y, z⟩ <;> simp [Blk.letters] at he
    | cons b' bs' =>
      have hbs' : ∀ b ∈ bs', Blk.Ok par b := fun b hb => h' b (List.mem_cons_of_mem _ hb)
      have hb' := h' b' (List.mem_cons_self ..)
      rcases b with y | ⟨y, z⟩ <;> rcases b' with y' | ⟨y', z'⟩
      · obtain ⟨rfl, h2⟩ := List.cons.inj
          (show y :: bs.flatMap Blk.letters = y' :: bs'.flatMap Blk.letters from he)
        rw [ih hbs hbs' h2]
      · obtain ⟨rfl, -⟩ := List.cons.inj
          (show y :: bs.flatMap Blk.letters = y' :: z' :: bs'.flatMap Blk.letters from he)
        exact absurd ((show par y = 0 from hb).symm.trans (show par y = 1 from hb'.1)) zero_ne_one
      · obtain ⟨rfl, -⟩ := List.cons.inj
          (show y :: z :: bs.flatMap Blk.letters = y' :: bs'.flatMap Blk.letters from he)
        exact absurd ((show par y = 0 from hb').symm.trans (show par y = 1 from hb.1)) zero_ne_one
      · obtain ⟨rfl, h2⟩ := List.cons.inj
          (show y :: z :: bs.flatMap Blk.letters = y' :: z' :: bs'.flatMap Blk.letters from he)
        obtain ⟨rfl, h3⟩ := List.cons.inj h2
        rw [ih hbs hbs' h3]

/-- The leading letter and the blocks are determined by the word. -/
theorem blocks_unique {par : Y → ZMod 2} {o o' : Option Y} {bs bs' : List (Blk Y)}
    (h : IsStr par o bs) (h' : IsStr par o' bs') (he : word o bs = word o' bs') :
    o = o' ∧ bs = bs' := by
  have h1 := lead_iff h
  rw [he, ← lead_iff h'] at h1
  cases o with
  | none =>
    cases o' with
    | none => exact ⟨rfl, flat_unique h.2 h'.2 he⟩
    | some y => simp at h1
  | some y =>
    cases o' with
    | none => simp at h1
    | some y' =>
      obtain ⟨rfl, h2⟩ := List.cons.inj
        (show y :: bs.flatMap Blk.letters = y' :: bs'.flatMap Blk.letters from he)
      exact ⟨rfl, flat_unique h.2 h'.2 h2⟩

/-- The blocks, where the pairs are regarded as unordered pairs. -/
def unord (bs : List (Blk Y)) : List (Y ⊕ Sym2 Y) := bs.map (Sum.map id fun q => s(q.1, q.2))

open Classical in
/-- Section 3.3: the block structure `β(w)` of an admissible monomial: the leading odd letter (or
nothing) and the sequence of blocks, each pair being regarded as an unordered pair. -/
noncomputable def beta (par : Y → ZMod 2) (w : List Y) : Option Y × List (Y ⊕ Sym2 Y) :=
  if h : ∃ q : Option Y × List (Blk Y), IsStr par q.1 q.2 ∧ w = word q.1 q.2 then
    (h.choose.1, unord h.choose.2) else (none, [])

theorem beta_word {par : Y → ZMod 2} {o : Option Y} {bs : List (Blk Y)} (h : IsStr par o bs) :
    beta par (word o bs) = (o, unord bs) := by
  have hex : ∃ q : Option Y × List (Blk Y), IsStr par q.1 q.2 ∧ word o bs = word q.1 q.2 :=
    ⟨(o, bs), h, rfl⟩
  obtain ⟨h1, h2⟩ := blocks_unique h hex.choose_spec.1 hex.choose_spec.2
  rw [beta, dite_eq_left hex, ← h1, ← h2]

/-- The blocks `b`, `b'` differ at most in the order of the letters inside a pair. -/
def SwapRel (b b' : Blk Y) : Prop := b' = b ∨ ∃ y z, b = .inr (y, z) ∧ b' = .inr (z, y)

theorem swapRel_iff (b b' : Blk Y) : SwapRel b b' ↔
    (Sum.map id (fun q => s(q.1, q.2)) b : Y ⊕ Sym2 Y) = Sum.map id (fun q => s(q.1, q.2)) b' := by
  constructor
  · rintro (rfl | ⟨y, z, rfl, rfl⟩)
    · rfl
    · exact congrArg Sum.inr Sym2.eq_swap
  · intro h
    rcases b with y | ⟨y, z⟩ <;> rcases b' with y' | ⟨y', z'⟩
    · exact Or.inl (congrArg Sum.inl (Sum.inl.inj h).symm)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · rcases Sym2.eq_iff.1 (Sum.inr.inj h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (by rw [show y = y' from h1, show z = z' from h2])
      · exact Or.inr ⟨y, z, rfl, by rw [show y = z' from h1, show z = y' from h2]⟩

theorem unord_eq_iff (bs bs' : List (Blk Y)) :
    unord bs = unord bs' ↔ List.Forall₂ SwapRel bs bs' := by
  rw [unord, unord, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact ⟨fun h => h.imp fun b b' => (swapRel_iff b b').2,
    fun h => h.imp fun b b' => (swapRel_iff b b').1⟩

/-- Section 3.3: two admissible monomials have the same block structure iff they differ only in the
order of the letters inside some pairs. -/
theorem beta_eq_iff {par : Y → ZMod 2} {w w' : List Y} (h : Adm (w.map par))
    (h' : Adm (w'.map par)) : beta par w = beta par w' ↔
      ∃ o bs bs', IsStr par o bs ∧ IsStr par o bs' ∧ w = word o bs ∧ w' = word o bs' ∧
        List.Forall₂ SwapRel bs bs' := by
  constructor
  · intro he
    obtain ⟨o, bs, hs, rfl⟩ := (lem_blocks par w).1 h
    obtain ⟨o', bs', hs', rfl⟩ := (lem_blocks par w').1 h'
    rw [beta_word hs, beta_word hs'] at he
    obtain rfl : o = o' := congrArg Prod.fst he
    exact ⟨o, bs, bs', hs, hs', rfl, rfl, (unord_eq_iff bs bs').1 (congrArg Prod.snd he)⟩
  · rintro ⟨o, bs, bs', hs, hs', rfl, rfl, h2⟩
    rw [beta_word hs, beta_word hs', (unord_eq_iff bs bs').2 h2]

/-! ### Proposition 28 (`prop:blockvalue`) -/

variable (K : Type*) [Field K]

/-- The substitution `y ↦ f_y ∈ 𝓔` for the even letters, `y ↦ θ g_y ∈ 𝓞` for the odd letters. -/
noncomputable def sub (par : Y → ZMod 2) (f : Y → PModel K) (g : Y → K[X]) (y : Y) : SModel K :=
  if par y = 0 then ofE K (f y) else ofO K (g y)

/-- Proposition 28 (`prop:blockvalue`): `φ_b = df_y/du` if the block is an even letter `y`, and
`φ_b = g_y g_{y'}` if it is the pair `(y, y')`. -/
noncomputable def phi (f : Y → PModel K) (g : Y → K[X]) : Blk Y → K[X]
  | .inl y => derivative (PModel.toPoly K (f y))
  | .inr q => g q.1 * g q.2

/-- Proof of Proposition 28 (`prop:blockvalue`): the polynomials `I_b`, `I_{B+1} = 1`,
`I_b = ∫_0^u φ_b I_{b+1}`. -/
noncomputable def Ib : List K[X] → K[X]
  | [] => 1
  | p :: l => formalInt K (p * Ib l)

variable [CharZero K]

omit [CharZero K] in
theorem rnormList_cons {A : Type*} [NonUnitalNonAssocRing A] (a : A) {l : List A} (h : l ≠ []) :
    rnormList (a :: l) = a * rnormList l := by
  cases l with
  | nil => exact absurd rfl h
  | cons b l => rfl

theorem flat_ne_nil {bs : List (Blk Y)} (h : bs ≠ []) : bs.flatMap Blk.letters ≠ [] := by
  cases bs with
  | nil => exact absurd rfl h
  | cons b bs => rcases b with y | ⟨y, z⟩ <;> simp [Blk.letters]

omit [CharZero K] in
theorem sub_even {par : Y → ZMod 2} (f : Y → PModel K) (g : Y → K[X]) {y : Y} (h : par y = 0) :
    sub K par f g y = ofE K (f y) := ite_eq_left h

omit [CharZero K] in
theorem sub_odd {par : Y → ZMod 2} (f : Y → PModel K) (g : Y → K[X]) {y : Y} (h : par y = 1) :
    sub K par f g y = ofO K (g y) := ite_eq_right (by rw [h]; exact one_ne_zero)

/-- Proof of Proposition 28 (`prop:blockvalue`): the suffix formed by the blocks `β_b, …, β_B`
evaluates to `I_b`. -/
theorem suffix_value {par : Y → ZMod 2} (f : Y → PModel K) (g : Y → K[X]) {bs : List (Blk Y)}
    (hne : bs ≠ []) (h : ∀ b ∈ bs, Blk.Ok par b) :
    ∃ F : PModel K, rnormList ((word none bs).map (sub K par f g)) = ofE K F ∧
      PModel.toPoly K F = Ib K (bs.map (phi K f g)) := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
    have hbs : ∀ b ∈ bs, Blk.Ok par b := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hb := h b (List.mem_cons_self ..)
    by_cases hn : bs = []
    · subst hn
      rcases b with y | ⟨y, z⟩
      · refine ⟨f y, sub_even K f g hb, ?_⟩
        change _ = formalInt K (derivative (PModel.toPoly K (f y)) * 1)
        exact (IntegralModel.intMul_one (PModel.X_dvd_toPoly K _)).symm
      · refine ⟨intE K (g y * g z), ?_, ?_⟩
        · change sub K par f g y * sub K par f g z = _
          rw [sub_odd K f g hb.1, sub_odd K f g hb.2, (products K 0 0 _ _).2.2.2.2.1]
        · change _ = formalInt K (g y * g z * 1)
          rw [mul_one]
          rfl
    · obtain ⟨F, hF, hI⟩ := ih hn hbs
      have hne' : (word none bs).map (sub K par f g) ≠ [] := by
        simpa [word] using flat_ne_nil hn
      rcases b with y | ⟨y, z⟩
      · refine ⟨f y * F, ?_, ?_⟩
        · change rnormList (sub K par f g y :: (word none bs).map (sub K par f g)) = _
          rw [rnormList_cons _ hne', hF, sub_even K f g hb, (products K _ _ 0 0).1]
        · rw [(products K _ _ 0 0).2.1, hI]
          rfl
      · refine ⟨intE K (g y * (g z * PModel.toPoly K F)), ?_, ?_⟩
        · change rnormList (sub K par f g y :: sub K par f g z ::
            (word none bs).map (sub K par f g)) = _
          rw [rnormList_cons _ (List.cons_ne_nil _ _), rnormList_cons _ hne', hF,
            sub_odd K f g hb.1, sub_odd K f g hb.2, (products K 0 _ _ 0).2.2.1,
            (products K 0 0 _ _).2.2.2.2.1]
        · rw [(products K 0 0 _ _).2.2.2.2.2, hI, ← mul_assoc]
          rfl

/-- Proposition 28 (`prop:blockvalue`), formal version: the value of an admissible monomial with the
leading letter `y_0` is `θ g_{y_0} I_1`. -/
theorem blockvalue_lead {par : Y → ZMod 2} (f : Y → PModel K) (g : Y → K[X]) {y₀ : Y}
    {bs : List (Blk Y)} (h : IsStr par (some y₀) bs) :
    rnormList ((word (some y₀) bs).map (sub K par f g)) =
      ofO K (g y₀ * Ib K (bs.map (phi K f g))) := by
  have hy : par y₀ = 1 := h.1 y₀ rfl
  by_cases hn : bs = []
  · subst hn
    change sub K par f g y₀ = ofO K (g y₀ * 1)
    rw [sub_odd K f g hy, mul_one]
  · obtain ⟨F, hF, hI⟩ := suffix_value K f g hn h.2
    have hne' : (word none bs).map (sub K par f g) ≠ [] := by
      simpa [word] using flat_ne_nil hn
    change rnormList (sub K par f g y₀ :: (word none bs).map (sub K par f g)) = _
    rw [rnormList_cons _ hne', hF, sub_odd K f g hy, (products K 0 _ _ 0).2.2.1, hI]

end Blocks

theorem Ib_ofFn {m : ℕ} (p : Fin m → ℂ[X]) :
    Ib ℂ (List.ofFn p) = wordPoly ℂ fun i => formalInt ℂ (p i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, Ib, ih, wordPoly, IntegralModel.intMul_apply,
      IntegralModel.derivative_formalInt]

theorem Ib_ofFn_eval {m : ℕ} (p : Fin m → ℂ[X]) {u : ℝ} (hu : 0 ≤ u) :
    (Ib ℂ (List.ofFn p)).eval (u : ℂ) = ∫ s in simplex u m, ∏ i, (p i).eval (s i : ℂ) := by
  rw [Ib_ofFn, ← IntegralModel.integral_simplex_eq _ hu]
  simp only [IntegralModel.derivative_formalInt]

/-- Proof of Proposition 28 (`prop:blockvalue`):
`I_1(u) = ∫_{u > s_1 > ⋯ > s_B > 0} φ_1(s_1) ⋯ φ_B(s_B) ds` for `u ≥ 0`. -/
theorem Ib_eq_integral (l : List ℂ[X]) {u : ℝ} (hu : 0 ≤ u) :
    (Ib ℂ l).eval (u : ℂ) =
      ∫ s in simplex u l.length, ∏ i, (l.get i).eval (s i : ℂ) := by
  have h := Ib_ofFn_eval l.get hu
  rwa [List.ofFn_get] at h

/-- Proposition 28 (`prop:blockvalue`): the value `F + θ G` of an admissible monomial
`w = [y_1 ⋯ y_m]` with the blocks `β_1, …, β_B`. If there is no leading letter, then `G = 0` and
`F(u) = ∫_{u > s_1 > ⋯ > s_B > 0} φ_1(s_1) ⋯ φ_B(s_B) ds`; if `y_0` is the leading letter, then
`F = 0` and `G(u) = g_{y_0}(u) ∫_{u > s_1 > ⋯ > s_B > 0} φ_1(s_1) ⋯ φ_B(s_B) ds`. -/
theorem prop_blockvalue {Y : Type*} {par : Y → ZMod 2} (f : Y → PModel ℂ) (g : Y → ℂ[X])
    {o : Option Y} {bs : List (Blk Y)} (h : IsStr par o bs) (hne : word o bs ≠ []) :
    ∃ (F : PModel ℂ) (G : ℂ[X]),
      rnormList ((word o bs).map (sub ℂ par f g)) = ofE ℂ F + ofO ℂ G ∧
      (o = none → G = 0 ∧ ∀ u : ℝ, 0 ≤ u → (PModel.toPoly ℂ F).eval (u : ℂ) =
        ∫ s in simplex u bs.length, ∏ i, (phi ℂ f g (bs.get i)).eval (s i : ℂ)) ∧
      ∀ y₀, o = some y₀ → F = 0 ∧ ∀ u : ℝ, 0 ≤ u → G.eval (u : ℂ) = (g y₀).eval (u : ℂ) *
        ∫ s in simplex u bs.length, ∏ i, (phi ℂ f g (bs.get i)).eval (s i : ℂ) := by
  have hI : ∀ u : ℝ, 0 ≤ u → (Ib ℂ (bs.map (phi ℂ f g))).eval (u : ℂ) =
      ∫ s in simplex u bs.length, ∏ i, (phi ℂ f g (bs.get i)).eval (s i : ℂ) := fun u hu => by
    rw [← Ib_ofFn_eval (fun i => phi ℂ f g (bs.get i)) hu]
    congr 2
    conv_lhs => rw [← List.ofFn_get bs, List.map_ofFn]
    rfl
  cases o with
  | none =>
    have hn : bs ≠ [] := by
      rintro rfl
      exact hne rfl
    obtain ⟨F, hF, hF'⟩ := suffix_value ℂ f g hn h.2
    refine ⟨F, 0, ?_, fun _ => ⟨rfl, fun u hu => by rw [hF', hI u hu]⟩, fun _ h => by cases h⟩
    rw [hF, show ofO ℂ (0 : ℂ[X]) = 0 from rfl, add_zero]
  | some y =>
    refine ⟨0, g y * Ib ℂ (bs.map (phi ℂ f g)), ?_, fun h => (by cases h), fun y₀ h0 => ?_⟩
    · rw [blockvalue_lead ℂ f g h, show ofE ℂ (0 : PModel ℂ) = 0 from rfl, zero_add]
    · cases h0
      exact ⟨rfl, fun u hu => by rw [eval_mul, hI u hu]⟩

/-- A polynomial is determined by its values at the real points `u > 0`. -/
theorem eq_of_eval_pos {p q : ℂ[X]} (h : ∀ u : ℝ, 0 < u → p.eval (u : ℂ) = q.eval (u : ℂ)) :
    p = q := by
  refine Polynomial.eq_of_infinite_eval_eq p q
    (Set.Infinite.mono ?_ ((Set.Ioi_infinite (0 : ℝ)).image Complex.ofReal_injective.injOn))
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

end SMod

end ZinbielGradedIdentities
