/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.SuperImages
import ZinbielGradedIdentities.ImagesInf

/-!
# Images of superpolynomials in the infinite-dimensional case (Section 5.3, Proposition 48)

* `SHat.ids_U`, `SHat.ids_basis`, `SHat.relfree_not_free`, `SHat.free_one`: the identities of
  `NF^s_∞` and its relatively free algebra;
* `SHat.HatS`: the completion of `NF^s_∞`, the space of the formal series `∑_{k ≥ 1} α_k e_k`;
* `SHat.orbits`, `SHat.thmA`, `SHat.thmB_image`, `SHat.thmC`, `SHat.thmD`: Lemma 45 and Theorem 46
  for the completion;
* `SHat.B_span`, `SHat.B_dense`: the image of a multilinear superpolynomial on `NF^s_∞`.
-/

open Module Finset PowerSeries

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

namespace SHat

open Chain (e)
open ZinbielGradings (cNFs leftPow)
open Sup (xv)
open SCyc (Lab PL T mono AdmPerm)
open SDer (P IsK cs omega odds U1 U2)
open SIm (Nf One mind itg)

/-! ### The completion -/

/-- Section 5.3: the completion of `NF^s_∞`, the space of the formal series `∑_{k ≥ 1} α_k e_k`
(the sequences `(α_k)` with the convention `α_0 = 0`). -/
def HatS : Type := Inf.hatS

noncomputable instance : AddCommGroup HatS := inferInstanceAs (AddCommGroup Inf.hatS)

noncomputable instance : Module ℂ HatS := inferInstanceAs (Module ℂ Inf.hatS)

/-- The coefficient `α_k` of the series `∑ α_k e_k`. -/
def cS (k : ℕ) : HatS →ₗ[ℂ] ℂ := (LinearMap.proj k).comp Inf.hatS.subtype

/-- The series with the coefficients `α_k`, `k ≥ 1`. -/
noncomputable def ser (α : ℕ → ℂ) : HatS :=
  ⟨fun k => if k = 0 then 0 else α k, by
    change (if (0 : ℕ) = 0 then (0 : ℂ) else α 0) = 0
    exact ite_eq_left rfl⟩

theorem cS_zero (a : HatS) : cS 0 a = 0 := a.2

theorem hat_ext {a b : HatS} (h : ∀ k, cS k a = cS k b) : a = b := Subtype.ext (funext h)

theorem cS_ser (α : ℕ → ℂ) (k : ℕ) : cS k (ser α) = if k = 0 then 0 else α k := rfl

/-- The product of formal series: the coefficient of `e_N` in the product of `∑ α_i e_i` and
`∑ β_j e_j` is `∑_{i+j=N} c(i, j) α_i β_j`. -/
noncomputable instance : Mul HatS :=
  ⟨fun a b => ser fun N => ∑ p ∈ antidiagonal N, (cNFs p.1 p.2 : ℂ) * (cS p.1 a * cS p.2 b)⟩

theorem cS_mul (N : ℕ) (a b : HatS) : cS N (a * b) =
    ∑ p ∈ antidiagonal N, (cNFs p.1 p.2 : ℂ) * (cS p.1 a * cS p.2 b) := by
  change (if N = 0 then (0 : ℂ) else _) = _
  split_ifs with h
  · subst h
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    have h1 : p.1 = 0 := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      omega
    rw [h1, cS_zero, zero_mul, mul_zero]
  · rfl

noncomputable instance : NonUnitalNonAssocRing HatS :=
  { (inferInstance : AddCommGroup HatS), (inferInstance : Mul HatS) with
    left_distrib := fun a b c => hat_ext fun N => by
      simp only [map_add, cS_mul, mul_add, Finset.sum_add_distrib]
    right_distrib := fun a b c => hat_ext fun N => by
      simp only [map_add, cS_mul, add_mul, mul_add, Finset.sum_add_distrib]
    zero_mul := fun a => hat_ext fun N => by
      simp only [map_zero, cS_mul, zero_mul, mul_zero, Finset.sum_const_zero]
    mul_zero := fun a => hat_ext fun N => by
      simp only [map_zero, cS_mul, mul_zero, Finset.sum_const_zero] }

noncomputable instance : IsScalarTower ℂ HatS HatS :=
  ⟨fun c a b => hat_ext fun N => by
    simp only [smul_eq_mul, map_smul, cS_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring⟩

noncomputable instance : SMulCommClass ℂ HatS HatS :=
  ⟨fun c a b => hat_ext fun N => by
    simp only [smul_eq_mul, map_smul, cS_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring⟩

/-- The basis vector `e_k` as a series (`e_0 = 0`). -/
noncomputable def eS (k : ℕ) : HatS := ser (Pi.single k 1)

/-- The homogeneous series of parity `p`. -/
noncomputable def HP (p : ZMod 2) : Submodule ℂ HatS where
  carrier := {a | ∀ k : ℕ, cS k a ≠ 0 → (k : ZMod 2) = p}
  zero_mem' := fun _ h => absurd (map_zero _) h
  add_mem' := fun {a b} ha hb k h => by
    by_cases h1 : cS k a = 0
    · exact hb k fun h2 => h (by rw [map_add, h1, h2, add_zero])
    · exact ha k h1
  smul_mem' := fun c a ha k h => ha k fun h1 => h (by rw [map_smul, h1, smul_zero])

/-- The series of order at least `N`. -/
noncomputable def FilS (N : ℕ) : Submodule ℂ HatS where
  carrier := {a | ∀ k, k < N → cS k a = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {a b} ha hb k h => by rw [map_add, ha k h, hb k h, add_zero]
  smul_mem' := fun c a ha k h => by rw [map_smul, ha k h, smul_zero]

/-- The order of a series. -/
noncomputable def ordH (a : HatS) : ℕ := sInf {k | cS k a ≠ 0}

/-- Section 5.3: `O^s_N`, the set of the non-zero homogeneous series of order `N`. -/
noncomputable def OS (N : ℕ) : Set HatS := {a | a ≠ 0 ∧ (∃ p, a ∈ HP p) ∧ ordH a = N}

/-- Section 5.3: `V̂_N`, the space of the homogeneous series of parity `N̄` and order at least
`N`. -/
noncomputable def VH (N : ℕ) : Submodule ℂ HatS := HP (N : ZMod 2) ⊓ FilS N

/-- The inclusion of `NF^s_∞` into its completion. -/
noncomputable def incl : NFs ℂ ⊤ →ₗ[ℂ] HatS where
  toFun a := ser fun k => SDer.coeffN k a
  map_add' a b := hat_ext fun k => by
    simp only [map_add, cS_ser]
    split_ifs
    · exact (add_zero 0).symm
    · rfl
  map_smul' c a := hat_ext fun k => by
    simp only [map_smul, cS_ser, RingHom.id_apply]
    split_ifs
    · exact (smul_zero c).symm
    · rfl

/-- The series which corresponds to `f ∈ u ℂ⟦u⟧`: `e_{2a} = u^a/a!`. -/
noncomputable def hE : ℂ⟦X⟧ →ₗ[ℂ] HatS where
  toFun f := ser fun k => if k % 2 = 0 then ((k / 2).factorial : ℂ) * PowerSeries.coeff (k / 2) f
    else 0
  map_add' f g := hat_ext fun k => by
    simp only [map_add, cS_ser]
    split_ifs <;> ring
  map_smul' c f := hat_ext fun k => by
    simp only [map_smul, cS_ser, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

/-- The series which corresponds to `θ g`, `g ∈ ℂ⟦u⟧`: `e_{2a+1} = θ u^a/a!`. -/
noncomputable def hO : ℂ⟦X⟧ →ₗ[ℂ] HatS where
  toFun g := ser fun k => if k % 2 = 1 then ((k / 2).factorial : ℂ) * PowerSeries.coeff (k / 2) g
    else 0
  map_add' f g := hat_ext fun k => by
    simp only [map_add, cS_ser]
    split_ifs <;> ring
  map_smul' c f := hat_ext fun k => by
    simp only [map_smul, cS_ser, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

/-- An automorphism of the superalgebra of formal series. -/
def IsAut (ψ : HatS ≃ₐ[ℂ] HatS) : Prop := ∀ p x, ψ x ∈ HP p ↔ x ∈ HP p

/-- The image of a superpolynomial on the completion: the values on the even (for the even
variables) and odd (for the odd variables) series. -/
def img (f : (Lab 1).F ℂ) : Set HatS :=
  {v | ∃ a : (Lab 1).Var → HatS, (∀ z, a z ∈ HP (PL 1 z)) ∧ FreeZ.evalLin (PL 1) a f = v}

/-- The set `S(f) = {ord(v) : 0 ≠ v ∈ f(A)}` for the completion `A`. -/
def S (f : (Lab 1).F ℂ) : Set ℕ := {N | ∃ v ∈ img f, v ≠ 0 ∧ ordH v = N}

/-- The image of a superpolynomial on `NF^s_∞`. -/
def imgT (f : (Lab 1).F ℂ) : Set (NFs ℂ ⊤) :=
  {v | ∃ a : (Lab 1).Var → NFs ℂ ⊤, (∀ z, a z ∈ NFs.parity ℂ ⊤ (PL 1 z)) ∧
    FreeZ.evalLin (PL 1) a f = v}

/-- Proposition 48 (`prop:superimagesinf`): `V_N = ⟨e_N, e_{N+2}, …⟩ ⊆ NF^s_∞`. -/
noncomputable def VT (N : ℕ) : Submodule ℂ (NFs ℂ ⊤) :=
  Submodule.span ℂ {u | ∃ j : ℕ, u = e (N + 2 * j)}

/-- The filtration of the `u`-adic topology of `NF^s_∞`: the elements divisible by `u^M`, that is,
the linear combinations of `e_{2a} = u^a/a!` and `e_{2a+1} = θ u^a/a!` with `a ≥ M`. -/
noncomputable def uF (M : ℕ) : Submodule ℂ (NFs ℂ ⊤) :=
  Submodule.span ℂ {u | ∃ a, M ≤ a ∧ (u = e (2 * a) ∨ u = e (2 * a + 1))}

theorem uF_anti : Antitone uF := fun _ _ h => Submodule.span_mono fun _ ⟨a, ha, h1⟩ =>
  ⟨a, h.trans ha, h1⟩

/-! ### Section 5.3: the identities of `NF^s_∞` -/

theorem coeffN_zero (a : NFs ℂ ⊤) : SDer.coeffN 0 a = 0 := by
  rw [SDer.coeffN, dite_eq_right (by omega)]
  rfl

theorem coeffN_e (k j : ℕ) :
    SDer.coeffN k (e j : NFs ℂ ⊤) = if k = j ∧ 1 ≤ j then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Chain.e_eq_zero (Or.inl rfl), map_zero, ite_eq_right (by omega)]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [coeffN_zero, ite_eq_right (by omega)]
    · have h1 := Chain.basis_repr_e (K := ℂ) (c := cNFs) (⟨j, hj, le_top⟩ : Idx ⊤)
      change (Chain.basis ℂ cNFs ⊤).repr (e j) = _ at h1
      have h2 : SDer.coeffN k (e j : NFs ℂ ⊤) =
          (Chain.basis ℂ cNFs ⊤).repr (e j) ⟨k, hk, le_top⟩ := by
        rw [SDer.coeffN, dite_eq_left (show 1 ≤ k from hk)]
        rfl
      rw [h2, h1, Finsupp.single_apply]
      exact ite_congr (propext ⟨fun h => ⟨(congrArg Subtype.val h).symm, hj⟩,
        fun h => Subtype.ext h.1.symm⟩) (fun _ => rfl) fun _ => rfl

theorem coeffN_idx (i : Idx ⊤) (a : NFs ℂ ⊤) :
    SDer.coeffN (i : ℕ) a = (Chain.basis ℂ cNFs ⊤).repr a i := by
  rw [SDer.coeffN, dite_eq_left i.2.1]
  rfl

theorem top_ext {a b : NFs ℂ ⊤} (h : ∀ k, SDer.coeffN k a = SDer.coeffN k b) : a = b := by
  refine (Chain.basis ℂ cNFs ⊤).repr.injective (Finsupp.ext fun i => ?_)
  rw [← coeffN_idx, ← coeffN_idx]
  exact h i

/-- The elements of the span of the vectors `e_k`, `k ∈ s`. -/
theorem sp_iff {s : ℕ → Prop} {a : NFs ℂ ⊤} :
    a ∈ Submodule.span ℂ {u : NFs ℂ ⊤ | ∃ k, s k ∧ u = e k} ↔
      ∀ k, SDer.coeffN k a ≠ 0 → s k := by
  constructor
  · intro ha k
    induction ha using Submodule.span_induction with
    | zero => exact fun h => absurd (map_zero _) h
    | add x y _ _ h1 h2 =>
      intro h
      rw [map_add] at h
      by_cases h3 : SDer.coeffN k x = 0
      · exact h2 fun h4 => h (by rw [h3, h4, add_zero])
      · exact h1 h3
    | smul c x _ h1 =>
      intro h
      rw [map_smul] at h
      exact h1 fun h4 => h (by rw [h4, smul_zero])
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      intro h
      rw [coeffN_e] at h
      by_cases h' : k = j ∧ 1 ≤ j
      · rw [h'.1]; exact hj
      · exact absurd (ite_eq_right h') h
  · intro h
    rw [← (Chain.basis ℂ cNFs ⊤).linearCombination_repr a, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun i hi => ?_
    change (Chain.basis ℂ cNFs ⊤).repr a i • (Chain.basis ℂ cNFs ⊤) i ∈ _
    rw [← Chain.e_eq_basis]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h i ?_, rfl⟩)
    rw [coeffN_idx]
    exact Finsupp.mem_support_iff.1 hi

theorem par_iff {p : ZMod 2} {a : NFs ℂ ⊤} :
    a ∈ NFs.parity ℂ ⊤ p ↔ ∀ k : ℕ, SDer.coeffN k a ≠ 0 → (k : ZMod 2) = p := sp_iff

/-- The coefficients of a product. -/
theorem coeff_mul {n : ℕ∞} (F : ℕ → NFs ℂ n →ₗ[ℂ] ℂ)
    (hF : ∀ k j : ℕ, F k (e j) = if k = j ∧ 1 ≤ j ∧ (j : ℕ∞) ≤ n then 1 else 0) {N : ℕ}
    (hN : (N : ℕ∞) ≤ n) (u v : NFs ℂ n) : F N (u * v) =
      ∑ p ∈ antidiagonal N, (cNFs p.1 p.2 : ℂ) * (F p.1 u * F p.2 v) := by
  have h : (LinearMap.mul ℂ (NFs ℂ n)).compr₂ (F N) = ∑ p ∈ antidiagonal N,
      (cNFs p.1 p.2 : ℂ) • (LinearMap.mul ℂ ℂ).compl₁₂ (F p.1) (F p.2) := by
    refine Chain.bilin_ext fun i j hi hj => ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
      LinearMap.compr₂_apply, LinearMap.mul_apply', smul_eq_mul]
    rw [NFs.e_mul_e ℂ n hi hj, map_smul, hF, smul_eq_mul]
    by_cases h : N = i + j
    · subst h
      have h1 : (i : ℕ∞) ≤ n := le_trans (by exact_mod_cast Nat.le_add_right i j) hN
      have h2 : (j : ℕ∞) ≤ n := le_trans (by exact_mod_cast Nat.le_add_left j i) hN
      rw [ite_eq_left ⟨rfl, by omega, hN⟩, Finset.sum_eq_single (i, j)]
      · simp only [hF]
        rw [ite_eq_left ⟨trivial, hi, h1⟩, ite_eq_left ⟨trivial, hj, h2⟩, mul_one, mul_one,
          mul_one]
      · rintro ⟨p, q⟩ hp hne
        have h3 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        have h4 : p ≠ i := fun h4 => hne (Prod.ext h4 (by simp only at h3 ⊢; omega))
        simp only [hF]
        rw [ite_eq_right fun h5 => h4 h5.1, zero_mul, mul_zero]
      · exact fun h => absurd
          (Finset.HasAntidiagonal.mem_antidiagonal.2 (rfl : (i, j).1 + (i, j).2 = i + j)) h
    · rw [ite_eq_right fun h' => h h'.1, mul_zero]
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      have h3 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rw [hF, hF]
      by_cases h4 : p.1 = i
      · rw [ite_eq_right (fun h5 => h (by omega) : ¬ (p.2 = j ∧ _)), mul_zero, mul_zero]
      · rw [ite_eq_right fun h5 => h4 h5.1, zero_mul, mul_zero]
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h u) v
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
      LinearMap.compr₂_apply, LinearMap.mul_apply', smul_eq_mul] using h1

theorem cS_eS (k j : ℕ) : cS k (eS j) = if k = j ∧ 1 ≤ j then 1 else 0 := by
  rw [eS, cS_ser]
  by_cases h : k = j
  · subst h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [ite_eq_left rfl, ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hk⟩, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, ite_self, ite_eq_right fun h' => h h'.1]

theorem eS_mul {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    eS i * eS j = (cNFs i j : ℂ) • eS (i + j) := hat_ext fun N => by
  have h := coeff_mul (n := ⊤) SDer.coeffN (fun k j => by
    rw [coeffN_e]; exact ite_congr (propext (by simp)) (fun _ => rfl) fun _ => rfl) (N := N) le_top
    (e i) (e j)
  rw [NFs.e_mul_e ℂ ⊤ hi hj, map_smul] at h
  rw [cS_mul, map_smul, cS_eS, ← coeffN_e, h]
  exact Finset.sum_congr rfl fun p _ => by rw [cS_eS, cS_eS, ← coeffN_e, ← coeffN_e]

theorem cS_incl (k : ℕ) (a : NFs ℂ ⊤) : cS k (incl a) = SDer.coeffN k a := by
  change (if k = 0 then (0 : ℂ) else SDer.coeffN k a) = _
  split_ifs with h
  · rw [h, coeffN_zero]
  · rfl

theorem incl_inj : Function.Injective incl := fun a b h => top_ext fun k => by
  rw [← cS_incl, ← cS_incl, h]

theorem incl_mul (a b : NFs ℂ ⊤) : incl (a * b) = incl a * incl b := hat_ext fun N => by
  rw [cS_incl, cS_mul, coeff_mul (n := ⊤) SDer.coeffN (fun k j => by
    rw [coeffN_e]; exact ite_congr (propext (by simp)) (fun _ => rfl) fun _ => rfl) (N := N) le_top]
  exact Finset.sum_congr rfl fun p _ => by rw [cS_incl, cS_incl]

theorem incl_e (k : ℕ) : incl (e k) = eS k := hat_ext fun j => by
  rw [cS_incl, coeffN_e, cS_eS]

theorem incl_par (p : ZMod 2) (a : NFs ℂ ⊤) : incl a ∈ HP p ↔ a ∈ NFs.parity ℂ ⊤ p := by
  rw [par_iff]
  exact forall_congr' fun k => by rw [cS_incl]

/-- The projection of the completion onto `NF^s_n`. -/
noncomputable def pn (n : ℕ) : HatS →ₗ[ℂ] NFs ℂ n :=
  ∑ k ∈ Icc 1 n, (cS k).smulRight (e k)

theorem cf_pn {n k : ℕ} (h : k ≤ n) (a : HatS) : SIm.cf k (pn n a) = cS k a := by
  rw [pn, LinearMap.sum_apply]
  simp only [LinearMap.smulRight_apply]
  rw [SIm.cf_sum fun k => cS k a]
  split_ifs with h1
  · rfl
  · rw [show k = 0 by omega, cS_zero]

theorem pn_mul (n : ℕ) (a b : HatS) : pn n (a * b) = pn n a * pn n b :=
  SIm.cf_ext fun N _ h2 => by
    rw [cf_pn h2, cS_mul, coeff_mul SIm.cf (fun k j => by
      rw [SIm.cf_e]
      exact ite_congr (propext (by rw [SIm.fn])) (fun _ => rfl) fun _ => rfl) (SIm.fn.2 h2)]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h3 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [cf_pn (by omega), cf_pn (by omega)]

theorem pn_ext {a b : HatS} (h : ∀ n, pn n a = pn n b) : a = b := hat_ext fun k => by
  rw [← cf_pn le_rfl, h, cf_pn le_rfl]

theorem pn_par {n : ℕ} {p : ZMod 2} {a : HatS} (h : a ∈ HP p) : pn n a ∈ NFs.parity ℂ n p := by
  refine SIm.par_iff.2 fun k hk => ?_
  by_cases h1 : k ≤ n
  · rw [cf_pn h1] at hk
    exact h k hk
  · exact absurd (SIm.cf_out (by omega) _) hk

theorem hP_zero {a : HatS} (h0 : a ∈ HP 0) (h1 : a ∈ HP 1) : a = 0 := hat_ext fun k => by
  rw [map_zero]
  by_contra h
  exact absurd ((h0 k h).symm.trans (h1 k h)) (by decide)

theorem hP_mul {p q : ZMod 2} {a b : HatS} (ha : a ∈ HP p) (hb : b ∈ HP q) :
    a * b ∈ HP (p + q) := fun N hN => by
  rw [cS_mul] at hN
  obtain ⟨r, hr, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hN
  have h1 := right_ne_zero_of_mul h
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, Nat.cast_add,
    ha _ (left_ne_zero_of_mul h1), hb _ (right_ne_zero_of_mul h1)]

/-- The component of parity `p` of a series. -/
theorem hP_split (a : HatS) : ∃ b ∈ HP 0, ∃ c ∈ HP 1, a = b + c := by
  refine ⟨ser fun k => if k % 2 = 0 then cS k a else 0, fun k hk => ?_,
    ser fun k => if k % 2 = 0 then 0 else cS k a, fun k hk => ?_, hat_ext fun k => ?_⟩
  · rw [cS_ser] at hk
    refine SIm.cast_zero_iff.2 ?_
    by_contra h
    exact hk (by rw [ite_eq_right h, ite_self])
  · rw [cS_ser] at hk
    refine SIm.cast_one_iff.2 ?_
    by_contra h
    exact hk (by rw [ite_eq_left (by omega : k % 2 = 0), ite_self])
  · rw [map_add, cS_ser, cS_ser]
    by_cases h0 : k = 0
    · subst h0
      rw [ite_eq_left rfl, ite_eq_left rfl, cS_zero, add_zero]
    · rw [ite_eq_right h0, ite_eq_right h0]
      split_ifs
      · rw [add_zero]
      · rw [zero_add]

theorem hat_super : ZinbielGradings.IsZinbielSuperalgebra HP := by
  have h01 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  refine ⟨⟨?_, ?_, fun h1 h2 => hP_mul h1 h2⟩, fun {i j k x y z} hx hy hz => pn_ext fun n => ?_⟩
  · refine (iSupIndep_pair (i := (0 : ZMod 2)) (j := 1) (by decide) h01).2 ?_
    exact Submodule.disjoint_def.2 fun x h0 h1 => hP_zero h0 h1
  · refine eq_top_iff.2 fun a _ => ?_
    obtain ⟨b, hb, c, hc, rfl⟩ := hP_split a
    exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 hb) (Submodule.mem_iSup_of_mem 1 hc)
  · rw [map_add, map_zsmul]
    simp only [pn_mul]
    exact (NFs.isZinbielSuperalgebra ℂ (n : ℕ∞)).zinbiel (pn_par hx) (pn_par hy) (pn_par hz)

theorem cS_hE (a : ℕ) (f : ℂ⟦X⟧) : cS (2 * a) (hE f) =
    (if 1 ≤ a then (a.factorial : ℂ) * PowerSeries.coeff a f else 0) ∧
      cS (2 * a + 1) (hE f) = 0 := by
  constructor
  · change (if 2 * a = 0 then (0 : ℂ) else if 2 * a % 2 = 0 then
      ((2 * a / 2).factorial : ℂ) * PowerSeries.coeff (2 * a / 2) f else 0) = _
    rw [ite_eq_left (show 2 * a % 2 = 0 by omega), show 2 * a / 2 = a by omega]
    by_cases h : 1 ≤ a
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h, ite_eq_left (by omega)]
  · change (if 2 * a + 1 = 0 then (0 : ℂ) else if (2 * a + 1) % 2 = 0 then
      (((2 * a + 1) / 2).factorial : ℂ) * PowerSeries.coeff ((2 * a + 1) / 2) f else 0) = _
    rw [ite_eq_right (show ¬ (2 * a + 1) % 2 = 0 by omega), ite_self]

theorem cS_hO (a : ℕ) (f : ℂ⟦X⟧) : cS (2 * a) (hO f) = 0 ∧
    cS (2 * a + 1) (hO f) = (a.factorial : ℂ) * PowerSeries.coeff a f := by
  constructor
  · change (if 2 * a = 0 then (0 : ℂ) else if 2 * a % 2 = 1 then
      ((2 * a / 2).factorial : ℂ) * PowerSeries.coeff (2 * a / 2) f else 0) = _
    rw [ite_eq_right (show ¬ 2 * a % 2 = 1 by omega), ite_self]
  · change (if 2 * a + 1 = 0 then (0 : ℂ) else if (2 * a + 1) % 2 = 1 then
      (((2 * a + 1) / 2).factorial : ℂ) * PowerSeries.coeff ((2 * a + 1) / 2) f else 0) = _
    rw [ite_eq_left (show (2 * a + 1) % 2 = 1 by omega), show (2 * a + 1) / 2 = a by omega,
      ite_eq_right (by omega)]

theorem pn_hE (n : ℕ) (f : ℂ⟦X⟧) : pn n (hE f) = SIm.rE n f := SIm.cf_ext fun k h1 h2 => by
  rw [cf_pn h2]
  rcases SIm.two_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [(cS_hE a f).1, (SIm.cf_rE n a f).1, ite_eq_left (by omega), ite_eq_left (by omega)]
  · rw [(cS_hE a f).2, (SIm.cf_rE n a f).2]

theorem pn_hO (n : ℕ) (f : ℂ⟦X⟧) : pn n (hO f) = SIm.rO n f := SIm.cf_ext fun k h1 h2 => by
  rw [cf_pn h2]
  rcases SIm.two_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [(cS_hO a f).1, (SIm.cf_rO n a f).1]
  · rw [(cS_hO a f).2, (SIm.cf_rO n a f).2, ite_eq_left h2]

theorem mul_model (f g : ℂ⟦X⟧) {h : ℂ⟦X⟧} (k : ℂ⟦X⟧) (hh : constantCoeff h = 0) :
    (hE f + hO g) * (hE h + hO k) =
      hE (itg (PowerSeries.derivative f * h) + itg (g * k)) + hO (g * h) := pn_ext fun n => by
  rw [pn_mul, map_add, map_add, map_add, pn_hE, pn_hO, pn_hE, pn_hO, pn_hE, pn_hO,
    SIm.mul_model n hh]

theorem hE_mem (f : ℂ⟦X⟧) : hE f ∈ HP 0 := fun k hk => by
  rcases SIm.two_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact SIm.cast_even a
  · exact absurd (cS_hE a f).2 hk

theorem hO_mem (f : ℂ⟦X⟧) : hO f ∈ HP 1 := fun k hk => by
  rcases SIm.two_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact absurd (cS_hO a f).1 hk
  · exact SIm.cast_odd a

/-- The even component of a series. -/
noncomputable def mE : HatS →ₗ[ℂ] ℂ⟦X⟧ where
  toFun v := PowerSeries.mk fun a => (a.factorial : ℂ)⁻¹ * cS (2 * a) v
  map_add' u v := by ext a; simp [mul_add]
  map_smul' c v := by ext a; simp [mul_left_comm]

/-- The odd component of a series. -/
noncomputable def mO : HatS →ₗ[ℂ] ℂ⟦X⟧ where
  toFun v := PowerSeries.mk fun a => (a.factorial : ℂ)⁻¹ * cS (2 * a + 1) v
  map_add' u v := by ext a; simp [mul_add]
  map_smul' c v := by ext a; simp [mul_left_comm]

theorem coeff_mE (v : HatS) (a : ℕ) :
    PowerSeries.coeff a (mE v) = (a.factorial : ℂ)⁻¹ * cS (2 * a) v :=
  PowerSeries.coeff_mk a fun a => (a.factorial : ℂ)⁻¹ * cS (2 * a) v

theorem coeff_mO (v : HatS) (a : ℕ) :
    PowerSeries.coeff a (mO v) = (a.factorial : ℂ)⁻¹ * cS (2 * a + 1) v :=
  PowerSeries.coeff_mk a fun a => (a.factorial : ℂ)⁻¹ * cS (2 * a + 1) v

theorem cc_mE (v : HatS) : constantCoeff (mE v) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mE]
  exact (congrArg _ (cS_zero v)).trans (mul_zero _)

theorem rep (v : HatS) : hE (mE v) + hO (mO v) = v := by
  refine hat_ext fun k => ?_
  rw [map_add]
  rcases SIm.two_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [(cS_hE a _).1, (cS_hO a _).1, add_zero]
    split_ifs with h
    · rw [coeff_mE, ← mul_assoc, mul_inv_cancel₀ (SIm.fac_ne a), one_mul]
    · rw [show 2 * a = 0 by omega, cS_zero]
  · rw [(cS_hE a _).2, (cS_hO a _).2, coeff_mO, ← mul_assoc,
      mul_inv_cancel₀ (SIm.fac_ne a), one_mul, zero_add]

theorem mE_model {f : ℂ⟦X⟧} (g : ℂ⟦X⟧) (hf : constantCoeff f = 0) : mE (hE f + hO g) = f := by
  ext a
  rw [coeff_mE, map_add, (cS_hE a _).1, (cS_hO a _).1, add_zero]
  split_ifs with h
  · rw [← mul_assoc, inv_mul_cancel₀ (SIm.fac_ne a), one_mul]
  · rw [show a = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, mul_zero]

theorem mO_model (f g : ℂ⟦X⟧) : mO (hE f + hO g) = g := by
  ext a
  rw [coeff_mO, map_add, (cS_hE a _).2, (cS_hO a _).2, zero_add, ← mul_assoc,
    inv_mul_cancel₀ (SIm.fac_ne a), one_mul]

theorem par0 {f g : ℂ⟦X⟧} : hE f + hO g ∈ HP 0 ↔ g = 0 := by
  constructor
  · intro h
    have h1 := Submodule.sub_mem _ h (hE_mem f)
    rw [add_sub_cancel_left] at h1
    have h2 := hP_zero h1 (hO_mem g)
    rw [← mO_model 0 g, h2, map_zero, add_zero, map_zero]
  · rintro rfl
    rw [map_zero, add_zero]
    exact hE_mem f

theorem par1 {f g : ℂ⟦X⟧} (hf : constantCoeff f = 0) : hE f + hO g ∈ HP 1 ↔ f = 0 := by
  constructor
  · intro h
    have h1 := Submodule.sub_mem _ h (hO_mem g)
    rw [add_sub_cancel_right] at h1
    have h2 := hP_zero (hE_mem f) h1
    rw [← mE_model 0 hf, h2, map_zero, add_zero, map_zero]
  · rintro rfl
    rw [map_zero, zero_add]
    exact hO_mem g

/-- Section 5.3: the identities of the superalgebra `NF^s_∞` are the consequences of (U1) and
(U2). -/
theorem ids_U : T ⊤ 1 = (Lab 1).tIdeal {U1, U2} := by
  exact SDer.U_generate

/-- Section 5.3: the multilinear part of the relatively free algebra of `NF^s_∞` has a basis
consisting of one monomial of each block structure. -/
theorem ids_basis {m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab 1).Var)
    (w : {β // ∃ σ, AdmPerm x σ ∧ SInf.bst x σ = β} → Equiv.Perm (Fin m))
    (hw : ∀ β, AdmPerm x (w β) ∧ SInf.bst x (w β) = β.1) :
    ∃ b : Basis {β // ∃ σ, AdmPerm x σ ∧ SInf.bst x σ = β} ℂ ((P x).map (T ⊤ 1).mkQ),
      ∀ β, (b β : (Lab 1).F ℂ ⧸ T ⊤ 1) = (T ⊤ 1).mkQ (mono x (w β)) := by
  refine SInf.thmB_basis le_rfl hm x (fun i => (SCyc.mem_supp_iff ⊤ _).2 ?_) w hw
  rcases Sup.zmod2 (SCyc.lab (x i)).2 with h | h
  · exact ⟨2, ⟨by omega, Subsingleton.elim _ _, by rw [h]; rfl⟩, le_top⟩
  · exact ⟨1, ⟨by omega, Subsingleton.elim _ _, by rw [h]; rfl⟩, le_top⟩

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

theorem pn_eval (n : ℕ) (a : (Lab 1).Var → HatS) (f : (Lab 1).F ℂ) :
    pn n (FreeZ.evalLin (PL 1) a f) = FreeZ.evalLin (PL 1) (fun z => pn n (a z)) f :=
  map_eval (pn n) (pn_mul n) a f

theorem incl_eval (a : (Lab 1).Var → NFs ℂ ⊤) (f : (Lab 1).F ℂ) :
    incl (FreeZ.evalLin (PL 1) a f) = FreeZ.evalLin (PL 1) (fun z => incl (a z)) f :=
  map_eval incl incl_mul a f

/-- The image of a superpolynomial of parity `q` consists of series of parity `q`. -/
theorem img_parity {q : ZMod 2} {f : (Lab 1).F ℂ} (hf : f ∈ (Lab 1).parity ℂ q) {v : HatS}
    (hv : v ∈ img f) : v ∈ HP q := by
  obtain ⟨a, ha, rfl⟩ := hv
  have h : (Lab 1).parity ℂ q ≤ (HP q).comap (FreeZ.evalLin (PL 1) a) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨y, l⟩, hl, rfl⟩
    change FreeZ.evalLin (PL 1) a (FreeZ.basis ℂ (PL 1) (y, l)) ∈ HP q
    rw [FreeZ.evalLin_basis]
    change parSum (PL 1) (y :: l) = q at hl
    subst hl
    clear hf
    induction l generalizing y with
    | nil =>
      rw [parSum_cons, parSum_nil, add_zero]
      exact ha y
    | cons z l ih =>
      rw [parSum_cons]
      exact hP_mul (ha y) (ih z)
  exact h hf

theorem basis_two {Y : Type} (par : Y → ZMod 2) (y z : Y) :
    FreeZ.var ℂ par y * FreeZ.var ℂ par z = FreeZ.basis ℂ par (y, [z]) := by
  rw [FreeZ.basis_eq_rnorm]
  rfl

theorem ev_one (z : (Lab 1).Var) (hz : PL 1 z = 1) : ∃ a : (Lab 1).Var → NFs ℂ ⊤,
    (∀ y, a y ∈ NFs.parity ℂ ⊤ (PL 1 y)) ∧ a z = e 1 ∧ ∀ y, y ≠ z → a y = 0 := by
  classical
  refine ⟨fun y => if y = z then e 1 else 0, fun y => ?_, ite_eq_left rfl,
    fun y hy => ite_eq_right hy⟩
  by_cases h : y = z
  · subst h
    refine (congrArg (· ∈ NFs.parity ℂ ⊤ (PL 1 y)) (ite_eq_left rfl)).mpr ?_
    rw [hz]
    exact Submodule.subset_span ⟨1, rfl, rfl⟩
  · refine (congrArg (· ∈ NFs.parity ℂ ⊤ (PL 1 y)) (ite_eq_right h)).mpr ?_
    exact Submodule.zero_mem _

theorem coeff_one_mul (u v : NFs ℂ ⊤) : SDer.coeffN 1 (u * v) = 0 := by
  rw [← cS_incl, incl_mul, cS_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rcases Nat.eq_zero_or_pos p.1 with h1 | h1
  · rw [h1, cS_zero, zero_mul, mul_zero]
  · rw [show p.2 = 0 by omega, cS_zero, mul_zero, mul_zero]

theorem free_ind {Y : Type} {par : Y → ZMod 2} {p : FreeZ ℂ par → Prop} (h0 : p 0)
    (ha : ∀ f g, p f → p g → p (f + g)) (hs : ∀ (r : ℂ) f, p f → p (r • f))
    (hb : ∀ w, p (FreeZ.basis ℂ par w)) (f : FreeZ ℂ par) : p f := by
  have h : f ∈ Submodule.span ℂ (Set.range (FreeZ.basis ℂ par)) := by
    rw [Basis.span_eq]
    exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | zero => exact h0
  | add f g _ _ h1 h2 => exact ha f g h1 h2
  | smul r f _ h1 => exact hs r f h1
  | mem f h =>
    obtain ⟨w, rfl⟩ := h
    exact hb w

/-- The span of the products. -/
noncomputable def Sq {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A] : Submodule ℂ A :=
  Submodule.span ℂ {u | ∃ a b : A, u = a * b}

theorem sq_free {Y : Type} (par : Y → ZMod 2) (y : Y) (hy : ∀ z, z = y) (f : FreeZ ℂ par) :
    ∃ c : ℂ, f - c • FreeZ.var ℂ par y ∈ (Sq : Submodule ℂ (FreeZ ℂ par)) := by
  induction f using free_ind with
  | h0 => exact ⟨0, by rw [zero_smul, sub_zero]; exact Submodule.zero_mem _⟩
  | ha f g hf hg =>
    obtain ⟨c, hc⟩ := hf
    obtain ⟨d, hd⟩ := hg
    refine ⟨c + d, ?_⟩
    rw [add_smul, add_sub_add_comm]
    exact Submodule.add_mem _ hc hd
  | hs r f hf =>
    obtain ⟨c, hc⟩ := hf
    refine ⟨r * c, ?_⟩
    rw [mul_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ hc
  | hb w =>
    obtain ⟨z, l⟩ := w
    obtain rfl := hy z
    cases l with
    | nil => exact ⟨1, by rw [one_smul, FreeZ.var, sub_self]; exact Submodule.zero_mem _⟩
    | cons b l =>
      refine ⟨0, ?_⟩
      rw [zero_smul, sub_zero, FreeZ.basis_eq_rnorm, List.map_cons, rnorm_cons]
      exact Submodule.subset_span ⟨_, _, rfl⟩

/-- Section 5.3: in contrast with `NF_∞`, which has no non-zero identities, the relatively free
algebra `F/T(NF^s_∞)` is not free: `T(NF^s_∞) ≠ 0`, and `F/T(NF^s_∞)` is not isomorphic to the free
Zinbiel superalgebra on any set of even and odd generators. -/
theorem relfree_not_free : Cyc.T ⊤ 1 = ⊥ ∧ T ⊤ 1 ≠ ⊥ ∧
    ∀ (Y : Type) (par : Y → ZMod 2), ¬ ∃ φ : (Lab 1).F ℂ →ₙₐ[ℂ] FreeZ ℂ par,
      Function.Surjective φ ∧ (∀ p, ∀ f ∈ (Lab 1).parity ℂ p, φ f ∈ FreeZ.parity ℂ par p) ∧
        ∀ f, φ f = 0 ↔ f ∈ T ⊤ 1 := by
  have hy1 : ∀ i : ℕ, PL 1 (((0 : ZMod 1), (1 : ZMod 2)), i) = 1 := fun _ => rfl
  have hv : ∀ z : (Lab 1).Var, PL 1 z = 1 → FreeZ.var ℂ (PL 1) z ∉ T ⊤ 1 := fun z hz h => by
    obtain ⟨a, h1, h2, -⟩ := ev_one z hz
    have h3 := (SDer.mem_T ⊤ _).1 h a h1
    rw [FreeZ.var, FreeZ.evalLin_basis] at h3
    change a z = 0 at h3
    rw [h2] at h3
    exact Chain.e_ne_zero le_rfl le_top h3
  refine ⟨RF.inf_no_identities, fun h => ?_, ?_⟩
  · have h1 := (SDer.U_mem ⊤).1
    rw [h] at h1
    have h2 : SDer.U1 = FreeZ.basis ℂ (PL 1)
        ((((0 : ZMod 1), (0 : ZMod 2)), 0), [(((0 : ZMod 1), (1 : ZMod 2)), 0)]) := by
      rw [FreeZ.basis_eq_rnorm]
      rfl
    rw [h2] at h1
    exact (FreeZ.basis ℂ (PL 1)).ne_zero _ ((Submodule.mem_bot ℂ).1 h1)
  · rintro Y par ⟨φ, hs, hp, hk⟩
    have hFS := (FreeZ.isZinbielSuperalgebra ℂ (PL 1)).isSuperalgebra
    have hYS := (FreeZ.isZinbielSuperalgebra ℂ par).isSuperalgebra
    have hd : ∀ u : FreeZ ℂ par, u ∈ FreeZ.parity ℂ par 0 → u ∈ FreeZ.parity ℂ par 1 → u = 0 :=
      fun u h0 h1 => Submodule.disjoint_def.1 (hYS.indep.pairwiseDisjoint
        (show (0 : ZMod 2) ≠ 1 by decide)) u h0 h1
    have hlift : ∀ p, ∀ u ∈ FreeZ.parity ℂ par p, ∃ f ∈ (Lab 1).parity ℂ p, φ f = u := by
      intro p u hu
      obtain ⟨f, rfl⟩ := hs u
      obtain ⟨b, hb, c, hc, rfl⟩ : ∃ b ∈ (Lab 1).parity ℂ 0, ∃ c ∈ (Lab 1).parity ℂ 1,
          f = b + c := by
        have h1 : f ∈ (Lab 1).parity ℂ 0 ⊔ (Lab 1).parity ℂ 1 := by
          have h2 : f ∈ ⨆ i, (Lab 1).parity ℂ i := by
            rw [show (⨆ i, (Lab 1).parity ℂ i) = ⊤ from hFS.iSup_eq_top]
            exact Submodule.mem_top
          refine (iSup_le fun i => ?_ : (⨆ i, (Lab 1).parity ℂ i) ≤ _) h2
          rcases Sup.zmod2 i with rfl | rfl
          · exact le_sup_left
          · exact le_sup_right
        obtain ⟨b, hb, c, hc, h3⟩ := Submodule.mem_sup.1 h1
        exact ⟨b, hb, c, hc, h3.symm⟩
      have h0 := hp 0 b hb
      have h1 := hp 1 c hc
      rw [map_add] at hu ⊢
      rcases Sup.zmod2 p with rfl | rfl
      · have h2 := Submodule.sub_mem _ hu h0
        rw [add_sub_cancel_left] at h2
        exact ⟨b, hb, by rw [hd _ h2 h1, add_zero]⟩
      · have h2 := Submodule.sub_mem _ hu h1
        rw [add_sub_cancel_right] at h2
        exact ⟨c, hc, by rw [hd _ h0 h2, zero_add]⟩
    have hNF := NFs.isZinbielSuperalgebra ℂ ⊤
    have hE : ∀ q (a : (Lab 1).Var → NFs ℂ ⊤), (∀ z, a z ∈ NFs.parity ℂ ⊤ (PL 1 z)) →
        ∀ f ∈ (Lab 1).parity ℂ q, FreeZ.evalLin (PL 1) a f ∈ NFs.parity ℂ ⊤ q :=
      fun q a ha f hf => by
        rw [← incl_par, incl_eval]
        exact img_parity hf ⟨_, fun z => (incl_par _ _).2 (ha z), rfl⟩
    have hU1 : ∀ u ∈ FreeZ.parity ℂ par 0, ∀ v ∈ FreeZ.parity ℂ par 1, u * v = 0 := by
      intro u hu v hv
      obtain ⟨f, hf, rfl⟩ := hlift 0 u hu
      obtain ⟨g, hg, rfl⟩ := hlift 1 v hv
      rw [← map_mul]
      refine (hk _).2 ((SDer.mem_T ⊤ _).2 fun a ha => ?_)
      rw [FreeZ.evalLin_mul hNF ha]
      exact Sup.even_mul_odd ⊤ (hE 0 a ha f hf) (hE 1 a ha g hg)
    have hU2 : ∀ u ∈ FreeZ.parity ℂ par 1, ∀ v ∈ FreeZ.parity ℂ par 1, u * v = v * u := by
      intro u hu v hv
      obtain ⟨f, hf, rfl⟩ := hlift 1 u hu
      obtain ⟨g, hg, rfl⟩ := hlift 1 v hv
      rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub]
      refine (hk _).2 ((SDer.mem_T ⊤ _).2 fun a ha => ?_)
      rw [map_sub, FreeZ.evalLin_mul hNF ha, FreeZ.evalLin_mul hNF ha, sub_eq_zero]
      exact SCyc.odd_mul_comm ⊤ (hE 1 a ha f hf) (hE 1 a ha g hg)
    have hvp : ∀ y, FreeZ.var ℂ par y ∈ FreeZ.parity ℂ par (par y) := FreeZ.var_mem_parity
    -- there is an odd generator
    obtain ⟨y, hy⟩ : ∃ y, par y = 1 := by
      by_contra h
      have h1 : ∀ y, par y = 0 := fun y => (Sup.zmod2 (par y)).resolve_right fun h2 => h ⟨y, h2⟩
      have h2 : ∀ u : FreeZ ℂ par, u ∈ FreeZ.parity ℂ par 0 := fun u => by
        induction u using free_ind with
        | h0 => exact Submodule.zero_mem _
        | ha f g hf hg => exact Submodule.add_mem _ hf hg
        | hs r f hf => exact Submodule.smul_mem _ _ hf
        | hb w =>
          refine FreeZ.basis_mem_wordSpan w ?_
          generalize (w.1 :: w.2) = l
          induction l with
          | nil => rfl
          | cons b l ih => rw [parSum_cons, ih, h1, add_zero]
      have h3 := hp 1 _ (FreeZ.var_mem_parity (K := ℂ) (par := PL 1)
        (((0 : ZMod 1), (1 : ZMod 2)), 0))
      exact hv _ (hy1 0) ((hk _).1 (hd _ (h2 _) h3))
    -- it is the only generator
    have hone : ∀ z, z = y := fun z => by
      by_contra hzy
      rcases Sup.zmod2 (par z) with h | h
      · have h1 := hU1 _ (h ▸ hvp z) _ (hy ▸ hvp y)
        rw [basis_two] at h1
        exact (FreeZ.basis ℂ par).ne_zero _ h1
      · have h1 := hU2 _ (h ▸ hvp z) _ (hy ▸ hvp y)
        rw [basis_two, basis_two] at h1
        exact hzy (congrArg Prod.fst ((FreeZ.basis ℂ par).injective h1))
    -- the images of two odd variables are dependent modulo the products
    have hsq : (Sq : Submodule ℂ (FreeZ ℂ par)) ≤
        (Sq : Submodule ℂ ((Lab 1).F ℂ)).map (φ : (Lab 1).F ℂ →ₗ[ℂ] FreeZ ℂ par) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, v, rfl⟩
      obtain ⟨f, rfl⟩ := hs u
      obtain ⟨g, rfl⟩ := hs v
      exact ⟨f * g, Submodule.subset_span ⟨f, g, rfl⟩, map_mul φ f g⟩
    have hL : ∀ (a : (Lab 1).Var → NFs ℂ ⊤), (∀ z, a z ∈ NFs.parity ℂ ⊤ (PL 1 z)) →
        ∀ f ∈ (Sq : Submodule ℂ ((Lab 1).F ℂ)), SDer.coeffN 1 (FreeZ.evalLin (PL 1) a f) = 0 := by
      intro a ha f hf
      have h1 : (Sq : Submodule ℂ ((Lab 1).F ℂ)) ≤
          LinearMap.ker (SDer.coeffN 1 ∘ₗ FreeZ.evalLin (PL 1) a) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨u, v, rfl⟩
        refine LinearMap.mem_ker.2 ?_
        rw [LinearMap.comp_apply, FreeZ.evalLin_mul hNF ha, coeff_one_mul]
      exact LinearMap.mem_ker.1 (h1 hf)
    have hdep : ∀ (r s : ℂ) (i j : (Lab 1).Var), PL 1 i = 1 → i ≠ j →
        φ (r • FreeZ.var ℂ (PL 1) i - s • FreeZ.var ℂ (PL 1) j) ∈
          (Sq : Submodule ℂ (FreeZ ℂ par)) → r = 0 := by
      intro r s i j hi hij h
      obtain ⟨g, hg, h1⟩ := hsq h
      change φ g = _ at h1
      rw [← sub_eq_zero, ← map_sub] at h1
      obtain ⟨a, h2, h3, h4⟩ := ev_one i hi
      have h5 := (SDer.mem_T ⊤ _).1 ((hk _).1 h1) a h2
      have h6 := congrArg (SDer.coeffN 1) h5
      have hvar : ∀ z, FreeZ.evalLin (PL 1) a (FreeZ.var ℂ (PL 1) z) = a z := fun z => by
        rw [FreeZ.var, FreeZ.evalLin_basis]
        rfl
      rw [map_sub, map_sub, map_sub, map_sub, hL a h2 g hg, map_smul (FreeZ.evalLin (PL 1) a),
        map_smul (FreeZ.evalLin (PL 1) a), hvar, hvar, h3,
        h4 j hij.symm, smul_zero, map_zero, sub_zero, zero_sub, map_smul, coeffN_e,
        ite_eq_left ⟨rfl, le_rfl⟩, smul_eq_mul, mul_one, neg_eq_zero] at h6
      exact h6
    let i : (Lab 1).Var := (((0 : ZMod 1), (1 : ZMod 2)), 0)
    let j : (Lab 1).Var := (((0 : ZMod 1), (1 : ZMod 2)), 1)
    have hij : i ≠ j := fun h => absurd (congrArg Prod.snd h) (by decide)
    obtain ⟨c, hc⟩ := sq_free par y hone (φ (FreeZ.var ℂ (PL 1) i))
    obtain ⟨d, hd'⟩ := sq_free par y hone (φ (FreeZ.var ℂ (PL 1) j))
    have h1 : d = 0 := hdep d c i j rfl hij (by
      have h2 := Submodule.sub_mem _ (Submodule.smul_mem _ d hc) (Submodule.smul_mem _ c hd')
      rw [map_sub, map_smul, map_smul]
      convert h2 using 1
      rw [smul_sub, smul_sub, smul_smul, smul_smul, mul_comm c d]
      abel)
    refine one_ne_zero (hdep 1 0 j i rfl hij.symm ?_)
    rw [h1, zero_smul, sub_zero] at hd'
    rw [one_smul, zero_smul, sub_zero]
    exact hd'

theorem pw_e {n : ℕ∞} (k : ℕ) :
    rnorm (e 1 : NFs ℂ n) (List.replicate k (e 1)) = e (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, rnorm_cons, ih, NFs.e_mul_e ℂ n le_rfl (by omega),
      cNFs_one _ (by omega), Nat.cast_one, one_smul, Nat.add_comm 1]

/-- Section 5.3: the superalgebra `NF^s_∞` itself is isomorphic to the free Zinbiel superalgebra on
one odd generator, and it has no non-zero identities in one odd variable. -/
theorem free_one : (∃ φ : FreeZ ℂ (fun _ : Unit => (1 : ZMod 2)) ≃ₗ[ℂ] NFs ℂ ⊤,
      (∀ a b, φ (a * b) = φ a * φ b) ∧ φ (FreeZ.var ℂ _ ()) = e 1 ∧
        ∀ p a, φ a ∈ NFs.parity ℂ ⊤ p ↔ a ∈ FreeZ.parity ℂ (fun _ : Unit => (1 : ZMod 2)) p) ∧
    ∀ z : (Lab 1).Var, PL 1 z = 1 → ∀ f ∈ One z, f ∈ T ⊤ 1 → f = 0 := by
  constructor
  · let par : Unit → ZMod 2 := fun _ => 1
    let σ : Unit × List Unit ≃ Idx ⊤ :=
      { toFun := fun w => ⟨w.2.length + 1, by omega, le_top⟩
        invFun := fun k => ((), List.replicate ((k : ℕ) - 1) ())
        left_inv := fun w => by
          refine Prod.ext rfl ?_
          change List.replicate (w.2.length + 1 - 1) () = w.2
          rw [Nat.add_sub_cancel]
          exact (List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩).symm
        right_inv := fun k => Subtype.ext (by
          change (List.replicate ((k : ℕ) - 1) ()).length + 1 = k
          have := k.2.1
          rw [List.length_replicate]
          omega) }
    let φ := (FreeZ.basis ℂ par).equiv (Chain.basis ℂ cNFs ⊤) σ
    have h1 : ∀ w, φ (FreeZ.basis ℂ par w) = e (w.2.length + 1) := fun w => by
      rw [Basis.equiv_apply, ← Chain.e_eq_basis]
      rfl
    have h2 : ∀ a, φ a = FreeZ.evalLin par (fun _ => e 1) a := fun a => by
      have h3 : (φ : FreeZ ℂ par →ₗ[ℂ] NFs ℂ ⊤) = FreeZ.evalLin par (fun _ => e 1) :=
        (FreeZ.basis ℂ par).ext fun w => by
          obtain ⟨u, l⟩ := w
          rw [FreeZ.evalLin_basis, List.map_const', pw_e]
          exact h1 (u, l)
      exact LinearMap.congr_fun h3 a
    have h3 : ∀ x : Unit, (e 1 : NFs ℂ ⊤) ∈ NFs.parity ℂ ⊤ (par x) := fun _ =>
      Submodule.subset_span ⟨1, rfl, rfl⟩
    have h4 : ∀ l : List Unit, parSum par l = ((l.length : ℕ) : ZMod 2) := fun l => by
      induction l with
      | nil => rfl
      | cons b l ih => rw [parSum_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
    refine ⟨φ, fun a b => ?_, h1 ((), []), fun p a => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [h2, h2, h2, FreeZ.evalLin_mul (NFs.isZinbielSuperalgebra ℂ ⊤) h3]
    · have h5 : NFs.parity ℂ ⊤ p ≤ (FreeZ.parity ℂ par p).comap
          (φ.symm : NFs ℂ ⊤ →ₗ[ℂ] FreeZ ℂ par) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨k, hk, rfl⟩
        change φ.symm (e k) ∈ FreeZ.parity ℂ par p
        rcases Nat.eq_zero_or_pos k with rfl | h0
        · rw [Chain.e_eq_zero (Or.inl rfl), map_zero]
          exact Submodule.zero_mem _
        · have h6 := h1 ((), List.replicate (k - 1) ())
          rw [show ((), List.replicate (k - 1) ()).2.length + 1 = k by
            change (List.replicate (k - 1) ()).length + 1 = k
            rw [List.length_replicate]
            omega] at h6
          rw [← h6, LinearEquiv.symm_apply_apply]
          refine FreeZ.basis_mem_wordSpan _ ?_
          rw [h4, List.length_cons, List.length_replicate, Nat.sub_add_cancel h0]
          exact hk
      have h6 := h5 h
      change φ.symm (φ a) ∈ FreeZ.parity ℂ par p at h6
      rwa [LinearEquiv.symm_apply_apply] at h6
    · have h5 : FreeZ.parity ℂ par p ≤ (NFs.parity ℂ ⊤ p).comap
          (φ : FreeZ ℂ par →ₗ[ℂ] NFs ℂ ⊤) := by
        refine FreeZ.wordSpan_le fun w hw => ?_
        change φ (FreeZ.basis ℂ par w) ∈ NFs.parity ℂ ⊤ p
        rw [h1]
        rw [h4] at hw
        exact Submodule.subset_span ⟨_, hw, rfl⟩
      exact h5 h
  · intro z hz f hf hT
    by_contra h0
    obtain ⟨-, hd, J, β, hβ, hJ, -, h1, -⟩ := (SIm.one_poly z).2 f hf h0
    obtain ⟨a, h2, h3, -⟩ := ev_one z hz
    generalize mind f = d at hd hβ hJ h1
    have h4 := congrArg (SDer.coeffN d) ((SDer.mem_T ⊤ f).1 hT a h2)
    have h5 : ∀ j ∈ Icc (d) J, SDer.coeffN d (FreeZ.evalLin (PL 1) a
        (β j • SIm.pw (FreeZ.var ℂ (PL 1) z) j)) = if j = d then β j else 0 := by
      intro j hj
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by have := (Finset.mem_Icc.1 hj).1; omega⟩
      rw [map_smul, map_smul, ← SIm.basis_rep, FreeZ.evalLin_basis, List.map_replicate, h3, pw_e,
        coeffN_e, smul_eq_mul]
      by_cases h : k + 1 = d
      · rw [ite_eq_left ⟨h.symm, by omega⟩, ite_eq_left h, mul_one]
      · rw [ite_eq_right fun h' => h h'.1.symm, ite_eq_right h, mul_zero]
    rw [h1, map_sum, map_sum, Finset.sum_congr rfl h5, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_Icc.2 ⟨le_rfl, hJ⟩), map_zero] at h4
    exact hβ h4

/-! ### Section 5.3: the completion -/

/-- Section 5.3: the product of the completion extends the product of `NF^s_∞`, and the completion
is a Zinbiel superalgebra. -/
theorem hat_product : (∀ i j, 1 ≤ i → 1 ≤ j → eS i * eS j = (cNFs i j : ℂ) • eS (i + j)) ∧
    (Function.Injective incl ∧ (∀ a b, incl (a * b) = incl a * incl b) ∧
      (∀ k, incl (e k) = eS k) ∧ ∀ p a, incl a ∈ HP p ↔ a ∈ NFs.parity ℂ ⊤ p) ∧
    ZinbielGradings.IsZinbielSuperalgebra HP := by
  exact ⟨fun _ _ hi hj => eS_mul hi hj, ⟨incl_inj, incl_mul, incl_e, incl_par⟩, hat_super⟩

theorem exists_cS {a : HatS} (h : a ≠ 0) : {k | cS k a ≠ 0}.Nonempty := by
  by_contra h1
  refine h (hat_ext fun k => ?_)
  rw [map_zero]
  by_contra h2
  exact h1 ⟨k, h2⟩

theorem ord_iff {N : ℕ} {a : HatS} : a ≠ 0 ∧ ordH a = N ↔ (∀ k, k < N → cS k a = 0) ∧
    cS N a ≠ 0 := by
  constructor
  · rintro ⟨h2, rfl⟩
    exact ⟨fun k hk => not_not.1 (Nat.notMem_of_lt_sInf hk), Nat.sInf_mem (exists_cS h2)⟩
  · rintro ⟨h2, h3⟩
    refine ⟨fun h => h3 (by rw [h, map_zero]), le_antisymm (Nat.sInf_le h3) ?_⟩
    refine le_csInf ⟨N, h3⟩ fun k hk => ?_
    by_contra h
    exact hk (h2 k (not_le.1 h))

theorem mem_OS {N : ℕ} {a : HatS} : a ∈ OS N ↔
    a ∈ HP (N : ZMod 2) ∧ (∀ k, k < N → cS k a = 0) ∧ cS N a ≠ 0 := by
  constructor
  · rintro ⟨h1, ⟨p, hp⟩, h2⟩
    have h3 := ord_iff.1 ⟨h1, h2⟩
    exact ⟨by rw [hp N h3.2]; exact hp, h3⟩
  · rintro ⟨h1, h2⟩
    have h3 := ord_iff.2 h2
    exact ⟨h3.1, ⟨_, h1⟩, h3.2⟩

theorem mem_VH {N : ℕ} {a : HatS} : a ∈ VH N ↔ ∀ k, cS k a ≠ 0 → ∃ j, k = N + 2 * j := by
  constructor
  · rintro ⟨h1, h2⟩ k hk
    have h3 := SIm.cast_iff.1 (h1 k hk)
    have h4 : N ≤ k := by
      by_contra h
      exact hk (h2 k (not_le.1 h))
    exact ⟨(k - N) / 2, by omega⟩
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · obtain ⟨j, rfl⟩ := h k hk
      exact SIm.cast_iff.2 (by omega)
    · by_contra h1
      obtain ⟨j, rfl⟩ := h k h1
      omega

/-- Section 5.3: `O^s_N` and `V̂_N` in terms of the coefficients. -/
theorem OS_iff {N : ℕ} {a : HatS} : (a ∈ OS N ↔
    a ∈ HP (N : ZMod 2) ∧ (∀ k, k < N → cS k a = 0) ∧ cS N a ≠ 0) ∧
      (a ∈ VH N ↔ ∀ k, cS k a ≠ 0 → ∃ j, k = N + 2 * j) := by
  exact ⟨mem_OS, mem_VH⟩

/-- Proof of Proposition 48 (`prop:superimagesinf`): the completion is
`u ℂ⟦u⟧ ⊕ θ ℂ⟦u⟧` with the product of Proposition 26 (`prop:supermodel`). -/
theorem hat_model :
    (∀ a, 1 ≤ a → hE ((a.factorial : ℂ)⁻¹ • (X : ℂ⟦X⟧) ^ a) = eS (2 * a)) ∧
    (∀ a, hO ((a.factorial : ℂ)⁻¹ • (X : ℂ⟦X⟧) ^ a) = eS (2 * a + 1)) ∧
    (∀ v : HatS, ∃! p : ℂ⟦X⟧ × ℂ⟦X⟧, constantCoeff p.1 = 0 ∧ v = hE p.1 + hO p.2) ∧
    (∀ f g, constantCoeff f = 0 → (hE f + hO g ∈ HP 0 ↔ g = 0) ∧ (hE f + hO g ∈ HP 1 ↔ f = 0)) ∧
    ∀ f g h k : ℂ⟦X⟧, constantCoeff f = 0 → constantCoeff h = 0 →
      (hE f + hO g) * (hE h + hO k) =
        hE (itg (PowerSeries.derivative f * h) + itg (g * k)) + hO (g * h) := by
  refine ⟨fun a ha => pn_ext fun n => ?_, fun a => pn_ext fun n => ?_, fun v =>
    ⟨(mE v, mO v), ⟨cc_mE v, (rep v).symm⟩, ?_⟩, fun f g hf => ⟨par0, par1 hf⟩,
    fun f g h k _ hh => mul_model f g k hh⟩
  · rw [pn_hE, SIm.rE_mon n ha]
    refine SIm.cf_ext fun k h1 h2 => ?_
    rw [cf_pn h2, SIm.cf_e, cS_eS]
    exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
  · rw [pn_hO, SIm.rO_mon n a]
    refine SIm.cf_ext fun k h1 h2 => ?_
    rw [cf_pn h2, SIm.cf_e, cS_eS]
    exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
  · rintro ⟨f, g⟩ ⟨hf, rfl⟩
    exact Prod.ext (mE_model g hf).symm (mO_model f g).symm

/-! ### Proposition 48 (`prop:superimagesinf`): Lemma 45 for the completion -/

/-- The map `Ψ`. -/
noncomputable def psL {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (ρ : ℂ⟦X⟧) : HatS →ₗ[ℂ] HatS where
  toFun v := hE ((mE v).subst φ) + hO (ρ * (mO v).subst φ)
  map_add' u v := by
    rw [map_add, map_add, subst_add (Im.hs hφ), subst_add (Im.hs hφ), mul_add, map_add, map_add]
    abel
  map_smul' c v := by
    rw [map_smul, map_smul, subst_smul (Im.hs hφ), subst_smul (Im.hs hφ), mul_smul_comm, map_smul,
      map_smul, RingHom.id_apply, smul_add]

theorem psL_rd {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (ρ : ℂ⟦X⟧) {f : ℂ⟦X⟧} (g : ℂ⟦X⟧)
    (hf : constantCoeff f = 0) :
    psL hφ ρ (hE f + hO g) = hE (f.subst φ) + hO (ρ * g.subst φ) := by
  change hE ((mE (hE f + hO g)).subst φ) + hO (ρ * (mO (hE f + hO g)).subst φ) = _
  rw [mE_model g hf, mO_model]

theorem psL_mul {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) {ρ : ℂ⟦X⟧}
    (hρ : ρ ^ 2 = PowerSeries.derivative φ) (v w : HatS) :
    psL hφ ρ (v * w) = psL hφ ρ v * psL hφ ρ w := by
  have hv := cc_mE v
  have hw := cc_mE w
  rw [← rep v, ← rep w]
  generalize mE v = f at hv ⊢
  generalize mO v = g
  generalize mE w = h at hw ⊢
  generalize mO w = k
  rw [mul_model f g k hw, psL_rd hφ ρ g hv, psL_rd hφ ρ k hw,
    mul_model _ _ _ (Im.cc_subst hφ hw),
    psL_rd hφ ρ _ (by rw [map_add, SIm.cc_itg, SIm.cc_itg, add_zero]), subst_add (Im.hs hφ),
    (SIm.psi_series hφ hρ f h).2.1, (SIm.psi_series hφ hρ g k).2.2.2.2,
    (SIm.psi_series hφ hρ g h).1]

theorem psL_bij {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ ≠ 0)
    {ρ : ℂ⟦X⟧} (hρ : ρ ^ 2 = PowerSeries.derivative φ) : Function.Bijective (psL hφ ρ) := by
  obtain ⟨χ, hχ, h2, h3⟩ := Im.exists_compInv hφ h1
  have hinv : ∀ p : ℂ⟦X⟧, (PowerSeries.subst χ (p.subst φ : ℂ⟦X⟧) : ℂ⟦X⟧) = p := fun p => by
    rw [subst_comp_subst_apply (Im.hs hφ) (Im.hs hχ), h3, X_subst]
  have hinv' : ∀ p : ℂ⟦X⟧, (PowerSeries.subst φ (p.subst χ : ℂ⟦X⟧) : ℂ⟦X⟧) = p := fun p => by
    rw [subst_comp_subst_apply (Im.hs hχ) (Im.hs hφ), h2, X_subst]
  have hu : IsUnit ρ :=
    PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 (SIm.cc_rho h1 hρ))
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv0 := cc_mE v
    rw [← rep v] at hv ⊢
    generalize mE v = f at hv0 hv ⊢
    generalize mO v = g at hv ⊢
    rw [psL_rd hφ ρ g hv0] at hv
    have h4 := par0.1 (by rw [hv]; exact Submodule.zero_mem (HP 0))
    have h5 := (par1 (Im.cc_subst hφ hv0)).1 (by rw [hv]; exact Submodule.zero_mem (HP 1))
    have h6 := (hu.mul_right_eq_zero).1 h4
    have h7 : (PowerSeries.subst χ (0 : ℂ⟦X⟧) : ℂ⟦X⟧) = 0 := by
      rw [← coe_substAlgHom (Im.hs hχ), map_zero]
    rw [← hinv f, ← hinv g, h5, h6, h7, map_zero, map_zero, add_zero]
  · intro v
    obtain ⟨σ, hσ⟩ := hu.exists_right_inv
    refine ⟨hE ((mE v).subst χ) + hO ((σ * mO v).subst χ), ?_⟩
    rw [psL_rd hφ ρ _ (Im.cc_subst hχ (cc_mE v)), hinv', hinv', ← mul_assoc, hσ, one_mul, rep]

/-- The automorphism `Ψ`. -/
noncomputable def psE {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ ≠ 0)
    {ρ : ℂ⟦X⟧} (hρ : ρ ^ 2 = PowerSeries.derivative φ) : HatS ≃ₐ[ℂ] HatS :=
  { LinearEquiv.ofBijective (psL hφ ρ) (psL_bij hφ h1 hρ) with map_mul' := psL_mul hφ hρ }

theorem psE_apply {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ ≠ 0)
    {ρ : ℂ⟦X⟧} (hρ : ρ ^ 2 = PowerSeries.derivative φ) (v : HatS) :
    psE hφ h1 hρ v = psL hφ ρ v := rfl

/-- Proof of Proposition 48 (`prop:superimagesinf`): the maps `Ψ(f) = f ∘ φ`, `Ψ(θ g) = θ ρ (g ∘ φ)`
of Lemma 45 (`lem:superorbits`), where `ρ² = φ'`, are automorphisms of `u ℂ⟦u⟧ ⊕ θ ℂ⟦u⟧`. -/
theorem psi_aut {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ ≠ 0) :
    (∃ ρ : ℂ⟦X⟧, ρ ^ 2 = PowerSeries.derivative φ) ∧
    ∀ ρ : ℂ⟦X⟧, ρ ^ 2 = PowerSeries.derivative φ → ∃ ψ : HatS ≃ₐ[ℂ] HatS, IsAut ψ ∧
      (∀ f : ℂ⟦X⟧, constantCoeff f = 0 → ψ (hE f) = hE (f.subst φ)) ∧
        ∀ g : ℂ⟦X⟧, ψ (hO g) = hO (ρ * g.subst φ) := by
  refine ⟨SIm.exists_sqrt (by rwa [SIm.cc_deriv]), fun ρ hρ => ⟨psE hφ h1 hρ, fun p x => ?_,
    fun f hf => ?_, fun g => ?_⟩⟩
  · have hz : ((0 : ℂ⟦X⟧).subst φ : ℂ⟦X⟧) = 0 := by
      rw [← coe_substAlgHom (Im.hs hφ), map_zero]
    have hinj := (psL_bij hφ h1 hρ).1
    have key : ∀ q x, x ∈ HP q → psL hφ ρ x ∈ HP q := fun q x hx => by
      have h0 := cc_mE x
      rw [← rep x] at hx ⊢
      rw [psL_rd hφ ρ _ h0]
      rcases Sup.zmod2 q with rfl | rfl
      · rw [par0] at hx ⊢
        rw [hx, hz, mul_zero]
      · rw [par1 h0] at hx
        rw [par1 (Im.cc_subst hφ h0), hx, hz]
    refine ⟨fun h => ?_, key p x⟩
    rw [psE_apply] at h
    obtain ⟨b, hb, c, hc, rfl⟩ := hP_split x
    rw [map_add] at h
    rcases Sup.zmod2 p with rfl | rfl
    · have h2 := Submodule.sub_mem _ h (key 0 b hb)
      rw [add_sub_cancel_left] at h2
      rw [hinj ((hP_zero h2 (key 1 c hc)).trans (map_zero _).symm), add_zero]
      exact hb
    · have h2 := Submodule.sub_mem _ h (key 1 c hc)
      rw [add_sub_cancel_right] at h2
      rw [hinj ((hP_zero (key 0 b hb) h2).trans (map_zero _).symm), zero_add]
      exact hc
  · have h := psL_rd hφ ρ 0 hf
    rwa [← coe_substAlgHom (Im.hs hφ), map_zero, map_zero, mul_zero, map_zero, add_zero, add_zero,
      coe_substAlgHom] at h
  · have h := psL_rd hφ ρ (f := 0) g (map_zero _)
    rwa [← coe_substAlgHom (Im.hs hφ), map_zero, map_zero, map_zero, zero_add, zero_add,
      coe_substAlgHom] at h

theorem OS_pos {N : ℕ} {a : HatS} (h : a ∈ OS N) : 1 ≤ N := by
  by_contra h'
  refine (mem_OS.1 h).2.2 ?_
  rw [show N = 0 by omega, cS_zero]

theorem OS_hE {a : ℕ} {v : HatS} (hv : v ∈ OS (2 * a)) :
    ∃ r : ℂ⟦X⟧, constantCoeff r ≠ 0 ∧ v = hE (X ^ a * r) := by
  obtain ⟨h1, h2, h3⟩ := mem_OS.1 hv
  rw [SIm.cast_even, ← rep v, par0] at h1
  have h4 : (X : ℂ⟦X⟧) ^ a ∣ mE v := PowerSeries.X_pow_dvd_iff.2 fun k hk => by
    rw [coeff_mE, h2 _ (by omega), mul_zero]
  obtain ⟨r, hr⟩ := h4
  refine ⟨r, ?_, ?_⟩
  · rw [← (Im.coeff_X_mul a r).2, ← hr, coeff_mE]
    exact mul_ne_zero (inv_ne_zero (SIm.fac_ne a)) h3
  · rw [← hr]
    have h5 := rep v
    rw [h1, map_zero, add_zero] at h5
    exact h5.symm

theorem OS_hO {a : ℕ} {v : HatS} (hv : v ∈ OS (2 * a + 1)) :
    ∃ r : ℂ⟦X⟧, constantCoeff r ≠ 0 ∧ v = hO (X ^ a * r) := by
  obtain ⟨h1, h2, h3⟩ := mem_OS.1 hv
  rw [SIm.cast_odd, ← rep v, par1 (cc_mE v)] at h1
  have h4 : (X : ℂ⟦X⟧) ^ a ∣ mO v := PowerSeries.X_pow_dvd_iff.2 fun k hk => by
    rw [coeff_mO, h2 _ (by omega), mul_zero]
  obtain ⟨r, hr⟩ := h4
  refine ⟨r, ?_, ?_⟩
  · rw [← (Im.coeff_X_mul a r).2, ← hr, coeff_mO]
    exact mul_ne_zero (inv_ne_zero (SIm.fac_ne a)) h3
  · rw [← hr]
    have h5 := rep v
    rw [h1, map_zero, zero_add] at h5
    exact h5.symm

/-- Proof of Proposition 48 (`prop:superimagesinf`): every series of `O^s_N` is the image of `e_N`
under an automorphism `Ψ` of Lemma 45 (`lem:superorbits`). -/
theorem exists_aut {N : ℕ} (hN : 1 ≤ N) {v : HatS} (hv : v ∈ OS N) :
    ∃ φ ρ : ℂ⟦X⟧, constantCoeff φ = 0 ∧ PowerSeries.coeff 1 φ ≠ 0 ∧
      ρ ^ 2 = PowerSeries.derivative φ ∧ ∃ ψ : HatS ≃ₐ[ℂ] HatS, IsAut ψ ∧
        (∀ f : ℂ⟦X⟧, constantCoeff f = 0 → ψ (hE f) = hE (f.subst φ)) ∧
          (∀ g : ℂ⟦X⟧, ψ (hO g) = hO (ρ * g.subst φ)) ∧ ψ (eS N) = v := by
  rcases SIm.two_cases N with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have ha : 1 ≤ a := by omega
    obtain ⟨r, hr, rfl⟩ := OS_hE hv
    obtain ⟨h, hh, h1⟩ := SIm.norm_form r hr
    obtain ⟨φ, w, -, -, h3, h4, h5⟩ := SIm.trans_even ha hr hh
    obtain ⟨⟨ρ, hρ⟩, h6⟩ := psi_aut h3 h4
    obtain ⟨ψ, h7, h8, h9⟩ := h6 ρ hρ
    refine ⟨φ, ρ, h3, h4, hρ, ψ, h7, h8, h9, ?_⟩
    rw [← hat_model.1 a ha, h8 _ ?_, h5, ← mul_smul_comm, ← h1]
    rw [PowerSeries.smul_eq_C_mul, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega), mul_zero]
  · obtain ⟨r, hr, rfl⟩ := OS_hO hv
    obtain ⟨h, hh, h1⟩ := SIm.norm_form r hr
    obtain ⟨-, -, -, φ, w, ρ, -, -, h3, h4, -, -, hρ, -, h5⟩ := SIm.trans_odd a hr hh
    obtain ⟨ψ, h7, h8, h9⟩ := (psi_aut h3 h4).2 ρ hρ
    refine ⟨φ, ρ, h3, h4, hρ, ψ, h7, h8, h9, ?_⟩
    rw [← hat_model.2.1 a, h9, h5, ← mul_smul_comm, ← h1]

theorem IsAut.symm {ψ : HatS ≃ₐ[ℂ] HatS} (h : IsAut ψ) : IsAut ψ.symm := fun p x => by
  rw [← h, AlgEquiv.apply_symm_apply]

theorem IsAut.trans {ψ χ : HatS ≃ₐ[ℂ] HatS} (h : IsAut ψ) (h' : IsAut χ) :
    IsAut (ψ.trans χ) := fun p x => by
  rw [AlgEquiv.trans_apply, h', h]

theorem filS_one : FilS 1 = ⊤ := eq_top_iff.2 fun a _ k hk => by
  rw [show k = 0 by omega, cS_zero]

theorem filS_pow {N : ℕ} (hN : 1 ≤ N) : leftPow ℂ HatS N = FilS N := by
  induction N, hN using Nat.le_induction with
  | base => exact filS_one.symm
  | succ N hN ih =>
    rw [ZinbielGradings.leftPow_succ hN, ih]
    refine le_antisymm (Submodule.map₂_le.2 fun a _ b hb k hk => ?_) fun a ha => ?_
    · change cS k (a * b) = 0
      rw [cS_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rcases Nat.eq_zero_or_pos p.1 with h2 | h2
      · rw [h2, cS_zero, zero_mul, mul_zero]
      · rw [hb p.2 (by omega), mul_zero, mul_zero]
    · have h1 : a = eS 1 * ser fun k => cS (k + 1) a := by
        refine hat_ext fun k => ?_
        rw [cS_mul]
        rcases Nat.lt_or_ge k 2 with h2 | h2
        · rw [ha k (by omega), Finset.sum_eq_zero]
          intro p hp
          have h3 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          rw [cS_eS, cS_ser]
          by_cases h4 : p.1 = 1
          · rw [ite_eq_left (by omega : p.2 = 0), mul_zero, mul_zero]
          · rw [ite_eq_right fun h5 => h4 h5.1, zero_mul, mul_zero]
        · rw [Finset.sum_eq_single (1, k - 1)]
          · rw [cS_eS, cS_ser, ite_eq_left ⟨rfl, le_rfl⟩, ite_eq_right (by simp only; omega),
              cNFs_one _ (by omega), Nat.cast_one, one_mul, one_mul,
              Nat.sub_add_cancel (by omega)]
          · rintro ⟨p, q⟩ hp hne
            have h3 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
            have h4 : p ≠ 1 := fun h4 => hne (Prod.ext h4 (by simp only at h3 ⊢; omega))
            rw [cS_eS, ite_eq_right fun h5 => h4 h5.1, zero_mul, mul_zero]
          · exact fun h => absurd
              (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp only; omega)) h
      rw [h1]
      refine Submodule.apply_mem_map₂ (LinearMap.mul ℂ HatS) Submodule.mem_top fun k hk => ?_
      rw [cS_ser]
      split_ifs
      · rfl
      · exact ha (k + 1) (by omega)

theorem aut_fil (ψ : HatS ≃ₐ[ℂ] HatS) {N : ℕ} (hN : 1 ≤ N) {a : HatS} (ha : a ∈ FilS N) :
    ψ a ∈ FilS N := by
  let ψL : HatS →ₗ[ℂ] HatS := { toFun := ψ, map_add' := map_add ψ, map_smul' := map_smul ψ }
  have h : ∀ M, 1 ≤ M → leftPow ℂ HatS M ≤ (leftPow ℂ HatS M).comap ψL := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => exact fun _ _ => Submodule.mem_top
    | succ k hk ih =>
      rw [ZinbielGradings.leftPow_succ hk]
      refine Submodule.map₂_le.2 fun x _ y hy => ?_
      change ψ (x * y) ∈ Submodule.map₂ (LinearMap.mul ℂ HatS) ⊤ (leftPow ℂ HatS k)
      rw [map_mul]
      exact Submodule.apply_mem_map₂ _ Submodule.mem_top (ih hy)
  rw [← filS_pow hN] at ha ⊢
  exact h N hN ha

theorem OS_fil {N : ℕ} {a : HatS} : a ∈ OS N ↔
    a ∈ HP (N : ZMod 2) ∧ a ∈ FilS N ∧ a ∉ FilS (N + 1) := by
  rw [mem_OS]
  refine and_congr_right fun _ => and_congr_right fun h => not_congr ⟨fun h1 k hk => ?_,
    fun h1 => h1 N (Nat.lt_succ_self N)⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h2 | rfl
  · exact h k h2
  · exact h1

theorem aut_OS {ψ : HatS ≃ₐ[ℂ] HatS} (hψ : IsAut ψ) {N : ℕ} {a : HatS} (ha : a ∈ OS N) :
    ψ a ∈ OS N := by
  have hN := OS_pos ha
  obtain ⟨h1, h2, h3⟩ := OS_fil.1 ha
  refine OS_fil.2 ⟨(hψ _ _).2 h1, aut_fil ψ hN h2, fun h => h3 ?_⟩
  have h4 := aut_fil ψ.symm (by omega) h
  rwa [AlgEquiv.symm_apply_apply] at h4

theorem OS_eS {N : ℕ} (hN : 1 ≤ N) : eS N ∈ OS N := by
  refine mem_OS.2 ⟨fun k hk => ?_, fun k hk => ?_, ?_⟩
  · rw [cS_eS] at hk
    by_contra h
    exact hk (ite_eq_right fun h' => h (congrArg _ h'.1))
  · rw [cS_eS, ite_eq_right fun h => hk.ne h.1]
  · rw [cS_eS, ite_eq_left ⟨rfl, hN⟩]
    exact one_ne_zero

theorem exists_aut₂ {N : ℕ} {a b : HatS} (ha : a ∈ OS N) (hb : b ∈ OS N) :
    ∃ ψ : HatS ≃ₐ[ℂ] HatS, IsAut ψ ∧ ψ a = b := by
  obtain ⟨-, -, -, -, -, ψ₁, h3, -, -, h4⟩ := exists_aut (OS_pos ha) ha
  obtain ⟨-, -, -, -, -, ψ₂, h5, -, -, h6⟩ := exists_aut (OS_pos ha) hb
  refine ⟨ψ₁.symm.trans ψ₂, h3.symm.trans h5, ?_⟩
  rw [AlgEquiv.trans_apply, ← h4, AlgEquiv.symm_apply_apply, h6]

theorem orbit_eq {N : ℕ} {a : HatS} (ha : a ∈ OS N) :
    {b | ∃ ψ : HatS ≃ₐ[ℂ] HatS, IsAut ψ ∧ ψ a = b} = OS N := by
  ext b
  constructor
  · rintro ⟨ψ, h, rfl⟩
    exact aut_OS h ha
  · exact fun hb => exists_aut₂ ha hb

theorem mem_OS_ord {p : ZMod 2} {a : HatS} (ha : a ∈ HP p) (h : a ≠ 0) :
    a ∈ OS (ordH a) ∧ ((ordH a : ℕ) : ZMod 2) = p := by
  have h1 : a ∈ OS (ordH a) := ⟨h, ⟨p, ha⟩, rfl⟩
  exact ⟨h1, ha _ (mem_OS.1 h1).2.2⟩

/-- Proposition 48 (`prop:superimagesinf`), Lemma 45 for the completion: the sets `O^s_1, O^s_2, …`
are the orbits of the group of automorphisms of the superalgebra on the set of non-zero homogeneous
elements. -/
theorem orbits :
    {U : Set HatS | ∃ a, a ≠ 0 ∧ (∃ p, a ∈ HP p) ∧
      U = {b | ∃ ψ : HatS ≃ₐ[ℂ] HatS, IsAut ψ ∧ ψ a = b}} = {U | ∃ N, 1 ≤ N ∧ U = OS N} := by
  ext U
  constructor
  · rintro ⟨a, ha, ⟨p, hp⟩, rfl⟩
    have h := (mem_OS_ord hp ha).1
    exact ⟨ordH a, OS_pos h, orbit_eq h⟩
  · rintro ⟨N, h1, rfl⟩
    have h := OS_eS h1
    exact ⟨eS N, h.1, h.2.1, (orbit_eq h).symm⟩

/-! ### Proposition 48 (`prop:superimagesinf`): Theorem 46 for the completion -/

theorem zero_mem_img (f : (Lab 1).F ℂ) : (0 : HatS) ∈ img f := by
  refine ⟨fun _ => 0, fun _ => Submodule.zero_mem _, ?_⟩
  exact (map_eval (0 : HatS →ₗ[ℂ] HatS) (fun a b => (mul_zero _).symm) (fun _ => 0) f).symm

/-- An automorphism as a linear map. -/
def lm (ψ : HatS ≃ₐ[ℂ] HatS) : HatS →ₗ[ℂ] HatS where
  toFun := ψ
  map_add' := map_add ψ
  map_smul' := map_smul ψ

theorem mem_un {S : Set ℕ} {v : HatS} :
    v ∈ ({0} ∪ ⋃ N ∈ S, OS N : Set HatS) ↔ v = 0 ∨ ∃ N ∈ S, v ∈ OS N := by
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]

/-- Proposition 48 (`prop:superimagesinf`), Theorem 46 (A) for the completion:
`f(A) = {0} ∪ ⋃_{N ∈ S(f)} O^s_N`, where `S(f) ⊆ {N : N ≡ q (mod 2)}`. -/
theorem thmA {q : ZMod 2} {f : (Lab 1).F ℂ} (hf : f ∈ (Lab 1).parity ℂ q) :
    img f = {0} ∪ ⋃ N ∈ S f, OS N ∧ S f ⊆ {N | 1 ≤ N ∧ (N : ZMod 2) = q} := by
  constructor
  · ext v
    rw [mem_un]
    constructor
    · intro hv
      by_cases h0 : v = 0
      · exact Or.inl h0
      · exact Or.inr ⟨ordH v, ⟨v, hv, h0, rfl⟩, (mem_OS_ord (img_parity hf hv) h0).1⟩
    · rintro (rfl | ⟨N, ⟨u, hu, h0, rfl⟩, hv⟩)
      · exact zero_mem_img f
      · obtain ⟨ψ, h1, rfl⟩ := exists_aut₂ (mem_OS_ord (img_parity hf hu) h0).1 hv
        obtain ⟨a, ha, rfl⟩ := hu
        exact ⟨fun z => ψ (a z), fun z => (h1 _ _).2 (ha z), (map_eval (lm ψ) (map_mul ψ) a f).symm⟩
  · rintro N ⟨v, hv, h0, rfl⟩
    obtain ⟨h1, h2⟩ := mem_OS_ord (img_parity hf hv) h0
    exact ⟨OS_pos h1, h2⟩

theorem VH_union (N₀ : ℕ) : (VH N₀ : Set HatS) = {0} ∪ ⋃ N ∈ {N | ∃ j, N = N₀ + 2 * j}, OS N := by
  ext a
  rw [mem_un, SetLike.mem_coe]
  constructor
  · intro ha
    by_cases h0 : a = 0
    · exact Or.inl h0
    · have h1 := (mem_OS_ord ha.1 h0).1
      exact Or.inr ⟨ordH a, mem_VH.1 ha _ (mem_OS.1 h1).2.2, h1⟩
  · rintro (rfl | ⟨N, ⟨j, rfl⟩, ha⟩)
    · exact Submodule.zero_mem _
    · obtain ⟨h2, h3, -⟩ := mem_OS.1 ha
      rw [SIm.cast_iff.2 (show (N₀ + 2 * j) % 2 = N₀ % 2 by omega)] at h2
      exact ⟨h2, fun k hk => h3 k (by omega)⟩

theorem space_iff {q : ZMod 2} {S : Set ℕ} (hS : S ⊆ {N | 1 ≤ N ∧ (N : ZMod 2) = q}) :
    (∃ U : Submodule ℂ HatS, (U : Set HatS) = {0} ∪ ⋃ N ∈ S, OS N) ↔
      S = ∅ ∨ ∃ N₀, 1 ≤ N₀ ∧ S = {N | ∃ j, N = N₀ + 2 * j} := by
  constructor
  · rintro ⟨U, hU⟩
    by_cases h0 : S = ∅
    · exact Or.inl h0
    · have hm := Nat.sInf_mem (Set.ne_empty_iff_nonempty.1 h0)
      refine Or.inr ⟨sInf S, (hS hm).1, Set.Subset.antisymm (fun N hN => ?_) ?_⟩
      · have h1 := Nat.sInf_le hN
        have h2 := SIm.cast_iff.1 ((hS hN).2.trans (hS hm).2.symm)
        exact ⟨(N - sInf S) / 2, by omega⟩
      · rintro _ ⟨j, rfl⟩
        by_contra h1
        have h2 : j ≠ 0 := by
          rintro rfl
          exact h1 hm
        have h4 := OS_eS (hS hm).1
        have h5 := OS_eS (show 1 ≤ sInf S + 2 * j by have := (hS hm).1; omega)
        have h6 : eS (sInf S) + eS (sInf S + 2 * j) ∈ OS (sInf S) := by
          have h7 := (mem_OS.1 h5).1
          rw [SIm.cast_iff.2 (show (sInf S + 2 * j) % 2 = sInf S % 2 by omega)] at h7
          refine mem_OS.2 ⟨Submodule.add_mem _ (mem_OS.1 h4).1 h7, fun k hk => ?_, ?_⟩
          · rw [map_add, (mem_OS.1 h4).2.1 k hk, (mem_OS.1 h5).2.1 k (by omega), add_zero]
          · rw [map_add, (mem_OS.1 h5).2.1 _ (by omega), add_zero]
            exact (mem_OS.1 h4).2.2
        have h7 : ∀ v ∈ OS (sInf S), v ∈ U := fun v hv => by
          rw [← SetLike.mem_coe, hU, mem_un]
          exact Or.inr ⟨_, hm, hv⟩
        have h8 := U.sub_mem (h7 _ h6) (h7 _ h4)
        rw [add_sub_cancel_left, ← SetLike.mem_coe, hU, mem_un] at h8
        rcases h8 with h8 | ⟨M, hM, h8⟩
        · exact h5.1 h8
        · exact h1 ((h8.2.2.symm.trans h5.2.2) ▸ hM)
  · rintro (rfl | ⟨N₀, -, rfl⟩)
    · refine ⟨⊥, ?_⟩
      ext a
      rw [mem_un]
      simp
    · exact ⟨_, VH_union N₀⟩

/-- Proposition 48 (`prop:superimagesinf`), Theorem 46 (A) for the completion: `f(A)` is a vector
space iff `S(f) = ∅` or `S(f) = {N_0, N_0 + 2, …}`. -/
theorem thmA_space {q : ZMod 2} {f : (Lab 1).F ℂ} (hf : f ∈ (Lab 1).parity ℂ q) :
    (∃ U : Submodule ℂ HatS, (U : Set HatS) = img f) ↔
      S f = ∅ ∨ ∃ N₀, 1 ≤ N₀ ∧ S f = {N | ∃ j, N = N₀ + 2 * j} := by
  rw [(thmA hf).1]
  exact space_iff (thmA hf).2

/-- Proposition 48 (`prop:superimagesinf`), Theorem 46 (A) for the completion: if
`S(f) = {N_0, N_0 + 2, …}`, then `f(A) = V̂_{N_0}`; if `S(f) = ∅`, then `f(A) = {0}`. -/
theorem thmA_V {q : ZMod 2} {f : (Lab 1).F ℂ} (hf : f ∈ (Lab 1).parity ℂ q) :
    (∀ N₀, 1 ≤ N₀ → S f = {N | ∃ j, N = N₀ + 2 * j} → img f = VH N₀) ∧
      (S f = ∅ → img f = {0}) := by
  constructor
  · intro N₀ _ h
    rw [(thmA hf).1, h, VH_union]
  · intro h
    rw [(thmA hf).1, h]
    ext a
    rw [mem_un]
    simp

/-- Proposition 48 (`prop:superimagesinf`): the space `V̂_N` of series is larger than the linear
span of `e_N, e_{N+2}, …`. -/
theorem VH_ne_span {N : ℕ} (hN : 1 ≤ N) :
    Submodule.span ℂ {u | ∃ j : ℕ, u = eS (N + 2 * j)} < VH N := by
  refine lt_of_le_of_ne (Submodule.span_le.2 ?_) fun h => ?_
  · rintro _ ⟨j, rfl⟩
    refine mem_VH.2 fun k hk => ⟨j, ?_⟩
    rw [cS_eS] at hk
    by_contra h
    exact hk (ite_eq_right fun h' => h h'.1)
  · classical
    have h1 : ser (fun k => if ∃ j, k = N + 2 * j then 1 else 0) ∈ VH N := mem_VH.2 fun k hk => by
      rw [cS_ser] at hk
      by_contra h2
      exact hk (by rw [ite_eq_right h2, ite_self])
    rw [← h] at h1
    have h2 : ∀ a ∈ Submodule.span ℂ {u | ∃ j : ℕ, u = eS (N + 2 * j)},
        ∃ M, ∀ k, M ≤ k → cS k a = 0 := fun a ha => by
      induction ha using Submodule.span_induction with
      | zero => exact ⟨0, fun k _ => map_zero _⟩
      | add x y _ _ hx hy =>
        obtain ⟨M, hM⟩ := hx
        obtain ⟨M', hM'⟩ := hy
        exact ⟨max M M', fun k hk => by
          rw [map_add, hM k (by omega), hM' k (by omega), add_zero]⟩
      | smul c x _ hx =>
        obtain ⟨M, hM⟩ := hx
        exact ⟨M, fun k hk => by rw [map_smul, hM k hk, smul_zero]⟩
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact ⟨N + 2 * j + 1, fun k hk => by rw [cS_eS, ite_eq_right (by omega)]⟩
    obtain ⟨M, hM⟩ := h2 _ h1
    have h3 := hM (N + 2 * M) (by omega)
    rw [cS_ser, ite_eq_right (by omega), ite_eq_left ⟨M, rfl⟩] at h3
    exact one_ne_zero h3

theorem exists_level {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (h : f ∉ T ⊤ 1) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → f ∉ T n 1 := by
  rw [SDer.mem_T_iff_levels ⊤ x hf] at h
  by_contra h1
  refine h fun N _ => ?_
  by_contra h2
  exact h1 ⟨N, fun n hn h3 => h2 ((SDer.mem_T_iff_levels n x hf).1 h3 N (SIm.fn.2 hn))⟩

/-- Proposition 48 (`prop:superimagesinf`), Theorem 46 (B) for the completion, and its proof: if
`f ∈ P_{p,q}` is not an identity of `NF^s_∞`, then the minimum `N(f) = min{|k| : c_f(k) ≠ 0}` is
finite, `2p + q ≤ N(f)`, `N(f) ≡ q (mod 2)`, and `c_f` does not vanish on any level `N ≥ N(f)`,
`N ≡ N(f) (mod 2)`. -/
theorem levels {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (h : f ∉ T ⊤ 1) :
    IsLeast {N | ∃ k, IsK x k ∧ cs x f k ≠ 0 ∧ ∑ i, k i = N} (Nf x f) ∧
      omega x ≤ Nf x f ∧ Nf x f ≡ odds x [MOD 2] ∧
        ∀ N, Nf x f ≤ N → N ≡ Nf x f [MOD 2] → ∃ k, IsK x k ∧ ∑ i, k i = N ∧ cs x f k ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_level x hf h
  have h1 := hn n le_rfl
  obtain ⟨h2, h3, -, h4⟩ := SIm.thmB x hf h1
  refine ⟨h2, h3, h4, fun N hN hp => ?_⟩
  have h5 := SIm.level_up x hf h1 ((N - Nf x f) / 2)
  rw [show Nf x f + 2 * ((N - Nf x f) / 2) = N by unfold Nat.ModEq at hp; omega] at h5
  by_contra h6
  refine h5 fun k h7 h8 => ?_
  by_contra h9
  exact h6 ⟨k, h7, h8, h9⟩

/-- A lift of an element of `NF^s_n`. -/
theorem exists_lift {n : ℕ} (b : (Lab 1).Var → NFs ℂ n) (hb : ∀ z, b z ∈ NFs.parity ℂ n (PL 1 z)) :
    ∃ a : (Lab 1).Var → HatS, (∀ z, a z ∈ HP (PL 1 z)) ∧ ∀ f : (Lab 1).F ℂ,
      pn n (FreeZ.evalLin (PL 1) a f) = FreeZ.evalLin (PL 1) b f := by
  refine ⟨fun z => ser fun k => SIm.cf k (b z), fun z k hk => ?_, fun f => ?_⟩
  · rw [cS_ser] at hk
    refine SIm.par_iff.1 (hb z) k fun h => hk ?_
    rw [h, ite_self]
  · rw [pn_eval]
    refine congrArg (fun c => FreeZ.evalLin (PL 1) c f) (funext fun z => ?_)
    refine SIm.cf_ext fun k h1 h2 => ?_
    rw [cf_pn h2, cS_ser, ite_eq_right (by omega)]

theorem ordS_iff {n N : ℕ} {a : NFs ℂ n} : a ≠ 0 ∧ SIm.ordS a = N ↔
    (∀ k, k < N → SIm.cf k a = 0) ∧ SIm.cf N a ≠ 0 := by
  constructor
  · rintro ⟨h2, rfl⟩
    exact ⟨fun k hk => not_not.1 (Nat.notMem_of_lt_sInf hk), Nat.sInf_mem (SIm.exists_cf h2)⟩
  · rintro ⟨h2, h3⟩
    refine ⟨fun h => h3 (by rw [h, map_zero]), le_antisymm (Nat.sInf_le h3) ?_⟩
    refine le_csInf ⟨N, h3⟩ fun k hk => ?_
    by_contra h
    exact hk (h2 k (not_le.1 h))

theorem pn_ord {n N : ℕ} (hN : N ≤ n) (a : HatS) :
    (pn n a ≠ 0 ∧ SIm.ordS (pn n a) = N) ↔ a ≠ 0 ∧ ordH a = N := by
  rw [ordS_iff, ord_iff, cf_pn hN]
  exact and_congr_left fun _ => forall₂_congr fun k hk => by rw [cf_pn (by omega)]

/-- The orders of the values on the completion and on `NF^s_n`. -/
theorem S_iff {f : (Lab 1).F ℂ} {N n : ℕ} (h : N ≤ n) : N ∈ S f ↔ N ∈ SIm.S n f := by
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, h1⟩
    have h2 := (pn_ord h _).2 h1
    rw [pn_eval] at h2
    exact ⟨_, ⟨_, fun z => pn_par (ha z), rfl⟩, h2⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, h1⟩
    obtain ⟨a, ha, h2⟩ := exists_lift b hb
    rw [← h2] at h1
    exact ⟨_, ⟨a, ha, rfl⟩, (pn_ord h _).1 h1⟩

theorem P_par {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) :
    ∃ q, f ∈ (Lab 1).parity ℂ q := by
  refine ⟨((Finset.univ.val.map x).map (PL 1)).sum, ?_⟩
  refine (FreeZ.wordSpan_le fun w hw => FreeZ.basis_mem_wordSpan w ?_) hf
  change parSum (PL 1) (w.1 :: w.2) = _
  change ((w.1 :: w.2 : List (Lab 1).Var) : Multiset (Lab 1).Var) = _ at hw
  rw [← hw, Multiset.map_coe, Multiset.sum_coe]
  rfl

/-- Proposition 48 (`prop:superimagesinf`): if `f ∈ P_{p,q}` is not a consequence of (U1) and (U2),
then the image of `f` on the completion is `V̂_{N(f)}`. -/
theorem thmB_image {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (h : f ∉ (Lab 1).tIdeal {U1, U2}) :
    img f = VH (Nf x f) ∧ S f = {N | ∃ j, N = Nf x f + 2 * j} := by
  rw [← SDer.U_generate] at h
  obtain ⟨n₀, hn⟩ := exists_level x hf h
  obtain ⟨q, hq⟩ := P_par x hf
  have hS : S f = {N | ∃ j, N = Nf x f + 2 * j} := by
    ext N
    rw [S_iff (le_max_left N n₀), (SIm.thmB_image x hf (hn _ (le_max_right N n₀))).2]
    exact ⟨fun ⟨j, h1, _⟩ => ⟨j, h1⟩, fun ⟨j, h1⟩ => ⟨j, h1, le_max_left N n₀⟩⟩
  have h1 : Nf x f ∈ S f := by rw [hS]; exact ⟨0, rfl⟩
  exact ⟨(thmA_V hq).1 _ ((thmA hq).2 h1).1 hS, hS⟩

/-- Proposition 48 (`prop:superimagesinf`), Theorem 46 (B) for the completion: the image of every
multilinear superpolynomial is a vector space. -/
theorem thmB_space {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) :
    ∃ U : Submodule ℂ HatS, (U : Set HatS) = img f := by
  by_cases h : f ∈ T ⊤ 1
  · refine ⟨⊥, Set.ext fun v => ⟨?_, ?_⟩⟩
    · intro h1
      rw [(Submodule.mem_bot ℂ).1 h1]
      exact zero_mem_img f
    · rintro ⟨a, ha, rfl⟩
      refine (Submodule.mem_bot ℂ).2 (pn_ext fun n => ?_)
      rw [pn_eval, map_zero]
      obtain ⟨-, h1⟩ := And.intro trivial ((SDer.mem_T_iff_levels ⊤ x hf).1 h)
      exact (SDer.mem_T n f).1 ((SDer.mem_T_iff_levels n x hf).2 fun N _ => h1 N le_top) _
        fun z => pn_par (ha z)
  · rw [SDer.U_generate] at h
    exact ⟨_, (thmB_image x hf h).1.symm⟩

theorem one_par {z : (Lab 1).Var} (hz : PL 1 z = 0) {f : (Lab 1).F ℂ} (hf : f ∈ One z) :
    f ∈ (Lab 1).parity ℂ 0 := by
  refine (FreeZ.wordSpan_le fun w hw => FreeZ.basis_mem_wordSpan w ?_) hf
  have h : ∀ l : List (Lab 1).Var, (∀ y ∈ l, y = z) → parSum (PL 1) l = 0 := fun l hl => by
    induction l with
    | nil => rfl
    | cons y l ih =>
      rw [parSum_cons, ih fun y hy => hl y (List.mem_cons_of_mem _ hy), hl y List.mem_cons_self,
        hz, add_zero]
  exact h _ hw

theorem top_sub_le (m : ℕ) : ¬ (⊤ : ℕ∞) - 1 ≤ (m : ℕ∞) := by
  rw [show (⊤ : ℕ∞) - 1 = ⊤ from rfl, top_le_iff]
  exact ENat.natCast_ne_top m

/-- Proposition 48 (`prop:superimagesinf`), Theorem 46 (C) for the completion: if `f ≠ 0` depends on
one even variable and `d` is the smallest degree of a non-zero homogeneous component of `f`, then
`f(A) = {0} ∪ ⋃_{2d ∣ N} O^s_N`. -/
theorem thmC {z : (Lab 1).Var} (hz : PL 1 z = 0) {f : (Lab 1).F ℂ} (hf : f ∈ One z) (h0 : f ≠ 0) :
    img f = {0} ∪ ⋃ N ∈ {N | 1 ≤ N ∧ 2 * mind f ∣ N}, OS N ∧
      S f = {N | 1 ≤ N ∧ 2 * mind f ∣ N} := by
  have h3 : S f = {N | 1 ≤ N ∧ 2 * mind f ∣ N} := by
    ext N
    rw [S_iff le_rfl, (SIm.thmC N hz hf h0).2]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, le_rfl, h.2⟩⟩
  exact ⟨by rw [(thmA (one_par hz hf)).1, h3], h3⟩

/-- Proposition 48 (`prop:superimagesinf`), Theorem 46 (C) for the completion: `f(A)` is a vector
space iff `d = 1` (the inequality `2d ≥ n - 1` is impossible for `n = ∞`). -/
theorem thmC_space {z : (Lab 1).Var} (hz : PL 1 z = 0) {f : (Lab 1).F ℂ} (hf : f ∈ One z)
    (h0 : f ≠ 0) :
    ((∃ U : Submodule ℂ HatS, (U : Set HatS) = img f) ↔
      mind f = 1 ∨ (⊤ : ℕ∞) - 1 ≤ ((2 * mind f : ℕ) : ℕ∞)) ∧
      ¬ (⊤ : ℕ∞) - 1 ≤ ((2 * mind f : ℕ) : ℕ∞) := by
  have hd := ((SIm.one_poly z).2 f hf h0).2.1
  refine ⟨?_, top_sub_le _⟩
  rw [or_iff_left (top_sub_le _), thmA_space (one_par hz hf), (thmC hz hf h0).2]
  generalize mind f = d at hd ⊢
  constructor
  · intro h
    have h4 : 2 * d ∈ {N | 1 ≤ N ∧ 2 * d ∣ N} := ⟨by omega, dvd_rfl⟩
    rcases h with h | ⟨N₀, -, h⟩
    · rw [h] at h4
      exact absurd h4 (Set.notMem_empty _)
    · rw [h] at h4
      obtain ⟨j, h5⟩ := h4
      have h6 : 2 * d + 2 ∈ {N | ∃ j, N = N₀ + 2 * j} := ⟨j + 1, by omega⟩
      rw [← h] at h6
      have h7 := Nat.le_of_dvd (by norm_num) ((Nat.dvd_add_right dvd_rfl).1 h6.2)
      omega
  · rintro rfl
    refine Or.inr ⟨2, by omega, ?_⟩
    ext N
    constructor
    · rintro ⟨h4, i, rfl⟩
      exact ⟨i - 1, by omega⟩
    · rintro ⟨j, rfl⟩
      exact ⟨by omega, 1 + j, by ring⟩

/-- Proposition 48 (`prop:superimagesinf`), Theorem 46 (D) for the completion: if the
`ℤ_2`-homogeneous polynomial `f ≠ 0` depends on one odd variable and `d` is the smallest degree of a
non-zero homogeneous component of `f`, then `f(A) = {0} ∪ ⋃ {O^s_N : N = d k, k odd}`. -/
theorem thmD {z : (Lab 1).Var} (hz : PL 1 z = 1) {q : ZMod 2} {f : (Lab 1).F ℂ} (hf : f ∈ One z)
    (hq : f ∈ (Lab 1).parity ℂ q) (h0 : f ≠ 0) :
    img f = {0} ∪ ⋃ N ∈ {N | ∃ k, Odd k ∧ N = mind f * k}, OS N ∧
      S f = {N | ∃ k, Odd k ∧ N = mind f * k} := by
  have h3 : S f = {N | ∃ k, Odd k ∧ N = mind f * k} := by
    ext N
    rw [S_iff le_rfl, (SIm.thmD N hz hf hq h0).2]
    exact ⟨fun h => h.2, fun h => ⟨le_rfl, h⟩⟩
  exact ⟨by rw [(thmA hq).1, h3], h3⟩

/-- Proposition 48 (`prop:superimagesinf`), Theorem 46 (D) for the completion: `f(A)` is a vector
space iff `d = 1` (the inequality `d ≥ n - 1` is impossible for `n = ∞`). -/
theorem thmD_space {z : (Lab 1).Var} (hz : PL 1 z = 1) {q : ZMod 2} {f : (Lab 1).F ℂ}
    (hf : f ∈ One z) (hq : f ∈ (Lab 1).parity ℂ q) (h0 : f ≠ 0) :
    ((∃ U : Submodule ℂ HatS, (U : Set HatS) = img f) ↔
      mind f = 1 ∨ (⊤ : ℕ∞) - 1 ≤ ((mind f : ℕ) : ℕ∞)) ∧
      ¬ (⊤ : ℕ∞) - 1 ≤ ((mind f : ℕ) : ℕ∞) := by
  have hd := ((SIm.one_poly z).2 f hf h0).2.1
  refine ⟨?_, top_sub_le _⟩
  rw [or_iff_left (top_sub_le _), thmA_space hq, (thmD hz hf hq h0).2]
  generalize mind f = d at hd ⊢
  constructor
  · intro h
    have h4 : d ∈ {N | ∃ k, Odd k ∧ N = d * k} := ⟨1, odd_one, (mul_one d).symm⟩
    rcases h with h | ⟨N₀, -, h⟩
    · rw [h] at h4
      exact absurd h4 (Set.notMem_empty _)
    · rw [h] at h4
      obtain ⟨j, h5⟩ := h4
      have h6 : d + 2 ∈ {N | ∃ j, N = N₀ + 2 * j} := ⟨j + 1, by omega⟩
      rw [← h] at h6
      obtain ⟨k, ⟨i, rfl⟩, h7⟩ := h6
      have h8 : d * (2 * i + 1) = 2 * (d * i) + d := by ring
      have h9 : d * i = 1 := by omega
      exact Nat.dvd_one.1 ⟨i, h9.symm⟩
  · rintro rfl
    refine Or.inr ⟨1, le_rfl, ?_⟩
    ext N
    constructor
    · rintro ⟨k, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by ring⟩
    · rintro ⟨j, rfl⟩
      exact ⟨2 * j + 1, ⟨j, rfl⟩, by ring⟩

/-! ### Proposition 48 (`prop:superimagesinf`): the image on `NF^s_∞` -/

theorem VT_iff {N : ℕ} {a : NFs ℂ ⊤} : a ∈ VT N ↔ incl a ∈ VH N := by
  have h : VT N = Submodule.span ℂ {u : NFs ℂ ⊤ | ∃ k, (∃ j, k = N + 2 * j) ∧ u = e k} :=
    congrArg (Submodule.span ℂ) (Set.ext fun u => by
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨_, ⟨j, rfl⟩, hj⟩
      · rintro ⟨_, ⟨j, rfl⟩, hu⟩
        exact ⟨j, hu⟩)
  rw [h, sp_iff, mem_VH]
  exact forall_congr' fun k => by rw [cS_incl]

theorem uF_iff {M : ℕ} {a : NFs ℂ ⊤} : a ∈ uF M ↔ incl a ∈ FilS (2 * M) := by
  have h : uF M = Submodule.span ℂ {u : NFs ℂ ⊤ | ∃ k, 2 * M ≤ k ∧ u = e k} :=
    congrArg (Submodule.span ℂ) (Set.ext fun u => by
      constructor
      · rintro ⟨a, ha, rfl | rfl⟩
        · exact ⟨_, by omega, rfl⟩
        · exact ⟨_, by omega, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        rcases SIm.two_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · exact ⟨a, by omega, Or.inl rfl⟩
        · exact ⟨a, by omega, Or.inr rfl⟩)
  rw [h, sp_iff]
  refine forall_congr' fun k => ?_
  rw [cS_incl, ← not_lt]
  exact ⟨fun h1 h2 => by_contra fun h3 => h1 h3 h2, fun h1 h2 h3 => h2 (h1 h3)⟩

/-- Proposition 48 (`prop:superimagesinf`): if `f ∈ P_{p,q}` is not a consequence of (U1) and (U2),
then `f(NF^s_∞)` is contained in `V_{N(f)} = ⟨e_{N(f)}, e_{N(f)+2}, …⟩`, contains a non-zero
multiple of each of these vectors, and spans `V_{N(f)}`. -/
theorem B_span {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (h : f ∉ (Lab 1).tIdeal {U1, U2}) : imgT f ⊆ VT (Nf x f) ∧
      (∀ j, ∃ c : ℂ, c ≠ 0 ∧ c • (e (Nf x f + 2 * j) : NFs ℂ ⊤) ∈ imgT f) ∧
        Submodule.span ℂ (imgT f) = VT (Nf x f) := by
  have h' := h
  rw [← SDer.U_generate] at h'
  have h1 := levels x hf h'
  have h2 : imgT f ⊆ VT (Nf x f) := by
    rintro _ ⟨a, ha, rfl⟩
    refine VT_iff.2 ?_
    have h3 : incl (FreeZ.evalLin (PL 1) a f) ∈ img f :=
      ⟨_, fun z => (incl_par _ _).2 (ha z), (incl_eval a f).symm⟩
    rw [(thmB_image x hf h).1] at h3
    exact h3
  have h3 : ∀ j, ∃ c : ℂ, c ≠ 0 ∧ c • (e (Nf x f + 2 * j) : NFs ℂ ⊤) ∈ imgT f := fun j => by
    obtain ⟨k, h4, h5, h6⟩ := h1.2.2.2 (Nf x f + 2 * j) (by omega) (by unfold Nat.ModEq; omega)
    exact ⟨_, h6, _, SDer.ev_mem ⊤ x h4, h5 ▸ SDer.cs_spec ⊤ x hf h4 _ (SDer.ev_apply ⊤ x k)⟩
  refine ⟨h2, h3, le_antisymm (Submodule.span_le.2 h2) (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨j, rfl⟩
  obtain ⟨c, hc, h5⟩ := h3 j
  exact (Submodule.smul_mem_iff _ hc).1 (Submodule.subset_span h5)

/-- Proof of Proposition 48 (`prop:superimagesinf`): if the series `a_i` and `b_i` agree up to the
degree `M`, then `f(a_1, …) - f(b_1, …)` has order greater than `M`. -/
theorem trunc_close (f : (Lab 1).F ℂ) (M : ℕ) (a b : (Lab 1).Var → HatS)
    (h : ∀ z, a z - b z ∈ FilS (M + 1)) :
    FreeZ.evalLin (PL 1) a f - FreeZ.evalLin (PL 1) b f ∈ FilS (M + 1) := by
  have h1 : (fun z => pn M (a z)) = fun z => pn M (b z) := funext fun z =>
    SIm.cf_ext fun k _ hk => by
      have h2 := h z k (by omega)
      rw [map_sub, sub_eq_zero] at h2
      rw [cf_pn hk, cf_pn hk, h2]
  have h2 : pn M (FreeZ.evalLin (PL 1) a f) = pn M (FreeZ.evalLin (PL 1) b f) := by
    rw [pn_eval, pn_eval, h1]
  intro k hk
  rw [map_sub, ← cf_pn (show k ≤ M by omega), h2, cf_pn (by omega), sub_self]

/-- Proposition 48 (`prop:superimagesinf`): `f(NF^s_∞)` is dense in `V_{N(f)}` with respect to the
`u`-adic topology. -/
theorem B_dense {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (h : f ∉ (Lab 1).tIdeal {U1, U2}) :
    @closure (NFs ℂ ⊤) (Inf.adic uF uF_anti) (imgT f) = VT (Nf x f) := by
  ext v
  rw [Inf.mem_adic, SetLike.mem_coe]
  constructor
  · intro h1
    refine VT_iff.2 (mem_VH.2 fun k hk => ?_)
    obtain ⟨w, hw, h2⟩ := h1 (k + 1)
    have h3 := uF_iff.1 h2 k (by omega)
    rw [map_sub, map_sub, sub_eq_zero] at h3
    rw [← h3] at hk
    exact mem_VH.1 (VT_iff.1 ((B_span x hf h).1 hw)) k hk
  · intro hv M
    have h1 : incl v ∈ img f := by
      rw [(thmB_image x hf h).1]
      exact VT_iff.1 hv
    obtain ⟨a, ha, h2⟩ := h1
    let b : (Lab 1).Var → NFs ℂ ⊤ := fun z => ∑ k ∈ Icc 1 (2 * M), cS k (a z) • e k
    have hb : ∀ z k, cS k (incl (b z)) = if k ≤ 2 * M then cS k (a z) else 0 := fun z k => by
      simp only [b, map_sum, map_smul, incl_e, cS_eS, smul_eq_mul]
      by_cases hk : k ∈ Icc 1 (2 * M)
      · have hk1 := Finset.mem_Icc.1 hk
        rw [Finset.sum_eq_single_of_mem k hk fun j _ hj => by
          rw [ite_eq_right fun h' => hj h'.1.symm, mul_zero], ite_eq_left ⟨rfl, hk1.1⟩, mul_one,
          ite_eq_left hk1.2]
      · rw [Finset.sum_eq_zero fun j hj => by
          rw [ite_eq_right (fun h' => hk (h'.1 ▸ hj) : ¬ (k = j ∧ 1 ≤ j)), mul_zero]]
        split_ifs with h3
        · rw [Finset.mem_Icc] at hk
          rw [show k = 0 by omega, cS_zero]
        · rfl
    refine ⟨_, ⟨b, fun z => (incl_par _ _).1 fun k hk => ?_, rfl⟩, uF_iff.2 ?_⟩
    · rw [hb] at hk
      exact ha z k fun h3 => hk (by rw [h3, ite_self])
    · rw [map_sub, incl_eval, ← h2]
      have h3 := trunc_close f (2 * M) (fun z => incl (b z)) a fun z k hk => by
        rw [map_sub, hb, ite_eq_left (by omega), sub_self]
      exact fun k hk => h3 k (by omega)

end SHat

end ZinbielGradedIdentities
