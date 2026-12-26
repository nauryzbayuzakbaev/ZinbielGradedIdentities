/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.RelFree

/-!
# Relatively free algebras of `NF_n`: rank one, the comparison with `L_n`, and `NF_∞`
(Corollary 34 (`cor:relfree`), (D) and the last claim; Corollary 35 (`cor:NFinfcod`))

* `RF.corD`: the basis `[x_1^j]`, `1 ≤ j ≤ n`, of `R_1(NF_n)`;
* `RF.LR`, `RF.LR_dim`, `RF.LR_dim_top`: the components of the relatively free algebras of the
  null-filiform Leibniz algebra `L_n` and their dimensions; `RF.corE`: the comparison;
* `RF.inf_no_identities`, `RF.inf_free`, `RF.inf_codim`: Corollary 35.
-/

open Module Finset

namespace ZinbielGradedIdentities

namespace RF

open Chain (e)
open Cyc (Lab PL T)
open Codim (canon)
open ZinbielGradings (cNF)
open _root_.ZinbielGradedIdentities.Small (X)

/-! ### Corollary 34 (`cor:relfree`), (D) -/

/-- Corollary 34 (`cor:relfree`), (D): the monomial `[x_1^j] = x_1(x_1(⋯ x_1))`. -/
noncomputable def xpow (j : ℕ) : (Lab 1).F ℂ := rnormList (List.replicate j (X 0))

theorem xpow_succ (j : ℕ) :
    xpow (j + 1) =
      FreeZ.basis ℂ (PL 1) (((0 : ZMod 1), 0), List.replicate j ((0 : ZMod 1), 0)) := by
  rw [FreeZ.basis_eq_rnorm, List.map_replicate]
  rfl

theorem let_one {l : List (Lab 1).Var} (h : Let 1 l) :
    l = List.replicate l.length ((0 : ZMod 1), 0) :=
  List.eq_replicate_length.2 fun z hz => by
    obtain ⟨i, hi⟩ := h z hz
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hi.symm

theorem let_replicate (j : ℕ) : Let 1 (List.replicate j ((0 : ZMod 1), 0)) := fun _ hz =>
  ⟨0, (List.eq_of_mem_replicate hz).symm⟩

theorem basis_one {w : (Lab 1).Var × List (Lab 1).Var} (h : Let 1 (w.1 :: w.2)) :
    FreeZ.basis ℂ (PL 1) w = xpow (w.2.length + 1) := by
  obtain ⟨y, l⟩ := w
  have h1 := let_one h
  rw [List.length_cons, List.replicate_succ] at h1
  obtain ⟨h2, h3⟩ := List.cons_eq_cons.1 h1
  rw [xpow_succ]
  congr 1
  exact Prod.ext h2 h3

theorem xpow_mem (j : ℕ) : xpow (j + 1) ∈ Nw 1 (j + 1) := by
  rw [xpow_succ]
  refine FreeZ.basis_mem_wordSpan (_, _) ⟨?_, ?_⟩
  · rw [List.length_cons, List.length_replicate]
  · exact let_replicate (j + 1)

/-- Proof of Corollary 34 (`cor:relfree`), (D): `[x_1^j] ∈ F_1`, and `[e_1^j]` is a non-zero
multiple of `e_j` for `j ≤ n` (it is equal to `e_j`). -/
theorem D_word (n : ℕ∞) {j : ℕ} (hj : 1 ≤ j) : xpow j ∈ (Fm 1).toSubmodule ∧
    rnormList (List.replicate j (e 1 : NF ℂ n)) = e j ∧
      ((j : ℕ∞) ≤ n → (e j : NF ℂ n) ≠ 0) := by
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  refine ⟨Nw_le 1 _ (xpow_mem j), ?_, fun h => Chain.e_ne_zero hj h⟩
  have h := word_ones' n (((0 : ZMod 1), 0) : (Lab 1).Var) (List.replicate j ((0 : ZMod 1), 0))
  rw [FreeZ.evalLin_basis, List.map_replicate, List.length_replicate] at h
  exact h

/-- Proof of Corollary 34 (`cor:relfree`), (D): the component of degree `j` of `F_1` is spanned by
`[x_1^j]`. -/
theorem D_component {j : ℕ} (hj : 1 ≤ j) :
    (Fm 1).toSubmodule ⊓ FreeZ.wordSpan ℂ (PL 1) (fun l => l.length = j) =
      Submodule.span ℂ {xpow j} := by
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h : (Fm 1).toSubmodule ⊓ FreeZ.wordSpan ℂ (PL 1) (fun l => l.length = j + 1) =
      Nw 1 (j + 1) := by
    rw [Fm_eq, inf_comm, ws_inf]
    rfl
  rw [h]
  refine le_antisymm (FreeZ.wordSpan_le fun w hw => Submodule.subset_span ?_)
    (Submodule.span_le.2 (by rintro _ rfl; exact xpow_mem j))
  rw [basis_one hw.2]
  exact congrArg xpow hw.1

/-- The value at `x_1 = e_1`, on `R_1(NF_n)`. -/
noncomputable def epsD (n : ℕ) : R 1 n →ₗ[ℂ] NF ℂ n :=
  ((T n 1).submoduleOf (Fm 1).toSubmodule).liftQ
    ((FreeZ.evalLin (PL 1) fun _ => (e 1 : NF ℂ n)) ∘ₗ (Fm 1).toSubmodule.subtype)
    fun f hf => by
      have h : f.val ∈ T n 1 := hf
      have h1 := (Cyc.mem_T_one_iff (n : ℕ∞) f.val).1 h fun _ => (e 1 : NF ℂ n)
      exact LinearMap.mem_ker.2 h1

/-- The image of `[x_1^{j+1}]`. -/
noncomputable def vD (n : ℕ) (j : Fin n) : R 1 n :=
  Submodule.Quotient.mk ⟨xpow (j + 1), (D_word n (Nat.succ_pos j)).1⟩

theorem epsD_vD (n : ℕ) (j : Fin n) : epsD n (vD n j) = e ((j : ℕ) + 1) := by
  have h : epsD n (vD n j) =
      FreeZ.evalLin (PL 1) (fun _ => (e 1 : NF ℂ n)) (xpow ((j : ℕ) + 1)) := rfl
  rw [h, xpow_succ, word_ones', List.length_replicate]

theorem vD_indep (n : ℕ) : LinearIndependent ℂ (vD n) := by
  refine LinearIndependent.of_comp (epsD n) ?_
  let q : Fin n → Idx n := fun j => ⟨(j : ℕ) + 1, by omega, by exact_mod_cast j.isLt⟩
  have h1 : epsD n ∘ vD n = Chain.basis ℂ cNF n ∘ q := funext fun j => by
    rw [Function.comp_apply, epsD_vD, Function.comp_apply, ← Chain.e_eq_basis]
  rw [h1]
  refine (Chain.basis ℂ cNF n).linearIndependent.comp q fun i j h => ?_
  have h2 : (i : ℕ) + 1 = j + 1 := congrArg Subtype.val h
  exact Fin.ext (by omega)

theorem vD_span (n : ℕ) : ⊤ ≤ Submodule.span ℂ (Set.range (vD n)) := fun x _ => by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h1 : img 1 n (FreeZ.wordSpan ℂ (PL 1) (Let 1)) ≤ Submodule.span ℂ (Set.range (vD n)) :=
    img_ws_le fun w hw => by
      have h2 : FreeZ.basis ℂ (PL 1) w ∈ (Fm 1).toSubmodule := by
        rw [Fm_eq]
        exact FreeZ.basis_mem_wordSpan w hw
      refine ⟨h2, ?_⟩
      by_cases h3 : w.2.length < n
      · refine Submodule.subset_span ⟨⟨_, h3⟩, ?_⟩
        exact congrArg _ (Subtype.ext (basis_one hw).symm)
      · have h4 := corA_zero 1 (n := n) (s := w.2.length + 1) (by omega)
        have h5 : (Submodule.Quotient.mk ⟨_, h2⟩ : R 1 n) ∈ Rs 1 n (w.2.length + 1) := by
          rw [Rs_img]
          exact mem_img.2 ⟨_, FreeZ.basis_mem_wordSpan w ⟨rfl, hw⟩, h2, rfl⟩
        rw [h4] at h5
        rw [(Submodule.mem_bot ℂ).1 h5]
        exact Submodule.zero_mem _
  exact h1 (mem_img.2 ⟨f.val, by rw [← Fm_eq]; exact f.property, f.property, rfl⟩)

/-- Corollary 34 (`cor:relfree`), (D): the images of `[x_1^j]`, `1 ≤ j ≤ n`, form a basis of
`R_1(NF_n)`. -/
theorem corD (n : ℕ) : ∃ b : Basis (Fin n) ℂ (R 1 n), ∀ j : Fin n,
    b j = Submodule.Quotient.mk ⟨xpow (j + 1), (D_word n (Nat.succ_pos j)).1⟩ := by
  exact ⟨Basis.mk (vD_indep n) (vD_span n), fun j => Basis.mk_apply _ _ j⟩

/-! ### The comparison with the null-filiform Leibniz algebras -/

/-- The component of degree `s` of the relatively free algebra of rank `m` of the null-filiform
Leibniz algebra `L_n`: the space of the functions defined by the non-associative polynomials of
degree `s` in `x_1, …, x_m`. -/
noncomputable def LR (m n s : ℕ) : Submodule ℂ ((Fin m → LNF.LN n) → LNF.LN n) :=
  Submodule.span ℂ {F | ∃ w : FreeMagma (Fin m), (LNF.letters w).card = s ∧ F = LNF.eval w}

open LNF (LN lam)

/-- The multiplication by `e_1` on the right. -/
noncomputable def shN (n : ℕ∞) : LN n →ₗ[ℂ] LN n := LinearMap.mulRight ℂ (e 1)

theorem shN_pow_e (n : ℕ∞) (r : ℕ) {k : ℕ} (hk : 1 ≤ k) : (shN n ^ r) (e k) = e (k + r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change (e (k + r) : LN n) * e 1 = e (k + r + 1)
    exact LNF.e_mul_one (by omega)

/-- The value of `[⋯[x_j x_{i_1}] ⋯ x_{i_r}]`, where `s = {i_1, …, i_r}`. -/
noncomputable def valN {n : ℕ∞} {m : ℕ} (j : Fin m) (s : Multiset (Fin m)) (a : Fin m → LN n) :
    LN n :=
  (s.map fun i => lam n (a i)).prod • (shN n ^ s.card) (a j)

theorem valN_mul {n : ℕ∞} {m : ℕ} (j i : Fin m) (s : Multiset (Fin m)) (a : Fin m → LN n) :
    valN j s a * a i = valN j (i ::ₘ s) a := by
  rw [LNF.mul_eq, valN, valN, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
    pow_succ', mul_apply_eq_comp, smul_mul_assoc, smul_smul]
  rfl

theorem evalN_cases {n : ℕ∞} {m : ℕ} (w : FreeMagma (Fin m)) :
    (∀ a : Fin m → LN n, LNF.eval w a = 0) ∨
      ∃ j s, LNF.letters w = j ::ₘ s ∧ ∀ a : Fin m → LN n, LNF.eval w a = valN j s a := by
  induction w with
  | ih1 i =>
    refine Or.inr ⟨i, 0, rfl, fun a => ?_⟩
    rw [valN, Multiset.map_zero, Multiset.prod_zero, one_smul, Multiset.card_zero, pow_zero]
    rfl
  | ih2 u v hu _ =>
    rcases hu with hu | ⟨j, s, h1, h2⟩
    · refine Or.inl fun a => ?_
      change LNF.eval u a * LNF.eval v a = 0
      rw [hu, zero_mul]
    · cases v with
      | of i =>
        refine Or.inr ⟨j, i ::ₘ s, ?_, fun a => ?_⟩
        · change LNF.letters u + {i} = _
          rw [h1, Multiset.cons_add, add_comm, Multiset.singleton_add]
        · change LNF.eval u a * a i = _
          rw [h2, valN_mul]
      | mul p q =>
        refine Or.inl fun a => ?_
        change LNF.eval u a * (LNF.eval p a * LNF.eval q a) = 0
        exact LNF.mul_mul_eq_zero _ _ _

theorem existsN_word (n : ℕ∞) {m : ℕ} (j : Fin m) (s : Multiset (Fin m)) :
    ∃ w : FreeMagma (Fin m), LNF.letters w = j ::ₘ s ∧ LNF.eval (n := n) w = valN j s := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨.of j, rfl, funext fun a => ?_⟩
    rw [valN, Multiset.map_zero, Multiset.prod_zero, one_smul, Multiset.card_zero, pow_zero]
    rfl
  | cons i s ih =>
    obtain ⟨w, h1, h2⟩ := ih
    refine ⟨.mul w (.of i), ?_, funext fun a => ?_⟩
    · change LNF.letters w + {i} = _
      rw [h1, Multiset.cons_add, add_comm, Multiset.singleton_add]
    · change LNF.eval w a * a i = _
      rw [h2, valN_mul]

theorem LR_eq (m n s : ℕ) (hs : 1 ≤ s) : LR m n s =
    Submodule.span ℂ {F | ∃ (j : Fin m) (t : Multiset (Fin m)), t.card = s - 1 ∧ F = valN j t} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨w, hw, rfl⟩
    rcases evalN_cases (n := n) w with h | ⟨j, t, h1, h2⟩
    · rw [show LNF.eval w = (0 : (Fin m → LN n) → LN n) from funext h]
      exact Submodule.zero_mem _
    · refine Submodule.subset_span ⟨j, t, ?_, funext h2⟩
      rw [h1, Multiset.card_cons] at hw
      omega
  · rintro _ ⟨j, t, ht, rfl⟩
    obtain ⟨w, h1, h2⟩ := existsN_word n j t
    refine Submodule.subset_span ⟨w, ?_, h2.symm⟩
    rw [h1, Multiset.card_cons]
    omega

theorem mprod {m : ℕ} (t : Multiset (Fin m)) (p : Fin m → ℂ) :
    (t.map p).prod = ∏ l, p l ^ t.count l := by
  rw [Finset.prod_multiset_map_count]
  refine Finset.prod_subset (Finset.subset_univ _) fun l _ hl => ?_
  rw [Multiset.count_eq_zero.2 fun h => hl (Multiset.mem_toFinset.2 h), pow_zero]

/-- The multiset with the multiplicities `d`. -/
def ms {m : ℕ} (d : Fin m → ℕ) : Multiset (Fin m) := ∑ i, d i • {i}

theorem count_ms {m : ℕ} (d : Fin m → ℕ) (i : Fin m) : (ms d).count i = d i := by
  rw [ms, Multiset.count_sum', Finset.sum_eq_single i]
  · rw [Multiset.count_nsmul, Multiset.count_singleton_self, mul_one]
  · intro j _ hj
    rw [Multiset.count_nsmul, Multiset.count_singleton, ite_eq_right hj.symm, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem card_ms {m : ℕ} (d : Fin m → ℕ) : (ms d).card = ∑ i, d i := by
  rw [ms, Multiset.card_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Multiset.card_nsmul, Multiset.card_singleton, mul_one]

theorem ms_count {m : ℕ} (t : Multiset (Fin m)) : ms (fun i => t.count i) = t :=
  Multiset.ext.2 fun i => count_ms _ i

theorem mono_indep {m : ℕ} {ι : Type*} [Fintype ι] (h : ι → Fin m → ℕ)
    (hh : Function.Injective h) (g : ι → ℂ)
    (h0 : ∀ t : Fin m → ℂ, ∑ x, g x * ∏ l, t l ^ h x l = 0) (x : ι) : g x = 0 := by
  classical
  let p : MvPolynomial (Fin m) ℂ :=
    ∑ x, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (h x)) (g x)
  have hp : p = 0 := MvPolynomial.funext fun t => by
    rw [map_sum, map_zero, ← h0 t]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    rfl
  have h1 := congrArg (MvPolynomial.lcoeff ℂ (Finsupp.equivFunOnFinite.symm (h x))) hp
  rw [map_sum, map_zero, Finset.sum_eq_single x] at h1
  · rwa [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, ite_eq_left rfl] at h1
  · intro y _ hy
    rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, ite_eq_right]
    exact fun h2 => hy (hh (Finsupp.equivFunOnFinite.symm.injective h2))
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The indices of the basis of the component of degree `s < n`. -/
abbrev Ix (m s : ℕ) : Type := Σ d : Ds m s, {i // d.val i ≠ 0}

/-- The basis of the component of degree `s < n`. -/
noncomputable def Gf (m n s : ℕ) (x : Ix m s) : (Fin m → LN n) → LN n :=
  valN (x.2 : Fin m) ((ms x.1.val).erase x.2)

theorem mem_ms {m : ℕ} {d : Fin m → ℕ} {i : Fin m} (hi : d i ≠ 0) : i ∈ ms d := by
  rw [← Multiset.count_pos, count_ms]
  exact Nat.pos_of_ne_zero hi

theorem card_erase {m s : ℕ} (x : Ix m s) :
    ((ms x.1.val).erase (x.2 : Fin m)).card = s - 1 := by
  rw [Multiset.card_erase_of_mem (mem_ms x.2.property), card_ms, Ds_sum]
  rfl

theorem LR_span (m n s : ℕ) (hs : 1 ≤ s) :
    LR m n s = Submodule.span ℂ (Set.range (Gf m n s)) := by
  rw [LR_eq m n s hs]
  congr 1
  ext F
  constructor
  · rintro ⟨j, t, ht, rfl⟩
    have h1 : ∑ i, (j ::ₘ t).count i = s := by
      rw [← card_ms, ms_count, Multiset.card_cons]
      omega
    refine ⟨⟨⟨fun i => (j ::ₘ t).count i, mem_Ds h1⟩, ⟨j, ?_⟩⟩, ?_⟩
    · change (j ::ₘ t).count j ≠ 0
      rw [Multiset.count_cons_self]
      exact Nat.succ_ne_zero _
    · change valN j ((ms fun i => (j ::ₘ t).count i).erase j) = _
      rw [ms_count, Multiset.erase_cons_head]
  · rintro ⟨x, rfl⟩
    exact ⟨x.2, _, card_erase x, rfl⟩

/-- The coefficient of `e_k`. -/
noncomputable def coL (n : ℕ∞) (k : Idx n) : LN n →ₗ[ℂ] ℂ :=
  Finsupp.lapply k ∘ₗ (Chain.basis ℂ LNF.cL n).repr.toLinearMap

theorem coL_same {n : ℕ∞} (k : Idx n) : coL n k (e k) = 1 := by
  change (Chain.basis ℂ LNF.cL n).repr (e k) k = 1
  rw [Chain.basis_repr_e, Finsupp.single_eq_same]

theorem coL_ne {n : ℕ∞} {k j : Idx n} (h : j ≠ k) : coL n k (e j) = 0 := by
  change (Chain.basis ℂ LNF.cL n).repr (e j) k = 0
  rw [Chain.basis_repr_e, Finsupp.single_apply, ite_eq_right h]

theorem Gf_indep (m : ℕ) {n s : ℕ} (hs : 1 ≤ s) (hsn : s < n) :
    LinearIndependent ℂ (Gf m n s) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  rintro ⟨d₀, i₀⟩
  have h11 : 1 ≤ 1 ∧ ((1 : ℕ) : ℕ∞) ≤ n := ⟨le_rfl, by exact_mod_cast (by omega : 1 ≤ n)⟩
  let k1 : Idx n := ⟨s + 1, by omega, by exact_mod_cast hsn⟩
  let k0 : Idx n := ⟨s, hs, by exact_mod_cast hsn.le⟩
  have hk : k0 ≠ k1 := fun h => by
    have : s = s + 1 := congrArg Subtype.val h
    omega
  have key : ∀ t : Fin m → ℂ, ∑ d : {d : Ds m s // d.val i₀ ≠ 0},
      g ⟨d.val, ⟨i₀, d.property⟩⟩ *
        ∏ l, t l ^ ((ms d.val.val).erase (i₀ : Fin m)).count l = 0 := fun t => by
    let a : Fin m → LN n := fun l => t l • e 1 + (if l = i₀ then (1 : ℂ) else 0) • e 2
    have ha : ∀ l, lam n (a l) = t l := fun l => by
      change lam n (_ + _) = _
      rw [map_add, map_smul, map_smul, LNF.lam_e_one h11, LNF.lam_e (by norm_num), smul_zero,
        add_zero, smul_eq_mul, mul_one]
    have hsh : ∀ l, coL n k1 ((shN n ^ (s - 1)) (a l)) = if l = i₀ then 1 else 0 := fun l => by
      change coL n k1 ((shN n ^ (s - 1)) (_ + _)) = _
      rw [map_add, map_smul, map_smul, shN_pow_e _ _ le_rfl, shN_pow_e _ _ (by norm_num),
        show 1 + (s - 1) = s by omega, show 2 + (s - 1) = s + 1 by omega, map_add, map_smul,
        map_smul]
      have e0 : coL n k1 (e s) = 0 := coL_ne hk
      have e1 : coL n k1 (e (s + 1)) = 1 := coL_same k1
      rw [e0, e1, smul_zero, zero_add, smul_eq_mul, mul_one]
    have hG : ∀ x : Ix m s, coL n k1 (Gf m n s x a) =
        (∏ l, t l ^ ((ms x.1.val).erase (x.2 : Fin m)).count l) *
          if (x.2 : Fin m) = i₀ then 1 else 0 := fun x => by
      rw [Gf, valN, map_smul, card_erase, hsh, mprod, smul_eq_mul]
      simp only [ha]
    have h1 := congrArg (coL n k1) (congrFun hg a)
    rw [Finset.sum_apply, map_sum, Fintype.sum_sigma] at h1
    have h2 : coL n k1 ((0 : (Fin m → LN n) → LN n) a) = 0 := map_zero _
    rw [h2] at h1
    rw [← h1]
    have h3 : ∀ d : Ds m s, ∑ i : {i // d.val i ≠ 0}, coL n k1 ((g ⟨d, i⟩ • Gf m n s ⟨d, i⟩) a) =
        if h : d.val i₀ ≠ 0 then
          g ⟨d, ⟨i₀, h⟩⟩ * ∏ l, t l ^ ((ms d.val).erase (i₀ : Fin m)).count l else 0 := fun d => by
      have h4 : ∀ i : {i // d.val i ≠ 0}, coL n k1 ((g ⟨d, i⟩ • Gf m n s ⟨d, i⟩) a) =
          g ⟨d, i⟩ * ((∏ l, t l ^ ((ms d.val).erase (i : Fin m)).count l) *
            if (i : Fin m) = i₀ then 1 else 0) := fun i => by
        rw [Pi.smul_apply, map_smul, hG, smul_eq_mul]
      rw [Finset.sum_congr rfl fun i _ => h4 i]
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨i₀, h⟩]
        · rw [ite_eq_left rfl, mul_one]
        · intro i _ hi
          rw [ite_eq_right fun h5 => hi (Subtype.ext h5), mul_zero, mul_zero]
        · exact fun h => absurd (Finset.mem_univ _) h
      · refine Finset.sum_eq_zero fun i _ => ?_
        rw [ite_eq_right fun h5 => h (by rw [← h5]; exact i.property), mul_zero, mul_zero]
    rw [Finset.sum_congr rfl fun d _ => h3 d]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun d : Ds m s => d.val i₀ ≠ 0),
      Finset.sum_eq_zero (s := univ.filter fun d : Ds m s => ¬ d.val i₀ ≠ 0) fun d hd =>
        dite_eq_right (Finset.mem_filter.1 hd).2, add_zero,
      Finset.sum_subtype (univ.filter fun d : Ds m s => d.val i₀ ≠ 0)
        (p := fun d => d.val i₀ ≠ 0) fun d => by simp]
    exact Finset.sum_congr rfl fun d _ => by rw [dite_eq_left d.property]
  refine mono_indep _ ?_ (fun d : {d : Ds m s // d.val i₀ ≠ 0} => g ⟨d.val, ⟨i₀, d.property⟩⟩) key
    ⟨d₀, i₀.property⟩
  intro d d' h
  have h1 : (ms d.val.val).erase (i₀ : Fin m) = (ms d'.val.val).erase (i₀ : Fin m) :=
    Multiset.ext.2 fun l => congrFun h l
  have h2 : ms d.val.val = ms d'.val.val := by
    rw [← Multiset.cons_erase (mem_ms d.property), h1, Multiset.cons_erase (mem_ms d'.property)]
  refine Subtype.ext (Subtype.ext (funext fun l => ?_))
  rw [← count_ms d.val.val, h2, count_ms]

/-- Proof of Corollary 34 (`cor:relfree`): the dimension of the component of degree `s`,
`1 ≤ s < n`, for `L_n` is `∑_l l binom(m, l) binom(s - 1, l - 1)`. -/
theorem LR_dim (m : ℕ) {n s : ℕ} (hs : 1 ≤ s) (hsn : s < n) : finrank ℂ (LR m n s) =
    ∑ l ∈ Icc 1 (min m s), l * m.choose l * (s - 1).choose (l - 1) := by
  rw [LR_span m n s hs, finrank_span_eq_card (Gf_indep m hs hsn), Fintype.card_sigma,
    ← sum_support m hs]
  exact Finset.sum_congr rfl fun d _ => Fintype.card_subtype _

theorem shN_top {n : ℕ} (hn : 1 ≤ n) (x : LN n) :
    (shN n ^ (n - 1)) x = lam n x • e n := by
  have h : shN n ^ (n - 1) = (lam n).smulRight (e n) := by
    refine (Chain.basis ℂ LNF.cL n).ext fun j => ?_
    rw [← Chain.e_eq_basis, shN_pow_e _ _ j.property.1, LinearMap.smulRight_apply]
    by_cases hj : (j : ℕ) = 1
    · rw [hj, LNF.lam_e_one ⟨le_rfl, by exact_mod_cast hn⟩, one_smul,
        show 1 + (n - 1) = n by omega]
    · have := j.property.1
      rw [LNF.lam_e hj, zero_smul]
      exact Chain.e_eq_zero (Or.inr (by exact_mod_cast (by omega : n < (j : ℕ) + (n - 1))))
  rw [h, LinearMap.smulRight_apply]

/-- The basis of the component of degree `n`. -/
noncomputable def Hf (m n : ℕ) (d : Ds m n) : (Fin m → LN n) → LN n :=
  fun a => (∏ l, lam n (a l) ^ d.val l) • e n

theorem valN_top {m n : ℕ} (hn : 1 ≤ n) (j : Fin m) {t : Multiset (Fin m)} (ht : t.card = n - 1)
    (a : Fin m → LN n) : valN j t a = (∏ l, lam n (a l) ^ (j ::ₘ t).count l) • e n := by
  rw [valN, ht, shN_top hn, smul_smul, ← mprod, Multiset.map_cons, Multiset.prod_cons, mul_comm]

theorem LR_span_top {m n : ℕ} (hn : 1 ≤ n) :
    LR m n n = Submodule.span ℂ (Set.range (Hf m n)) := by
  rw [LR_eq m n n hn]
  congr 1
  ext F
  constructor
  · rintro ⟨j, t, ht, rfl⟩
    have h1 : ∑ i, (j ::ₘ t).count i = n := by
      rw [← card_ms, ms_count, Multiset.card_cons]
      omega
    exact ⟨⟨fun i => (j ::ₘ t).count i, mem_Ds h1⟩, funext fun a => (valN_top hn j ht a).symm⟩
  · rintro ⟨d, rfl⟩
    obtain ⟨j, -, hj⟩ : ∃ j ∈ (univ : Finset (Fin m)), d.val j ≠ 0 := by
      refine Finset.exists_ne_zero_of_sum_ne_zero ?_
      rw [Ds_sum]
      omega
    have h2 : ((ms d.val).erase j).card = n - 1 := card_erase (⟨d, ⟨j, hj⟩⟩ : Ix m n)
    refine ⟨j, _, h2, funext fun a => ?_⟩
    rw [valN_top hn j h2, Multiset.cons_erase (mem_ms hj)]
    simp only [count_ms]
    rfl

/-- Proof of Corollary 34 (`cor:relfree`): the dimension of the component of degree `n` for `L_n` is
`binom(n + m - 1, m - 1)`. -/
theorem LR_dim_top {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    finrank ℂ (LR m n n) = (n + m - 1).choose (m - 1) := by
  have hli : LinearIndependent ℂ (Hf m n) := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    refine mono_indep (fun d : Ds m n => d.val) Subtype.val_injective g fun t => ?_
    have h1 := congrFun hg fun l => t l • (e 1 : LN n)
    have h2 : ∀ l, lam n (t l • (e 1 : LN n)) = t l := fun l => by
      rw [map_smul, LNF.lam_e_one ⟨le_rfl, by exact_mod_cast hn⟩, smul_eq_mul, mul_one]
    rw [Finset.sum_apply] at h1
    simp only [Pi.smul_apply, Hf, h2, smul_smul, ← Finset.sum_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_right (Chain.e_ne_zero hn le_rfl)
  rw [LR_span_top hn, finrank_span_eq_card hli, Fintype.card_coe, card_multidegrees hm]

/-- Proof of Corollary 34 (`cor:relfree`): `∑_l l binom(m, l) binom(s - 1, l - 1)` equals `m` for
`s = 1` and `m²` for `s = 2`. -/
theorem formula_small (m : ℕ) :
    ∑ l ∈ Icc 1 (min m 1), l * m.choose l * (1 - 1).choose (l - 1) = m ∧
      ∑ l ∈ Icc 1 (min m 2), l * m.choose l * (2 - 1).choose (l - 1) = m ^ 2 := by
  constructor
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rfl
    · rw [min_eq_right hm, Finset.Icc_self, Finset.sum_singleton]
      simp
  · rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m <;> rfl
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      have h1 : Icc 1 2 = ({1, 2} : Finset ℕ) := rfl
      have h2 := Nat.add_one_mul_choose_eq (k + 1) 1
      rw [min_eq_right hm, h1, Finset.sum_pair (by norm_num)]
      simp only [Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right, one_mul, mul_one,
        Nat.reduceSub, Nat.choose_self] at h2 ⊢
      linarith [h2, (by ring : (k + 2) ^ 2 = (k + 2) + (k + 1 + 1) * (k + 1))]

/-- Corollary 34 (`cor:relfree`), the last claim: for `n ≥ 3` the dimensions of `R_m^{(s)}`,
`s ∈ {1, 2, n - 1, n}`, coincide with those of the corresponding components of the relatively free
algebras of the null-filiform Leibniz algebra `L_n`. -/
theorem corE {m n s : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (hs : s = 1 ∨ s = 2 ∨ s = n - 1 ∨ s = n) :
    finrank ℂ (Rs m n s) = finrank ℂ (LR m n s) := by
  rcases hs with rfl | rfl | rfl | rfl
  · rw [corA_one m (by exact_mod_cast (by omega : 1 ≤ n)), LR_dim m le_rfl (by omega),
      (formula_small m).1]
  · rw [corA_two m (by exact_mod_cast hn), LR_dim m (by norm_num) (by omega), (formula_small m).2]
  · rw [corC_dim m (by omega), LR_dim m (by omega) (by omega)]
    rfl
  · rw [corB_dim hm (by omega), LR_dim_top hm (by omega)]

/-! ### Corollary 35 (`cor:NFinfcod`) -/

/-- Corollary 35 (`cor:NFinfcod`): `NF_∞` has no non-zero polynomial identities. -/
theorem inf_no_identities : T ⊤ 1 = ⊥ := NFInf.thmA le_rfl

/-- Corollary 35 (`cor:NFinfcod`): the relatively free algebras of `NF_∞` are free: the canonical
homomorphisms `F_m → R_m(NF_∞)` and `F → F/T(NF_∞)` are bijective. -/
theorem inf_free :
    (∀ m : ℕ, Function.Bijective (Submodule.mkQ ((T ⊤ 1).submoduleOf (Fm m).toSubmodule))) ∧
      Function.Bijective (Submodule.mkQ (T ⊤ 1)) := by
  constructor
  · intro m
    refine ⟨?_, Submodule.mkQ_surjective _⟩
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, inf_no_identities]
    exact Submodule.ker_subtype _
  · refine ⟨?_, Submodule.mkQ_surjective _⟩
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, inf_no_identities]

theorem adjoin_hom_ext {B A : Type*} [NonUnitalNonAssocRing B] [Module ℂ B] [IsScalarTower ℂ B B]
    [SMulCommClass ℂ B B] [NonUnitalNonAssocRing A] [Module ℂ A] (s : Set B)
    (φ ψ : NonUnitalAlgebra.adjoin ℂ s →ₙₐ[ℂ] A)
    (h : ∀ x ∈ s, ∀ h : x ∈ NonUnitalAlgebra.adjoin ℂ s, φ ⟨x, h⟩ = ψ ⟨x, h⟩) : φ = ψ := by
  refine NonUnitalAlgHom.ext fun f => ?_
  obtain ⟨f, hf⟩ := f
  induction hf using NonUnitalAlgebra.adjoin_induction with
  | mem x hx => exact h x hx _
  | zero => exact (map_zero φ).trans (map_zero ψ).symm
  | add x y hx hy h1 h2 =>
    exact (map_add φ ⟨x, hx⟩ ⟨y, hy⟩).trans
      ((congrArg₂ (· + ·) h1 h2).trans (map_add ψ ⟨x, hx⟩ ⟨y, hy⟩).symm)
  | mul x y hx hy h1 h2 =>
    exact (map_mul φ ⟨x, hx⟩ ⟨y, hy⟩).trans
      ((congrArg₂ (· * ·) h1 h2).trans (map_mul ψ ⟨x, hx⟩ ⟨y, hy⟩).symm)
  | smul r x hx h1 =>
    exact (map_smul φ r ⟨x, hx⟩).trans
      ((congrArg (r • ·) h1).trans (map_smul ψ r ⟨x, hx⟩).symm)

/-- Corollary 35 (`cor:NFinfcod`): `F_m` is a free Zinbiel algebra on `x_1, …, x_m`. -/
theorem Fm_free (m : ℕ) {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] (hA : ZinbielGradings.IsZinbiel A) (a : Fin m → A) :
    ∃! φ : Fm m →ₙₐ[ℂ] A, ∀ (i : Fin m) (h : X i ∈ Fm m), φ ⟨X i, h⟩ = a i := by
  classical
  let a' : (Lab 1).Var → A := fun z => if h : ∃ i, canon m i = z then a h.choose else 0
  have ha : ∀ i, a' (canon m i) = a i := fun i => by
    have h : ∃ j, canon m j = canon m i := ⟨i, rfl⟩
    change (if h : _ then _ else _) = _
    rw [dite_eq_left h]
    exact congrArg a ((canon m).injective h.choose_spec)
  obtain ⟨φ, -, hφ, -⟩ := FreeZ.exists_unique_hom (K := ℂ) (par := PL 1)
    (ZinbielGradings.isZinbielSuperalgebra_trivialParity_iff (K := ℂ).2 hA) a'
    fun x => by
      change a' x ∈ ZinbielGradings.trivialParity ℂ A 0
      simp [ZinbielGradings.trivialParity]
  exact ⟨φ.comp (NonUnitalSubalgebraClass.subtype (Fm m)),
    fun i h => (hφ (canon m i)).trans (ha i),
    fun ψ hψ => adjoin_hom_ext _ _ _ (by
      rintro _ ⟨i, rfl⟩ h
      exact (hψ i h).trans ((hφ (canon m i)).trans (ha i)).symm)⟩

/-- Corollary 35 (`cor:NFinfcod`): `c_m(NF_∞) = m!` for all `m ≥ 1`. -/
theorem inf_codim {m : ℕ} (hm : 1 ≤ m) : Codim.c m ⊤ = m.factorial := by
  have h : (T ⊤ 1).submoduleOf (Cyc.P (canon m)) = ⊥ := by
    rw [inf_no_identities]
    exact Submodule.ker_subtype _
  rw [Codim.c, Cyc.codim, (Submodule.quotEquivOfEqBot _ h).finrank_eq]
  exact FreeZ.finrank_multilin hm (canon m)

end RF

end ZinbielGradedIdentities
