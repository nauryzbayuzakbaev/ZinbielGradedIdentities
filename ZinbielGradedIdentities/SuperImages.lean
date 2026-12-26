/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.SuperSmall
import ZinbielGradedIdentities.Images

/-!
# Images of superpolynomials on `NF^s_n` (Section 5.2: Lemma 45, Theorem 46, Example 47)

* `SIm.OS`, `SIm.V`: the sets `O^s_N` and the spaces `V_N`;
* `SIm.rE`, `SIm.rO`: the classes of the power series `f` and `θ g` in `NF^s_n`;
* `SIm.psi_aut`, `SIm.orbits`: the automorphisms `Ψ` and Lemma 45 (`lem:superorbits`);
* `SIm.thmA`, `SIm.thmB_image`, `SIm.thmC`, `SIm.thmD`: Theorem 46 (`thm:superimages`).
-/

open Module Finset PowerSeries

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

namespace SIm

open Chain (e)
open ZinbielGradings (cNFs leftPow)
open Sup (xv)
open SCyc (Lab PL T mono)
open SDer (P IsK cs omega odds)

/-! ### Definitions -/

/-- The coefficient `α_k` of `e_k` in the element `∑ α_k e_k` of `NF^s_n`. -/
noncomputable def cf {n : ℕ} (k : ℕ) : NFs ℂ n →ₗ[ℂ] ℂ :=
  if h : 1 ≤ k ∧ (k : ℕ∞) ≤ (n : ℕ∞) then
    Finsupp.lapply ⟨k, h⟩ ∘ₗ (Chain.basis ℂ cNFs n).repr.toLinearMap else 0

/-- Section 5.2: `ord(a) = min{i : α_i ≠ 0}` for `0 ≠ a = ∑ α_i e_i`. -/
noncomputable def ordS {n : ℕ} (a : NFs ℂ n) : ℕ := sInf {k | cf k a ≠ 0}

/-- Section 5.2: `O^s_N = {a ∈ (NF^s_n)_{N̄} : a ≠ 0, ord(a) = N}`. -/
def OS (n N : ℕ) : Set (NFs ℂ n) :=
  {a | a ∈ NFs.parity ℂ n (N : ZMod 2) ∧ a ≠ 0 ∧ ordS a = N}

/-- Section 5.2: `V_N = ⟨e_N, e_{N+2}, e_{N+4}, …⟩`, where the indices do not exceed `n`. -/
noncomputable def V (n N : ℕ) : Submodule ℂ (NFs ℂ n) :=
  Submodule.span ℂ {u | ∃ j : ℕ, N + 2 * j ≤ n ∧ u = e (N + 2 * j)}

/-- Section 5.2: the image `f(NF^s_n)`: the values of `f` on the even (for the even variables) and
odd (for the odd variables) elements. -/
def img (n : ℕ) (f : (Lab 1).F ℂ) : Set (NFs ℂ n) :=
  {v | ∃ a : (Lab 1).Var → NFs ℂ n, (∀ z, a z ∈ NFs.parity ℂ n (PL 1 z)) ∧
    FreeZ.evalLin (PL 1) a f = v}

/-- Theorem 46 (`thm:superimages`), (A): `S(f) = {ord(v) : 0 ≠ v ∈ f(NF^s_n)}`. -/
def S (n : ℕ) (f : (Lab 1).F ℂ) : Set ℕ := {N | ∃ v ∈ img n f, v ≠ 0 ∧ ordS v = N}

/-- An automorphism of the superalgebra `NF^s_n`. -/
def IsAut {n : ℕ} (ψ : NFs ℂ n ≃ₐ[ℂ] NFs ℂ n) : Prop :=
  ∀ p x, ψ x ∈ NFs.parity ℂ n p ↔ x ∈ NFs.parity ℂ n p

/-- The formal integral `∫_0^u p`. -/
noncomputable def itg : ℂ⟦X⟧ →ₗ[ℂ] ℂ⟦X⟧ where
  toFun p := PowerSeries.mk fun k => PowerSeries.coeff (k - 1) p / (k : ℂ)
  map_add' p q := by ext k; simp [add_div]
  map_smul' c p := by ext k; simp [mul_div_assoc]

/-- Proof of Lemma 45 (`lem:superorbits`): the class of `f ∈ u ℂ⟦u⟧` in `NF^s_n`, where
`e_{2a} = u^a/a!`. -/
noncomputable def rE (n : ℕ) : ℂ⟦X⟧ →ₗ[ℂ] NFs ℂ n :=
  ∑ k ∈ Icc 1 n, ((if k % 2 = 0 then ((k / 2).factorial : ℂ) else 0) •
    PowerSeries.coeff (k / 2)).smulRight (e k)

/-- Proof of Lemma 45 (`lem:superorbits`): the class of `θ g`, `g ∈ ℂ⟦u⟧`, in `NF^s_n`, where
`e_{2a+1} = θ u^a/a!`. -/
noncomputable def rO (n : ℕ) : ℂ⟦X⟧ →ₗ[ℂ] NFs ℂ n :=
  ∑ k ∈ Icc 1 n, ((if k % 2 = 1 then ((k / 2).factorial : ℂ) else 0) •
    PowerSeries.coeff (k / 2)).smulRight (e k)

/-- Theorem 46 (`thm:superimages`), (B): `N(f) = min{|k| : c_f(k) ≠ 0}`. -/
noncomputable def Nf {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (f : (Lab 1).F ℂ) : ℕ :=
  sInf {N | ∃ k, IsK x k ∧ cs x f k ≠ 0 ∧ ∑ i, k i = N}

/-- The polynomials which depend on one variable `z`. -/
noncomputable def One (z : (Lab 1).Var) : Submodule ℂ ((Lab 1).F ℂ) :=
  FreeZ.wordSpan ℂ (PL 1) fun l => ∀ y ∈ l, y = z

/-- The homogeneous component of degree `j` of a polynomial. -/
noncomputable def hc (j : ℕ) : (Lab 1).F ℂ →ₗ[ℂ] (Lab 1).F ℂ :=
  (FreeZ.basis ℂ (PL 1)).constr ℂ fun w =>
    if w.2.length + 1 = j then FreeZ.basis ℂ (PL 1) w else 0

/-- Theorem 46 (`thm:superimages`), (C), (D): the smallest degree of a non-zero homogeneous
component. -/
noncomputable def mind (f : (Lab 1).F ℂ) : ℕ := sInf {j | hc j f ≠ 0}

/-- The right-normed power `[b^j] = b (b (⋯ b))`. -/
def pw {A : Type*} [NonUnitalNonAssocRing A] (b : A) (j : ℕ) : A :=
  rnormList (List.replicate j b)

/-! ### Section 5.2: preliminaries -/

/-! ### Auxiliary statements: coefficients -/

theorem fn {n k : ℕ} : (k : ℕ∞) ≤ (n : ℕ∞) ↔ k ≤ n := Nat.cast_le

theorem cf_idx {n : ℕ} (i : Idx (n : ℕ∞)) (a : NFs ℂ n) :
    cf (i : ℕ) a = (Chain.basis ℂ cNFs n).repr a i := by
  rw [cf, dite_eq_left i.2]
  rfl

theorem cf_out {n k : ℕ} (h : ¬ (1 ≤ k ∧ k ≤ n)) (a : NFs ℂ n) : cf k a = 0 := by
  rw [cf, dite_eq_right fun h' => h ⟨h'.1, fn.1 h'.2⟩]
  rfl

theorem cf_e {n : ℕ} (k j : ℕ) :
    cf k (e j : NFs ℂ n) = if k = j ∧ 1 ≤ j ∧ j ≤ n then 1 else 0 := by
  by_cases hj : 1 ≤ j ∧ j ≤ n
  · by_cases hk : 1 ≤ k ∧ k ≤ n
    · have h1 := Chain.basis_repr_e (K := ℂ) (c := cNFs) (⟨j, hj.1, fn.2 hj.2⟩ : Idx (n : ℕ∞))
      have h2 := cf_idx (⟨k, hk.1, fn.2 hk.2⟩ : Idx (n : ℕ∞)) (e j : NFs ℂ n)
      change cf k (e j : NFs ℂ n) = _ at h2
      change (Chain.basis ℂ cNFs n).repr (e j) = _ at h1
      rw [h2, h1, Finsupp.single_apply]
      by_cases h : k = j
      · subst h
        rw [ite_eq_left rfl, ite_eq_left ⟨rfl, hj⟩]
      · rw [ite_eq_right fun h' => h (congrArg Subtype.val h').symm, ite_eq_right fun h' => h h'.1]
    · rw [cf_out hk, ite_eq_right]
      rintro ⟨rfl, h⟩
      exact hk h
  · rw [Chain.e_eq_zero, map_zero, ite_eq_right fun h => hj h.2]
    by_contra h
    refine hj ⟨by omega, ?_⟩
    by_contra h'
    exact h (Or.inr (by exact_mod_cast not_le.1 h'))

theorem cf_ext {n : ℕ} {a b : NFs ℂ n} (h : ∀ k, 1 ≤ k → k ≤ n → cf k a = cf k b) : a = b := by
  refine (Chain.basis ℂ cNFs n).repr.injective (Finsupp.ext fun i => ?_)
  rw [← cf_idx, ← cf_idx]
  exact h i i.2.1 (fn.1 i.2.2)

theorem cf_sum {n : ℕ} (F : ℕ → ℂ) (k : ℕ) : cf k (∑ j ∈ Icc 1 n, F j • (e j : NFs ℂ n)) =
    if 1 ≤ k ∧ k ≤ n then F k else 0 := by
  simp only [map_sum, map_smul, cf_e, smul_eq_mul]
  by_cases h : 1 ≤ k ∧ k ≤ n
  · rw [ite_eq_left h, Finset.sum_eq_single k, ite_eq_left ⟨rfl, h⟩, mul_one]
    · exact fun j _ hj => by rw [ite_eq_right fun h' => hj h'.1.symm, mul_zero]
    · exact fun h' => absurd (Finset.mem_Icc.2 h) h'
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right, mul_zero]
    rintro ⟨rfl, h'⟩
    exact h h'

theorem eq_sum {n : ℕ} (a : NFs ℂ n) : a = ∑ k ∈ Icc 1 n, cf k a • e k :=
  cf_ext fun k h1 h2 => by rw [cf_sum fun k => cf k a, ite_eq_left ⟨h1, h2⟩]

theorem par_iff {n : ℕ} {p : ZMod 2} {a : NFs ℂ n} :
    a ∈ NFs.parity ℂ n p ↔ ∀ k : ℕ, cf k a ≠ 0 → (k : ZMod 2) = p := by
  constructor
  · intro ha k
    induction ha using Submodule.span_induction with
    | zero => exact fun h => absurd (map_zero _) h
    | add x y _ _ h1 h2 =>
      intro h
      rw [map_add] at h
      by_cases h3 : cf k x = 0
      · exact h2 fun h4 => h (by rw [h3, h4, add_zero])
      · exact h1 h3
    | smul c x _ h1 =>
      intro h
      rw [map_smul] at h
      exact h1 fun h4 => h (by rw [h4, smul_zero])
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      intro h
      rw [cf_e] at h
      by_cases h' : k = j ∧ 1 ≤ j ∧ j ≤ n
      · rw [h'.1]; exact hj
      · exact absurd (ite_eq_right h') h
  · intro h
    rw [eq_sum a]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases h0 : cf k a = 0
    · rw [h0, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, h k h0, rfl⟩)

theorem pow_iff {n N : ℕ} (hN : 1 ≤ N) {a : NFs ℂ n} :
    a ∈ leftPow ℂ (NFs ℂ n) N ↔ ∀ k, k < N → cf k a = 0 := by
  rw [Chain.leftPow_eq_tail cNFs_one hN, Chain.mem_tail_iff]
  constructor
  · intro h k hk
    by_cases h' : 1 ≤ k ∧ k ≤ n
    · exact (cf_idx (⟨k, h'.1, fn.2 h'.2⟩ : Idx (n : ℕ∞)) a).trans (h _ hk)
    · exact cf_out h' a
  · exact fun h k hk => (cf_idx k a).symm.trans (h k hk)

theorem exists_cf {n : ℕ} {a : NFs ℂ n} (h : a ≠ 0) : {k | cf k a ≠ 0}.Nonempty := by
  by_contra h1
  refine h (cf_ext fun k _ _ => ?_)
  rw [map_zero]
  by_contra h2
  exact h1 ⟨k, h2⟩

theorem OS_iff {n N : ℕ} {a : NFs ℂ n} : a ∈ OS n N ↔
    a ∈ NFs.parity ℂ n (N : ZMod 2) ∧ (∀ k, k < N → cf k a = 0) ∧ cf N a ≠ 0 := by
  constructor
  · rintro ⟨h1, h2, rfl⟩
    exact ⟨h1, fun k hk => not_not.1 (Nat.notMem_of_lt_sInf hk), Nat.sInf_mem (exists_cf h2)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h3 (by rw [h, map_zero]), le_antisymm (Nat.sInf_le h3) ?_⟩
    refine le_csInf ⟨N, h3⟩ fun k hk => ?_
    by_contra h
    exact hk (h2 k (not_le.1 h))

theorem OS_range {n N : ℕ} {a : NFs ℂ n} (h : a ∈ OS n N) : 1 ≤ N ∧ N ≤ n := by
  by_contra h'
  exact (OS_iff.1 h).2.2 (cf_out h' a)

theorem mem_OS_ord {n : ℕ} {p : ZMod 2} {a : NFs ℂ n} (ha : a ∈ NFs.parity ℂ n p) (h : a ≠ 0) :
    a ∈ OS n (ordS a) ∧ ((ordS a : ℕ) : ZMod 2) = p := by
  have h1 : cf (ordS a) a ≠ 0 := Nat.sInf_mem (exists_cf h)
  have h2 := par_iff.1 ha _ h1
  exact ⟨⟨by rw [h2]; exact ha, h, rfl⟩, h2⟩

theorem OS_e {n N : ℕ} (h1 : 1 ≤ N) (h2 : N ≤ n) : (e N : NFs ℂ n) ∈ OS n N := by
  refine OS_iff.2 ⟨Submodule.subset_span ⟨N, rfl, rfl⟩, fun k hk => ?_, ?_⟩
  · rw [cf_e, ite_eq_right fun h => hk.ne h.1]
  · rw [cf_e, ite_eq_left ⟨rfl, h1, h2⟩]
    exact one_ne_zero

/-- Section 5.2: the order is the smallest index of a non-zero coefficient. -/
theorem ord_spec {n : ℕ} (a : NFs ℂ n) : a = ∑ k ∈ Icc 1 n, cf k a • e k ∧
    (a ≠ 0 → IsLeast {k | cf k a ≠ 0} (ordS a) ∧ 1 ≤ ordS a ∧ ordS a ≤ n) := by
  refine ⟨eq_sum a, fun h => ?_⟩
  have h1 : cf (ordS a) a ≠ 0 := Nat.sInf_mem (exists_cf h)
  refine ⟨⟨h1, fun k hk => Nat.sInf_le hk⟩, ?_⟩
  by_contra h2
  exact h1 (cf_out h2 a)

/-- Section 5.2: `f` is of parity `q̄` iff the numbers of the odd letters in its monomials are
congruent to `q` modulo `2`. -/
theorem parity_count (q : ZMod 2) : (Lab 1).parity ℂ q = FreeZ.wordSpan ℂ (PL 1)
    fun l => (((l.map (PL 1)).count 1 : ℕ) : ZMod 2) = q := by
  have h : ∀ l : List (Lab 1).Var, parSum (PL 1) l =
      (((l.map (PL 1)).count 1 : ℕ) : ZMod 2) := fun l => by
    induction l with
    | nil => rfl
    | cons z l ih =>
      rw [parSum_cons, ih, List.map_cons]
      rcases Sup.zmod2 (PL 1 z) with h | h
      · rw [h, List.count_cons_of_ne (by decide), zero_add]
      · rw [h, List.count_cons_self, Nat.cast_add, Nat.cast_one, add_comm]
  change FreeZ.wordSpan ℂ (PL 1) (fun l => parSum (PL 1) l = q) = _
  simp only [h]

/-- Section 5.2: if `f` is of parity `q̄`, then `f(NF^s_n) ⊆ (NF^s_n)_{q̄}`. -/
theorem img_parity (n : ℕ) {q : ZMod 2} {f : (Lab 1).F ℂ} (hf : f ∈ (Lab 1).parity ℂ q) :
    img n f ⊆ NFs.parity ℂ n q := by
  rintro _ ⟨a, ha, rfl⟩
  have h : (Lab 1).parity ℂ q ≤ (NFs.parity ℂ n q).comap (FreeZ.evalLin (PL 1) a) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨y, l⟩, hl, rfl⟩
    change FreeZ.evalLin (PL 1) a (FreeZ.basis ℂ (PL 1) (y, l)) ∈ NFs.parity ℂ n q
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
      exact (NFs.isZinbielSuperalgebra ℂ (n : ℕ∞)).isSuperalgebra.mul_mem (ha y)
        (ih z)
  exact h hf

theorem V_iff {n N : ℕ} {a : NFs ℂ n} : a ∈ V n N ↔
    a ∈ NFs.parity ℂ n (N : ZMod 2) ∧ ∀ k, k < N → cf k a = 0 := by
  constructor
  · intro ha
    have hc : ∀ j : ℕ, ((N + 2 * j : ℕ) : ZMod 2) = N := fun j => by
      push_cast
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]
    refine ⟨(Submodule.span_le.2 ?_ : V n N ≤ _) ha, fun k hk => ?_⟩
    · rintro _ ⟨j, -, rfl⟩
      exact Submodule.subset_span ⟨N + 2 * j, hc j, rfl⟩
    · refine (Submodule.span_le.2 ?_ : V n N ≤ LinearMap.ker (cf k)) ha
      rintro _ ⟨j, -, rfl⟩
      refine LinearMap.mem_ker.2 ?_
      rw [cf_e, ite_eq_right]
      rintro ⟨h, -⟩
      omega
  · rintro ⟨h1, h2⟩
    rw [eq_sum a]
    refine Submodule.sum_mem _ fun k hk => ?_
    by_cases h0 : cf k a = 0
    · rw [h0, zero_smul]; exact Submodule.zero_mem _
    · have h3 : N ≤ k := by
        by_contra h
        exact h0 (h2 k (not_le.1 h))
      have h4 := (ZMod.natCast_eq_natCast_iff _ _ _).1 (par_iff.1 h1 k h0)
      unfold Nat.ModEq at h4
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k - N) / 2, ?_, ?_⟩)
      · have := (Finset.mem_Icc.1 hk).2
        omega
      · congr 1
        omega

/-- Section 5.2: `V_N = (NF^s_n)^N ∩ (NF^s_n)_{N̄}`. -/
theorem V_eq (n : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    V n N = leftPow ℂ (NFs ℂ n) N ⊓ NFs.parity ℂ n (N : ZMod 2) := by
  ext a
  rw [V_iff, Submodule.mem_inf, pow_iff hN, and_comm]

/-! ### Lemma 45 (`lem:superorbits`) -/

theorem aut_pow_le {n : ℕ} (ψ : NFs ℂ n ≃ₐ[ℂ] NFs ℂ n) {N : ℕ} (hN : 1 ≤ N) {a : NFs ℂ n}
    (ha : a ∈ leftPow ℂ (NFs ℂ n) N) : ψ a ∈ leftPow ℂ (NFs ℂ n) N := by
  let ψL : NFs ℂ n →ₗ[ℂ] NFs ℂ n :=
    { toFun := ψ, map_add' := map_add ψ, map_smul' := map_smul ψ }
  have h : ∀ M, 1 ≤ M → leftPow ℂ (NFs ℂ n) M ≤ (leftPow ℂ (NFs ℂ n) M).comap ψL := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => exact fun _ _ => Submodule.mem_top
    | succ M hM ih =>
      rw [ZinbielGradings.leftPow_succ hM]
      refine Submodule.map₂_le.2 fun x _ y hy => ?_
      change ψ (x * y) ∈ Submodule.map₂ _ _ _
      rw [map_mul]
      exact Submodule.apply_mem_map₂ _ Submodule.mem_top (ih hy)
  exact h N hN ha

theorem OS_pow {n N : ℕ} (hN : 1 ≤ N) {a : NFs ℂ n} : a ∈ OS n N ↔
    a ∈ NFs.parity ℂ n (N : ZMod 2) ∧ a ∈ leftPow ℂ (NFs ℂ n) N ∧
      a ∉ leftPow ℂ (NFs ℂ n) (N + 1) := by
  rw [OS_iff, pow_iff hN, pow_iff (by omega)]
  refine and_congr_right fun _ => and_congr_right fun h => ⟨fun h1 h2 => h1 (h2 N (by omega)),
    fun h1 h2 => h1 fun k hk => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h3 | rfl
  · exact h k h3
  · exact h2

/-- Proof of Lemma 45 (`lem:superorbits`): the automorphisms of the superalgebra preserve the ideals
`(NF^s_n)^N = ⟨e_N, …, e_n⟩` and the sets `O^s_N`. -/
theorem aut_invariant {n : ℕ} {ψ : NFs ℂ n ≃ₐ[ℂ] NFs ℂ n} (hψ : IsAut ψ) {N : ℕ} (hN : 1 ≤ N) :
    leftPow ℂ (NFs ℂ n) N = Submodule.span ℂ {u | ∃ k, N ≤ k ∧ k ≤ n ∧ u = e k} ∧
      ∀ a, (ψ a ∈ leftPow ℂ (NFs ℂ n) N ↔ a ∈ leftPow ℂ (NFs ℂ n) N) ∧
        (ψ a ∈ OS n N ↔ a ∈ OS n N) := by
  have h : ∀ M, 1 ≤ M → ∀ a, (ψ a ∈ leftPow ℂ (NFs ℂ n) M ↔ a ∈ leftPow ℂ (NFs ℂ n) M) :=
    fun M hM a => ⟨fun h => by
      have h1 := aut_pow_le ψ.symm hM h
      rwa [AlgEquiv.symm_apply_apply] at h1, aut_pow_le ψ hM⟩
  refine ⟨?_, fun a => ⟨h N hN a, ?_⟩⟩
  · refine le_antisymm (fun a ha => ?_) (Submodule.span_le.2 ?_)
    · rw [eq_sum a]
      refine Submodule.sum_mem _ fun k hk => ?_
      by_cases h0 : N ≤ k
      · exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨k, h0, (Finset.mem_Icc.1 hk).2, rfl⟩)
      · rw [(pow_iff hN).1 ha k (not_le.1 h0), zero_smul]
        exact Submodule.zero_mem _
    · rintro _ ⟨k, h1, -, rfl⟩
      refine (pow_iff hN).2 fun j hj => ?_
      rw [cf_e, ite_eq_right]
      rintro ⟨h2, -⟩
      omega
  · rw [OS_pow hN, OS_pow hN, h N hN, h (N + 1) (by omega), hψ]

/-! ### Auxiliary statements: power series -/

theorem rE_apply (n : ℕ) (f : ℂ⟦X⟧) : rE n f = ∑ k ∈ Icc 1 n,
    ((if k % 2 = 0 then ((k / 2).factorial : ℂ) else 0) * PowerSeries.coeff (k / 2) f) • e k := by
  rw [rE, LinearMap.sum_apply]
  rfl

theorem rO_apply (n : ℕ) (f : ℂ⟦X⟧) : rO n f = ∑ k ∈ Icc 1 n,
    ((if k % 2 = 1 then ((k / 2).factorial : ℂ) else 0) * PowerSeries.coeff (k / 2) f) • e k := by
  rw [rO, LinearMap.sum_apply]
  rfl

theorem cf_rE (n a : ℕ) (f : ℂ⟦X⟧) : cf (2 * a) (rE n f) =
    (if 1 ≤ a ∧ 2 * a ≤ n then (a.factorial : ℂ) * PowerSeries.coeff a f else 0) ∧
      cf (2 * a + 1) (rE n f) = 0 := by
  constructor
  · rw [rE_apply, cf_sum (F := fun k => (if k % 2 = 0 then ((k / 2).factorial : ℂ) else 0) *
      PowerSeries.coeff (k / 2) f)]
    rw [ite_eq_left (show 2 * a % 2 = 0 by omega), show 2 * a / 2 = a by omega]
    exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
  · rw [rE_apply, cf_sum (F := fun k => (if k % 2 = 0 then ((k / 2).factorial : ℂ) else 0) *
      PowerSeries.coeff (k / 2) f)]
    rw [ite_eq_right (show ¬ (2 * a + 1) % 2 = 0 by omega), zero_mul]
    split_ifs <;> rfl

theorem cf_rO (n a : ℕ) (f : ℂ⟦X⟧) : cf (2 * a) (rO n f) = 0 ∧ cf (2 * a + 1) (rO n f) =
    if 2 * a + 1 ≤ n then (a.factorial : ℂ) * PowerSeries.coeff a f else 0 := by
  constructor
  · rw [rO_apply, cf_sum (F := fun k => (if k % 2 = 1 then ((k / 2).factorial : ℂ) else 0) *
      PowerSeries.coeff (k / 2) f)]
    rw [ite_eq_right (show ¬ 2 * a % 2 = 1 by omega), zero_mul]
    split_ifs <;> rfl
  · rw [rO_apply, cf_sum (F := fun k => (if k % 2 = 1 then ((k / 2).factorial : ℂ) else 0) *
      PowerSeries.coeff (k / 2) f)]
    rw [ite_eq_left (show (2 * a + 1) % 2 = 1 by omega), show (2 * a + 1) / 2 = a by omega]
    exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl

theorem two_cases (k : ℕ) : (∃ a, k = 2 * a) ∨ ∃ a, k = 2 * a + 1 := by
  rcases Nat.even_or_odd k with ⟨a, h⟩ | ⟨a, h⟩
  · exact Or.inl ⟨a, by omega⟩
  · exact Or.inr ⟨a, h⟩

theorem fac_ne (a : ℕ) : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a)

theorem cast_even (a : ℕ) : ((2 * a : ℕ) : ZMod 2) = 0 :=
  ZMod.natCast_eq_zero_iff_even.2 (even_two_mul a)

theorem cast_odd (a : ℕ) : ((2 * a + 1 : ℕ) : ZMod 2) = 1 :=
  ZMod.natCast_eq_one_iff_odd.2 (odd_two_mul_add_one a)

theorem rE_mem (n : ℕ) (f : ℂ⟦X⟧) : rE n f ∈ NFs.parity ℂ n 0 := by
  refine par_iff.2 fun k hk => ?_
  rcases two_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact cast_even a
  · exact absurd (cf_rE n a f).2 hk

theorem rO_mem (n : ℕ) (f : ℂ⟦X⟧) : rO n f ∈ NFs.parity ℂ n 1 := by
  refine par_iff.2 fun k hk => ?_
  rcases two_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact absurd (cf_rO n a f).1 hk
  · exact cast_odd a

theorem rE_zero {n : ℕ} {f : ℂ⟦X⟧} (h : ∀ a, 1 ≤ a → 2 * a ≤ n → PowerSeries.coeff a f = 0) :
    rE n f = 0 := by
  refine cf_ext fun k _ _ => ?_
  rw [map_zero]
  rcases two_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [(cf_rE n a f).1]
    split_ifs with h'
    · rw [h a h'.1 h'.2, mul_zero]
    · rfl
  · exact (cf_rE n a f).2

theorem rO_zero {n : ℕ} {f : ℂ⟦X⟧} (h : ∀ a, 2 * a + 1 ≤ n → PowerSeries.coeff a f = 0) :
    rO n f = 0 := by
  refine cf_ext fun k _ h2 => ?_
  rw [map_zero]
  rcases two_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact (cf_rO n a f).1
  · rw [(cf_rO n a f).2, ite_eq_left h2, h a h2, mul_zero]

theorem rE_dvd {n N : ℕ} (hN : n < 2 * N) {f : ℂ⟦X⟧} (h : (X : ℂ⟦X⟧) ^ N ∣ f) : rE n f = 0 :=
  rE_zero fun _ _ h2 => PowerSeries.X_pow_dvd_iff.1 h _ (by omega)

theorem rO_dvd {n N : ℕ} (hN : n < 2 * N + 1) {f : ℂ⟦X⟧} (h : (X : ℂ⟦X⟧) ^ N ∣ f) : rO n f = 0 :=
  rO_zero fun _ h2 => PowerSeries.X_pow_dvd_iff.1 h _ (by omega)

/-- The embedding `NF_{⌊n/2⌋} → NF^s_n`, `e_k ↦ e_{2k}`. -/
noncomputable def evP (n : ℕ) : NF ℂ (n / 2 : ℕ) →ₙₐ[ℂ] NFs ℂ n :=
  Classical.choose (Sup.even_part ℂ n)

theorem evP_spec (n : ℕ) : Function.Injective (evP n) ∧ (∀ k, evP n (e k) = e (2 * k)) ∧
    LinearMap.range (evP n : NF ℂ (n / 2 : ℕ) →ₗ[ℂ] NFs ℂ n) = NFs.parity ℂ n 0 :=
  Classical.choose_spec (Sup.even_part ℂ n)

theorem rE_rd (n : ℕ) (f : ℂ⟦X⟧) : rE n f = evP n (Im.rd (n / 2) f) := by
  let F : ℕ → NFs ℂ n := fun k =>
    ((if k % 2 = 0 then ((k / 2).factorial : ℂ) else 0) * PowerSeries.coeff (k / 2) f) • e k
  have h : evP n (Im.rd (n / 2) f) = ∑ a ∈ Icc 1 (n / 2), F (2 * a) := by
    rw [Im.rd_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, (evP_spec n).2.1]
    simp only [F]
    rw [ite_eq_left (show 2 * a % 2 = 0 by omega), show 2 * a / 2 = a by omega]
  rw [h, rE_apply]
  change ∑ k ∈ Icc 1 n, F k = _
  rw [← Finset.sum_image (f := F) (s := Icc 1 (n / 2)) (g := fun a => 2 * a)
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by norm_num) h]
  symm
  refine Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hk
    rw [Finset.mem_Icc] at ha ⊢
    omega
  · rw [Finset.mem_Icc] at hk
    have h2 : ¬ k % 2 = 0 := fun h2 => hk' (Finset.mem_image.2
      ⟨k / 2, Finset.mem_Icc.2 (by omega), show 2 * (k / 2) = k by omega⟩)
    simp only [F]
    rw [ite_eq_right h2, zero_mul, zero_smul]

theorem rE_mon (n : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    rE n ((a.factorial : ℂ)⁻¹ • (X : ℂ⟦X⟧) ^ a) = e (2 * a) := by
  rw [rE_rd, Im.rd_mon _ ha, (evP_spec n).2.1]

theorem rO_mon (n a : ℕ) : rO n ((a.factorial : ℂ)⁻¹ • (X : ℂ⟦X⟧) ^ a) = e (2 * a + 1) := by
  refine cf_ext fun k h1 h2 => ?_
  rcases two_cases k with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [(cf_rO n b _).1, cf_e, ite_eq_right (by omega)]
  · rw [(cf_rO n b _).2, cf_e, ite_eq_left h2, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow]
    by_cases h : b = a
    · subst h
      rw [ite_eq_left rfl, ite_eq_left ⟨rfl, by omega, h2⟩, smul_eq_mul, mul_one,
        mul_inv_cancel₀ (fac_ne b)]
    · rw [ite_eq_right h, ite_eq_right (by omega), smul_zero, mul_zero]

theorem rE_X (n : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    rE n ((X : ℂ⟦X⟧) ^ a) = (a.factorial : ℂ) • e (2 * a) := by
  rw [← rE_mon n ha, map_smul, smul_smul, mul_inv_cancel₀ (fac_ne a), one_smul]

theorem rO_X (n a : ℕ) : rO n ((X : ℂ⟦X⟧) ^ a) = (a.factorial : ℂ) • e (2 * a + 1) := by
  rw [← rO_mon n a, map_smul, smul_smul, mul_inv_cancel₀ (fac_ne a), one_smul]

theorem coeff_itg (k : ℕ) (p : ℂ⟦X⟧) :
    PowerSeries.coeff k (itg p) = PowerSeries.coeff (k - 1) p / (k : ℂ) :=
  PowerSeries.coeff_mk k fun k => PowerSeries.coeff (k - 1) p / (k : ℂ)

theorem deriv_itg (p : ℂ⟦X⟧) : PowerSeries.derivative (itg p) = p := by
  ext k
  rw [PowerSeries.coeff_derivative, coeff_itg, Nat.add_sub_cancel]
  push_cast
  exact div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero k)

theorem cc_itg (p : ℂ⟦X⟧) : constantCoeff (itg p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_itg, Nat.cast_zero, div_zero]

theorem itg_eq {p q : ℂ⟦X⟧} (h1 : PowerSeries.derivative q = p) (h2 : constantCoeff q = 0) :
    itg p = q :=
  PowerSeries.derivative.ext ((deriv_itg p).trans h1.symm) ((cc_itg p).trans h2.symm)

theorem itg_dvd {N : ℕ} {p : ℂ⟦X⟧} (h : (X : ℂ⟦X⟧) ^ N ∣ p) : (X : ℂ⟦X⟧) ^ N ∣ itg p := by
  refine PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_
  rw [coeff_itg, PowerSeries.X_pow_dvd_iff.1 h _ (by omega), zero_div]

theorem itg_X (m : ℕ) : itg ((X : ℂ⟦X⟧) ^ m) = ((m + 1 : ℕ) : ℂ)⁻¹ • X ^ (m + 1) := by
  refine itg_eq ?_ ?_
  · rw [Derivation.map_smul, PowerSeries.derivative_pow, Nat.add_sub_cancel,
      PowerSeries.derivative_X, mul_one, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)), one_smul]
  · rw [PowerSeries.smul_eq_C_mul, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (Nat.succ_ne_zero m), mul_zero]

theorem split (N : ℕ) (f : ℂ⟦X⟧) :
    ∃ r, f = ∑ a ∈ Finset.range N, PowerSeries.coeff a f • X ^ a + X ^ N * r := by
  have h : (X : ℂ⟦X⟧) ^ N ∣ f - ∑ a ∈ Finset.range N, PowerSeries.coeff a f • X ^ a := by
    refine PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_
    rw [map_sub, map_sum]
    simp only [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hk), sub_self]
  obtain ⟨r, hr⟩ := h
  exact ⟨r, by rw [← hr]; ring⟩

/-- Two bilinear maps which agree on the monomials and vanish on `u^N ℂ⟦u⟧` are equal. -/
theorem bil {A : Type*} [AddCommGroup A] [Module ℂ A] (B₁ B₂ : ℂ⟦X⟧ →ₗ[ℂ] ℂ⟦X⟧ →ₗ[ℂ] A) (N : ℕ)
    (h : ∀ a b : ℕ, B₁ (X ^ a) (X ^ b) = B₂ (X ^ a) (X ^ b))
    (h1 : ∀ r g, B₁ (X ^ N * r) g = 0) (h2 : ∀ r g, B₂ (X ^ N * r) g = 0)
    (h3 : ∀ f r, B₁ f (X ^ N * r) = 0) (h4 : ∀ f r, B₂ f (X ^ N * r) = 0) (f g : ℂ⟦X⟧) :
    B₁ f g = B₂ f g := by
  obtain ⟨r, hr⟩ := split N f
  obtain ⟨s, hs⟩ := split N g
  rw [hr, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h1, h2, hs, map_add, map_add,
    h3, h4, add_zero, add_zero, add_zero, add_zero]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h]

theorem even_even (n : ℕ) (f : ℂ⟦X⟧) {h : ℂ⟦X⟧} (hh : constantCoeff h = 0) :
    rE n f * rE n h = rE n (itg (PowerSeries.derivative f * h)) := by
  rw [rE_rd, rE_rd, ← map_mul, ← Im.rd_pmul _ f h hh, ← rE_rd]
  rfl

theorem c_odd_odd (a b : ℕ) : cNFs (2 * a + 1) (2 * b + 1) = (a + b).choose b := by
  rw [cNFs, ite_eq_left (by omega), show (2 * a + 1) / 2 = a by omega,
    show (2 * b + 1) / 2 = b by omega]

theorem fact_mul (a b : ℕ) : (a.factorial : ℂ) * (b.factorial : ℂ) * ((a + b).choose b : ℂ) =
    ((a + b).factorial : ℂ) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial a b
  rw [← h]
  push_cast
  ring

theorem odd_odd (n : ℕ) (g h : ℂ⟦X⟧) : rO n g * rO n h = rE n (itg (g * h)) := by
  let B₁ : ℂ⟦X⟧ →ₗ[ℂ] ℂ⟦X⟧ →ₗ[ℂ] NFs ℂ n := LinearMap.mk₂ ℂ (fun g h => rO n g * rO n h)
    (fun _ _ _ => by rw [map_add, add_mul]) (fun _ _ _ => by rw [map_smul, smul_mul_assoc])
    (fun _ _ _ => by rw [map_add, mul_add]) fun _ _ _ => by rw [map_smul, mul_smul_comm]
  let B₂ : ℂ⟦X⟧ →ₗ[ℂ] ℂ⟦X⟧ →ₗ[ℂ] NFs ℂ n := LinearMap.mk₂ ℂ (fun g h => rE n (itg (g * h)))
    (fun _ _ _ => by rw [add_mul, map_add, map_add])
    (fun _ _ _ => by rw [smul_mul_assoc, map_smul, map_smul])
    (fun _ _ _ => by rw [mul_add, map_add, map_add])
    fun _ _ _ => by rw [mul_smul_comm, map_smul, map_smul]
  refine bil B₁ B₂ (n + 1) (fun a b => ?_) (fun r g => ?_) (fun r g => ?_) (fun f r => ?_)
    (fun f r => ?_) g h
  · change rO n (X ^ a) * rO n (X ^ b) = rE n (itg (X ^ a * X ^ b))
    rw [rO_X, rO_X, ← pow_add, itg_X, map_smul, rE_X n (by omega), smul_mul_smul_comm,
      NFs.e_mul_e ℂ _ (by omega) (by omega), smul_smul, smul_smul, c_odd_odd, fact_mul,
      show 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) by ring]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)), one_mul]
  · change rO n _ * rO n g = 0
    rw [rO_dvd (N := n + 1) (by omega) (dvd_mul_right _ _), zero_mul]
  · change rE n (itg (_ * g)) = 0
    rw [mul_assoc]
    exact rE_dvd (N := n + 1) (by omega) (itg_dvd (dvd_mul_right _ _))
  · change rO n f * rO n _ = 0
    rw [rO_dvd (N := n + 1) (by omega) (dvd_mul_right _ _), mul_zero]
  · change rE n (itg (f * _)) = 0
    exact rE_dvd (N := n + 1) (by omega) (itg_dvd ((dvd_mul_right _ _).mul_left _))

theorem odd_even (n : ℕ) (g : ℂ⟦X⟧) {h : ℂ⟦X⟧} (hh : constantCoeff h = 0) :
    rO n g * rE n h = rO n (g * h) := by
  obtain ⟨h, rfl⟩ := PowerSeries.X_dvd_iff.2 hh
  let B₁ : ℂ⟦X⟧ →ₗ[ℂ] ℂ⟦X⟧ →ₗ[ℂ] NFs ℂ n := LinearMap.mk₂ ℂ (fun g h => rO n g * rE n (X * h))
    (fun _ _ _ => by rw [map_add, add_mul]) (fun _ _ _ => by rw [map_smul, smul_mul_assoc])
    (fun _ _ _ => by rw [mul_add, map_add, mul_add])
    fun _ _ _ => by rw [mul_smul_comm, map_smul, mul_smul_comm]
  let B₂ : ℂ⟦X⟧ →ₗ[ℂ] ℂ⟦X⟧ →ₗ[ℂ] NFs ℂ n := LinearMap.mk₂ ℂ (fun g h => rO n (g * (X * h)))
    (fun _ _ _ => by rw [add_mul, map_add])
    (fun _ _ _ => by rw [smul_mul_assoc, map_smul])
    (fun _ _ _ => by rw [mul_add, mul_add, map_add])
    fun _ _ _ => by rw [mul_smul_comm, mul_smul_comm, map_smul]
  refine bil B₁ B₂ (n + 1) (fun a b => ?_) (fun r g => ?_) (fun r g => ?_) (fun f r => ?_)
    (fun f r => ?_) g h
  · change rO n (X ^ a) * rE n (X * X ^ b) = rO n (X ^ a * (X * X ^ b))
    rw [← pow_succ', ← pow_add, rO_X, rO_X, rE_X n (by omega), smul_mul_smul_comm,
      NFs.e_mul_e ℂ _ (by omega) (by omega), smul_smul,
      ZinbielGradings.cNFs_odd_even a (b + 1) (by omega), Nat.choose_symm_add, fact_mul,
      show 2 * a + 1 + 2 * (b + 1) = 2 * (a + (b + 1)) + 1 by ring]
  · change rO n _ * rE n _ = 0
    rw [rO_dvd (N := n + 1) (by omega) (dvd_mul_right _ _), zero_mul]
  · change rO n (_ * _) = 0
    rw [mul_assoc]
    exact rO_dvd (N := n + 1) (by omega) (dvd_mul_right _ _)
  · change rO n f * rE n _ = 0
    rw [rE_dvd (N := n + 1) (by omega) ((dvd_mul_right _ _).mul_left _), mul_zero]
  · change rO n (f * _) = 0
    exact rO_dvd (N := n + 1) (by omega) (((dvd_mul_right _ _).mul_left _).mul_left _)

theorem mul_model (n : ℕ) {f g h k : ℂ⟦X⟧} (hh : constantCoeff h = 0) :
    (rE n f + rO n g) * (rE n h + rO n k) =
      rE n (itg (PowerSeries.derivative f * h) + itg (g * k)) + rO n (g * h) := by
  rw [add_mul, mul_add, mul_add, even_even n f hh, odd_odd, odd_even n g hh,
    Sup.even_mul_odd _ (rE_mem n f) (rO_mem n k), map_add]
  abel

/-- The even component of a representative of an element of `NF^s_n`. -/
noncomputable def mE {n : ℕ} : NFs ℂ n →ₗ[ℂ] ℂ⟦X⟧ where
  toFun v := PowerSeries.mk fun a => (a.factorial : ℂ)⁻¹ * cf (2 * a) v
  map_add' u v := by ext a; simp [mul_add]
  map_smul' c v := by ext a; simp [mul_left_comm]

/-- The odd component of a representative of an element of `NF^s_n`. -/
noncomputable def mO {n : ℕ} : NFs ℂ n →ₗ[ℂ] ℂ⟦X⟧ where
  toFun v := PowerSeries.mk fun a => (a.factorial : ℂ)⁻¹ * cf (2 * a + 1) v
  map_add' u v := by ext a; simp [mul_add]
  map_smul' c v := by ext a; simp [mul_left_comm]

theorem coeff_mE {n : ℕ} (v : NFs ℂ n) (a : ℕ) :
    PowerSeries.coeff a (mE v) = (a.factorial : ℂ)⁻¹ * cf (2 * a) v :=
  PowerSeries.coeff_mk a fun a => (a.factorial : ℂ)⁻¹ * cf (2 * a) v

theorem coeff_mO {n : ℕ} (v : NFs ℂ n) (a : ℕ) :
    PowerSeries.coeff a (mO v) = (a.factorial : ℂ)⁻¹ * cf (2 * a + 1) v :=
  PowerSeries.coeff_mk a fun a => (a.factorial : ℂ)⁻¹ * cf (2 * a + 1) v

theorem cc_mE {n : ℕ} (v : NFs ℂ n) : constantCoeff (mE v) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mE, cf_out (by omega), mul_zero]

theorem rep {n : ℕ} (v : NFs ℂ n) : rE n (mE v) + rO n (mO v) = v := by
  refine cf_ext fun k h1 h2 => ?_
  rw [map_add]
  rcases two_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [(cf_rE n a _).1, (cf_rO n a _).1, ite_eq_left (by omega), coeff_mE, ← mul_assoc,
      mul_inv_cancel₀ (fac_ne a), one_mul, add_zero]
  · rw [(cf_rE n a _).2, (cf_rO n a _).2, ite_eq_left h2, coeff_mO, ← mul_assoc,
      mul_inv_cancel₀ (fac_ne a), one_mul, zero_add]

/-- Proof of Lemma 45 (`lem:superorbits`): the model of Proposition 26 (`prop:supermodel`) with
power series: `NF^s_n ≅ (u ℂ⟦u⟧ ⊕ θ ℂ⟦u⟧)/Î_n`, where `Î_n` consists of the elements whose
components have index greater than `n` (the index of `u^a` is `2a` and that of `θ u^a` is
`2a + 1`). -/
theorem model (n : ℕ) :
    (∀ a, 1 ≤ a → rE n ((a.factorial : ℂ)⁻¹ • (X : ℂ⟦X⟧) ^ a) = e (2 * a)) ∧
    (∀ a, rO n ((a.factorial : ℂ)⁻¹ • (X : ℂ⟦X⟧) ^ a) = e (2 * a + 1)) ∧
    (∀ v : NFs ℂ n, ∃ f g : ℂ⟦X⟧, constantCoeff f = 0 ∧ v = rE n f + rO n g) ∧
    (∀ f g : ℂ⟦X⟧, constantCoeff f = 0 → (rE n f + rO n g = 0 ↔
      (∀ a, 2 * a ≤ n → PowerSeries.coeff a f = 0) ∧
        ∀ a, 2 * a + 1 ≤ n → PowerSeries.coeff a g = 0)) ∧
    ∀ f g h k : ℂ⟦X⟧, constantCoeff f = 0 → constantCoeff h = 0 →
      (rE n f + rO n g) * (rE n h + rO n k) =
        rE n (itg (PowerSeries.derivative f * h) + itg (g * k)) + rO n (g * h) := by
  refine ⟨fun a ha => rE_mon n ha, rO_mon n, fun v => ⟨mE v, mO v, cc_mE v, (rep v).symm⟩,
    fun f g hf => ⟨fun h => ⟨fun a ha => ?_, fun a ha => ?_⟩, fun h => ?_⟩,
    fun f g h k _ hh => mul_model n hh⟩
  · rcases Nat.eq_zero_or_pos a with rfl | h0
    · rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    · have h1 := congrArg (cf (2 * a)) h
      rw [map_add, (cf_rE n a _).1, (cf_rO n a _).1, add_zero, ite_eq_left ⟨h0, ha⟩,
        map_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left (fac_ne a)
  · have h1 := congrArg (cf (2 * a + 1)) h
    rw [map_add, (cf_rE n a _).2, (cf_rO n a _).2, zero_add, ite_eq_left ha, map_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (fac_ne a)
  · rw [rE_zero fun a _ => h.1 a, rO_zero h.2, add_zero]

theorem itg_pmul (f g : ℂ⟦X⟧) : itg (PowerSeries.derivative f * g) = Im.pmul f g := rfl

/-- Proof of Lemma 45 (`lem:superorbits`): `Ψ((θ f)·g) = Ψ(θ f)·Ψ(g)`, `Ψ(f·g) = Ψ(f)·Ψ(g)` for
even `f, g`, and `Ψ(∫_0^u f g)`, `Ψ(θ f)·Ψ(θ g) = ∫_0^u ρ² (f∘φ)(g∘φ)` have zero constant term and
the derivative `φ' (f∘φ)(g∘φ)`, hence they are equal. -/
theorem psi_series {φ ρ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (hρ : ρ ^ 2 = PowerSeries.derivative φ)
    (f g : ℂ⟦X⟧) :
    ρ * ((f * g).subst φ : ℂ⟦X⟧) = ρ * f.subst φ * g.subst φ ∧
    ((itg (PowerSeries.derivative f * g)).subst φ : ℂ⟦X⟧) =
      itg (PowerSeries.derivative (f.subst φ : ℂ⟦X⟧) * g.subst φ) ∧
    (constantCoeff ((itg (f * g)).subst φ : ℂ⟦X⟧) = 0 ∧
      constantCoeff (itg (ρ * f.subst φ * (ρ * g.subst φ))) = 0) ∧
    (PowerSeries.derivative ((itg (f * g)).subst φ : ℂ⟦X⟧) =
        PowerSeries.derivative φ * (f.subst φ * g.subst φ) ∧
      PowerSeries.derivative (itg (ρ * f.subst φ * (ρ * g.subst φ))) =
        PowerSeries.derivative φ * (f.subst φ * g.subst φ)) ∧
    ((itg (f * g)).subst φ : ℂ⟦X⟧) = itg (ρ * f.subst φ * (ρ * g.subst φ)) := by
  have h1 := Im.psi_mul hφ f g
  have h2 : PowerSeries.derivative ((itg (f * g)).subst φ : ℂ⟦X⟧) =
      PowerSeries.derivative φ * (f.subst φ * g.subst φ) := by
    rw [PowerSeries.derivative_subst (Im.hs hφ), deriv_itg, subst_mul (Im.hs hφ), mul_comm]
  have h3 : ρ * f.subst φ * (ρ * g.subst φ) =
      PowerSeries.derivative φ * (f.subst φ * g.subst φ) := by
    rw [← hρ]
    ring
  have h4 := Im.cc_subst hφ (cc_itg (f * g))
  refine ⟨by rw [subst_mul (Im.hs hφ), mul_assoc], h1.2.2, ⟨h4, cc_itg _⟩,
    ⟨h2, by rw [deriv_itg, h3]⟩, ?_⟩
  rw [h3]
  exact (itg_eq h2 h4).symm

theorem subst_X_pow_mul {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (N : ℕ) (r : ℂ⟦X⟧) :
    ((X ^ N * r).subst φ : ℂ⟦X⟧) = φ ^ N * r.subst φ := by
  rw [subst_mul (Im.hs hφ), subst_pow (Im.hs hφ), subst_X (Im.hs hφ)]

theorem cc_subst_eq {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (r : ℂ⟦X⟧) :
    constantCoeff (r.subst φ : ℂ⟦X⟧) = constantCoeff r := by
  have h0 : constantCoeff (r - constantCoeff r • (1 : ℂ⟦X⟧)) = 0 := by
    rw [map_sub, PowerSeries.smul_eq_C_mul, mul_one, PowerSeries.constantCoeff_C, sub_self]
  have h1 := Im.cc_subst hφ h0
  have h2 : ((r - constantCoeff r • (1 : ℂ⟦X⟧)).subst φ : ℂ⟦X⟧) =
      r.subst φ - constantCoeff r • (1 : ℂ⟦X⟧) := by
    rw [← coe_substAlgHom (Im.hs hφ), map_sub, map_smul, map_one]
  rw [h2, map_sub, PowerSeries.smul_eq_C_mul, mul_one, PowerSeries.constantCoeff_C,
    sub_eq_zero] at h1
  exact h1

theorem cc_deriv (φ : ℂ⟦X⟧) : constantCoeff (PowerSeries.derivative φ) =
    PowerSeries.coeff 1 φ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative, zero_add,
    Nat.cast_zero, zero_add, mul_one]

theorem cc_rho {φ ρ : ℂ⟦X⟧} (h1 : PowerSeries.coeff 1 φ ≠ 0)
    (hρ : ρ ^ 2 = PowerSeries.derivative φ) : constantCoeff ρ ≠ 0 := by
  intro h
  refine h1 ?_
  rw [← cc_deriv, ← hρ, map_pow, h, zero_pow two_ne_zero]

/-- Proof of Lemma 45 (`lem:superorbits`): `Ψ` preserves the index of the lowest term and multiplies
its coefficient by a non-zero number. -/
theorem psi_lead {φ ρ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ ≠ 0)
    (hρ : ρ ^ 2 = PowerSeries.derivative φ) (a : ℕ) (r : ℂ⟦X⟧) :
    constantCoeff ρ ≠ 0 ∧ ∃ r' : ℂ⟦X⟧, ((X ^ a * r).subst φ : ℂ⟦X⟧) = X ^ a * r' ∧
      constantCoeff r' = PowerSeries.coeff 1 φ ^ a * constantCoeff r ∧
      ρ * ((X ^ a * r).subst φ : ℂ⟦X⟧) = X ^ a * (ρ * r') ∧
      constantCoeff (ρ * r') = constantCoeff ρ * PowerSeries.coeff 1 φ ^ a * constantCoeff r := by
  obtain ⟨w, rfl⟩ := Im.X_dvd hφ
  have hw : PowerSeries.coeff 1 (X * w) = constantCoeff w := by
    have h := PowerSeries.coeff_succ_X_mul 0 w
    rwa [zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  have h2 : ((X ^ a * r).subst (X * w) : ℂ⟦X⟧) = X ^ a * (w ^ a * r.subst (X * w)) := by
    rw [subst_X_pow_mul hφ, mul_pow, mul_assoc]
  have h3 : constantCoeff (w ^ a * (r.subst (X * w) : ℂ⟦X⟧)) =
      PowerSeries.coeff 1 (X * w) ^ a * constantCoeff r := by
    rw [map_mul, map_pow, cc_subst_eq hφ, hw]
  refine ⟨cc_rho h1 hρ, _, h2, h3, ?_, ?_⟩
  · rw [h2]; ring
  · rw [map_mul, h3, mul_assoc]

theorem norm_form (r : ℂ⟦X⟧) (hr : constantCoeff r ≠ 0) : ∃ h : ℂ⟦X⟧, constantCoeff h = 0 ∧
    r = constantCoeff r • (1 + h) := by
  refine ⟨(constantCoeff r)⁻¹ • r - 1, ?_, ?_⟩
  · rw [map_sub, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C,
      inv_mul_cancel₀ hr, map_one, sub_self]
  · rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ hr, one_smul]

theorem exists_sqrt {p : ℂ⟦X⟧} (hp : constantCoeff p ≠ 0) : ∃ ρ : ℂ⟦X⟧, ρ ^ 2 = p := by
  obtain ⟨h, hh, h1⟩ := norm_form p hp
  obtain ⟨-, u, -, hu, -⟩ := Im.exists_root (N := 2) (by norm_num)
    (c := (2 : ℂ)⁻¹ * constantCoeff p) (mul_ne_zero (by norm_num) hp) hh
  refine ⟨u, ?_⟩
  rw [hu, Nat.factorial_two, Nat.cast_ofNat, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  exact h1.symm

theorem dvd_subst {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) {N : ℕ} {f : ℂ⟦X⟧}
    (h : (X : ℂ⟦X⟧) ^ N ∣ f) : (X : ℂ⟦X⟧) ^ N ∣ f.subst φ := by
  obtain ⟨r, rfl⟩ := h
  rw [subst_X_pow_mul hφ]
  exact (pow_dvd_pow_of_dvd (Im.X_dvd hφ) N).mul_right _

theorem rE_ker {n : ℕ} {f : ℂ⟦X⟧} (hf : constantCoeff f = 0) :
    rE n f = 0 ↔ (X : ℂ⟦X⟧) ^ (n / 2 + 1) ∣ f := by
  have h := (model n).2.2.2.1 f 0 hf
  rw [map_zero, add_zero] at h
  rw [h, PowerSeries.X_pow_dvd_iff]
  exact ⟨fun h1 a ha => h1.1 a (by omega), fun h1 => ⟨fun a ha => h1 a (by omega),
    fun a _ => map_zero _⟩⟩

theorem rO_ker {n : ℕ} {g : ℂ⟦X⟧} : rO n g = 0 ↔ (X : ℂ⟦X⟧) ^ ((n + 1) / 2) ∣ g := by
  have h := (model n).2.2.2.1 0 g (map_zero _)
  rw [map_zero, zero_add] at h
  rw [h, PowerSeries.X_pow_dvd_iff]
  exact ⟨fun h1 a ha => h1.2 a (by omega), fun h1 => ⟨fun a _ => map_zero _,
    fun a ha => h1 a (by omega)⟩⟩

theorem par_zero {n : ℕ} {x : NFs ℂ n} (h0 : x ∈ NFs.parity ℂ n 0) (h1 : x ∈ NFs.parity ℂ n 1) :
    x = 0 := by
  refine cf_ext fun k _ _ => ?_
  rw [map_zero]
  by_contra h
  exact absurd ((par_iff.1 h0 k h).symm.trans (par_iff.1 h1 k h)) (by decide)

theorem par0_iff {n : ℕ} (f g : ℂ⟦X⟧) : rE n f + rO n g ∈ NFs.parity ℂ n 0 ↔ rO n g = 0 := by
  constructor
  · intro h
    have h1 := Submodule.sub_mem _ h (rE_mem n f)
    rw [add_sub_cancel_left] at h1
    exact par_zero h1 (rO_mem n g)
  · intro h
    rw [h, add_zero]
    exact rE_mem n f

theorem par1_iff {n : ℕ} (f g : ℂ⟦X⟧) : rE n f + rO n g ∈ NFs.parity ℂ n 1 ↔ rE n f = 0 := by
  constructor
  · intro h
    have h1 := Submodule.sub_mem _ h (rO_mem n g)
    rw [add_sub_cancel_right] at h1
    exact par_zero (rE_mem n f) h1
  · intro h
    rw [h, zero_add]
    exact rO_mem n g

/-- The map `Ψ`. -/
noncomputable def psL (n : ℕ) {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (ρ : ℂ⟦X⟧) :
    NFs ℂ n →ₗ[ℂ] NFs ℂ n where
  toFun v := rE n ((mE v).subst φ) + rO n (ρ * (mO v).subst φ)
  map_add' u v := by
    rw [map_add, map_add, subst_add (Im.hs hφ), subst_add (Im.hs hφ), mul_add, map_add, map_add]
    abel
  map_smul' c v := by
    rw [map_smul, map_smul, subst_smul (Im.hs hφ), subst_smul (Im.hs hφ), mul_smul_comm, map_smul,
      map_smul, RingHom.id_apply, smul_add]

theorem psL_rd (n : ℕ) {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (ρ : ℂ⟦X⟧) {f g : ℂ⟦X⟧}
    (hf : constantCoeff f = 0) :
    psL n hφ ρ (rE n f + rO n g) = rE n (f.subst φ) + rO n (ρ * g.subst φ) := by
  set v := rE n f + rO n g with hv
  have h1 : rE n (mE v - f) + rO n (mO v - g) = 0 := by
    rw [map_sub, map_sub, sub_add_sub_comm, rep v, sub_self]
  have hc : constantCoeff (mE v - f) = 0 := by rw [map_sub, cc_mE, hf, sub_zero]
  have h2 : rO n (mO v - g) = 0 := (par0_iff _ _).1 (by rw [h1]; exact Submodule.zero_mem _)
  have h3 : rE n (mE v - f) = 0 := by rwa [h2, add_zero] at h1
  have h4 := (rE_ker (Im.cc_subst hφ hc)).2 (dvd_subst hφ ((rE_ker hc).1 h3))
  have h5 := rO_ker.2 ((dvd_subst hφ (rO_ker.1 h2)).mul_left ρ)
  rw [← coe_substAlgHom (Im.hs hφ), map_sub, map_sub, coe_substAlgHom, sub_eq_zero] at h4
  rw [← coe_substAlgHom (Im.hs hφ), map_sub, mul_sub, map_sub, coe_substAlgHom, sub_eq_zero] at h5
  change rE n ((mE v).subst φ) + rO n (ρ * (mO v).subst φ) = _
  rw [h4, h5]

theorem psL_mul (n : ℕ) {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) {ρ : ℂ⟦X⟧}
    (hρ : ρ ^ 2 = PowerSeries.derivative φ) (v w : NFs ℂ n) :
    psL n hφ ρ (v * w) = psL n hφ ρ v * psL n hφ ρ w := by
  obtain ⟨f, g, hf, rfl⟩ := (model n).2.2.1 v
  obtain ⟨h, k, hh, rfl⟩ := (model n).2.2.1 w
  rw [mul_model n hh, psL_rd n hφ ρ hf, psL_rd n hφ ρ hh, mul_model n (Im.cc_subst hφ hh),
    psL_rd n hφ ρ (by rw [map_add, cc_itg, cc_itg, add_zero]), subst_add (Im.hs hφ),
    (psi_series hφ hρ f h).2.1, (psi_series hφ hρ g k).2.2.2.2, (psi_series hφ hρ g h).1]

theorem psL_inj (n : ℕ) {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ ≠ 0)
    {ρ : ℂ⟦X⟧} (hρ : ρ ^ 2 = PowerSeries.derivative φ) : Function.Injective (psL n hφ ρ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  obtain ⟨f, g, hf, rfl⟩ := (model n).2.2.1 v
  obtain ⟨χ, hχ, -, h3⟩ := Im.exists_compInv hφ h1
  have hinv : ∀ p : ℂ⟦X⟧, (PowerSeries.subst χ (p.subst φ : ℂ⟦X⟧) : ℂ⟦X⟧) = p := fun p => by
    rw [subst_comp_subst_apply (Im.hs hφ) (Im.hs hχ), h3, X_subst]
  rw [psL_rd n hφ ρ hf] at hv
  have h2 := (par0_iff _ _).1 (by rw [hv]; exact Submodule.zero_mem _)
  rw [h2, add_zero] at hv
  have h4 := dvd_subst hχ ((rE_ker (Im.cc_subst hφ hf)).1 hv)
  have h5 := rO_ker.1 h2
  have h6 : IsUnit ρ := PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 (cc_rho h1 hρ))
  have h7 := dvd_subst hχ ((h6.dvd_mul_left).1 h5)
  rw [hinv] at h4 h7
  rw [(rE_ker hf).2 h4, rO_ker.2 h7, add_zero]

/-- The automorphism `Ψ`. -/
noncomputable def psE (n : ℕ) {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0)
    (h1 : PowerSeries.coeff 1 φ ≠ 0) {ρ : ℂ⟦X⟧} (hρ : ρ ^ 2 = PowerSeries.derivative φ) :
    NFs ℂ n ≃ₐ[ℂ] NFs ℂ n :=
  haveI : FiniteDimensional ℂ (NFs ℂ n) := Chain.finite_chain n
  { LinearEquiv.ofInjectiveEndo (psL n hφ ρ) (psL_inj n hφ h1 hρ) with
    map_mul' := psL_mul n hφ hρ }

theorem psE_apply (n : ℕ) {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0)
    (h1 : PowerSeries.coeff 1 φ ≠ 0) {ρ : ℂ⟦X⟧} (hρ : ρ ^ 2 = PowerSeries.derivative φ)
    (v : NFs ℂ n) : psE n hφ h1 hρ v = psL n hφ ρ v := rfl

/-- Proof of Lemma 45 (`lem:superorbits`): for `φ ∈ u ℂ⟦u⟧` with `φ'(0) ≠ 0` and `ρ² = φ'` (such `ρ`
exists), `Ψ(f) = f ∘ φ`, `Ψ(θ g) = θ ρ (g ∘ φ)` induces an automorphism of the superalgebra
`NF^s_n`. -/
theorem psi_aut (n : ℕ) {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ ≠ 0) :
    (∃ ρ : ℂ⟦X⟧, ρ ^ 2 = PowerSeries.derivative φ) ∧
    ∀ ρ : ℂ⟦X⟧, ρ ^ 2 = PowerSeries.derivative φ → ∃ ψ : NFs ℂ n ≃ₐ[ℂ] NFs ℂ n, IsAut ψ ∧
      (∀ f : ℂ⟦X⟧, constantCoeff f = 0 → ψ (rE n f) = rE n (f.subst φ)) ∧
        ∀ g : ℂ⟦X⟧, ψ (rO n g) = rO n (ρ * g.subst φ) := by
  refine ⟨exists_sqrt (by rwa [cc_deriv]), fun ρ hρ => ⟨psE n hφ h1 hρ, fun p x => ?_,
    fun f hf => ?_, fun g => ?_⟩⟩
  · have hinj := psL_inj n hφ h1 hρ
    obtain ⟨f, g, hf, rfl⟩ := (model n).2.2.1 x
    have hE := psL_rd n hφ ρ (g := 0) hf
    have hO := psL_rd n hφ ρ (f := 0) (g := g) (map_zero _)
    have hz : ∀ q : ℂ⟦X⟧, ((0 : ℂ⟦X⟧).subst φ : ℂ⟦X⟧) = 0 := fun _ => by
      rw [← coe_substAlgHom (Im.hs hφ), map_zero]
    rw [hz 0, mul_zero, map_zero, add_zero, add_zero] at hE
    rw [hz 0, map_zero, zero_add, zero_add] at hO
    rw [psE_apply, psL_rd n hφ ρ hf]
    rcases Sup.zmod2 p with rfl | rfl
    · rw [par0_iff, par0_iff, ← hO]
      exact map_eq_zero_iff _ hinj
    · rw [par1_iff, par1_iff, ← hE]
      exact map_eq_zero_iff _ hinj
  · have h := psL_rd n hφ ρ (g := 0) hf
    rwa [← coe_substAlgHom (Im.hs hφ), map_zero, map_zero, mul_zero, map_zero, add_zero, add_zero,
      coe_substAlgHom] at h
  · have h := psL_rd n hφ ρ (f := 0) (g := g) (map_zero _)
    rwa [← coe_substAlgHom (Im.hs hφ), map_zero, map_zero, map_zero, zero_add, zero_add,
      coe_substAlgHom] at h

theorem rE_OS {n a : ℕ} (ha : 1 ≤ a) (hn : 2 * a ≤ n) {r : ℂ⟦X⟧} (hr : constantCoeff r ≠ 0) :
    rE n (X ^ a * r) ∈ OS n (2 * a) := by
  refine OS_iff.2 ⟨by rw [cast_even]; exact rE_mem n _, fun k hk => ?_, ?_⟩
  · rcases two_cases k with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [(cf_rE n b _).1, (Im.coeff_X_mul a r).1 b (by omega), mul_zero]
      split_ifs <;> rfl
    · exact (cf_rE n b _).2
  · rw [(cf_rE n a _).1, ite_eq_left ⟨ha, hn⟩, (Im.coeff_X_mul a r).2]
    exact mul_ne_zero (fac_ne a) hr

theorem rO_OS {n a : ℕ} (hn : 2 * a + 1 ≤ n) {r : ℂ⟦X⟧} (hr : constantCoeff r ≠ 0) :
    rO n (X ^ a * r) ∈ OS n (2 * a + 1) := by
  refine OS_iff.2 ⟨by rw [cast_odd]; exact rO_mem n _, fun k hk => ?_, ?_⟩
  · rcases two_cases k with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact (cf_rO n b _).1
    · rw [(cf_rO n b _).2, (Im.coeff_X_mul a r).1 b (by omega), mul_zero]
      split_ifs <;> rfl
  · rw [(cf_rO n a _).2, ite_eq_left hn, (Im.coeff_X_mul a r).2]
    exact mul_ne_zero (fac_ne a) hr

theorem OS_rE {n a : ℕ} {v : NFs ℂ n} (hv : v ∈ OS n (2 * a)) :
    ∃ r : ℂ⟦X⟧, constantCoeff r ≠ 0 ∧ v = rE n (X ^ a * r) := by
  obtain ⟨h1, h2, h3⟩ := OS_iff.1 hv
  rw [cast_even, ← rep v, par0_iff] at h1
  have h4 : (X : ℂ⟦X⟧) ^ a ∣ mE v := PowerSeries.X_pow_dvd_iff.2 fun k hk => by
    rw [coeff_mE, h2 _ (by omega), mul_zero]
  obtain ⟨r, hr⟩ := h4
  refine ⟨r, ?_, ?_⟩
  · rw [← (Im.coeff_X_mul a r).2, ← hr, coeff_mE]
    exact mul_ne_zero (inv_ne_zero (fac_ne a)) h3
  · rw [← hr]
    have h5 := rep v
    rw [h1, add_zero] at h5
    exact h5.symm

theorem OS_rO {n a : ℕ} {v : NFs ℂ n} (hv : v ∈ OS n (2 * a + 1)) :
    ∃ r : ℂ⟦X⟧, constantCoeff r ≠ 0 ∧ v = rO n (X ^ a * r) := by
  obtain ⟨h1, h2, h3⟩ := OS_iff.1 hv
  rw [cast_odd, ← rep v, par1_iff] at h1
  have h4 : (X : ℂ⟦X⟧) ^ a ∣ mO v := PowerSeries.X_pow_dvd_iff.2 fun k hk => by
    rw [coeff_mO, h2 _ (by omega), mul_zero]
  obtain ⟨r, hr⟩ := h4
  refine ⟨r, ?_, ?_⟩
  · rw [← (Im.coeff_X_mul a r).2, ← hr, coeff_mO]
    exact mul_ne_zero (inv_ne_zero (fac_ne a)) h3
  · rw [← hr]
    have h5 := rep v
    rw [h1, zero_add] at h5
    exact h5.symm

theorem cc_form (c : ℂ) {h : ℂ⟦X⟧} (hh : constantCoeff h = 0) :
    constantCoeff (c • (1 + h)) = c := by
  rw [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C, map_add, map_one, hh,
    add_zero, mul_one]

/-- Proof of Lemma 45 (`lem:superorbits`): the elements of `O^s_{2a}` are the classes of
`c u^a (1 + h)`, and those of `O^s_{2a+1}` are the classes of `θ c u^a (1 + h)`, `c ≠ 0`,
`h ∈ u ℂ⟦u⟧`. -/
theorem OS_form (n a : ℕ) :
    (1 ≤ a → 2 * a ≤ n → ∀ v, v ∈ OS n (2 * a) ↔ ∃ (c : ℂ) (h : ℂ⟦X⟧), c ≠ 0 ∧
      constantCoeff h = 0 ∧ v = rE n (c • (X ^ a * (1 + h)))) ∧
    (2 * a + 1 ≤ n → ∀ v, v ∈ OS n (2 * a + 1) ↔ ∃ (c : ℂ) (h : ℂ⟦X⟧), c ≠ 0 ∧
      constantCoeff h = 0 ∧ v = rO n (c • (X ^ a * (1 + h)))) := by
  refine ⟨fun ha hn v => ⟨fun hv => ?_, ?_⟩, fun hn v => ⟨fun hv => ?_, ?_⟩⟩
  · obtain ⟨r, hr, rfl⟩ := OS_rE hv
    obtain ⟨h, hh, h1⟩ := norm_form r hr
    exact ⟨_, h, hr, hh, by rw [← mul_smul_comm, ← h1]⟩
  · rintro ⟨c, h, hc, hh, rfl⟩
    rw [← mul_smul_comm]
    exact rE_OS ha hn (by rwa [cc_form c hh])
  · obtain ⟨r, hr, rfl⟩ := OS_rO hv
    obtain ⟨h, hh, h1⟩ := norm_form r hr
    exact ⟨_, h, hr, hh, by rw [← mul_smul_comm, ← h1]⟩
  · rintro ⟨c, h, hc, hh, rfl⟩
    rw [← mul_smul_comm]
    exact rO_OS hn (by rwa [cc_form c hh])

theorem subst_mon {φ : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) (a : ℕ) :
    (((a.factorial : ℂ)⁻¹ • (X : ℂ⟦X⟧) ^ a).subst φ : ℂ⟦X⟧) = (a.factorial : ℂ)⁻¹ • φ ^ a := by
  rw [subst_smul (Im.hs hφ), subst_pow (Im.hs hφ), subst_X (Im.hs hφ)]

/-- Proof of Lemma 45 (`lem:superorbits`): for `φ = u (a! c (1+h))^{1/a}` we have
`Ψ(u^a/a!) = c u^a (1 + h)`. -/
theorem trans_even {a : ℕ} (ha : 1 ≤ a) {c : ℂ} (hc : c ≠ 0) {h : ℂ⟦X⟧}
    (hh : constantCoeff h = 0) :
    ∃ φ w : ℂ⟦X⟧, φ = X * w ∧ w ^ a = ((a.factorial : ℂ) * c) • (1 + h) ∧ constantCoeff φ = 0 ∧
      PowerSeries.coeff 1 φ ≠ 0 ∧
      (((a.factorial : ℂ)⁻¹ • (X : ℂ⟦X⟧) ^ a).subst φ : ℂ⟦X⟧) = c • (X ^ a * (1 + h)) := by
  obtain ⟨φ, w, h1, h2, h3, h4⟩ := Im.exists_root ha hc hh
  refine ⟨φ, w, h1, h2, h3, h4, ?_⟩
  rw [subst_mon h3, h1, mul_pow, h2, mul_smul_comm, smul_smul, ← mul_assoc,
    inv_mul_cancel₀ (fac_ne a), one_mul]

theorem itg_lead (m : ℕ) (q : ℂ⟦X⟧) : ∃ r : ℂ⟦X⟧, itg (X ^ m * q) = X ^ (m + 1) * r ∧
    constantCoeff r = constantCoeff q / ((m + 1 : ℕ) : ℂ) := by
  have h : (X : ℂ⟦X⟧) ^ (m + 1) ∣ itg (X ^ m * q) := PowerSeries.X_pow_dvd_iff.2 fun k hk => by
    rw [coeff_itg]
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [Nat.cast_zero, div_zero]
    · rw [(Im.coeff_X_mul m q).1 _ (by omega), zero_div]
  obtain ⟨r, hr⟩ := h
  refine ⟨r, hr, ?_⟩
  rw [← (Im.coeff_X_mul (m + 1) r).2, ← hr, coeff_itg, Nat.add_sub_cancel, (Im.coeff_X_mul m q).2]

/-- Proof of Lemma 45 (`lem:superorbits`): the choice of `h̃`, `φ` and `ρ` for
`v = θ c u^a (1 + h)`. -/
theorem trans_odd (a : ℕ) {c : ℂ} (hc : c ≠ 0) {h : ℂ⟦X⟧} (hh : constantCoeff h = 0) :
    ∃ ht : ℂ⟦X⟧, constantCoeff ht = 0 ∧
      ((2 * a + 1 : ℕ) : ℂ) • itg (X ^ (2 * a) * (1 + h) ^ 2) = X ^ (2 * a + 1) * (1 + ht) ∧
      ∃ φ w ρ : ℂ⟦X⟧, φ = X * w ∧ w ^ (2 * a + 1) = (((a.factorial : ℂ) * c) ^ 2) • (1 + ht) ∧
        constantCoeff φ = 0 ∧ PowerSeries.coeff 1 φ ≠ 0 ∧
        ((2 * a + 1 : ℕ) : ℂ) • (φ ^ (2 * a) * PowerSeries.derivative φ) =
          PowerSeries.derivative (φ ^ (2 * a + 1)) ∧
        PowerSeries.derivative (φ ^ (2 * a + 1)) =
          ((2 * a + 1 : ℕ) : ℂ) • (((a.factorial : ℂ) * c) • (X ^ a * (1 + h))) ^ 2 ∧
        ρ ^ 2 = PowerSeries.derivative φ ∧
        ρ * φ ^ a = ((a.factorial : ℂ) * c) • (X ^ a * (1 + h)) ∧
        ρ * (((a.factorial : ℂ)⁻¹ • (X : ℂ⟦X⟧) ^ a).subst φ : ℂ⟦X⟧) = c • (X ^ a * (1 + h)) := by
  obtain ⟨r, hr, hr0⟩ := itg_lead (2 * a) ((1 + h) ^ 2)
  have hn : ((2 * a + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have h1 : constantCoeff (((2 * a + 1 : ℕ) : ℂ) • r - 1) = 0 := by
    rw [map_sub, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C, hr0,
      mul_div_cancel₀ _ hn, map_pow, map_add, map_one, hh, add_zero, one_pow, sub_self]
  have h2 : ((2 * a + 1 : ℕ) : ℂ) • itg (X ^ (2 * a) * (1 + h) ^ 2) =
      X ^ (2 * a + 1) * (1 + (((2 * a + 1 : ℕ) : ℂ) • r - 1)) := by
    rw [hr, add_sub_cancel, mul_smul_comm]
  refine ⟨_, h1, h2, ?_⟩
  set ht := ((2 * a + 1 : ℕ) : ℂ) • r - 1
  have hf := fac_ne (2 * a + 1)
  have hac : (a.factorial : ℂ) * c ≠ 0 := mul_ne_zero (fac_ne a) hc
  obtain ⟨φ, w, h3, h4, h5, h6⟩ := Im.exists_root (N := 2 * a + 1) (by omega)
    (c := ((2 * a + 1).factorial : ℂ)⁻¹ * ((a.factorial : ℂ) * c) ^ 2)
    (mul_ne_zero (inv_ne_zero hf) (pow_ne_zero 2 hac)) h1
  rw [← mul_assoc, mul_inv_cancel₀ hf, one_mul] at h4
  have h7 : ((2 * a + 1 : ℕ) : ℂ) • (φ ^ (2 * a) * PowerSeries.derivative φ) =
      PowerSeries.derivative (φ ^ (2 * a + 1)) := by
    rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, PowerSeries.smul_eq_C_mul, map_natCast,
      mul_assoc]
  have h8 : PowerSeries.derivative (φ ^ (2 * a + 1)) =
      ((2 * a + 1 : ℕ) : ℂ) • (((a.factorial : ℂ) * c) • (X ^ a * (1 + h))) ^ 2 := by
    rw [h3, mul_pow, h4, mul_smul_comm, ← h2, Derivation.map_smul, Derivation.map_smul, deriv_itg,
      smul_pow, smul_comm]
    congr 2
    ring
  have h9 : φ ^ (2 * a) * PowerSeries.derivative φ =
      (((a.factorial : ℂ) * c) • (X ^ a * (1 + h))) ^ 2 :=
    smul_right_injective _ hn (h7.trans h8)
  obtain ⟨ρ, hρ⟩ := exists_sqrt (p := PowerSeries.derivative φ) (by rwa [cc_deriv])
  have h10 : (ρ * φ ^ a) ^ 2 = (((a.factorial : ℂ) * c) • (X ^ a * (1 + h))) ^ 2 := by
    rw [← h9, ← hρ]
    ring
  have h11 : ∃ σ : ℂ⟦X⟧, σ ^ 2 = PowerSeries.derivative φ ∧
      σ * φ ^ a = ((a.factorial : ℂ) * c) • (X ^ a * (1 + h)) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h10 with h | h
    · exact ⟨ρ, hρ, h⟩
    · exact ⟨-ρ, by rw [neg_sq, hρ], by rw [neg_mul, h, neg_neg]⟩
  obtain ⟨σ, h12, h13⟩ := h11
  refine ⟨φ, w, σ, h3, h4, h5, h6, h7, h8, h12, h13, ?_⟩
  rw [subst_mon h5, mul_smul_comm, h13, smul_smul, ← mul_assoc, inv_mul_cancel₀ (fac_ne a), one_mul]

/-- Proof of Lemma 45 (`lem:superorbits`): every element of `O^s_N` lies in the orbit of `e_N`. -/
theorem exists_aut {n N : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n) {v : NFs ℂ n} (hv : v ∈ OS n N) :
    ∃ ψ : NFs ℂ n ≃ₐ[ℂ] NFs ℂ n, IsAut ψ ∧ ψ (e N) = v := by
  rcases two_cases N with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have ha : 1 ≤ a := by omega
    obtain ⟨c, h, hc, hh, rfl⟩ := ((OS_form n a).1 ha hNn v).1 hv
    obtain ⟨φ, w, -, -, h3, h4, h5⟩ := trans_even ha hc hh
    obtain ⟨⟨ρ, hρ⟩, h6⟩ := psi_aut n h3 h4
    obtain ⟨ψ, h7, h8, -⟩ := h6 ρ hρ
    refine ⟨ψ, h7, ?_⟩
    rw [← rE_mon n ha, h8 _ ?_, h5]
    rw [PowerSeries.smul_eq_C_mul, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega), mul_zero]
  · obtain ⟨c, h, hc, hh, rfl⟩ := ((OS_form n a).2 hNn v).1 hv
    obtain ⟨-, -, -, φ, w, ρ, -, -, h3, h4, -, -, hρ, -, h5⟩ := trans_odd a hc hh
    obtain ⟨ψ, h7, -, h8⟩ := (psi_aut n h3 h4).2 ρ hρ
    exact ⟨ψ, h7, by rw [← rO_mon n a, h8, h5]⟩

theorem IsAut.symm {n : ℕ} {ψ : NFs ℂ n ≃ₐ[ℂ] NFs ℂ n} (h : IsAut ψ) : IsAut ψ.symm := fun p x => by
  rw [← h, AlgEquiv.apply_symm_apply]

theorem IsAut.trans {n : ℕ} {ψ χ : NFs ℂ n ≃ₐ[ℂ] NFs ℂ n} (h : IsAut ψ) (h' : IsAut χ) :
    IsAut (ψ.trans χ) := fun p x => by
  rw [AlgEquiv.trans_apply, h', h]

theorem exists_aut₂ {n N : ℕ} {a b : NFs ℂ n} (ha : a ∈ OS n N) (hb : b ∈ OS n N) :
    ∃ ψ : NFs ℂ n ≃ₐ[ℂ] NFs ℂ n, IsAut ψ ∧ ψ a = b := by
  obtain ⟨h1, h2⟩ := OS_range ha
  obtain ⟨ψ₁, h3, h4⟩ := exists_aut h1 h2 ha
  obtain ⟨ψ₂, h5, h6⟩ := exists_aut h1 h2 hb
  refine ⟨ψ₁.symm.trans ψ₂, h3.symm.trans h5, ?_⟩
  rw [AlgEquiv.trans_apply, ← h4, AlgEquiv.symm_apply_apply, h6]

theorem orbit_eq {n N : ℕ} {a : NFs ℂ n} (ha : a ∈ OS n N) :
    {b | ∃ ψ : NFs ℂ n ≃ₐ[ℂ] NFs ℂ n, IsAut ψ ∧ ψ a = b} = OS n N := by
  ext b
  constructor
  · rintro ⟨ψ, h, rfl⟩
    exact ((aut_invariant h (OS_range ha).1).2 a).2.2 ha
  · exact fun hb => exists_aut₂ ha hb

/-- Lemma 45 (`lem:superorbits`): for `1 ≤ n < ∞` the sets `O^s_1, …, O^s_n` are the orbits of the
group of automorphisms of the superalgebra `NF^s_n` on the set of non-zero homogeneous elements. -/
theorem orbits (n : ℕ) :
    {U : Set (NFs ℂ n) | ∃ a, a ≠ 0 ∧ (∃ p, a ∈ NFs.parity ℂ n p) ∧
      U = {b | ∃ ψ : NFs ℂ n ≃ₐ[ℂ] NFs ℂ n, IsAut ψ ∧ ψ a = b}} =
        {U | ∃ N, 1 ≤ N ∧ N ≤ n ∧ U = OS n N} := by
  ext U
  constructor
  · rintro ⟨a, ha, ⟨p, hp⟩, rfl⟩
    have h := (mem_OS_ord hp ha).1
    exact ⟨ordS a, (OS_range h).1, (OS_range h).2, orbit_eq h⟩
  · rintro ⟨N, h1, h2, rfl⟩
    have h := OS_e h1 h2
    exact ⟨e N, h.2.1, ⟨_, h.1⟩, (orbit_eq h).symm⟩

/-- Lemma 45 (`lem:superorbits`): the sets `O^s_1, …, O^s_n` are non-empty and pairwise disjoint,
and their union is the set of non-zero homogeneous elements. -/
theorem orbits_partition (n : ℕ) :
    (∀ N, 1 ≤ N → N ≤ n → (e N : NFs ℂ n) ∈ OS n N) ∧
      (∀ N N', N ≠ N' → Disjoint (OS n N) (OS n N')) ∧
      ⋃ N ∈ Set.Icc 1 n, OS n N = {a : NFs ℂ n | a ≠ 0 ∧ ∃ p, a ∈ NFs.parity ℂ n p} := by
  refine ⟨fun N h1 h2 => OS_e h1 h2, fun N N' h => ?_, ?_⟩
  · rw [Set.disjoint_left]
    exact fun a h1 h2 => h (h1.2.2.symm.trans h2.2.2)
  · ext a
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨N, -, h⟩
      exact ⟨h.2.1, _, h.1⟩
    · rintro ⟨h1, p, h2⟩
      have h := (mem_OS_ord h2 h1).1
      exact ⟨_, Set.mem_Icc.2 (OS_range h), h⟩

/-! ### Theorem 46 (`thm:superimages`), (A) -/

theorem aut_rnorm {n : ℕ} (ψ : NFs ℂ n ≃ₐ[ℂ] NFs ℂ n) (b : NFs ℂ n) (l : List (NFs ℂ n)) :
    ψ (rnorm b l) = rnorm (ψ b) (l.map ψ) := by
  induction l generalizing b with
  | nil => rfl
  | cons c l ih => rw [List.map_cons, rnorm_cons, rnorm_cons, map_mul, ih]

theorem aut_eval {n : ℕ} (ψ : NFs ℂ n ≃ₐ[ℂ] NFs ℂ n) (a : (Lab 1).Var → NFs ℂ n)
    (f : (Lab 1).F ℂ) :
    ψ (FreeZ.evalLin (PL 1) a f) = FreeZ.evalLin (PL 1) (fun z => ψ (a z)) f := by
  let ψL : NFs ℂ n →ₗ[ℂ] NFs ℂ n :=
    { toFun := ψ, map_add' := map_add ψ, map_smul' := map_smul ψ }
  have h : ψL ∘ₗ FreeZ.evalLin (PL 1) a = FreeZ.evalLin (PL 1) fun z => ψ (a z) :=
    (FreeZ.basis ℂ (PL 1)).ext fun w => by
      change ψ (FreeZ.evalLin (PL 1) a (FreeZ.basis ℂ (PL 1) (w.1, w.2))) =
        FreeZ.evalLin (PL 1) (fun z => ψ (a z)) (FreeZ.basis ℂ (PL 1) (w.1, w.2))
      rw [FreeZ.evalLin_basis, FreeZ.evalLin_basis, aut_rnorm, List.map_map]
      rfl
  exact LinearMap.congr_fun h f

theorem eval_zero {n : ℕ} (f : (Lab 1).F ℂ) :
    FreeZ.evalLin (PL 1) (fun _ => (0 : NFs ℂ n)) f = 0 := by
  have h : FreeZ.evalLin (PL 1) (fun _ => (0 : NFs ℂ n)) = 0 :=
    (FreeZ.basis ℂ (PL 1)).ext fun w => by
      change FreeZ.evalLin (PL 1) _ (FreeZ.basis ℂ (PL 1) (w.1, w.2)) = 0
      rw [FreeZ.evalLin_basis]
      cases w.2 with
      | nil => rfl
      | cons y l => rw [List.map_cons, rnorm_cons, zero_mul]
  rw [h, LinearMap.zero_apply]

/-- Proof of Theorem 46 (`thm:superimages`), (A): the image contains `0` and is stable under the
automorphisms of the superalgebra. -/
theorem img_stable (n : ℕ) (f : (Lab 1).F ℂ) : (0 : NFs ℂ n) ∈ img n f ∧
    ∀ ψ : NFs ℂ n ≃ₐ[ℂ] NFs ℂ n, IsAut ψ → ∀ v ∈ img n f, ψ v ∈ img n f := by
  refine ⟨⟨fun _ => 0, fun _ => Submodule.zero_mem _, eval_zero f⟩, ?_⟩
  rintro ψ hψ _ ⟨a, ha, rfl⟩
  exact ⟨fun z => ψ (a z), fun z => (hψ _ _).2 (ha z), (aut_eval ψ a f).symm⟩

theorem mem_union {n : ℕ} {S : Set ℕ} {v : NFs ℂ n} :
    v ∈ ({0} ∪ ⋃ N ∈ S, OS n N : Set (NFs ℂ n)) ↔ v = 0 ∨ ∃ N ∈ S, v ∈ OS n N := by
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]

theorem img_union {n : ℕ} {f : (Lab 1).F ℂ}
    (h : ∀ v ∈ img n f, ∃ p, v ∈ NFs.parity ℂ n p) :
    img n f = {0} ∪ ⋃ N ∈ S n f, OS n N := by
  ext v
  rw [mem_union]
  constructor
  · intro hv
    by_cases h0 : v = 0
    · exact Or.inl h0
    · obtain ⟨p, hp⟩ := h v hv
      exact Or.inr ⟨ordS v, ⟨v, hv, h0, rfl⟩, (mem_OS_ord hp h0).1⟩
  · rintro (rfl | ⟨N, ⟨u, hu, h0, rfl⟩, hv⟩)
    · exact (img_stable n f).1
    · obtain ⟨p, hp⟩ := h u hu
      obtain ⟨ψ, h1, rfl⟩ := exists_aut₂ (mem_OS_ord hp h0).1 hv
      exact (img_stable n f).2 ψ h1 u hu

/-- Theorem 46 (`thm:superimages`), (A): `f(NF^s_n) = {0} ∪ ⋃_{N ∈ S(f)} O^s_N`, where
`S(f) ⊆ {N ≤ n : N ≡ q (mod 2)}`. -/
theorem thmA (n : ℕ) {q : ZMod 2} {f : (Lab 1).F ℂ} (hf : f ∈ (Lab 1).parity ℂ q) :
    img n f = {0} ∪ ⋃ N ∈ S n f, OS n N ∧
      S n f ⊆ {N | 1 ≤ N ∧ N ≤ n ∧ (N : ZMod 2) = q} := by
  refine ⟨img_union fun v hv => ⟨q, img_parity n hf hv⟩, ?_⟩
  rintro N ⟨v, hv, h0, rfl⟩
  obtain ⟨h1, h2⟩ := mem_OS_ord (img_parity n hf hv) h0
  exact ⟨(OS_range h1).1, (OS_range h1).2, h2⟩

/-- Proof of Theorem 46 (`thm:superimages`), (A): if `N < N'` are of the same parity, `N ∈ S` and
`N' ∉ S`, then `e_N + e_{N'}` and `e_N` belong to the union, but their difference does not. -/
theorem union_not_space {n N N' : ℕ} {q : ZMod 2} {S : Set ℕ}
    (hS : S ⊆ {N | 1 ≤ N ∧ N ≤ n ∧ (N : ZMod 2) = q}) (hN : N ∈ S) (hNN : N < N') (hN' : N' ≤ n)
    (hq : (N' : ZMod 2) = q) (h : N' ∉ S) :
    (e N + e N' : NFs ℂ n) ∈ ({0} ∪ ⋃ N ∈ S, OS n N : Set (NFs ℂ n)) ∧
      (e N : NFs ℂ n) ∈ ({0} ∪ ⋃ N ∈ S, OS n N : Set (NFs ℂ n)) ∧
      (e N + e N' - e N : NFs ℂ n) ∉ ({0} ∪ ⋃ N ∈ S, OS n N : Set (NFs ℂ n)) := by
  obtain ⟨h1, h2, h3⟩ := hS hN
  have hp : ∀ k : ℕ, (e k : NFs ℂ n) ∈ NFs.parity ℂ n (k : ZMod 2) := fun k =>
    Submodule.subset_span ⟨k, rfl, rfl⟩
  have h4 := OS_e h1 h2
  have h5 := OS_e (n := n) (N := N') (by omega) hN'
  have h6 : (e N + e N' : NFs ℂ n) ∈ OS n N := by
    refine OS_iff.2 ⟨Submodule.add_mem _ (hp N) (by rw [h3, ← hq]; exact hp N'), fun k hk => ?_, ?_⟩
    · rw [map_add, (OS_iff.1 h4).2.1 k hk, (OS_iff.1 h5).2.1 k (hk.trans hNN), add_zero]
    · rw [map_add, (OS_iff.1 h5).2.1 N hNN, add_zero]
      exact (OS_iff.1 h4).2.2
  rw [mem_union, mem_union, mem_union, add_sub_cancel_left]
  refine ⟨Or.inr ⟨N, hN, h6⟩, Or.inr ⟨N, hN, h4⟩, ?_⟩
  rintro (h7 | ⟨M, hM, h7⟩)
  · exact h5.2.1 h7
  · exact h ((h7.2.2.symm.trans h5.2.2) ▸ hM)

theorem cast_iff {a b : ℕ} : (a : ZMod 2) = b ↔ a % 2 = b % 2 := ZMod.natCast_eq_natCast_iff' _ _ _

theorem V_union {n N₀ : ℕ} : (V n N₀ : Set (NFs ℂ n)) =
    {0} ∪ ⋃ N ∈ {N | ∃ j, N = N₀ + 2 * j ∧ N ≤ n}, OS n N := by
  ext a
  rw [mem_union, SetLike.mem_coe, V_iff]
  constructor
  · rintro ⟨h2, h3⟩
    by_cases h0 : a = 0
    · exact Or.inl h0
    · obtain ⟨h4, h5⟩ := mem_OS_ord h2 h0
      rw [cast_iff] at h5
      have h6 : N₀ ≤ ordS a := by
        by_contra h6
        exact (OS_iff.1 h4).2.2 (h3 _ (not_le.1 h6))
      exact Or.inr ⟨ordS a, ⟨(ordS a - N₀) / 2, by omega, (OS_range h4).2⟩, h4⟩
  · rintro (rfl | ⟨N, ⟨j, rfl, -⟩, ha⟩)
    · exact ⟨Submodule.zero_mem _, fun k _ => map_zero _⟩
    · obtain ⟨h2, h3, -⟩ := OS_iff.1 ha
      rw [cast_iff.2 (show (N₀ + 2 * j) % 2 = N₀ % 2 by omega)] at h2
      exact ⟨h2, fun k hk => h3 k (by omega)⟩

/-- Proof of Theorem 46 (`thm:superimages`), (A): `{0} ∪ ⋃_{N ∈ S} O^s_N` is a vector space iff
`S = ∅` or `S = {N_0, N_0 + 2, …} ∩ [1, n]`. -/
theorem union_space {n : ℕ} {q : ZMod 2} {S : Set ℕ}
    (hS : S ⊆ {N | 1 ≤ N ∧ N ≤ n ∧ (N : ZMod 2) = q}) :
    (∃ U : Submodule ℂ (NFs ℂ n), (U : Set (NFs ℂ n)) = {0} ∪ ⋃ N ∈ S, OS n N) ↔
      S = ∅ ∨ ∃ N₀, 1 ≤ N₀ ∧ N₀ ≤ n ∧ S = {N | ∃ j, N = N₀ + 2 * j ∧ N ≤ n} := by
  constructor
  · rintro ⟨U, hU⟩
    by_cases h0 : S = ∅
    · exact Or.inl h0
    · have hm := Nat.sInf_mem (Set.ne_empty_iff_nonempty.1 h0)
      refine Or.inr ⟨sInf S, (hS hm).1, (hS hm).2.1, Set.Subset.antisymm (fun N hN => ?_) ?_⟩
      · have h1 := Nat.sInf_le hN
        have h2 := cast_iff.1 ((hS hN).2.2.trans (hS hm).2.2.symm)
        exact ⟨(N - sInf S) / 2, by omega, (hS hN).2.1⟩
      · rintro _ ⟨j, rfl, hj⟩
        by_contra h1
        have h2 : j ≠ 0 := by
          rintro rfl
          exact h1 hm
        obtain ⟨h3, h4, h5⟩ := union_not_space hS hm (show sInf S < sInf S + 2 * j by omega) hj
          ((cast_iff.2 (by omega)).trans (hS hm).2.2) h1
        rw [← hU] at h3 h4 h5
        exact h5 (U.sub_mem h3 h4)
  · rintro (rfl | ⟨N₀, -, -, rfl⟩)
    · refine ⟨⊥, ?_⟩
      ext a
      rw [mem_union]
      simp
    · exact ⟨_, V_union⟩

/-- Theorem 46 (`thm:superimages`), (A): `f(NF^s_n)` is a vector space iff `S(f) = ∅` or
`S(f) = {N_0, N_0 + 2, …} ∩ [1, n]`. -/
theorem thmA_space (n : ℕ) {q : ZMod 2} {f : (Lab 1).F ℂ} (hf : f ∈ (Lab 1).parity ℂ q) :
    (∃ U : Submodule ℂ (NFs ℂ n), (U : Set (NFs ℂ n)) = img n f) ↔
      S n f = ∅ ∨ ∃ N₀, 1 ≤ N₀ ∧ N₀ ≤ n ∧ S n f = {N | ∃ j, N = N₀ + 2 * j ∧ N ≤ n} := by
  rw [(thmA n hf).1]
  exact union_space (thmA n hf).2

/-- Theorem 46 (`thm:superimages`), (A): if `S(f) = {N_0, N_0 + 2, …} ∩ [1, n]`, then
`f(NF^s_n) = V_{N_0}`; if `S(f) = ∅`, then `f(NF^s_n) = {0}`. -/
theorem thmA_V (n : ℕ) {q : ZMod 2} {f : (Lab 1).F ℂ} (hf : f ∈ (Lab 1).parity ℂ q) :
    (∀ N₀, 1 ≤ N₀ → S n f = {N | ∃ j, N = N₀ + 2 * j ∧ N ≤ n} → img n f = V n N₀) ∧
      (S n f = ∅ → img n f = {0}) := by
  constructor
  · intro N₀ _ h
    rw [(thmA n hf).1, h, V_union]
  · intro h
    rw [(thmA n hf).1, h]
    ext a
    rw [mem_union]
    simp

/-! ### Theorem 46 (`thm:superimages`), (B) -/

theorem notMem_iff {n m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (h : f ∉ T n 1) : ∃ k, IsK x k ∧ cs x f k ≠ 0 ∧ ∑ i, k i ≤ n := by
  by_contra h1
  refine h ((SDer.mem_T_iff_levels n x hf).2 fun N hN k hk hs => ?_)
  by_contra h2
  exact h1 ⟨k, hk, h2, by rw [hs]; exact fn.1 hN⟩

/-- Theorem 46 (`thm:superimages`), (B): if `f ∈ P_{p,q}` is not an identity of `NF^s_n` and
`N(f) = min{|k| : c_f(k) ≠ 0}`, then `2p + q ≤ N(f) ≤ n` and `N(f) ≡ q (mod 2)`. -/
theorem thmB {n m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (h : f ∉ T n 1) :
    IsLeast {N | ∃ k, IsK x k ∧ cs x f k ≠ 0 ∧ ∑ i, k i = N} (Nf x f) ∧
      omega x ≤ Nf x f ∧ Nf x f ≤ n ∧ Nf x f ≡ odds x [MOD 2] := by
  obtain ⟨k, h1, h2, h3⟩ := notMem_iff x hf h
  have hne : {N | ∃ k, IsK x k ∧ cs x f k ≠ 0 ∧ ∑ i, k i = N}.Nonempty := ⟨_, k, h1, h2, rfl⟩
  have hl : IsLeast {N | ∃ k, IsK x k ∧ cs x f k ≠ 0 ∧ ∑ i, k i = N} (Nf x f) :=
    ⟨Nat.sInf_mem hne, fun N hN => Nat.sInf_le hN⟩
  obtain ⟨k', h4, -, h5⟩ := hl.1
  have h6 := SDer.level_parity x h4
  rw [h5] at h6
  exact ⟨hl, h6.2, (hl.2 ⟨k, h1, h2, rfl⟩).trans h3, h6.1⟩

/-- Proof of Theorem 46 (`thm:superimages`), (B): for `a_i = ∑_j α_{ij} e_j` (with `j` of the parity
of the `i`-th variable), `f(a_1, …, b_q) = ∑_k ∏_i α_{i k_i} c_f(k) e_{|k|}`. -/
theorem B_value (n : ℕ) {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (α : Fin m → ℕ → ℂ) (a : (Lab 1).Var → NFs ℂ n)
    (ha : ∀ i, a (x i) = ∑ j ∈ (Icc 1 n).filter (fun j : ℕ => (j : ZMod 2) = PL 1 (x i)),
      α i j • e j) : FreeZ.evalLin (PL 1) a f =
      ∑ k ∈ Fintype.piFinset fun i : Fin m =>
        (Icc 1 n).filter (fun j : ℕ => (j : ZMod 2) = PL 1 (x i)),
        ((∏ i, α i (k i)) * cs x f k) • e (∑ i, k i) := by
  classical
  obtain ⟨F, hF⟩ := SDer.exists_lin (NFs ℂ n) x hf
  rw [hF, funext ha, F.map_sum_finset]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : IsK x k := fun i => by
    have h := Finset.mem_filter.1 (Fintype.mem_piFinset.1 hk i)
    exact ⟨(Finset.mem_Icc.1 h.1).1, h.2⟩
  have h2 := SDer.cs_spec n x hf hk1 _ (SDer.ev_apply n x k)
  rw [hF, funext (SDer.ev_apply n x k)] at h2
  rw [F.map_smul_univ, h2, smul_smul]
  rfl

theorem level_up {n m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (h : f ∉ T n 1) (j : ℕ) : ¬ SDer.Vanishes x f (Nf x f + 2 * j) := by
  induction j with
  | zero =>
    obtain ⟨k, h1, h2, h3⟩ := (thmB x hf h).1.1
    exact fun h4 => h2 (h4 k h1 h3)
  | succ j ih => exact fun h4 => ih (SDer.van_pred x hf h4)

theorem smul_mem_OS {n N : ℕ} {c : ℂ} (hc : c ≠ 0) {a : NFs ℂ n} (ha : a ∈ OS n N) :
    c • a ∈ OS n N := by
  obtain ⟨h1, h2, h3⟩ := OS_iff.1 ha
  refine OS_iff.2 ⟨Submodule.smul_mem _ c h1, fun k hk => ?_, ?_⟩
  · rw [map_smul, h2 k hk, smul_zero]
  · rw [map_smul]
    exact smul_ne_zero hc h3

/-- Proof of Theorem 46 (`thm:superimages`), (B): for `N(f) ≤ N ≤ n`, `N ≡ q (mod 2)`, some value
`c_f(k) e_N` lies in `O^s_N`. -/
theorem B_level {n m N : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (h : f ∉ T n 1) (h1 : Nf x f ≤ N) (h2 : N ≤ n) (h3 : N ≡ odds x [MOD 2]) :
    ∃ k, IsK x k ∧ ∑ i, k i = N ∧ cs x f k ≠ 0 ∧
      FreeZ.evalLin (PL 1) (SDer.ev n x k) f = cs x f k • e N ∧
        (cs x f k • e N : NFs ℂ n) ∈ OS n N := by
  obtain ⟨-, -, -, h4⟩ := thmB x hf h
  have h5 : ¬ SDer.Vanishes x f N := by
    have h6 : N = Nf x f + 2 * ((N - Nf x f) / 2) := by
      unfold Nat.ModEq at h3 h4
      omega
    rw [h6]
    exact level_up x hf h _
  obtain ⟨k, h6, h7, h8⟩ : ∃ k, IsK x k ∧ ∑ i, k i = N ∧ cs x f k ≠ 0 := by
    by_contra h6
    refine h5 fun k h7 h8 => ?_
    by_contra h9
    exact h6 ⟨k, h7, h8, h9⟩
  have h9 := SDer.cs_spec n x hf h6 _ (SDer.ev_apply n x k)
  rw [h7] at h9
  have hN : 1 ≤ N := by
    rcases SDer.cases_P hf with ⟨-, rfl⟩ | ⟨hm, -⟩
    · exact absurd (Submodule.zero_mem _) h
    · rw [← h7]
      exact SDer.sum_pos' hm fun i => (h6 i).1
  exact ⟨k, h6, h7, h8, h9, smul_mem_OS h8 (OS_e hN h2)⟩

theorem sum_par {n : ℕ} {p : ZMod 2} {a : NFs ℂ n} (ha : a ∈ NFs.parity ℂ n p) :
    a = ∑ j ∈ (Icc 1 n).filter (fun j : ℕ => (j : ZMod 2) = p), cf j a • e j := by
  rw [Finset.sum_filter]
  refine (eq_sum a).trans (Finset.sum_congr rfl fun k _ => ?_)
  split_ifs with h
  · rfl
  · have h1 : cf k a = 0 := by
      by_contra h1
      exact h (par_iff.1 ha k h1)
    rw [h1, zero_smul]

theorem img_V {n m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (h : f ∉ T n 1) {v : NFs ℂ n} (hv : v ∈ img n f) : v ∈ V n (Nf x f) := by
  obtain ⟨a, ha, rfl⟩ := hv
  obtain ⟨h1, -, -, h4⟩ := thmB x hf h
  rw [B_value n x hf (fun i j => cf j (a (x i))) a fun i => sum_par (ha _)]
  refine Submodule.sum_mem _ fun k hk => ?_
  by_cases hc : cs x f k = 0
  · rw [hc, mul_zero, zero_smul]
    exact Submodule.zero_mem _
  · have hk1 : IsK x k := fun i => by
      have h := Finset.mem_filter.1 (Fintype.mem_piFinset.1 hk i)
      exact ⟨(Finset.mem_Icc.1 h.1).1, h.2⟩
    have h5 := h1.2 ⟨k, hk1, hc, rfl⟩
    have h6 := (SDer.level_parity x hk1).1
    unfold Nat.ModEq at h4 h6
    refine Submodule.smul_mem _ _ (V_iff.2 ⟨?_, fun j hj => ?_⟩)
    · rw [← cast_iff.2 (h6.trans h4.symm)]
      exact Submodule.subset_span ⟨_, rfl, rfl⟩
    · rw [cf_e, ite_eq_right]
      rintro ⟨h7, -⟩
      omega

/-- Theorem 46 (`thm:superimages`), (B): `f(NF^s_n) = V_{N(f)}`. -/
theorem thmB_image {n m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (h : f ∉ T n 1) : img n f = V n (Nf x f) ∧
      S n f = {N | ∃ j, N = Nf x f + 2 * j ∧ N ≤ n} := by
  obtain ⟨h1, h2, h3, h4⟩ := thmB x hf h
  have hS : S n f = {N | ∃ j, N = Nf x f + 2 * j ∧ N ≤ n} := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, h0, rfl⟩
      have h5 := img_V x hf h hv
      rw [← SetLike.mem_coe, V_union, mem_union] at h5
      obtain ⟨N, h6, h7⟩ := h5.resolve_left h0
      rw [h7.2.2]
      exact h6
    · rintro _ ⟨j, rfl, hj⟩
      obtain ⟨k, h5, -, -, h6, h7⟩ := B_level x hf h (show Nf x f ≤ Nf x f + 2 * j by omega) hj
        (by unfold Nat.ModEq at h4 ⊢; omega)
      exact ⟨_, ⟨_, SDer.ev_mem n x h5, h6⟩, h7.2.1, h7.2.2⟩
  exact ⟨by rw [img_union fun v hv => ⟨_, (V_iff.1 (img_V x hf h hv)).1⟩, hS, V_union], hS⟩

/-- Theorem 46 (`thm:superimages`), (B): the image of every multilinear superpolynomial on `NF^s_n`
is a vector space. -/
theorem thmB_space (n : ℕ) {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) :
    ∃ U : Submodule ℂ (NFs ℂ n), (U : Set (NFs ℂ n)) = img n f := by
  by_cases h : f ∈ T n 1
  · refine ⟨⊥, Set.ext fun v => ⟨?_, ?_⟩⟩
    · intro h1
      rw [(Submodule.mem_bot ℂ).1 h1]
      exact (img_stable n f).1
    · rintro ⟨a, ha, rfl⟩
      exact (Submodule.mem_bot ℂ).2 ((SDer.mem_T n f).1 h a ha)
  · exact ⟨_, (thmB_image x hf h).1.symm⟩

/-! ### Theorem 46 (`thm:superimages`), (C) and (D) -/

theorem ws_inf (p q : List (Lab 1).Var → Prop) :
    FreeZ.wordSpan ℂ (PL 1) p ⊓ FreeZ.wordSpan ℂ (PL 1) q =
      FreeZ.wordSpan ℂ (PL 1) fun l => p l ∧ q l := by
  refine le_antisymm ?_ (le_inf
    (FreeZ.wordSpan_le fun w hw => FreeZ.basis_mem_wordSpan w hw.1)
    (FreeZ.wordSpan_le fun w hw => FreeZ.basis_mem_wordSpan w hw.2))
  rintro f ⟨h1, h2⟩
  exact FreeZ.mem_wordSpan_of_coord fun w hw =>
    ⟨FreeZ.coord_of_mem_wordSpan h1 hw, FreeZ.coord_of_mem_wordSpan h2 hw⟩

theorem basis_rep (z : (Lab 1).Var) (k : ℕ) :
    FreeZ.basis ℂ (PL 1) (z, List.replicate k z) = pw (FreeZ.var ℂ (PL 1) z) (k + 1) := by
  rw [FreeZ.basis_eq_rnorm, List.map_replicate]
  rfl

theorem hc_basis (j : ℕ) (w : (Lab 1).Var × List (Lab 1).Var) :
    hc j (FreeZ.basis ℂ (PL 1) w) =
      if w.2.length + 1 = j then FreeZ.basis ℂ (PL 1) w else 0 := by
  rw [hc, Basis.constr_basis]

theorem hc_zero (f : (Lab 1).F ℂ) : hc 0 f = 0 := by
  have h : hc 0 = 0 := (FreeZ.basis ℂ (PL 1)).ext fun w => by
    rw [hc_basis, ite_eq_right (Nat.succ_ne_zero _), LinearMap.zero_apply]
  rw [h, LinearMap.zero_apply]

theorem hc_ws {p : List (Lab 1).Var → Prop} (j : ℕ) {f : (Lab 1).F ℂ}
    (hf : f ∈ FreeZ.wordSpan ℂ (PL 1) p) : hc j f ∈ FreeZ.wordSpan ℂ (PL 1) p ⊓
      FreeZ.wordSpan ℂ (PL 1) (fun l => l.length = j) := by
  have h : FreeZ.wordSpan ℂ (PL 1) p ≤ (FreeZ.wordSpan ℂ (PL 1) p ⊓
      FreeZ.wordSpan ℂ (PL 1) fun l => l.length = j).comap (hc j) :=
    FreeZ.wordSpan_le fun w hw => by
      rw [Submodule.mem_comap, hc_basis]
      split_ifs with h
      · exact ⟨FreeZ.basis_mem_wordSpan w hw, FreeZ.basis_mem_wordSpan w h⟩
      · exact Submodule.zero_mem _
  exact h hf

theorem one_comp (z : (Lab 1).Var) {j : ℕ} (hj : 1 ≤ j) :
    One z ⊓ FreeZ.wordSpan ℂ (PL 1) (fun l => l.length = j) =
      Submodule.span ℂ {pw (FreeZ.var ℂ (PL 1) z) j} := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [One, ws_inf, ← basis_rep]
  refine le_antisymm (FreeZ.wordSpan_le fun w hw => ?_) ?_
  · obtain ⟨y, l⟩ := w
    have h1 : y = z := hw.1 y List.mem_cons_self
    have h2 : l = List.replicate k z :=
      List.eq_replicate_iff.2 ⟨Nat.succ_injective hw.2,
        fun u hu => hw.1 u (List.mem_cons_of_mem _ hu)⟩
    subst h1
    rw [h2]
    exact Submodule.mem_span_singleton_self _
  · rw [Submodule.span_singleton_le_iff_mem]
    refine FreeZ.basis_mem_wordSpan _ ⟨fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.1 hy with h | h
      · exact h
      · exact List.eq_of_mem_replicate h
    · change (List.replicate k z).length + 1 = k + 1
      rw [List.length_replicate]

theorem sum_hc (f : (Lab 1).F ℂ) : ∃ J, ∀ J' ≥ J, f = ∑ j ∈ Icc 1 J', hc j f := by
  have h : f ∈ Submodule.span ℂ (Set.range (FreeZ.basis ℂ (PL 1))) := by
    rw [Basis.span_eq]
    exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, rfl⟩ := hu
    refine ⟨w.2.length + 1, fun J hJ => ?_⟩
    rw [Finset.sum_eq_single (w.2.length + 1), hc_basis, ite_eq_left rfl]
    · intro j _ h
      rw [hc_basis, ite_eq_right (Ne.symm h)]
    · exact fun h => absurd (Finset.mem_Icc.2 ⟨by omega, hJ⟩) h
  | zero => exact ⟨0, fun J _ => by simp only [map_zero, Finset.sum_const_zero]⟩
  | add u v _ _ h1 h2 =>
    obtain ⟨J1, h1⟩ := h1
    obtain ⟨J2, h2⟩ := h2
    refine ⟨max J1 J2, fun J hJ => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [← h1 J ((le_max_left _ _).trans hJ), ← h2 J ((le_max_right _ _).trans hJ)]
  | smul c u _ h1 =>
    obtain ⟨J1, h1⟩ := h1
    refine ⟨J1, fun J hJ => ?_⟩
    simp only [map_smul]
    rw [← Finset.smul_sum, ← h1 J hJ]

theorem parSum_rep (z : (Lab 1).Var) (j : ℕ) :
    parSum (PL 1) (List.replicate j z) = (j : ZMod 2) * PL 1 z := by
  induction j with
  | zero => rw [Nat.cast_zero, zero_mul]; rfl
  | succ j ih =>
    rw [List.replicate_succ, parSum_cons, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

theorem pw_par (z : (Lab 1).Var) {j : ℕ} (hj : 1 ≤ j) :
    pw (FreeZ.var ℂ (PL 1) z) j ∈ (Lab 1).parity ℂ ((j : ZMod 2) * PL 1 z) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [← basis_rep, ← parSum_rep]
  exact FreeZ.basis_mem_wordSpan _ rfl

theorem pw_ne (z : (Lab 1).Var) {j : ℕ} (hj : 1 ≤ j) : pw (FreeZ.var ℂ (PL 1) z) j ≠ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [← basis_rep]
  exact (FreeZ.basis ℂ (PL 1)).ne_zero _

theorem par_unique {p q : ZMod 2} {f : (Lab 1).F ℂ} (h1 : f ∈ (Lab 1).parity ℂ p)
    (h2 : f ∈ (Lab 1).parity ℂ q) (h0 : f ≠ 0) : p = q := by
  by_contra h
  have h3 : f ∈ FreeZ.wordSpan ℂ (PL 1) (fun l => parSum (PL 1) l = p) ⊓
      FreeZ.wordSpan ℂ (PL 1) (fun l => parSum (PL 1) l = q) := ⟨h1, h2⟩
  rw [ws_inf] at h3
  refine h0 ((Submodule.mem_bot ℂ).1 ((FreeZ.wordSpan_le fun w hw => ?_ :
    FreeZ.wordSpan ℂ (PL 1) _ ≤ ⊥) h3))
  exact absurd (hw.1.symm.trans hw.2) h

/-- Proof of Theorem 46 (`thm:superimages`), (D): the homogeneous component of degree `j` of the
free Zinbiel superalgebra on one variable `z` is spanned by `[z^j]`; a non-zero polynomial `f` in
`z` is `∑_{j ≥ d} β_j [z^j]` with `β_d ≠ 0`, where `d` is the smallest degree of a non-zero
homogeneous component; if `z` is odd and `f` is `ℤ_2`-homogeneous, then `β_j = 0` unless
`j ≡ d (mod 2)`. -/
theorem one_poly (z : (Lab 1).Var) :
    (∀ j, 1 ≤ j → One z ⊓ FreeZ.wordSpan ℂ (PL 1) (fun l => l.length = j) =
      Submodule.span ℂ {pw (FreeZ.var ℂ (PL 1) z) j}) ∧
    ∀ f ∈ One z, f ≠ 0 → IsLeast {j | hc j f ≠ 0} (mind f) ∧ 1 ≤ mind f ∧
      ∃ (J : ℕ) (β : ℕ → ℂ), β (mind f) ≠ 0 ∧ mind f ≤ J ∧
        (∀ j, hc j f = if j ∈ Icc (mind f) J then β j • pw (FreeZ.var ℂ (PL 1) z) j else 0) ∧
        f = ∑ j ∈ Icc (mind f) J, β j • pw (FreeZ.var ℂ (PL 1) z) j ∧
        ∀ q, f ∈ (Lab 1).parity ℂ q → PL 1 z = 1 →
          ∀ j ∈ Icc (mind f) J, β j ≠ 0 → j ≡ mind f [MOD 2] := by
  refine ⟨fun j hj => one_comp z hj, fun f hf h0 => ?_⟩
  obtain ⟨J, hJ⟩ := sum_hc f
  have hbig : ∀ j, J < j → hc j f = 0 := fun j hj => by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h1 := hJ (i + 1) (by omega)
    rw [Finset.sum_Icc_succ_top (by omega), ← hJ i (by omega)] at h1
    exact left_eq_add.1 h1
  have hne : {j | hc j f ≠ 0}.Nonempty := by
    by_contra hc0
    refine h0 ?_
    rw [hJ J le_rfl]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_contra h4
    exact hc0 ⟨j, h4⟩
  have hd : hc (mind f) f ≠ 0 := Nat.sInf_mem hne
  have hl : ∀ j, j < mind f → hc j f = 0 := fun j hj => not_not.1 (Nat.notMem_of_lt_sInf hj)
  have hd1 : 1 ≤ mind f := by
    by_contra h4
    have h5 : mind f = 0 := by omega
    rw [h5] at hd
    exact hd (hc_zero f)
  have hdJ : mind f ≤ J := by
    by_contra h
    exact hd (hbig _ (not_le.1 h))
  have h4 : ∀ j, ∃ b : ℂ, 1 ≤ j → hc j f = b • pw (FreeZ.var ℂ (PL 1) z) j := fun j => by
    by_cases hj : 1 ≤ j
    · have h5 := hc_ws j hf
      change _ ∈ One z ⊓ _ at h5
      rw [one_comp z hj, Submodule.mem_span_singleton] at h5
      obtain ⟨b, hb⟩ := h5
      exact ⟨b, fun _ => hb.symm⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose β hβ using h4
  have hβd : β (mind f) ≠ 0 := fun h5 => hd (by rw [hβ _ hd1, h5, zero_smul])
  refine ⟨⟨hd, fun j hj => Nat.sInf_le hj⟩, hd1, J, β, hβd, hdJ, fun j => ?_, ?_,
    fun q hq hz j hj hj0 => ?_⟩
  · split_ifs with h
    · exact hβ j (hd1.trans (Finset.mem_Icc.1 h).1)
    · rw [Finset.mem_Icc, not_and_or] at h
      rcases h with h | h
      · exact hl j (not_le.1 h)
      · exact hbig j (not_le.1 h)
  · refine (hJ J le_rfl).trans ?_
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.Icc_subset_Icc_left hd1) (fun j hj => ?_)
      fun j hj => (hβ j (hd1.trans (Finset.mem_Icc.1 hj).1)).symm
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hj
    exact hl j (by omega)
  · have h5 : ∀ i, 1 ≤ i → β i ≠ 0 → (i : ZMod 2) = q := fun i hi h6 => by
      have h7 : hc i f ∈ (Lab 1).parity ℂ q := (hc_ws i hq).1
      rw [hβ i hi] at h7
      have h8 := par_unique (pw_par z hi) ((Submodule.smul_mem_iff _ h6).1 h7) (pw_ne z hi)
      rwa [hz, mul_one] at h8
    exact cast_iff.1 ((h5 j (hd1.trans (Finset.mem_Icc.1 hj).1) hj0).trans (h5 _ hd1 hβd).symm)

/-- Proof of Theorem 46 (`thm:superimages`), (C): the values of a polynomial `g` in even variables
on `NF^s_n` are the values of `g` on `NF_{⌊n/2⌋}`, with all orders doubled (`NF_0 = 0`). -/
theorem C_even (n : ℕ) : ∃ δ : NF ℂ (n / 2 : ℕ) →ₗ[ℂ] NFs ℂ n, Function.Injective δ ∧
    (∀ k, δ (e k) = e (2 * k)) ∧ (∀ u v, δ (u * v) = δ u * δ v) ∧
    (∀ v, v ≠ 0 → ordS (δ v) = 2 * Der.ord v) ∧
      ∀ g : (Cyc.Lab 1).F ℂ, img n (SDer.evF g) = δ '' Im.img (n / 2) g := by
  obtain ⟨h1, h2, h3⟩ := evP_spec n
  have hmem : ∀ u : NFs ℂ n, u ∈ NFs.parity ℂ n 0 ↔ ∃ a, evP n a = u := fun u => by
    rw [← h3]
    rfl
  let ν : (Cyc.Lab 1).Var → (Lab 1).Var := fun z => (((0 : ZMod 1), (0 : ZMod 2)), z.2)
  have hev : ∀ (a : (Lab 1).Var → NFs ℂ n) g, FreeZ.evalLin (PL 1) a (SDer.evF g) =
      FreeZ.evalLin (Cyc.PL 1) (fun z => a (ν z)) g := fun a g =>
    FreeZ.evalLin_evalLin_var ν a g
  have hg : ∀ (b : (Cyc.Lab 1).Var → NF ℂ (n / 2 : ℕ)) g,
      evP n (FreeZ.evalLin (Cyc.PL 1) b g) = FreeZ.evalLin (Cyc.PL 1) (fun z => evP n (b z)) g :=
    fun b g => FreeZ.map_evalLin (evP n : NF ℂ (n / 2 : ℕ) →ₗ[ℂ] NFs ℂ n) (map_mul (evP n)) b g
  refine ⟨(evP n : NF ℂ (n / 2 : ℕ) →ₗ[ℂ] NFs ℂ n), h1, h2, map_mul (evP n), fun v hv => ?_,
    fun g => ?_⟩
  · obtain ⟨h4, h5, h6⟩ := Im.mem_O_ord hv
    obtain ⟨r, hr, h7⟩ := Im.O_form h4 h5 h6
    have h8 := rE_OS (n := n) h4 (by omega) hr
    rw [rE_rd, ← h7] at h8
    exact h8.2.2
  · ext v
    constructor
    · rintro ⟨a, ha, rfl⟩
      choose b hb using fun z => (hmem (a (ν z))).1 (ha (ν z))
      have h4 : (fun z => a (ν z)) = fun z => evP n (b z) := funext fun z => (hb z).symm
      exact ⟨_, ⟨b, rfl⟩, by rw [hev, h4, ← hg]; rfl⟩
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      refine ⟨fun z => if PL 1 z = 0 then evP n (b ((0 : ZMod 1), z.2)) else 0, fun z => ?_, ?_⟩
      · by_cases hz : PL 1 z = 0
        · refine (congrArg (· ∈ NFs.parity ℂ n (PL 1 z)) (ite_eq_left hz)).mpr ?_
          exact (congrArg (_ ∈ NFs.parity ℂ n ·) hz).mpr ((hmem _).2 ⟨_, rfl⟩)
        · refine (congrArg (· ∈ NFs.parity ℂ n (PL 1 z)) (ite_eq_right hz)).mpr ?_
          exact Submodule.zero_mem _
      · rw [hev]
        refine Eq.trans ?_ (hg b g).symm
        refine congrArg (fun a => FreeZ.evalLin (Cyc.PL 1) a g) (funext fun z => ?_)
        have hz : z = ((0 : ZMod 1), z.2) :=
          Prod.ext (Subsingleton.elim (α := ZMod 1) _ _) rfl
        exact (ite_eq_left rfl).trans (congrArg (fun w => evP n (b w)) hz).symm

/-! ### Auxiliary statements: right-normed powers -/

theorem pw_succ {A : Type*} [NonUnitalNonAssocRing A] (b : A) (j : ℕ) :
    pw b (j + 2) = b * pw b (j + 1) := rfl

theorem pw_one {A : Type*} [NonUnitalNonAssocRing A] (b : A) : pw b 1 = b := rfl

theorem itg_power (g : ℂ⟦X⟧) (i : ℕ) :
    itg (g * (g * ((i.factorial : ℂ)⁻¹ • itg (g ^ 2) ^ i))) =
      ((i + 1).factorial : ℂ)⁻¹ • itg (g ^ 2) ^ (i + 1) := by
  refine itg_eq ?_ ?_
  · rw [Derivation.map_smul, PowerSeries.derivative_pow, Nat.add_sub_cancel, deriv_itg]
    have h2 : ((i + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero i)
    have h1 : ((i + 1).factorial : ℂ)⁻¹ * ((i + 1 : ℕ) : ℂ) = (i.factorial : ℂ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ h2,
        one_mul]
    have h3 : ((i + 1 : ℕ) : ℂ⟦X⟧) = PowerSeries.C ((i + 1 : ℕ) : ℂ) :=
      (map_natCast PowerSeries.C _).symm
    rw [h3, ← h1, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul]
    ring
  · rw [PowerSeries.smul_eq_C_mul, map_mul, map_pow, cc_itg, zero_pow (Nat.succ_ne_zero i),
      mul_zero]

theorem cc_smul_pow {g : ℂ⟦X⟧} (hg : constantCoeff g = 0) (c : ℂ) (i : ℕ) :
    constantCoeff (c • g ^ (i + 1)) = 0 := by
  rw [PowerSeries.smul_eq_C_mul, map_mul, map_pow, hg, zero_pow (Nat.succ_ne_zero i), mul_zero]

theorem pw_rO (n : ℕ) (g : ℂ⟦X⟧) (i : ℕ) :
    pw (rO n g) (2 * i + 1) = rO n (g * ((i.factorial : ℂ)⁻¹ • itg (g ^ 2) ^ i)) ∧
      pw (rO n g) (2 * i + 2) = rE n (((i + 1).factorial : ℂ)⁻¹ • itg (g ^ 2) ^ (i + 1)) := by
  induction i with
  | zero =>
    have h : pw (rO n g) (2 * 0 + 1) =
        rO n (g * (((0 : ℕ).factorial : ℂ)⁻¹ • itg (g ^ 2) ^ 0)) := by
      rw [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, mul_one]
      rfl
    exact ⟨h, by rw [pw_succ, h, odd_odd, itg_power]⟩
  | succ i ih =>
    have h : pw (rO n g) (2 * (i + 1) + 1) =
        rO n (g * (((i + 1).factorial : ℂ)⁻¹ • itg (g ^ 2) ^ (i + 1))) := by
      rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring, pw_succ, ih.2,
        odd_even n g (cc_smul_pow (cc_itg _) _ i)]
    exact ⟨h, by rw [pw_succ, h, odd_odd, itg_power]⟩

theorem pw_rE (n : ℕ) {g : ℂ⟦X⟧} (hg : constantCoeff g = 0) (i : ℕ) :
    pw (rE n g) (i + 1) = rE n (((i + 1).factorial : ℂ)⁻¹ • g ^ (i + 1)) := by
  induction i with
  | zero =>
    rw [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
    rfl
  | succ i ih =>
    rw [pw_succ, ih, even_even n g (cc_smul_pow hg _ i)]
    exact congrArg (rE n) (Im.C_model_power hg (j := i + 2) (by omega))

theorem cc_smul (c : ℂ) (p : ℂ⟦X⟧) : constantCoeff (c • p) = c * constantCoeff p := by
  rw [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C]

theorem pw_order {n k j : ℕ} (hj : 1 ≤ j) {b : NFs ℂ n} (hb : b ∈ OS n k) :
    (j * k ≤ n → pw b j ∈ OS n (j * k)) ∧ (n < j * k → pw b j = 0) := by
  have hk := (OS_range hb).1
  rcases two_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · obtain ⟨r, hr, rfl⟩ := OS_rE hb
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have ha : 1 ≤ a := by omega
    have hg : constantCoeff (X ^ a * r) = 0 := by
      rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul]
    have h1 : pw (rE n (X ^ a * r)) (i + 1) =
        rE n (X ^ (a * (i + 1)) * (((i + 1).factorial : ℂ)⁻¹ • r ^ (i + 1))) := by
      rw [pw_rE n hg, mul_pow, ← pow_mul, mul_smul_comm]
    have h2 : (i + 1) * (2 * a) = 2 * (a * (i + 1)) := by ring
    rw [h1, h2]
    refine ⟨fun h => rE_OS (Nat.mul_pos ha (Nat.succ_pos i)) h ?_,
      fun h => rE_dvd h (dvd_mul_right _ _)⟩
    rw [cc_smul, map_pow]
    exact mul_ne_zero (inv_ne_zero (fac_ne _)) (pow_ne_zero _ hr)
  · obtain ⟨r, hr, rfl⟩ := OS_rO hb
    obtain ⟨R, hR, hR0⟩ := itg_lead (2 * a) (r ^ 2)
    have hR1 : constantCoeff R ≠ 0 := by
      rw [hR0, map_pow]
      exact div_ne_zero (pow_ne_zero _ hr) (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
    have hG : itg ((X ^ a * r) ^ 2) = X ^ (2 * a + 1) * R := by
      rw [← hR, mul_pow, ← pow_mul, mul_comm a 2]
    rcases two_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h1 : pw (rO n (X ^ a * r)) (2 * (i + 1)) =
          rE n (X ^ ((2 * a + 1) * (i + 1)) * (((i + 1).factorial : ℂ)⁻¹ • R ^ (i + 1))) := by
        refine ((pw_rO n (X ^ a * r) i).2).trans ?_
        rw [hG, mul_pow, ← pow_mul, mul_smul_comm]
      have h2 : 2 * (i + 1) * (2 * a + 1) = 2 * ((2 * a + 1) * (i + 1)) := by ring
      rw [h1, h2]
      refine ⟨fun h => rE_OS (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos i)) h ?_,
        fun h => rE_dvd h (dvd_mul_right _ _)⟩
      rw [cc_smul, map_pow]
      exact mul_ne_zero (inv_ne_zero (fac_ne _)) (pow_ne_zero _ hR1)
    · have h1 : pw (rO n (X ^ a * r)) (2 * i + 1) =
          rO n (X ^ (a + (2 * a + 1) * i) * ((i.factorial : ℂ)⁻¹ • (r * R ^ i))) := by
        rw [(pw_rO n (X ^ a * r) i).1, hG, mul_pow, ← pow_mul, pow_add, mul_smul_comm,
          mul_smul_comm]
        congr 2
        ring
      have h2 : (2 * i + 1) * (2 * a + 1) = 2 * (a + (2 * a + 1) * i) + 1 := by ring
      rw [h1, h2]
      refine ⟨fun h => rO_OS h ?_, fun h => rO_dvd h (dvd_mul_right _ _)⟩
      rw [cc_smul, map_mul, map_pow]
      exact mul_ne_zero (inv_ne_zero (fac_ne _)) (mul_ne_zero hr (pow_ne_zero _ hR1))

theorem pw_zero' {A : Type*} [NonUnitalNonAssocRing A] {j : ℕ} (hj : 1 ≤ j) :
    pw (0 : A) j = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  cases i with
  | zero => rfl
  | succ i => rw [pw_succ, zero_mul]

theorem eval_pw {n : ℕ} (z : (Lab 1).Var) (a : (Lab 1).Var → NFs ℂ n) {j : ℕ} (hj : 1 ≤ j) :
    FreeZ.evalLin (PL 1) a (pw (FreeZ.var ℂ (PL 1) z) j) = pw (a z) j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [← basis_rep, FreeZ.evalLin_basis, List.map_replicate]
  rfl

theorem eval_one {n : ℕ} {z : (Lab 1).Var} {f : (Lab 1).F ℂ} (hf : f ∈ One z) (h0 : f ≠ 0)
    {a : (Lab 1).Var → NFs ℂ n} (ha : a z = 0) : FreeZ.evalLin (PL 1) a f = 0 := by
  obtain ⟨-, hd, J, β, -, -, -, h1, -⟩ := (one_poly z).2 f hf h0
  rw [h1, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj1 := hd.trans (Finset.mem_Icc.1 hj).1
  rw [map_smul, eval_pw z a hj1, ha, pw_zero' hj1, smul_zero]

/-- The order of the values of a polynomial in one variable. -/
theorem val_ord {n k : ℕ} {z : (Lab 1).Var} {f : (Lab 1).F ℂ} (hf : f ∈ One z) (h0 : f ≠ 0)
    (hp : PL 1 z = 0 ∨ ∃ q, f ∈ (Lab 1).parity ℂ q) {a : (Lab 1).Var → NFs ℂ n}
    (hz : (k : ZMod 2) = PL 1 z) (ha : a z ∈ OS n k) :
    (mind f * k ≤ n → FreeZ.evalLin (PL 1) a f ∈ OS n (mind f * k)) ∧
      (n < mind f * k → FreeZ.evalLin (PL 1) a f = 0) := by
  obtain ⟨-, hd, J, β, hβ, hdJ, -, h1, h2⟩ := (one_poly z).2 f hf h0
  have hk := (OS_range ha).1
  have hev : FreeZ.evalLin (PL 1) a f = ∑ j ∈ Icc (mind f) J, β j • pw (a z) j := by
    rw [congrArg (FreeZ.evalLin (PL 1) a) h1, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_smul, eval_pw z a (hd.trans (Finset.mem_Icc.1 hj).1)]
  rw [hev]
  have hle : ∀ j ∈ Icc (mind f) J, mind f * k ≤ j * k := fun j hj =>
    Nat.mul_le_mul_right k (Finset.mem_Icc.1 hj).1
  constructor
  · intro hn
    have hlow : ∀ j ∈ Icc (mind f) J, ∀ i, i < j * k → cf i (pw (a z) j) = 0 := fun j hj i hi => by
      have hj1 := hd.trans (Finset.mem_Icc.1 hj).1
      rcases Nat.lt_or_ge n (j * k) with h | h
      · rw [(pw_order hj1 ha).2 h, map_zero]
      · exact (OS_iff.1 ((pw_order hj1 ha).1 h)).2.1 i hi
    refine OS_iff.2 ⟨Submodule.sum_mem _ fun j hj => ?_, fun i hi => ?_, ?_⟩
    · by_cases hj0 : β j = 0
      · rw [hj0, zero_smul]
        exact Submodule.zero_mem _
      · have hj1 := hd.trans (Finset.mem_Icc.1 hj).1
        have h3 : ((mind f * k : ℕ) : ZMod 2) = ((j * k : ℕ) : ZMod 2) := by
          rw [Nat.cast_mul, Nat.cast_mul, hz]
          rcases Sup.zmod2 (PL 1 z) with h4 | h4
          · rw [h4, mul_zero, mul_zero]
          · obtain ⟨q, hq⟩ := hp.resolve_left (by rw [h4]; decide)
            rw [cast_iff.2 (h2 q hq h4 j hj hj0)]
        rw [h3]
        refine Submodule.smul_mem _ _ ?_
        rcases Nat.lt_or_ge n (j * k) with h | h
        · rw [(pw_order hj1 ha).2 h]
          exact Submodule.zero_mem _
        · exact ((pw_order hj1 ha).1 h).1
    · rw [map_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [map_smul, hlow j hj i (hi.trans_le (hle j hj)), smul_zero]
    · rw [map_sum, Finset.sum_eq_single (mind f)]
      · rw [map_smul]
        exact smul_ne_zero hβ (OS_iff.1 ((pw_order hd ha).1 hn)).2.2
      · intro j hj hjd
        have h3 : mind f < j := lt_of_le_of_ne (Finset.mem_Icc.1 hj).1 (Ne.symm hjd)
        rw [map_smul, hlow j hj _ (Nat.mul_lt_mul_of_pos_right h3 hk), smul_zero]
      · exact fun h => absurd (Finset.mem_Icc.2 ⟨le_rfl, hdJ⟩) h
  · intro hn
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [(pw_order (hd.trans (Finset.mem_Icc.1 hj).1) ha).2 (hn.trans_le (hle j hj)), smul_zero]

theorem one_img {n : ℕ} {z : (Lab 1).Var} {f : (Lab 1).F ℂ} (hf : f ∈ One z) (h0 : f ≠ 0)
    (hp : PL 1 z = 0 ∨ ∃ q, f ∈ (Lab 1).parity ℂ q) :
    img n f = {0} ∪ ⋃ N ∈ S n f, OS n N ∧
      S n f = {N | N ≤ n ∧ ∃ k : ℕ, 1 ≤ k ∧ (k : ZMod 2) = PL 1 z ∧ N = mind f * k} := by
  classical
  have hd := ((one_poly z).2 f hf h0).2.1
  have hv : ∀ v ∈ img n f, v = 0 ∨ ∃ k : ℕ,
      1 ≤ k ∧ (k : ZMod 2) = PL 1 z ∧ v ∈ OS n (mind f * k) := by
    rintro _ ⟨a, ha, rfl⟩
    by_cases h1 : a z = 0
    · exact Or.inl (eval_one hf h0 h1)
    · obtain ⟨h2, h3⟩ := mem_OS_ord (ha z) h1
      have h4 := val_ord hf h0 hp h3 h2
      rcases Nat.lt_or_ge n (mind f * ordS (a z)) with h5 | h5
      · exact Or.inl (h4.2 h5)
      · exact Or.inr ⟨_, (OS_range h2).1, h3, h4.1 h5⟩
  refine ⟨img_union fun v h => ?_, Set.Subset.antisymm ?_ ?_⟩
  · rcases hv v h with rfl | ⟨k, -, -, h1⟩
    · exact ⟨0, Submodule.zero_mem _⟩
    · exact ⟨_, h1.1⟩
  · rintro _ ⟨v, h, h1, rfl⟩
    obtain ⟨k, h2, h3, h4⟩ := (hv v h).resolve_left h1
    rw [h4.2.2]
    exact ⟨(OS_range h4).2, k, h2, h3, rfl⟩
  · rintro _ ⟨h1, k, h2, h3, rfl⟩
    have h4 := OS_e (n := n) h2 ((Nat.le_mul_of_pos_left k hd).trans h1)
    have h5 := (val_ord hf h0 hp (a := fun y => if y = z then e k else 0) h3
      (by rw [ite_eq_left rfl]; exact h4)).1 h1
    refine ⟨_, ⟨_, fun y => ?_, rfl⟩, h5.2.1, h5.2.2⟩
    by_cases hy : y = z
    · rw [ite_eq_left hy, hy, ← h3]
      exact h4.1
    · rw [ite_eq_right hy]
      exact Submodule.zero_mem _

/-- Theorem 46 (`thm:superimages`), (C): if `f ≠ 0` depends on one even variable and `d` is the
smallest degree of a non-zero homogeneous component of `f`, then
`f(NF^s_n) = {0} ∪ ⋃_{2d ∣ N} O^s_N`. -/
theorem thmC (n : ℕ) {z : (Lab 1).Var} (hz : PL 1 z = 0) {f : (Lab 1).F ℂ} (hf : f ∈ One z)
    (h0 : f ≠ 0) :
    img n f = {0} ∪ ⋃ N ∈ {N | 1 ≤ N ∧ N ≤ n ∧ 2 * mind f ∣ N}, OS n N ∧
      S n f = {N | 1 ≤ N ∧ N ≤ n ∧ 2 * mind f ∣ N} := by
  obtain ⟨h1, h2⟩ := one_img (n := n) hf h0 (Or.inl hz)
  have hd := ((one_poly z).2 f hf h0).2.1
  have h3 : S n f = {N | 1 ≤ N ∧ N ≤ n ∧ 2 * mind f ∣ N} := by
    rw [h2]
    ext N
    constructor
    · rintro ⟨h4, k, h5, h6, rfl⟩
      rw [hz, ZMod.natCast_eq_zero_iff_even] at h6
      obtain ⟨i, rfl⟩ := h6
      exact ⟨Nat.mul_pos hd h5, h4, i, by ring⟩
    · rintro ⟨h4, h5, i, rfl⟩
      refine ⟨h5, 2 * i, ?_, by rw [hz]; exact cast_even i, by ring⟩
      have := Nat.pos_of_mul_pos_left h4
      omega
  exact ⟨by rw [h1, h3], h3⟩

theorem cast_zero_iff {a : ℕ} : (a : ZMod 2) = 0 ↔ a % 2 = 0 := by
  rw [ZMod.natCast_eq_zero_iff_even, Nat.even_iff]

theorem cast_one_iff {a : ℕ} : (a : ZMod 2) = 1 ↔ a % 2 = 1 := by
  rw [ZMod.natCast_eq_one_iff_odd, Nat.odd_iff]

/-- Theorem 46 (`thm:superimages`), (C): `f(NF^s_n)` is a vector space iff `d = 1` or
`2d ≥ n - 1`. -/
theorem thmC_space (n : ℕ) {z : (Lab 1).Var} (hz : PL 1 z = 0) {f : (Lab 1).F ℂ} (hf : f ∈ One z)
    (h0 : f ≠ 0) : (∃ U : Submodule ℂ (NFs ℂ n), (U : Set (NFs ℂ n)) = img n f) ↔
      mind f = 1 ∨ n - 1 ≤ 2 * mind f := by
  obtain ⟨h1, h2⟩ := thmC n hz hf h0
  have hd := ((one_poly z).2 f hf h0).2.1
  have hS : S n f ⊆ {N | 1 ≤ N ∧ N ≤ n ∧ (N : ZMod 2) = 0} := by
    rw [h2]
    rintro N ⟨h3, h4, i, rfl⟩
    exact ⟨h3, h4, cast_zero_iff.2 (by rw [mul_assoc]; exact Nat.mul_mod_right 2 _)⟩
  rw [h1, ← h2, union_space hS, h2]
  set d := mind f
  constructor
  · intro h
    by_contra h3
    rw [not_or] at h3
    have h4 : 2 * d ∈ {N | 1 ≤ N ∧ N ≤ n ∧ 2 * d ∣ N} := ⟨by omega, by omega, dvd_rfl⟩
    rcases h with h | ⟨N₀, -, -, h⟩
    · rw [h] at h4
      exact h4
    · rw [h] at h4
      obtain ⟨j, h5, -⟩ := h4
      have h6 : 2 * d + 2 ∈ {N | ∃ j, N = N₀ + 2 * j ∧ N ≤ n} := ⟨j + 1, by omega, by omega⟩
      rw [← h] at h6
      have h7 := Nat.le_of_dvd (by norm_num) ((Nat.dvd_add_right dvd_rfl).1 h6.2.2)
      omega
  · intro h
    rcases Nat.lt_or_ge n (2 * d) with h3 | h3
    · left
      ext N
      refine ⟨fun h4 => ?_, fun h4 => absurd h4 (Set.notMem_empty N)⟩
      have := Nat.le_of_dvd h4.1 h4.2.2
      have := h4.2.1
      omega
    · right
      refine ⟨2 * d, by omega, h3, ?_⟩
      ext N
      constructor
      · rintro ⟨h4, h5, i, rfl⟩
        have h6 : 1 ≤ i := Nat.pos_of_mul_pos_left h4
        obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        exact ⟨d * i, by ring, h5⟩
      · rintro ⟨j, rfl, h4⟩
        refine ⟨by omega, h4, ?_⟩
        rcases h with h | h
        · rw [h]
          exact ⟨1 + j, by ring⟩
        · rcases Nat.eq_zero_or_pos j with rfl | h5
          · exact dvd_rfl
          · omega

/-- Proof of Theorem 46 (`thm:superimages`), (C): `d ≥ ⌊n/2⌋` iff `2d ≥ n - 1`. -/
theorem C_arith (n d : ℕ) : n / 2 ≤ d ↔ n - 1 ≤ 2 * d := by
  omega

/-- Proof of Theorem 46 (`thm:superimages`), (D): for `b = θ g` and `G = ∫_0^u g²`,
`[b^{2i}] = G^i/i!` (`i ≥ 1`), `[b^{2i+1}] = θ g G^i/i!`, since `∫_0^u g² G^i/i! =
G^{i+1}/(i+1)!`. -/
theorem D_model (n : ℕ) (g : ℂ⟦X⟧) :
    (∀ i, itg (g * (g * ((i.factorial : ℂ)⁻¹ • itg (g ^ 2) ^ i))) =
      ((i + 1).factorial : ℂ)⁻¹ • itg (g ^ 2) ^ (i + 1)) ∧
    (∀ i, 1 ≤ i → pw (rO n g) (2 * i) = rE n ((i.factorial : ℂ)⁻¹ • itg (g ^ 2) ^ i)) ∧
      ∀ i, pw (rO n g) (2 * i + 1) = rO n (g * ((i.factorial : ℂ)⁻¹ • itg (g ^ 2) ^ i)) := by
  refine ⟨itg_power g, fun i hi => ?_, fun i => (pw_rO n g i).1⟩
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  exact (pw_rO n g i).2

/-- Proof of Theorem 46 (`thm:superimages`), (C), (D): for a homogeneous `b` of order `k`,
`ord([b^j]) = j ord(b)` if `j ord(b) ≤ n`, and `[b^j] = 0` otherwise. -/
theorem pw_ord {n k j : ℕ} (hj : 1 ≤ j) {b : NFs ℂ n} (hb : b ∈ OS n k) :
    (j * k ≤ n → pw b j ∈ OS n (j * k)) ∧ (n < j * k → pw b j = 0) := by
  exact pw_order hj hb

/-- Theorem 46 (`thm:superimages`), (D): if the `ℤ_2`-homogeneous polynomial `f ≠ 0` depends on one
odd variable and `d` is the smallest degree of a non-zero homogeneous component of `f`, then
`f(NF^s_n) = {0} ∪ ⋃ {O^s_N : N = d k ≤ n, k odd}`. -/
theorem thmD (n : ℕ) {z : (Lab 1).Var} (hz : PL 1 z = 1) {q : ZMod 2} {f : (Lab 1).F ℂ}
    (hf : f ∈ One z) (hq : f ∈ (Lab 1).parity ℂ q) (h0 : f ≠ 0) :
    img n f = {0} ∪ ⋃ N ∈ {N | N ≤ n ∧ ∃ k, Odd k ∧ N = mind f * k}, OS n N ∧
      S n f = {N | N ≤ n ∧ ∃ k, Odd k ∧ N = mind f * k} := by
  obtain ⟨h1, h2⟩ := one_img (n := n) hf h0 (Or.inr ⟨q, hq⟩)
  have h3 : S n f = {N | N ≤ n ∧ ∃ k, Odd k ∧ N = mind f * k} := by
    rw [h2]
    ext N
    constructor
    · rintro ⟨h4, k, -, h6, rfl⟩
      rw [hz, ZMod.natCast_eq_one_iff_odd] at h6
      exact ⟨h4, k, h6, rfl⟩
    · rintro ⟨h4, k, h5, rfl⟩
      exact ⟨h4, k, h5.pos, by rw [hz]; exact ZMod.natCast_eq_one_iff_odd.2 h5, rfl⟩
  exact ⟨by rw [h1, h3], h3⟩

/-- Theorem 46 (`thm:superimages`), (D): `f(NF^s_n)` is a vector space iff `d = 1` or
`d ≥ n - 1`. -/
theorem thmD_space (n : ℕ) {z : (Lab 1).Var} (hz : PL 1 z = 1) {q : ZMod 2} {f : (Lab 1).F ℂ}
    (hf : f ∈ One z) (hq : f ∈ (Lab 1).parity ℂ q) (h0 : f ≠ 0) :
    (∃ U : Submodule ℂ (NFs ℂ n), (U : Set (NFs ℂ n)) = img n f) ↔
      mind f = 1 ∨ n - 1 ≤ mind f := by
  obtain ⟨h1, h2⟩ := thmD n hz hf hq h0
  have hd := ((one_poly z).2 f hf h0).2.1
  rw [thmA_space n hq, h2]
  set d := mind f
  constructor
  · intro h
    by_contra h3
    rw [not_or] at h3
    have h4 : d ∈ {N | N ≤ n ∧ ∃ k, Odd k ∧ N = d * k} := ⟨by omega, 1, odd_one, (mul_one d).symm⟩
    rcases h with h | ⟨N₀, -, -, h⟩
    · rw [h] at h4
      exact h4
    · rw [h] at h4
      obtain ⟨j, h5, -⟩ := h4
      have h6 : d + 2 ∈ {N | ∃ j, N = N₀ + 2 * j ∧ N ≤ n} := ⟨j + 1, by omega, by omega⟩
      rw [← h] at h6
      obtain ⟨-, k, ⟨i, rfl⟩, h7⟩ := h6
      have h8 : d * (2 * i + 1) = 2 * (d * i) + d := by ring
      have h9 : d * i = 1 := by omega
      exact h3.1 (Nat.dvd_one.1 ⟨i, h9.symm⟩)
  · intro h
    rcases Nat.lt_or_ge n d with h3 | h3
    · left
      ext N
      refine ⟨?_, fun h4 => absurd h4 (Set.notMem_empty N)⟩
      rintro ⟨h4, k, h5, rfl⟩
      have := Nat.le_mul_of_pos_right d h5.pos
      omega
    · right
      refine ⟨d, hd, h3, ?_⟩
      ext N
      constructor
      · rintro ⟨h5, k, ⟨i, rfl⟩, rfl⟩
        exact ⟨d * i, by ring, h5⟩
      · rintro ⟨j, rfl, h4⟩
        refine ⟨h4, ?_⟩
        rcases h with h | h
        · exact ⟨2 * j + 1, ⟨j, rfl⟩, by rw [h]; ring⟩
        · exact ⟨1, odd_one, by omega⟩

/-- Proof of Theorem 46 (`thm:superimages`), (D): for `0 ≠ b` odd, `ord(f(b)) = d ord(b)` if
`d ord(b) ≤ n`, and `f(b) = 0` otherwise. -/
theorem D_value (n : ℕ) {z : (Lab 1).Var} (hz : PL 1 z = 1) {q : ZMod 2} {f : (Lab 1).F ℂ}
    (hf : f ∈ One z) (hq : f ∈ (Lab 1).parity ℂ q) (h0 : f ≠ 0) {a : (Lab 1).Var → NFs ℂ n}
    (ha : a z ∈ NFs.parity ℂ n 1) (ha0 : a z ≠ 0) :
    (mind f * ordS (a z) ≤ n → FreeZ.evalLin (PL 1) a f ≠ 0 ∧
      ordS (FreeZ.evalLin (PL 1) a f) = mind f * ordS (a z)) ∧
      (n < mind f * ordS (a z) → FreeZ.evalLin (PL 1) a f = 0) := by
  obtain ⟨h1, h2⟩ := mem_OS_ord ha ha0
  have h3 := val_ord hf h0 (Or.inr ⟨q, hq⟩) (h2.trans hz.symm) h1
  exact ⟨fun h => ⟨(h3.1 h).2.1, (h3.1 h).2.2⟩, h3.2⟩

/-! ### Example 47 -/

theorem e_mul {n : ℕ} : (e 2 : NFs ℂ n) = e 1 * e 1 := by
  rw [NFs.e_mul_e ℂ _ le_rfl le_rfl, show cNFs 1 1 = 1 by decide, Nat.cast_one, one_smul]

/-- The substitution of `u` for the variables of the parity `p`. -/
noncomputable def cs1 {n : ℕ} (p : ZMod 2) (u : NFs ℂ n) : (Lab 1).Var → NFs ℂ n := fun z =>
  if PL 1 z = p then u else 0

theorem cs1_mem {n : ℕ} {p : ZMod 2} {u : NFs ℂ n} (hu : u ∈ NFs.parity ℂ n p)
    (z : (Lab 1).Var) : cs1 p u z ∈ NFs.parity ℂ n (PL 1 z) := by
  rw [cs1]
  by_cases h : PL 1 z = p
  · rw [ite_eq_left h, h]
    exact hu
  · rw [ite_eq_right h]
    exact Submodule.zero_mem _

theorem eval_xx {n : ℕ} {p : ZMod 2} {u : NFs ℂ n} (hu : u ∈ NFs.parity ℂ n p) (i j : ℕ) :
    FreeZ.evalLin (PL 1) (cs1 p u) (xv ℂ (0 : ZMod 1) p i * xv ℂ (0 : ZMod 1) p j) = u * u := by
  refine (FreeZ.evalLin_mul (NFs.isZinbielSuperalgebra ℂ (n : ℕ∞)) (cs1_mem hu) _ _).trans ?_
  rw [xv, xv]
  have h : ∀ i, FreeZ.evalLin (PL 1) (cs1 p u) (FreeZ.var ℂ (PL 1) (((0 : ZMod 1), p), i)) = u :=
    fun i => (FreeZ.evalLin_basis _ _ _).trans (ite_eq_left rfl)
  exact congrArg₂ (· * ·) (h i) (h j)

theorem e_par {n k : ℕ} {p : ZMod 2} (h : (k : ZMod 2) = p) : (e k : NFs ℂ n) ∈ NFs.parity ℂ n p :=
  Submodule.subset_span ⟨k, h, rfl⟩

/-- Example 47: for `n ≥ 4` the image of `y_1 y_2` on `NF^s_n` is `V_2 = ⟨e_2, e_4, e_6, …⟩`. -/
theorem ex_mult {n : ℕ} (hn : 4 ≤ n) : img n (xv ℂ (0 : ZMod 1) 1 1 * xv ℂ (0 : ZMod 1) 1 2) =
    V n 2 := by
  obtain ⟨x, h1, h2, -⟩ := SDer.pair (y := (((0 : ZMod 1), (1 : ZMod 2)), 1))
    (z := (((0 : ZMod 1), (1 : ZMod 2)), 2)) (fun h => absurd (congrArg Prod.snd h) (by decide))
  have h3 : SDer.lw (((0 : ZMod 1), (1 : ZMod 2)), 1) = 1 := SDer.lw_odd rfl
  have h4 : SDer.lw (((0 : ZMod 1), (1 : ZMod 2)), 2) = 1 := SDer.lw_odd rfl
  have h5 : xv ℂ (0 : ZMod 1) 1 1 * xv ℂ (0 : ZMod 1) 1 2 = mono x 1 := h2.symm
  have h6 := eval_xx (n := n) (e_par (k := 1) (p := 1) Nat.cast_one) 1 2
  rw [← e_mul] at h6
  have h7 := cs1_mem (n := n) (e_par (k := 1) (p := 1) Nat.cast_one)
  have h8 : cf 2 (e 2 : NFs ℂ n) = 1 := by rw [cf_e, ite_eq_left (by omega)]
  rw [h5] at h6 ⊢
  have h9 : mono x 1 ∉ T n 1 := fun h => by
    rw [(SDer.mem_T n _).1 h _ h7] at h6
    rw [← h6, map_zero] at h8
    exact zero_ne_one h8
  have hP := SDer.mono_mem x 1
  have h10 := (thmB_image x hP h9).1
  have h11 : (e 2 : NFs ℂ n) ∈ V n (Nf x (mono x 1)) := by
    rw [← SetLike.mem_coe, ← h10]
    exact ⟨_, h7, h6⟩
  have h12 := (thmB x hP h9).2.1
  rw [h1, h3, h4] at h12
  have h13 : Nf x (mono x 1) = 2 := by
    refine le_antisymm ?_ h12
    by_contra h
    rw [(V_iff.1 h11).2 2 (not_le.1 h)] at h8
    exact zero_ne_one h8
  rw [h10, h13]

theorem xx_one (p : ZMod 2) : xv ℂ (0 : ZMod 1) p 0 * xv ℂ (0 : ZMod 1) p 0 ∈
      One (((0 : ZMod 1), p), 0) ∧ xv ℂ (0 : ZMod 1) p 0 * xv ℂ (0 : ZMod 1) p 0 ≠ 0 ∧
    xv ℂ (0 : ZMod 1) p 0 * xv ℂ (0 : ZMod 1) p 0 ∈ (Lab 1).parity ℂ 0 ∧
      mind (xv ℂ (0 : ZMod 1) p 0 * xv ℂ (0 : ZMod 1) p 0) = 2 := by
  set z : (Lab 1).Var := (((0 : ZMod 1), p), 0)
  have h : xv ℂ (0 : ZMod 1) p 0 * xv ℂ (0 : ZMod 1) p 0 =
      FreeZ.basis ℂ (PL 1) (z, List.replicate 1 z) := (basis_rep z 1).symm
  have h1 : FreeZ.basis ℂ (PL 1) (z, List.replicate 1 z) ≠ 0 := (FreeZ.basis ℂ (PL 1)).ne_zero _
  rw [h]
  refine ⟨FreeZ.basis_mem_wordSpan _ fun y hy => ?_, h1, FreeZ.basis_mem_wordSpan _ ?_, ?_⟩
  · exact List.eq_of_mem_replicate (n := 2) hy
  · refine (parSum_rep z 2).trans ?_
    rw [show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
  · have h2 : {j | hc j (FreeZ.basis ℂ (PL 1) (z, List.replicate 1 z)) ≠ 0} = {2} := by
      ext j
      rw [Set.mem_ofPred_eq, hc_basis, Set.mem_singleton_iff]
      by_cases hj : j = 2
      · subst hj
        exact ⟨fun _ => rfl, fun _ => h1⟩
      · rw [ite_eq_right (show ¬ (z, List.replicate 1 z).2.length + 1 = j from
          fun h' => hj h'.symm)]
        exact ⟨fun h' => absurd rfl h', fun h' => absurd h' hj⟩
    rw [mind, h2, csInf_singleton]

theorem ordS_e {n k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ n) : ordS (e k : NFs ℂ n) = k := (OS_e h1 h2).2.2

/-- Example 47: for `n ≥ 4` the image of `y·y`, `y` odd, consists of `0` and the even elements of
the orders `2, 6, 10, …`; it contains `e_2 = e_1 e_1`, but not `e_4`, and it is not a vector
space. -/
theorem ex_odd {n : ℕ} (hn : 4 ≤ n) :
    img n (xv ℂ (0 : ZMod 1) 1 0 * xv ℂ (0 : ZMod 1) 1 0) =
      {v | v = 0 ∨ v ∈ NFs.parity ℂ n 0 ∧ ∃ j, ordS v = 2 + 4 * j} ∧
    (e 2 : NFs ℂ n) = e 1 * e 1 ∧
    (e 2 : NFs ℂ n) ∈ img n (xv ℂ (0 : ZMod 1) 1 0 * xv ℂ (0 : ZMod 1) 1 0) ∧
    (e 4 : NFs ℂ n) ∉ img n (xv ℂ (0 : ZMod 1) 1 0 * xv ℂ (0 : ZMod 1) 1 0) ∧
    ¬ ∃ U : Submodule ℂ (NFs ℂ n),
      (U : Set (NFs ℂ n)) = img n (xv ℂ (0 : ZMod 1) 1 0 * xv ℂ (0 : ZMod 1) 1 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := xx_one 1
  have hS := thmD_space n (z := (((0 : ZMod 1), (1 : ZMod 2)), 0)) rfl h1 h3 h2
  have hI := (thmD n (z := (((0 : ZMod 1), (1 : ZMod 2)), 0)) rfl h1 h3 h2).1
  rw [h4] at hS hI
  have hI' : img n (xv ℂ (0 : ZMod 1) 1 0 * xv ℂ (0 : ZMod 1) 1 0) =
      {v | v = 0 ∨ v ∈ NFs.parity ℂ n 0 ∧ ∃ j, ordS v = 2 + 4 * j} := by
    rw [hI]
    ext v
    rw [mem_union, Set.mem_ofPred_eq]
    refine or_congr_right' fun h0 => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨h5, k, ⟨j, rfl⟩, rfl⟩, h6⟩
      refine ⟨?_, j, by rw [h6.2.2]; ring⟩
      rw [← cast_even (2 * j + 1)]
      exact h6.1
    · rintro ⟨h5, j, h6⟩
      obtain ⟨h7, -⟩ := mem_OS_ord h5 h0
      exact ⟨ordS v, ⟨(OS_range h7).2, 2 * j + 1, ⟨j, rfl⟩, by omega⟩, h7⟩
  refine ⟨hI', e_mul, ⟨_, cs1_mem (e_par (k := 1) (p := 1) Nat.cast_one), ?_⟩, fun h => ?_,
    fun h => ?_⟩
  · rw [eval_xx (e_par (k := 1) (p := 1) Nat.cast_one), ← e_mul]
  · rw [hI'] at h
    have h5 := OS_e (n := n) (N := 4) (by norm_num) hn
    obtain ⟨-, j, h6⟩ := h.resolve_left h5.2.1
    rw [h5.2.2] at h6
    omega
  · have := hS.1 h
    omega

/-- Example 47: for `n ≥ 6` the image of `x·x`, `x` even, contains `e_4` but not `e_6`, and it is
not a vector space. -/
theorem ex_even {n : ℕ} (hn : 6 ≤ n) :
    (e 4 : NFs ℂ n) ∈ img n (xv ℂ (0 : ZMod 1) 0 0 * xv ℂ (0 : ZMod 1) 0 0) ∧
    (e 6 : NFs ℂ n) ∉ img n (xv ℂ (0 : ZMod 1) 0 0 * xv ℂ (0 : ZMod 1) 0 0) ∧
    ¬ ∃ U : Submodule ℂ (NFs ℂ n),
      (U : Set (NFs ℂ n)) = img n (xv ℂ (0 : ZMod 1) 0 0 * xv ℂ (0 : ZMod 1) 0 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := xx_one 0
  have hS := thmC_space n (z := (((0 : ZMod 1), (0 : ZMod 2)), 0)) rfl h1 h2
  have hI := (thmC n (z := (((0 : ZMod 1), (0 : ZMod 2)), 0)) rfl h1 h2).1
  rw [h4] at hS hI
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [hI, mem_union]
    exact Or.inr ⟨4, ⟨by norm_num, by omega, dvd_rfl⟩, OS_e (by norm_num) (by omega)⟩
  · rw [hI, mem_union] at h
    have h5 := OS_e (n := n) (N := 6) (by norm_num) hn
    obtain ⟨N, h6, h7⟩ := h.resolve_left h5.2.1
    have h8 := h6.2.2
    rw [← h7.2.2, h5.2.2] at h8
    omega
  · have := hS.1 h
    omega

end SIm

end ZinbielGradedIdentities
