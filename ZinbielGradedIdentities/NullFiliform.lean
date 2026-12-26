/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.Basic

/-!
# The algebras `NF_n` and the superalgebras `NF^s_n`, `1 ≤ n ≤ ∞` (Section 1.1)

`Chain K c n` is the space with the basis `e_k`, `1 ≤ k ≤ n`, and the product
`e_i e_j = c(i, j) e_{i+j}`, where `e_k = 0` for `k > n`; here `n : ℕ∞`. The two cases of
Definition 1 (def:nf) are `NF K n` and `NFs K n`. The value `n = 0` is allowed by the type, the
results of the paper are stated for `1 ≤ n`.
-/

open Module
open ZinbielGradings (IsGrading IsGradedSubspace IsZinbiel koszulSign IsSuperalgebra
  IsZinbielSuperalgebra trivialParity leftPow IsNullFiliform cNF cNFs lpow Grading SuperIsomorphic)

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

/-! ### The numbers `c(i, j)` -/

/-- Section 1.1: `c(2k+1, 2l) = binom(k+l, k)`. -/
theorem c_odd_even (k l : ℕ) (hl : 1 ≤ l) : cNFs (2 * k + 1) (2 * l) = (k + l).choose k :=
  ZinbielGradings.cNFs_odd_even k l hl

/-- Section 1.1: `c(2k, 2l) = binom(k+l-1, l)`. -/
theorem c_even_even (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    cNFs (2 * k) (2 * l) = (k + l - 1).choose l :=
  ZinbielGradings.cNFs_even_even k l hk hl

/-- Section 1.1: `c(2k+1, 2l+1) = binom(k+l, l)`. -/
theorem c_odd_odd (k l : ℕ) : cNFs (2 * k + 1) (2 * l + 1) = (k + l).choose l :=
  ZinbielGradings.cNFs_odd_odd k l

/-- Section 1.1: `c(2k, 2l+1) = 0`. -/
theorem c_even_odd (k l : ℕ) (hk : 1 ≤ k) : cNFs (2 * k) (2 * l + 1) = 0 :=
  ZinbielGradings.cNFs_even_odd k l hk

/-- Section 1.1: for `i, j ≥ 1`, `c(i, j) > 0` unless `i` is even and `j` is odd (and then
`c(i, j) = 0`). -/
theorem c_pos_iff {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : 0 < cNFs i j ↔ ¬ (Even i ∧ Odd j) := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩ <;> rcases Nat.even_or_odd' j with ⟨l, rfl | rfl⟩
  · rw [c_even_even k l (by omega) (by omega)]
    simp only [even_two_mul, true_and, Nat.not_odd_iff_even, iff_true]
    exact Nat.choose_pos (by omega)
  · rw [c_even_odd k l (by omega)]
    simp
  · rw [c_odd_even k l (by omega)]
    simp only [Nat.not_even_bit1, false_and, not_false_eq_true, iff_true]
    exact Nat.choose_pos (by omega)
  · rw [c_odd_odd]
    simp only [Nat.not_even_bit1, false_and, not_false_eq_true, iff_true]
    exact Nat.choose_pos (by omega)

/-! ### The space `Chain K c n` -/

/-- The indices `1 ≤ k ≤ n`, where `n` may be `∞`. -/
abbrev Idx (n : ℕ∞) : Type := {k : ℕ // 1 ≤ k ∧ (k : ℕ∞) ≤ n}

/-- The space with the basis `e_k`, `1 ≤ k ≤ n`, and the product `e_i e_j = c(i, j) e_{i+j}`. -/
def Chain (K : Type*) [Field K] (_c : ℕ → ℕ → ℕ) (n : ℕ∞) : Type _ := Idx n →₀ K

namespace Chain

variable {K : Type*} [Field K] {c : ℕ → ℕ → ℕ} {n : ℕ∞}

noncomputable instance : AddCommGroup (Chain K c n) := inferInstanceAs (AddCommGroup (Idx n →₀ K))
noncomputable instance : Module K (Chain K c n) := inferInstanceAs (Module K (Idx n →₀ K))

/-- The basis `e_1, e_2, …` of `Chain K c n`, indexed by `1 ≤ k ≤ n`. -/
noncomputable def basis (K : Type*) [Field K] (c : ℕ → ℕ → ℕ) (n : ℕ∞) :
    Basis (Idx n) K (Chain K c n) := ⟨LinearEquiv.refl K (Idx n →₀ K)⟩

open Classical in
/-- `e_k`, with `e_k = 0` for `k > n` (and for `k = 0`). -/
noncomputable def e (k : ℕ) : Chain K c n :=
  if h : 1 ≤ k ∧ (k : ℕ∞) ≤ n then basis K c n ⟨k, h⟩ else 0

/-- The product as a bilinear map. -/
noncomputable def mulLin (K : Type*) [Field K] (c : ℕ → ℕ → ℕ) (n : ℕ∞) :
    Chain K c n →ₗ[K] Chain K c n →ₗ[K] Chain K c n :=
  (basis K c n).constr K fun i : Idx n =>
    (basis K c n).constr K fun j : Idx n => (c i j : K) • (e (i + j) : Chain K c n)

noncomputable instance : NonUnitalNonAssocRing (Chain K c n) where
  __ := (inferInstance : AddCommGroup (Chain K c n))
  mul x y := mulLin K c n x y
  left_distrib x y z := map_add (mulLin K c n x) y z
  right_distrib x y z := LinearMap.map_add₂ (mulLin K c n) x y z
  zero_mul x := LinearMap.map_zero₂ (mulLin K c n) x
  mul_zero x := map_zero (mulLin K c n x)

instance : IsScalarTower K (Chain K c n) (Chain K c n) :=
  ⟨fun a x y => LinearMap.map_smul₂ (mulLin K c n) a x y⟩
instance : SMulCommClass K (Chain K c n) (Chain K c n) :=
  ⟨fun a x y => (map_smul (mulLin K c n x) a y).symm⟩

theorem mul_def (x y : Chain K c n) : x * y = mulLin K c n x y := rfl

theorem e_eq_basis (k : Idx n) : (e (k : ℕ) : Chain K c n) = basis K c n k := by
  rw [e, dite_eq_left k.2]

theorem e_eq_zero {k : ℕ} (h : k = 0 ∨ n < k) : (e k : Chain K c n) = 0 := by
  rw [e, dite_eq_right]
  rintro ⟨h1, h2⟩
  rcases h with rfl | h
  · omega
  · exact absurd h2 (not_le.2 h)

theorem e_ne_zero {k : ℕ} (hk : 1 ≤ k) (hkn : (k : ℕ∞) ≤ n) : (e k : Chain K c n) ≠ 0 := by
  rw [e_eq_basis (⟨k, hk, hkn⟩ : Idx n)]
  exact (basis K c n).ne_zero _

/-- The coefficients of `e_k`: `(e_k)_l = δ_{kl}`. -/
theorem basis_repr_e (k : Idx n) :
    (basis K c n).repr (e (k : ℕ)) = Finsupp.single k 1 := by
  rw [e_eq_basis, Basis.repr_self]

/-- Definition 1 (def:nf): `e_i e_j = c(i, j) e_{i+j}` for all `i, j ≥ 1`, where `e_k = 0` for
`k > n`. -/
theorem e_mul_e {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (e i : Chain K c n) * e j = (c i j : K) • e (i + j) := by
  by_cases h : (i : ℕ∞) ≤ n ∧ (j : ℕ∞) ≤ n
  · rw [mul_def, e_eq_basis (⟨i, hi, h.1⟩ : Idx n), e_eq_basis (⟨j, hj, h.2⟩ : Idx n), mulLin,
      Basis.constr_basis, Basis.constr_basis]
  · have hij : n < ((i + j : ℕ) : ℕ∞) := by
      rw [not_and_or, not_le, not_le] at h
      rcases h with h | h
      · exact h.trans_le (by exact_mod_cast Nat.le_add_right i j)
      · exact h.trans_le (by exact_mod_cast Nat.le_add_left j i)
    rw [e_eq_zero (Or.inr hij), smul_zero]
    rw [not_and_or, not_le, not_le] at h
    rcases h with h | h
    · rw [e_eq_zero (Or.inr h), zero_mul]
    · rw [e_eq_zero (Or.inr h), mul_zero]

theorem span_e_eq_top : Submodule.span K {x | ∃ k : ℕ, 1 ≤ k ∧ x = (e k : Chain K c n)} = ⊤ := by
  rw [eq_top_iff, ← (basis K c n).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨k, k.2.1, (e_eq_basis k).symm⟩

/-! ### Degrees -/

/-- The components of `Γ(d)` and `Γ^s(d)`: `deg e_k = k̄ ∈ ℤ_d`, where `ZMod 0 = ℤ`.
The definition makes sense for every `d` and every `n ≤ ∞`. -/
noncomputable def comp (K : Type*) [Field K] (c : ℕ → ℕ → ℕ) (n : ℕ∞) (d : ℕ) (g : ZMod d) :
    Submodule K (Chain K c n) := Submodule.span K {x | ∃ k : ℕ, (k : ZMod d) = g ∧ x = e k}

/-- The parity `|e_k| ≡ k (mod 2)` of `NF^s_n`. -/
noncomputable def superParity (K : Type*) [Field K] (c : ℕ → ℕ → ℕ) (n : ℕ∞) (p : ZMod 2) :
    Submodule K (Chain K c n) := Submodule.span K {x | ∃ k : ℕ, (k : ZMod 2) = p ∧ x = e k}

theorem e_mem_comp (d k : ℕ) : (e k : Chain K c n) ∈ comp K c n d (k : ZMod d) :=
  Submodule.subset_span ⟨k, rfl, rfl⟩

theorem e_mem_superParity (k : ℕ) : (e k : Chain K c n) ∈ superParity K c n (k : ZMod 2) :=
  Submodule.subset_span ⟨k, rfl, rfl⟩

theorem comp_eq_span_basis (d : ℕ) (g : ZMod d) : comp K c n d g =
    Submodule.span K (basis K c n '' {k : Idx n | ((k : ℕ) : ZMod d) = g}) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨k, hk, rfl⟩
    by_cases h : 1 ≤ k ∧ (k : ℕ∞) ≤ n
    · rw [e_eq_basis (⟨k, h⟩ : Idx n)]
      exact Submodule.subset_span ⟨_, hk, rfl⟩
    · rw [e, dite_eq_right h]
      exact Submodule.zero_mem _
  · rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, hk, (e_eq_basis k).symm⟩

theorem basis_mul_basis_mem (d : ℕ) (i j : Idx n) :
    basis K c n i * basis K c n j ∈ Submodule.span K
      (basis K c n '' {k : Idx n | ((k : ℕ) : ZMod d) =
        ((i : ℕ) : ZMod d) + ((j : ℕ) : ZMod d)}) := by
  rw [← comp_eq_span_basis, ← e_eq_basis, ← e_eq_basis, e_mul_e i.2.1 j.2.1, ← Nat.cast_add]
  exact Submodule.smul_mem _ _ (e_mem_comp d _)

theorem isGrading_comp (d : ℕ) : IsGrading (comp K c n d) := by
  rw [show comp K c n d = fun g => Submodule.span K
    (basis K c n '' {k : Idx n | ((k : ℕ) : ZMod d) = g}) from funext (comp_eq_span_basis d)]
  exact (Grading.ofBasis (P := trivialParity K (Chain K c n)) (basis K c n) (fun _ => 0)
    (fun _ => by simp [trivialParity]) _ (basis_mul_basis_mem d)).isGrading

theorem isSuperalgebra_superParity : IsSuperalgebra (superParity K c n) := isGrading_comp 2

/-! ### The ideals `⟨e_N, e_{N+1}, …⟩` -/

/-- The subspace `⟨e_N, e_{N+1}, …⟩` (all `e_k` with `N ≤ k ≤ n`). -/
noncomputable def tail (K : Type*) [Field K] (c : ℕ → ℕ → ℕ) (n : ℕ∞) (N : ℕ) :
    Submodule K (Chain K c n) := Submodule.span K {x | ∃ k, N ≤ k ∧ x = e k}

theorem e_mem_tail {N k : ℕ} (h : N ≤ k) : (e k : Chain K c n) ∈ tail K c n N :=
  Submodule.subset_span ⟨k, h, rfl⟩

theorem tail_one : tail K c n 1 = ⊤ := span_e_eq_top

theorem tail_eq_bot {N : ℕ} (h : n < N) : tail K c n N = ⊥ := by
  rw [tail, Submodule.span_eq_bot]
  rintro _ ⟨k, hk, rfl⟩
  exact e_eq_zero (Or.inr (h.trans_le (by exact_mod_cast hk)))

theorem tail_mul_le {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    Submodule.map₂ (LinearMap.mul K (Chain K c n)) (tail K c n M) (tail K c n N) ≤
      tail K c n (M + N) := by
  rw [tail, tail, Submodule.map₂_span_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
  change (e i : Chain K c n) * e j ∈ tail K c n (M + N)
  rw [e_mul_e (hM.trans hi) (hN.trans hj)]
  exact Submodule.smul_mem _ _ (e_mem_tail (by omega))

theorem mem_tail_iff {N : ℕ} {x : Chain K c n} :
    x ∈ tail K c n N ↔ ∀ k : Idx n, (k : ℕ) < N → (basis K c n).repr x k = 0 := by
  constructor
  · intro hx k hk
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x y _ _ h1 h2 => simp [h1, h2]
    | smul a x _ h1 => simp [h1]
    | mem x h =>
      obtain ⟨l, hl, rfl⟩ := h
      by_cases h : 1 ≤ l ∧ (l : ℕ∞) ≤ n
      · rw [basis_repr_e (⟨l, h⟩ : Idx n), Finsupp.single_eq_of_ne]
        rintro rfl
        simp only at hk
        omega
      · rw [e, dite_eq_right h]
        simp
  · intro h
    rw [← (basis K c n).linearCombination_repr x, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : (k : ℕ) < N
    · simp only [h k hk, zero_smul]
      exact Submodule.zero_mem _
    · change _ • basis K c n k ∈ _
      rw [← e_eq_basis]
      exact Submodule.smul_mem _ _ (e_mem_tail (not_lt.1 hk))

/-- Two bilinear maps which agree on the pairs `(e_i, e_j)` are equal. -/
theorem bilin_ext {B : Type*} [AddCommGroup B] [Module K B]
    {f g : Chain K c n →ₗ[K] Chain K c n →ₗ[K] B}
    (h : ∀ i j, 1 ≤ i → 1 ≤ j → f (e i) (e j) = g (e i) (e j)) : f = g :=
  (basis K c n).ext fun i => (basis K c n).ext fun j => by
    rw [← e_eq_basis, ← e_eq_basis]
    exact h i j i.2.1 j.2.1

/-! ### The powers -/

theorem e_one_mul (hc : ∀ j, 1 ≤ j → c 1 j = 1) {k : ℕ} (hk : 1 ≤ k) :
    (e 1 : Chain K c n) * e k = e (k + 1) := by
  rw [e_mul_e le_rfl hk, hc k hk, Nat.cast_one, one_smul, add_comm]

/-- If `c(1, j) = 1` for all `j`, then `Z^k = ⟨e_k, e_{k+1}, …⟩`. -/
theorem leftPow_eq_tail (hc : ∀ j, 1 ≤ j → c 1 j = 1) {k : ℕ} (hk : 1 ≤ k) :
    leftPow K (Chain K c n) k = tail K c n k := by
  induction k, hk using Nat.le_induction with
  | base => exact tail_one.symm
  | succ k hk ih =>
    rw [ZinbielGradings.leftPow_succ hk, ih]
    refine le_antisymm ?_ ?_
    · rw [← tail_one, add_comm k 1]
      exact tail_mul_le le_rfl hk
    · rw [tail, Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
      rw [← e_one_mul hc (by omega)]
      exact Submodule.apply_mem_map₂ (LinearMap.mul K _) Submodule.mem_top (e_mem_tail (by omega))

theorem leftPow_eq_bot (hc : ∀ j, 1 ≤ j → c 1 j = 1) (n : ℕ) :
    leftPow K (Chain K c n) (n + 1) = ⊥ := by
  rw [leftPow_eq_tail hc (by omega)]
  exact tail_eq_bot (by exact_mod_cast Nat.lt_succ_self n)

theorem leftPow_ne_bot (hc : ∀ j, 1 ≤ j → c 1 j = 1) {k : ℕ} (hk : 1 ≤ k) (hkn : (k : ℕ∞) ≤ n) :
    leftPow K (Chain K c n) k ≠ ⊥ := by
  rw [leftPow_eq_tail hc hk]
  exact fun h => e_ne_zero hk hkn ((Submodule.mem_bot K).1 (h ▸ e_mem_tail le_rfl))

/-! ### The case of a finite `n` -/

/-- `{0, …, n-1} ≃ {1, …, n}`. -/
def finIdx (n : ℕ) : Fin n ≃ Idx (n : ℕ∞) where
  toFun i := ⟨i + 1, by omega, by exact_mod_cast i.isLt⟩
  invFun k := ⟨k - 1, by
    have h1 := k.2.1
    have h2 : (k : ℕ) ≤ n := by exact_mod_cast k.2.2
    omega⟩
  left_inv i := by ext; simp
  right_inv k := by ext; have := k.2.1; simp only; omega

theorem finite_chain (n : ℕ) : FiniteDimensional K (Chain K c n) :=
  Module.Finite.of_basis ((basis K c n).reindex (finIdx n).symm)

theorem finrank_chain (n : ℕ) : finrank K (Chain K c n) = n := by
  rw [finrank_eq_card_basis ((basis K c n).reindex (finIdx n).symm), Fintype.card_fin]

theorem isNullFiliform (hc : ∀ j, 1 ≤ j → c 1 j = 1) {n : ℕ} (hn : 1 ≤ n) :
    IsNullFiliform K (Chain K c n) n :=
  (isNullFiliform_iff_nilpotencyIndex hn).2 ⟨finite_chain n, finrank_chain n, leftPow_eq_bot hc n,
    leftPow_ne_bot hc hn le_rfl⟩

/-- `NF_∞` and `NF^s_∞` are infinite-dimensional. -/
theorem not_finite_chain_top : ¬ FiniteDimensional K (Chain K c ⊤) := fun _ => by
  have hinf : Infinite (Idx ⊤) := Infinite.of_injective
    (fun k : ℕ => (⟨k + 1, by omega, le_top⟩ : Idx ⊤)) fun a b h => by simpa using h
  exact not_finite_iff_infinite.2 hinf (Module.Finite.finite_basis (basis K c ⊤))

/-- A superalgebra with a basis `v_1, …, v_n` multiplied by the rule
`v_i v_j = c(i, j) v_{i+j}` is isomorphic to `Chain K c n`. -/
theorem exists_iso {n : ℕ} {A : Type*} [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] {Q : ZMod 2 → Submodule K (Chain K c n)}
    {P : ZMod 2 → Submodule K A} (hQ : IsSuperalgebra Q) (hP : IsSuperalgebra P)
    (b : Basis (Fin n) K A) (v : ℕ → A) (hb : ∀ i : Fin n, b i = v (i + 1))
    (hv0 : ∀ k, n < k → v k = 0)
    (hmul : ∀ i j, 1 ≤ i → 1 ≤ j → v i * v j = (c i j : K) • v (i + j)) (p : ℕ → ZMod 2)
    (hpQ : ∀ k, 1 ≤ k → e k ∈ Q (p k)) (hpP : ∀ k, 1 ≤ k → v k ∈ P (p k)) :
    ∃ φ : Chain K c n ≃ₐ[K] A, (∀ i x, φ x ∈ P i ↔ x ∈ Q i) ∧ ∀ k, 1 ≤ k → φ (e k) = v k := by
  set b' := (basis K c n).reindex (finIdx n).symm
  have hb' : ∀ i : Fin n, b' i = e (i + 1) := fun i => by
    rw [Basis.reindex_apply]
    exact (e_eq_basis (finIdx n i)).symm
  have hrepr : ∀ m, 1 ≤ m → b.repr (v m) = b'.repr (e m) := by
    intro m hm
    by_cases hmn : m ≤ n
    · have e1 := hb ⟨m - 1, by omega⟩
      have e2 := hb' ⟨m - 1, by omega⟩
      simp only [Nat.sub_add_cancel hm] at e1 e2
      rw [← e1, ← e2, Basis.repr_self, Basis.repr_self]
    · rw [hv0 m (by omega), e_eq_zero (Or.inr (by exact_mod_cast not_le.1 hmn)), map_zero, map_zero]
  obtain ⟨φ, h1, h2⟩ := ZinbielGradings.exists_superIso_of_same_table hQ hP b' b
    (fun i j k => by
      rw [hb, hb, hb', hb', hmul _ _ (by omega) (by omega), e_mul_e (by omega) (by omega),
        map_smul, map_smul, hrepr _ (by omega)])
    (fun i => p (i + 1)) (fun i => by rw [hb']; exact hpQ _ (by omega))
    (fun i => by rw [hb]; exact hpP _ (by omega))
  refine ⟨φ, h1, fun k hk => ?_⟩
  by_cases hkn : k ≤ n
  · have e1 := hb ⟨k - 1, by omega⟩
    have e2 := hb' ⟨k - 1, by omega⟩
    simp only [Nat.sub_add_cancel hk] at e1 e2
    rw [← e1, ← e2, h2]
  · rw [hv0 k (by omega), e_eq_zero (Or.inr (by exact_mod_cast not_le.1 hkn)), map_zero]

/-! ### The truncation `Chain K c m → Chain K c n`, `n ≤ m` -/

/-- The linear map `e_k ↦ e_k`. -/
noncomputable def trunc (K : Type*) [Field K] (c : ℕ → ℕ → ℕ) (m n : ℕ∞) :
    Chain K c m →ₗ[K] Chain K c n := (basis K c m).constr K fun k => e k

theorem trunc_e {m n : ℕ∞} (h : n ≤ m) (k : ℕ) : trunc K c m n (e k) = e k := by
  by_cases hk : 1 ≤ k ∧ (k : ℕ∞) ≤ m
  · rw [e_eq_basis (⟨k, hk⟩ : Idx m), trunc, Basis.constr_basis]
  · have h0 : k = 0 ∨ m < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (not_le.1 fun h' => hk ⟨h0, h'⟩)
    rw [e_eq_zero h0, e_eq_zero (h0.imp id h.trans_lt), map_zero]

theorem trunc_mul {m n : ℕ∞} (h : n ≤ m) (x y : Chain K c m) :
    trunc K c m n (x * y) = trunc K c m n x * trunc K c m n y := by
  have : (LinearMap.mul K (Chain K c m)).compr₂ (trunc K c m n) =
      (LinearMap.mul K (Chain K c n)).compl₁₂ (trunc K c m n) (trunc K c m n) := by
    refine bilin_ext fun i j hi hj => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    rw [e_mul_e hi hj, map_smul, trunc_e h, trunc_e h, trunc_e h, e_mul_e hi hj]
  exact LinearMap.congr_fun₂ this x y

theorem trunc_surjective {m n : ℕ∞} (h : n ≤ m) : Function.Surjective (trunc K c m n) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_e_eq_top, Submodule.span_le]
  rintro _ ⟨k, -, rfl⟩
  exact ⟨e k, trunc_e h k⟩

theorem repr_trunc {m n : ℕ∞} (h : n ≤ m) (x : Chain K c m) (k : Idx n) :
    (basis K c n).repr (trunc K c m n x) k =
      (basis K c m).repr x ⟨k, k.2.1, k.2.2.trans h⟩ := by
  have : Finsupp.lapply k ∘ₗ (basis K c n).repr.toLinearMap ∘ₗ trunc K c m n =
      Finsupp.lapply (⟨k, k.2.1, k.2.2.trans h⟩ : Idx m) ∘ₗ (basis K c m).repr.toLinearMap := by
    refine (basis K c m).ext fun l => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply,
      Basis.repr_self]
    rw [← e_eq_basis, trunc_e h]
    by_cases hl : (l : ℕ∞) ≤ n
    · rw [basis_repr_e (⟨l, l.2.1, hl⟩ : Idx n)]
      simp only [Finsupp.single_apply, Subtype.ext_iff]
    · rw [e_eq_zero (Or.inr (not_le.1 hl)), map_zero, Finsupp.zero_apply, Finsupp.single_eq_of_ne]
      rintro rfl
      exact hl k.2.2
  exact LinearMap.congr_fun this x

theorem ker_trunc (n : ℕ) : LinearMap.ker (trunc K c ⊤ n) = tail K c ⊤ (n + 1) := by
  ext x
  rw [LinearMap.mem_ker, mem_tail_iff, ← (basis K c n).repr.map_eq_zero_iff, Finsupp.ext_iff]
  constructor
  · intro h k hk
    have := h ⟨k, k.2.1, by exact_mod_cast Nat.lt_succ_iff.1 hk⟩
    rwa [repr_trunc le_top] at this
  · intro h k
    rw [repr_trunc le_top]
    exact h _ (Nat.lt_succ_iff.2 (by exact_mod_cast k.2.2))

end Chain

/-! ### Two-sided ideals -/

section Ideals

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- A (two-sided) ideal of an algebra. -/
def IsIdeal (I : Submodule K A) : Prop := ∀ x, ∀ y ∈ I, x * y ∈ I ∧ y * x ∈ I

/-- The ideal generated by `S`. -/
def idealSpan (K : Type*) {A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (S : Set A) : Submodule K A := sInf {I | IsIdeal I ∧ S ⊆ I}

end Ideals

namespace Chain

variable {K : Type*} [Field K] {c : ℕ → ℕ → ℕ} {n : ℕ∞}

theorem isIdeal_tail {N : ℕ} (hN : 1 ≤ N) : IsIdeal (tail K c n N) := fun x y hy => by
  have hx : x ∈ tail K c n 1 := by rw [tail_one]; exact Submodule.mem_top
  have hle : ∀ M, N ≤ M → tail K c n M ≤ tail K c n N := fun M hM => Submodule.span_mono (by
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, hM.trans hk, rfl⟩)
  exact ⟨hle (1 + N) (by omega)
      (tail_mul_le le_rfl hN (Submodule.apply_mem_map₂ (LinearMap.mul K _) hx hy)),
    hle (N + 1) (by omega)
      (tail_mul_le hN le_rfl (Submodule.apply_mem_map₂ (LinearMap.mul K _) hy hx))⟩

/-- The ideal generated by `e_{n+1}, e_{n+2}, …` is the span of these vectors. -/
theorem idealSpan_eq_tail (N : ℕ) :
    idealSpan K {x : Chain K c n | ∃ k, N < k ∧ x = e k} = tail K c n (N + 1) := by
  refine le_antisymm (sInf_le ⟨isIdeal_tail (by omega), Submodule.subset_span⟩) ?_
  exact le_sInf fun I hI => Submodule.span_le.2 hI.2

/-- `Chain K c n` is the quotient of `Chain K c ∞` by the ideal `⟨e_{n+1}, e_{n+2}, …⟩`: the
linear isomorphism `ψ` of the quotient space maps the class of `e_k` to `e_k` and is
multiplicative. -/
theorem exists_quotient_iso (K : Type*) [Field K] (c : ℕ → ℕ → ℕ) (n : ℕ) :
    ∃ ψ : (Chain K c ⊤ ⧸ idealSpan K {x : Chain K c ⊤ | ∃ k, n < k ∧ x = e k}) ≃ₗ[K] Chain K c n,
      (∀ k, ψ (Submodule.Quotient.mk (e k)) = e k) ∧
      ∀ x y, ψ (Submodule.Quotient.mk (x * y)) =
        ψ (Submodule.Quotient.mk x) * ψ (Submodule.Quotient.mk y) := by
  have hker : idealSpan K {x : Chain K c ⊤ | ∃ k, n < k ∧ x = e k} =
      LinearMap.ker (trunc K c ⊤ n) := by rw [idealSpan_eq_tail, ker_trunc]
  let ψ := (Submodule.quotEquivOfEq _ _ hker).trans
    ((trunc K c ⊤ n).quotKerEquivOfSurjective (trunc_surjective le_top))
  have hψ : ∀ x, ψ (Submodule.Quotient.mk x) = trunc K c ⊤ n x := fun x => rfl
  exact ⟨ψ, fun k => by rw [hψ, trunc_e le_top], fun x y => by
    rw [hψ, hψ, hψ, trunc_mul le_top]⟩

end Chain

/-! ### Definition 1 (def:nf) -/

/-- Definition 1 (def:nf): the algebra `NF_n`, `1 ≤ n ≤ ∞`. -/
abbrev NF (K : Type*) [Field K] (n : ℕ∞) := Chain K cNF n

/-- Definition 1 (def:nf): the superalgebra `NF^s_n`, `1 ≤ n ≤ ∞`, with the parity
`NFs.parity`. -/
abbrev NFs (K : Type*) [Field K] (n : ℕ∞) := Chain K cNFs n

/-- `NF_n` is an ordinary algebra: its odd part is zero. -/
noncomputable abbrev NF.parity (K : Type*) [Field K] (n : ℕ∞) : ZMod 2 → Submodule K (NF K n) :=
  trivialParity K (NF K n)

/-- Definition 1 (def:nf): the parity of `NF^s_n`, `|e_k| ≡ k (mod 2)`. -/
noncomputable abbrev NFs.parity (K : Type*) [Field K] (n : ℕ∞) : ZMod 2 → Submodule K (NFs K n) :=
  Chain.superParity K cNFs n

open Chain (e)

theorem cNF_one (j : ℕ) (_ : 1 ≤ j) : cNF 1 j = 1 := ZinbielGradings.cNF_one j

theorem cNFs_one (j : ℕ) (_ : 1 ≤ j) : cNFs 1 j = 1 := ZinbielGradings.cNFs_one j

namespace NF

variable (K : Type*) [Field K] (n : ℕ∞)

/-- Definition 1 (def:nf): `e_i e_j = binom(i+j-1, j) e_{i+j}` in `NF_n`. -/
theorem e_mul_e {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (e i : NF K n) * e j = ((i + j - 1).choose j : K) • e (i + j) := Chain.e_mul_e hi hj

theorem isZinbielSuperalgebra : IsZinbielSuperalgebra (NF.parity K n) := by
  refine ZinbielGradings.isZinbielSuperalgebra_of_basis ZinbielGradings.isSuperalgebra_trivialParity
    (Chain.basis K cNF n) (fun _ => 0) (fun _ => by simp [trivialParity]) fun i j k => ?_
  have hi := i.2.1
  have hj := j.2.1
  have hk := k.2.1
  have h0 : koszulSign 0 0 = 1 := by decide
  rw [← Chain.e_eq_basis, ← Chain.e_eq_basis, ← Chain.e_eq_basis, h0, one_smul,
    Chain.e_mul_e hi hj, Chain.e_mul_e hj hk, Chain.e_mul_e hk hj, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm, Chain.e_mul_e (by omega) hk, Chain.e_mul_e hi (by omega),
    Chain.e_mul_e hi (by omega), add_comm (k : ℕ) j, ← add_smul, smul_smul, smul_smul,
    ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul, ZinbielGradings.cNF_zinbiel hi hj, add_assoc]

/-- Definition 1 (def:nf): `NF_n` is a Zinbiel algebra for `1 ≤ n ≤ ∞`. -/
theorem isZinbiel : IsZinbiel (NF K n) :=
  ZinbielGradings.isZinbielSuperalgebra_trivialParity_iff.1 (isZinbielSuperalgebra K n)

/-- Section 1.1: `NF_n^{n+1} = 0` for a finite `n`. -/
theorem leftPow_succ_eq_bot (n : ℕ) : leftPow K (NF K n) (n + 1) = ⊥ :=
  Chain.leftPow_eq_bot cNF_one n

/-- Section 1.1: `NF_n` is a null-filiform algebra of dimension `n`. -/
theorem isNullFiliform {n : ℕ} (hn : 1 ≤ n) : IsNullFiliform K (NF K n) n :=
  Chain.isNullFiliform cNF_one hn

/-- Section 1.1: `NF_n` is the quotient of `NF_∞` by the ideal `⟨e_{n+1}, e_{n+2}, …⟩`. -/
theorem exists_quotient_iso (n : ℕ) :
    ∃ ψ : (NF K ⊤ ⧸ idealSpan K {x : NF K ⊤ | ∃ k, n < k ∧ x = e k}) ≃ₗ[K] NF K n,
      (∀ k, ψ (Submodule.Quotient.mk (e k)) = e k) ∧
      ∀ x y, ψ (Submodule.Quotient.mk (x * y)) =
        ψ (Submodule.Quotient.mk x) * ψ (Submodule.Quotient.mk y) :=
  Chain.exists_quotient_iso K cNF n

end NF

namespace NFs

variable (K : Type*) [Field K] (n : ℕ∞)

/-- Definition 1 (def:nf): `e_i e_j = c(i, j) e_{i+j}` in `NF^s_n`. -/
theorem e_mul_e {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (e i : NFs K n) * e j = (cNFs i j : K) • e (i + j) := Chain.e_mul_e hi hj

/-- Definition 1 (def:nf): `NF^s_n` is a Zinbiel superalgebra for `1 ≤ n ≤ ∞`. -/
theorem isZinbielSuperalgebra : IsZinbielSuperalgebra (NFs.parity K n) := by
  refine ZinbielGradings.isZinbielSuperalgebra_of_basis Chain.isSuperalgebra_superParity
    (Chain.basis K cNFs n) (fun k => ((k : ℕ) : ZMod 2))
    (fun k => by rw [← Chain.e_eq_basis]; exact Chain.e_mem_superParity _) fun i j k => ?_
  have hi := i.2.1
  have hj := j.2.1
  have hk := k.2.1
  rw [← Chain.e_eq_basis, ← Chain.e_eq_basis, ← Chain.e_eq_basis,
    Chain.e_mul_e hi hj, Chain.e_mul_e hj hk, Chain.e_mul_e hk hj, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm, Chain.e_mul_e (by omega) hk, Chain.e_mul_e hi (by omega),
    Chain.e_mul_e hi (by omega), add_comm (k : ℕ) j, add_assoc, smul_smul, smul_smul, smul_smul]
  by_cases hjk : (j : ℕ) % 2 = 1 ∧ (k : ℕ) % 2 = 1
  · obtain ⟨h1, h2⟩ := ZinbielGradings.cNFs_superid_odd hi hjk.1 hjk.2
    have hs : koszulSign ((j : ℕ) : ZMod 2) ((k : ℕ) : ZMod 2) = -1 := by
      simp [koszulSign, ZinbielGradings.zmod2_natCast_eq_one, hjk]
    rw [hs, h1, ← Nat.cast_mul, h2]
    simp
  · have hs : koszulSign ((j : ℕ) : ZMod 2) ((k : ℕ) : ZMod 2) = 1 := by
      simp only [koszulSign, ZinbielGradings.zmod2_natCast_eq_one]
      exact ite_eq_right hjk
    rw [hs, one_smul, ← add_smul]
    congr 1
    rw [← add_mul]
    have := congrArg (Nat.cast : ℕ → K) (ZinbielGradings.cNFs_superid hi hj hk hjk)
    push_cast at this
    exact this

/-- Section 1.1: the odd part of `NF^s_n`, `1 ≤ n ≤ ∞`, is non-zero. -/
theorem parity_one_ne_bot (hn : 1 ≤ n) : NFs.parity K n 1 ≠ ⊥ := fun h => by
  change Chain.superParity K cNFs n 1 = ⊥ at h
  have := Chain.e_mem_superParity (K := K) (c := cNFs) (n := n) 1
  rw [Nat.cast_one, h, Submodule.mem_bot] at this
  exact Chain.e_ne_zero le_rfl (by exact_mod_cast hn) this

/-- Section 1.1: `(NF^s_n)^{n+1} = 0` for a finite `n`. -/
theorem leftPow_succ_eq_bot (n : ℕ) : leftPow K (NFs K n) (n + 1) = ⊥ :=
  Chain.leftPow_eq_bot cNFs_one n

/-- Section 1.1: `NF^s_n` is a null-filiform superalgebra of dimension `n`. -/
theorem isNullFiliform {n : ℕ} (hn : 1 ≤ n) : IsNullFiliform K (NFs K n) n :=
  Chain.isNullFiliform cNFs_one hn

/-- Section 1.1: `NF^s_n` is the quotient of `NF^s_∞` by the ideal `⟨e_{n+1}, e_{n+2}, …⟩`; the
isomorphism preserves the parity. -/
theorem exists_quotient_iso (n : ℕ) :
    ∃ ψ : (NFs K ⊤ ⧸ idealSpan K {x : NFs K ⊤ | ∃ k, n < k ∧ x = e k}) ≃ₗ[K] NFs K n,
      (∀ k, ψ (Submodule.Quotient.mk (e k)) = e k) ∧
      (∀ x y, ψ (Submodule.Quotient.mk (x * y)) =
        ψ (Submodule.Quotient.mk x) * ψ (Submodule.Quotient.mk y)) ∧
      ∀ p, ((NFs.parity K ⊤ p).map (Submodule.mkQ _)).map ψ.toLinearMap = NFs.parity K n p := by
  obtain ⟨ψ, h1, h2⟩ := Chain.exists_quotient_iso K cNFs n
  refine ⟨ψ, h1, h2, fun p => ?_⟩
  simp only [NFs.parity, Chain.superParity, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
    exact ⟨k, hk, h1 k⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, h1 k⟩

end NFs

/-! ### Uniqueness -/

section Unique

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- A null-filiform Zinbiel superalgebra of dimension `n` has a basis `u, u², u(uu), …` with a
homogeneous `u`. -/
theorem exists_lpow_basis {P : ZMod 2 → Submodule K A} (hP : IsZinbielSuperalgebra P) {n : ℕ}
    (hn : 1 ≤ n) (hA : IsNullFiliform K A n) : ∃ i, ∃ u ∈ P i, (∀ k, n < k → lpow u k = 0) ∧
      ∃ b : Basis (Fin n) K A, ∀ i : Fin n, b i = lpow u (i + 1) := by
  have := hA.finite
  have hS := hP.isSuperalgebra
  have hfin := hA.finrank_leftPow
  -- a homogeneous element outside `Z²`
  have h2ne : leftPow K A 2 ≠ ⊤ := by
    intro h
    have := hfin 2 (by omega) (by omega)
    rw [h, finrank_top, hA.finrank_eq] at this
    omega
  obtain ⟨i, u, huP, hu2⟩ : ∃ i u, u ∈ P i ∧ u ∉ leftPow K A 2 := by
    by_contra hcon
    push Not at hcon
    apply h2ne
    rw [eq_top_iff, ← hS.iSup_eq_top, iSup_le_iff]
    exact fun i x hx => hcon i x hx
  -- `Z = K u ⊕ Z²`
  have htop : Submodule.span K {u} ⊔ leftPow K A 2 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hlt : leftPow K A 2 < Submodule.span K {u} ⊔ leftPow K A 2 :=
      lt_of_le_of_ne le_sup_right fun h => hu2 (by
        rw [h]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self u))
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := hfin 2 (by omega) (by omega)
    have h3 := Submodule.finrank_le (Submodule.span K {u} ⊔ leftPow K A 2)
    rw [hA.finrank_eq] at h3 ⊢
    omega
  -- `Z^k = K ℓ_k(u) + Z^{k+1}`
  have hkey : ∀ k, 1 ≤ k →
      leftPow K A k ≤ Submodule.span K {lpow u k} ⊔ leftPow K A (k + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      change ⊤ ≤ Submodule.span K {u} ⊔ leftPow K A 2
      rw [htop]
    | succ k hk ih =>
      rw [ZinbielGradings.leftPow_succ hk, Submodule.map₂_le]
      intro x _ y hy
      have hx : x ∈ Submodule.span K {u} ⊔ leftPow K A 2 := by rw [htop]; exact Submodule.mem_top
      obtain ⟨x1, hx1, x2, hx2, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 (ih hy)
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx1
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy1
      change (a • u + x2) * (b • lpow u k + y2) ∈ _
      have e : (a • u + x2) * (b • lpow u k + y2) = (a * b) • lpow u (k + 1) +
          (a • (u * y2) + (b • (x2 * lpow u k) + x2 * y2)) := by
        rw [ZinbielGradings.lpow_succ u hk]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
        module
      rw [e]
      refine Submodule.add_mem_sup (Submodule.mem_span_singleton.2 ⟨a * b, rfl⟩) ?_
      refine add_mem (Submodule.smul_mem _ _ ?_) (add_mem (Submodule.smul_mem _ _ ?_) ?_)
      · have := ZinbielGradings.mul_mem_leftPow hP (i := 1) (j := k + 1) le_rfl (by omega)
          (Submodule.mem_top : u ∈ (⊤ : Submodule K A)) hy2
        rwa [show 1 + (k + 1) = k + 1 + 1 by omega] at this
      · have := ZinbielGradings.mul_mem_leftPow hP (i := 2) (j := k) (by omega) hk hx2
          (ZinbielGradings.lpow_mem_leftPow u hk)
        rwa [show 2 + k = k + 1 + 1 by omega] at this
      · exact ZinbielGradings.leftPow_anti (by omega) (by omega)
          (ZinbielGradings.mul_mem_leftPow hP (i := 2) (j := k + 1) (by omega) (by omega) hx2 hy2)
  have hZbot : leftPow K A (n + 1) = ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    have := hfin (n + 1) (by omega) le_rfl
    omega
  have hl0 : ∀ k, n < k → lpow u k = 0 := fun k hk => by
    have := ZinbielGradings.leftPow_anti (A := A) (K := K) (by omega : 1 ≤ n + 1) hk
      (ZinbielGradings.lpow_mem_leftPow u (by omega))
    rwa [hZbot, Submodule.mem_bot] at this
  -- `ℓ_1(u), …, ℓ_n(u)` span `Z`
  let b : Fin n → A := fun i => lpow u ((i : ℕ) + 1)
  have hspan : ∀ k, 1 ≤ k → k ≤ n + 1 →
      leftPow K A k ≤ Submodule.span K (Set.range b) := by
    intro k
    induction hd : n + 1 - k using Nat.strong_induction_on generalizing k with
    | _ d ih =>
    intro hk hkn
    rcases hkn.lt_or_eq with hlt | rfl
    · refine (hkey k hk).trans (sup_le ?_ (ih (n + 1 - (k + 1)) (by omega) (k + 1) rfl
        (by omega) (by omega)))
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨⟨k - 1, by omega⟩, by simp only [b]; congr 1; omega⟩
    · rw [hZbot]
      exact bot_le
  have htop' : ⊤ ≤ Submodule.span K (Set.range b) := hspan 1 le_rfl (by omega)
  have hcard : Fintype.card (Fin n) = finrank K A := by rw [Fintype.card_fin, hA.finrank_eq]
  let e' := basisOfTopLeSpanOfCardEqFinrank b htop' hcard
  have he' : ∀ i, e' i = b i := fun i => by simp [e']
  exact ⟨i, u, huP, hl0, e', he'⟩

/-- Section 1.1: for a finite `n ≥ 1`, `NF_n` is the unique null-filiform Zinbiel algebra of
dimension `n`, up to isomorphism. -/
theorem NF.unique {n : ℕ} (hn : 1 ≤ n) (hZ : IsZinbiel A) (hA : IsNullFiliform K A n) :
    Nonempty (NF K n ≃ₐ[K] A) := by
  have hP := ZinbielGradings.isZinbielSuperalgebra_trivialParity_iff (K := K).2 hZ
  obtain ⟨-, u, -, h0, b, hb⟩ := exists_lpow_basis hP hn hA
  have hmem : ∀ x : A, x ∈ trivialParity K A 0 := fun x => by simp [trivialParity]
  obtain ⟨φ, -, -⟩ := Chain.exists_iso (c := cNF)
    (NF.isZinbielSuperalgebra K n).isSuperalgebra hP.isSuperalgebra b (lpow u) hb h0
    (fun i j hi hj => ZinbielGradings.lpow_mul_lpow_of_even hP (hmem u) hi hj) (fun _ => 0)
    (fun _ _ => by simp [trivialParity]) (fun _ _ => hmem _)
  exact ⟨φ⟩

end Unique

end ZinbielGradedIdentities
