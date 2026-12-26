/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.NullFiliform

/-!
# The null-filiform Leibniz algebras `L_n` and `L_∞` (introduction to Section 4)

* `LNF.mul_mul_eq_zero`: `L_n` and `L_∞` satisfy `x_1 (x_2 x_3) = 0`;
* `LNF.eval_eq_zero`: for `n < ∞` all monomials of degree `m > n` are identities of `L_n`;
* `LNF.codim_top`: the codimensions of `L_∞` are `c_m(L_∞) = m`, `m ≥ 1`.

The codimension `c_m` is the dimension of the space of the functions defined by the multilinear
(non-associative) polynomials in `x_1, …, x_m`.
-/

open Module

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

namespace LNF

open Chain (e)

/-- The structure constants of `L_n`: `e_i e_1 = e_{i+1}`, the other products are zero. -/
def cL (_i j : ℕ) : ℕ := if j = 1 then 1 else 0

/-- The null-filiform Leibniz algebra `L_n`, `1 ≤ n ≤ ∞`. -/
abbrev LN (n : ℕ∞) := Chain ℂ cL n

/-- The value of a non-associative monomial. -/
noncomputable def eval {n : ℕ∞} {m : ℕ} (w : FreeMagma (Fin m)) (a : Fin m → LN n) : LN n :=
  FreeMagma.lift a w

/-- The multiset of the letters of a monomial. -/
def letters {m : ℕ} : FreeMagma (Fin m) → Multiset (Fin m)
  | .of i => {i}
  | .mul u v => letters u + letters v

/-- The codimension `c_m(L_n)`: the dimension of the space of the functions defined by the
multilinear polynomials in `x_1, …, x_m`. -/
noncomputable def codim (m : ℕ) (n : ℕ∞) : ℕ :=
  finrank ℂ (Submodule.span ℂ {F : (Fin m → LN n) → LN n |
    ∃ w : FreeMagma (Fin m), letters w = Finset.univ.val ∧ F = eval w})

/-- The coefficient of `e_1`. -/
noncomputable def lam (n : ℕ∞) : LN n →ₗ[ℂ] ℂ :=
  if h : 1 ≤ 1 ∧ ((1 : ℕ) : ℕ∞) ≤ n then
    Finsupp.lapply ⟨1, h⟩ ∘ₗ (Chain.basis ℂ cL n).repr.toLinearMap else 0

theorem lam_e {n : ℕ∞} {k : ℕ} (hk : k ≠ 1) : lam n (e k) = 0 := by
  rw [lam]
  split_ifs with h
  · by_cases h' : 1 ≤ k ∧ (k : ℕ∞) ≤ n
    · change (Chain.basis ℂ cL n).repr (e k) ⟨1, h⟩ = 0
      rw [Chain.basis_repr_e (K := ℂ) (c := cL) (⟨k, h'⟩ : Idx n), Finsupp.single_apply,
        ite_eq_right]
      exact fun h1 => hk (congrArg Subtype.val h1)
    · have h0 : (e k : LN n) = 0 := dite_eq_right h'
      rw [h0, map_zero]
  · rfl

theorem lam_e_one {n : ℕ∞} (h : 1 ≤ 1 ∧ ((1 : ℕ) : ℕ∞) ≤ n) : lam n (e 1) = 1 := by
  rw [lam, dite_eq_left h]
  change (Chain.basis ℂ cL n).repr (e 1) ⟨1, h⟩ = 1
  rw [Chain.basis_repr_e (K := ℂ) (c := cL) (⟨1, h⟩ : Idx n), Finsupp.single_eq_same]

theorem mul_eq {n : ℕ∞} (x y : LN n) : x * y = lam n y • (x * e 1) := by
  have h : LinearMap.mul ℂ (LN n) =
      (LinearMap.lsmul ℂ (LN n)).flip.compl₁₂ (LinearMap.mulRight ℂ (e 1 : LN n)) (lam n) := by
    refine Chain.bilin_ext fun i j hi hj => ?_
    change (e i : LN n) * e j = lam n (e j) • ((e i : LN n) * e 1)
    by_cases h1 : j = 1
    · subst h1
      by_cases h : 1 ≤ 1 ∧ ((1 : ℕ) : ℕ∞) ≤ n
      · rw [lam_e_one h, one_smul]
      · rw [show (e 1 : LN n) = 0 from dite_eq_right h, mul_zero, smul_zero]
    · rw [lam_e h1, zero_smul, Chain.e_mul_e hi hj, cL, ite_eq_right h1, Nat.cast_zero, zero_smul]
  exact LinearMap.congr_fun₂ h x y

theorem lam_mul {n : ℕ∞} (x y : LN n) : lam n (x * y) = 0 := by
  have h : lam n ∘ₗ LinearMap.mulRight ℂ (e 1 : LN n) = 0 := by
    refine (Chain.basis ℂ cL n).ext fun i => ?_
    rw [← Chain.e_eq_basis]
    change lam n (e i * e 1) = 0
    rw [Chain.e_mul_e i.2.1 le_rfl, map_smul, lam_e (by have := i.2.1; omega), smul_zero]
  rw [mul_eq, map_smul]
  exact (congrArg _ (LinearMap.congr_fun h x)).trans (smul_zero _)

/-- `L_n` is a (right) Leibniz algebra: `(xy)z = (xz)y + x(yz)`. -/
theorem leibniz {n : ℕ∞} (x y z : LN n) : x * y * z = x * z * y + x * (y * z) := by
  rw [mul_eq x (y * z), lam_mul, zero_smul, add_zero, mul_eq (x * y) z, mul_eq x y,
    mul_eq (x * z) y, mul_eq x z, smul_mul_assoc, smul_mul_assoc, smul_comm]

/-- Introduction to Section 4: `L_n`, `1 ≤ n ≤ ∞`, satisfies `x_1 (x_2 x_3) = 0`. -/
theorem mul_mul_eq_zero {n : ℕ∞} (x y z : LN n) : x * (y * z) = 0 := by
  rw [mul_eq, lam_mul, zero_smul]

theorem card_letters_pos {m : ℕ} (w : FreeMagma (Fin m)) : 1 ≤ (letters w).card := by
  induction w with
  | ih1 i => exact le_rfl
  | ih2 u v hu hv =>
    change 1 ≤ (letters u + letters v).card
    rw [Multiset.card_add]
    omega

theorem eval_mem_tail {n : ℕ∞} {m : ℕ} (w : FreeMagma (Fin m)) (a : Fin m → LN n) :
    eval w a ∈ Chain.tail ℂ cL n (letters w).card := by
  induction w with
  | ih1 i =>
    change _ ∈ Chain.tail ℂ cL n 1
    rw [Chain.tail_one]
    exact Submodule.mem_top
  | ih2 u v hu hv =>
    change eval u a * eval v a ∈ Chain.tail ℂ cL n (letters u + letters v).card
    rw [Multiset.card_add]
    exact Chain.tail_mul_le (card_letters_pos u) (card_letters_pos v)
      (Submodule.apply_mem_map₂ _ hu hv)

/-- Introduction to Section 4: for `n < ∞` every monomial of degree `m > n` is an identity
of `L_n`. -/
theorem eval_eq_zero {n m : ℕ} (w : FreeMagma (Fin m)) (h : n < (letters w).card)
    (a : Fin m → LN n) : eval w a = 0 := by
  have h1 := eval_mem_tail w a
  rwa [Chain.tail_eq_bot (by exact_mod_cast h), Submodule.mem_bot] at h1

/-- Introduction to Section 4: `c_m(L_n) = 0` for `m > n`. -/
theorem codim_eq_zero {n m : ℕ} (h : n < m) : codim m n = 0 := by
  rw [codim, Submodule.span_eq_bot.2, finrank_bot]
  rintro _ ⟨w, hw, rfl⟩
  funext a
  exact eval_eq_zero w (by rw [hw]; simpa using h) a

/-- The multiplication by `e_1` on the right. -/
noncomputable def sh : LN ⊤ →ₗ[ℂ] LN ⊤ := LinearMap.mulRight ℂ (e 1)

theorem sh_pow_e (r : ℕ) {k : ℕ} (hk : 1 ≤ k) : (sh ^ r) (e k) = e (k + r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change e (k + r) * e 1 = _
    rw [Chain.e_mul_e (by omega) le_rfl, cL, ite_eq_left rfl, Nat.cast_one, one_smul]
    rfl

/-- The value of `[⋯[x_j x_{i_1}] ⋯ x_{i_r}]`, where `s = {i_1, …, i_r}`. -/
noncomputable def val {m : ℕ} (j : Fin m) (s : Multiset (Fin m)) (a : Fin m → LN ⊤) : LN ⊤ :=
  (s.map fun i => lam ⊤ (a i)).prod • (sh ^ s.card) (a j)

theorem val_mul {m : ℕ} (j i : Fin m) (s : Multiset (Fin m)) (a : Fin m → LN ⊤) :
    val j s a * a i = val j (i ::ₘ s) a := by
  rw [mul_eq, val, val, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ',
    mul_apply_eq_comp, smul_mul_assoc, smul_smul]
  rfl

theorem eval_cases {m : ℕ} (w : FreeMagma (Fin m)) : (∀ a : Fin m → LN ⊤, eval w a = 0) ∨
    ∃ j s, letters w = j ::ₘ s ∧ ∀ a : Fin m → LN ⊤, eval w a = val j s a := by
  induction w with
  | ih1 i =>
    refine Or.inr ⟨i, 0, rfl, fun a => ?_⟩
    rw [val, Multiset.map_zero, Multiset.prod_zero, one_smul, Multiset.card_zero, pow_zero]
    rfl
  | ih2 u v hu _ =>
    rcases hu with hu | ⟨j, s, h1, h2⟩
    · refine Or.inl fun a => ?_
      change eval u a * eval v a = 0
      rw [hu, zero_mul]
    · cases v with
      | of i =>
        refine Or.inr ⟨j, i ::ₘ s, ?_, fun a => ?_⟩
        · change letters u + {i} = _
          rw [h1, Multiset.cons_add, add_comm, Multiset.singleton_add]
        · change eval u a * a i = _
          rw [h2, val_mul]
      | mul p q =>
        refine Or.inl fun a => ?_
        change eval u a * (eval p a * eval q a) = 0
        exact mul_mul_eq_zero _ _ _

theorem exists_word {m : ℕ} (j : Fin m) (s : Multiset (Fin m)) :
    ∃ w : FreeMagma (Fin m), letters w = j ::ₘ s ∧ eval w = val j s := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨.of j, rfl, funext fun a => ?_⟩
    rw [val, Multiset.map_zero, Multiset.prod_zero, one_smul, Multiset.card_zero, pow_zero]
    rfl
  | cons i s ih =>
    obtain ⟨w, h1, h2⟩ := ih
    refine ⟨.mul w (.of i), ?_, funext fun a => ?_⟩
    · change letters w + {i} = _
      rw [h1, Multiset.cons_add, add_comm, Multiset.singleton_add]
    · change eval w a * a i = _
      rw [h2, val_mul]

/-- Introduction to Section 4: `c_m(L_∞) = m` for `m ≥ 1`; the codimensions of `L_∞` grow
linearly. -/
theorem codim_top {m : ℕ} (hm : 1 ≤ m) : codim m ⊤ = m := by
  classical
  let F : Fin m → (Fin m → LN ⊤) → LN ⊤ := fun j => val j (Finset.univ.val.erase j)
  have hF : Submodule.span ℂ {F : (Fin m → LN ⊤) → LN ⊤ |
      ∃ w : FreeMagma (Fin m), letters w = Finset.univ.val ∧ F = eval w} =
      Submodule.span ℂ (Set.range F) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨w, hw, rfl⟩
      rcases eval_cases w with h | ⟨j, s, h1, h2⟩
      · rw [show eval w = (0 : (Fin m → LN ⊤) → LN ⊤) from funext h]
        exact Submodule.zero_mem _
      · refine Submodule.subset_span ⟨j, ?_⟩
        rw [show eval w = val j s from funext h2]
        change val j (Finset.univ.val.erase j) = _
        rw [← hw, h1, Multiset.erase_cons_head]
    · rintro _ ⟨j, rfl⟩
      obtain ⟨w, h1, h2⟩ := exists_word j (Finset.univ.val.erase j)
      refine Submodule.subset_span ⟨w, ?_, h2.symm⟩
      rw [h1, Multiset.cons_erase (Finset.mem_univ j)]
  have hcard : ∀ j : Fin m, (Finset.univ.val.erase j).card = m - 1 := fun j => by
    rw [Multiset.card_erase_of_mem (Finset.mem_univ j)]
    simp
  have h11 : 1 ≤ 1 ∧ ((1 : ℕ) : ℕ∞) ≤ ⊤ := ⟨le_rfl, le_top⟩
  have hli : LinearIndependent ℂ F := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    let a : Fin m → LN ⊤ := fun l => if l = i then e 1 + e 2 else e 1
    have ha : ∀ l, lam ⊤ (a l) = 1 := fun l => by
      by_cases h : l = i
      · rw [show a l = e 1 + e 2 from ite_eq_left h, map_add, lam_e_one h11, lam_e (by omega),
          add_zero]
      · rw [show a l = e 1 from ite_eq_right h, lam_e_one h11]
    have hv : ∀ j, F j a = if j = i then e m + e (m + 1) else e m := fun j => by
      change (Multiset.map _ _).prod • (sh ^ (Finset.univ.val.erase j).card) (a j) = _
      simp only [ha, Multiset.map_const', Multiset.prod_replicate, one_pow, one_smul, hcard]
      by_cases h : j = i
      · rw [show a j = e 1 + e 2 from ite_eq_left h, ite_eq_left h, map_add,
          sh_pow_e _ le_rfl, sh_pow_e _ (by omega), show 1 + (m - 1) = m by omega,
          show 2 + (m - 1) = m + 1 by omega]
      · rw [show a j = e 1 from ite_eq_right h, ite_eq_right h, sh_pow_e _ le_rfl,
          show 1 + (m - 1) = m by omega]
    let i0 : Idx ⊤ := ⟨m + 1, by omega, le_top⟩
    let im : Idx ⊤ := ⟨m, hm, le_top⟩
    have hne : im ≠ i0 := fun h => by
      have : m = m + 1 := congrArg Subtype.val h
      omega
    have c0 : (Chain.basis ℂ cL ⊤).repr (e (m + 1)) i0 = 1 := by
      rw [Chain.basis_repr_e i0, Finsupp.single_eq_same]
    have c1 : (Chain.basis ℂ cL ⊤).repr (e m) i0 = 0 := by
      rw [Chain.basis_repr_e im, Finsupp.single_apply, ite_eq_right hne]
    let φ : LN ⊤ →ₗ[ℂ] ℂ := Finsupp.lapply i0 ∘ₗ (Chain.basis ℂ cL ⊤).repr.toLinearMap
    have d0 : φ (e (m + 1)) = 1 := c0
    have d1 : φ (e m) = 0 := c1
    have h0 : ∑ j, g j • F j a = 0 := by
      have := congrFun hg a
      rwa [Finset.sum_apply] at this
    have h1 := congrArg φ h0
    simp only [map_sum, map_smul, hv, map_zero] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right hj, d1, smul_zero])
      (fun h => absurd (Finset.mem_univ i) h), ite_eq_left rfl, map_add, d0, d1,
      zero_add, smul_eq_mul, mul_one] at h1
    exact h1
  rw [codim, hF, finrank_span_eq_card hli, Fintype.card_fin]

/-! ### The number of polynomials in a minimal basis of the identities of `L_n` -/

/-- Section 4.1: for `n = 2` the identity `x_1(x_2x_3) = 0` of `L_n` is a consequence of
`x_1x_2 - x_2x_1 = 0` in the variety of Leibniz algebras. -/
theorem leib_two {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    (hL : ∀ x y z : A, x * (y * z) = (x * y) * z - (x * z) * y) (hc : ∀ x y : A, x * y = y * x)
    (x y z : A) : x * (y * z) = 0 := by
  have h : x * (y * z) = -(x * (y * z)) := by
    conv_rhs => rw [hc y z, hL x z y, neg_sub]
    exact hL x y z
  have h2 : (2 : ℂ) • (x * (y * z)) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.2 h
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- A nilpotent Leibniz algebra of dimension five. -/
def Mod5 : Type := ℂ × ℂ × ℂ × ℂ × ℂ

namespace Mod5

noncomputable instance : AddCommGroup Mod5 := inferInstanceAs (AddCommGroup (ℂ × ℂ × ℂ × ℂ × ℂ))
noncomputable instance : Module ℂ Mod5 := inferInstanceAs (Module ℂ (ℂ × ℂ × ℂ × ℂ × ℂ))

/-- The product. -/
noncomputable def mulM (x y : ℂ × ℂ × ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ × ℂ × ℂ :=
  (0, 0, x.1 * y.1, x.1 * y.2.1 - x.2.1 * y.1, x.2.2.1 * y.2.1 + x.1 * y.2.2.2.1)

theorem mulM_add (x y z : ℂ × ℂ × ℂ × ℂ × ℂ) : mulM x (y + z) = mulM x y + mulM x z := by
  simp only [mulM, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem add_mulM (x y z : ℂ × ℂ × ℂ × ℂ × ℂ) : mulM (x + y) z = mulM x z + mulM y z := by
  simp only [mulM, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem zero_mulM (x : ℂ × ℂ × ℂ × ℂ × ℂ) : mulM 0 x = 0 := by
  have h := add_mulM 0 0 x
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem mulM_zero (x : ℂ × ℂ × ℂ × ℂ × ℂ) : mulM x 0 = 0 := by
  have h := mulM_add x 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

noncomputable instance : NonUnitalNonAssocRing Mod5 :=
  { (inferInstance : AddCommGroup Mod5) with
    mul := mulM
    left_distrib := mulM_add
    right_distrib := add_mulM
    zero_mul := zero_mulM
    mul_zero := mulM_zero }

theorem leibniz (x y z : Mod5) : x * (y * z) = (x * y) * z - (x * z) * y := by
  change mulM x (mulM y z) = mulM (mulM x y) z - mulM (mulM x z) y
  simp only [mulM, Prod.mk_sub_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem symm (x y z : Mod5) : (x * y) * z = (y * x) * z := by
  change mulM (mulM x y) z = mulM (mulM y x) z
  simp only [mulM, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring

theorem ne_zero : ∃ x y z : Mod5, x * (y * z) ≠ 0 := by
  refine ⟨((1, 0, 0, 0, 0) : ℂ × ℂ × ℂ × ℂ × ℂ), ((1, 0, 0, 0, 0) : ℂ × ℂ × ℂ × ℂ × ℂ),
    ((0, 1, 0, 0, 0) : ℂ × ℂ × ℂ × ℂ × ℂ), fun h => ?_⟩
  have h1 : (mulM (1, 0, 0, 0, 0) (mulM (1, 0, 0, 0, 0) (0, 1, 0, 0, 0))).2.2.2.2 = 0 :=
    congrArg (fun x : ℂ × ℂ × ℂ × ℂ × ℂ => x.2.2.2.2) h
  norm_num [mulM] at h1

end Mod5

/-- Section 4.1: for `n ≥ 3` the identity `x_1(x_2x_3) = 0` is not a consequence of
`x_1x_2x_3 ⋯ x_n - x_2x_1x_3 ⋯ x_n = 0` (left-normed products) in the variety of Leibniz
algebras. -/
theorem leib_indep_left {n : ℕ} (hn : 3 ≤ n) :
    ∃ (A : Type) (_ : NonUnitalNonAssocRing A) (_ : Module ℂ A),
      (∀ x y z : A, x * (y * z) = (x * y) * z - (x * z) * y) ∧
      (∀ (x y : A) (l : List A), l.length = n - 2 →
        l.foldl (· * ·) (x * y) = l.foldl (· * ·) (y * x)) ∧
      ∃ x y z : A, x * (y * z) ≠ 0 := by
  refine ⟨Mod5, inferInstance, inferInstance, Mod5.leibniz, fun x y l hl => ?_, Mod5.ne_zero⟩
  cases l with
  | nil => simp only [List.length_nil] at hl; omega
  | cons z l => rw [List.foldl_cons, List.foldl_cons, Mod5.symm]

theorem e_mul_one {N : ℕ∞} {i : ℕ} (hi : 1 ≤ i) : (e i : LN N) * e 1 = e (i + 1) := by
  rw [Chain.e_mul_e hi le_rfl, cL, ite_eq_left rfl, Nat.cast_one, one_smul]

theorem e_mul_two {N : ℕ∞} : (e 1 : LN N) * e 2 = 0 := by
  rw [Chain.e_mul_e le_rfl (by norm_num), cL, ite_eq_right (by norm_num), Nat.cast_zero, zero_smul]

theorem foldl_e (N : ℕ∞) (k i : ℕ) (hi : 1 ≤ i) :
    (List.replicate k (e 1 : LN N)).foldl (· * ·) (e i) = e (i + k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons, e_mul_one hi, ih (i + 1) (by omega)]
    congr 1
    omega

theorem foldl_zero (N : ℕ∞) (l : List (LN N)) : l.foldl (· * ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [List.foldl_cons, zero_mul, ih]

/-- Section 4.1: for `n ≥ 2` the identity `x_1x_2x_3 ⋯ x_n - x_2x_1x_3 ⋯ x_n = 0` (left-normed
products) is not a consequence of `x_1(x_2x_3) = 0` in the variety of Leibniz algebras: consider
`L_{n+1}`. -/
theorem leib_indep_right {n : ℕ} (hn : 2 ≤ n) :
    (∀ x y z : LN ((n + 1 : ℕ) : ℕ∞), x * (y * z) = 0) ∧
      ∃ (x y : LN ((n + 1 : ℕ) : ℕ∞)) (l : List (LN ((n + 1 : ℕ) : ℕ∞))), l.length = n - 2 ∧
        l.foldl (· * ·) (x * y) ≠ l.foldl (· * ·) (y * x) := by
  refine ⟨mul_mul_eq_zero, e 1, e 2, List.replicate (n - 2) (e 1), List.length_replicate, ?_⟩
  rw [e_mul_two, foldl_zero, e_mul_one (by norm_num), foldl_e _ _ _ (by norm_num)]
  exact (Chain.e_ne_zero (by omega) (by exact_mod_cast (by omega : 2 + 1 + (n - 2) ≤ n + 1))).symm

end LNF

end ZinbielGradedIdentities
