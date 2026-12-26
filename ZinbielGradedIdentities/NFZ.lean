/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.Specht
import ZinbielGradedIdentities.Simplex

/-!
# The `ℤ`-grading of `NF_n` (Section 2.1)

* `NFZ.Gam`: the grading `Γ(0)`, `deg e_k = k ∈ ℤ`; `NFZ.Gam_supp`, `NFZ.finrank_Gam_comp`;
* `NFZ.R`, `NFZ.gens`, `NFZ.I`: the polynomials `R_{a,b}` and the `T_ℤ`-ideal `I_n`;
  `NFZ.R_mem_TG`, `NFZ.mul_mem_TG_of_lt`;
* `NFZ.C1`, `NFZ.C2`, `NFZ.lem_prop_step`, `NFZ.lem_prop`: Lemma 8 (`lem:prop`) and its proof;
* `NFZ.thmA`, `NFZ.thmB`, `NFZ.thmC`: Theorem 9 (`thm:NFZ`), also over every infinite field of
  characteristic `p > n` (`NFZ.thmA_charP`, …);
* `NFZ.cor_dim`, `NFZ.cor_ratio`: Corollary 10 (`cor:NFZcod`);
* `NFZ.example_n3`: Example 11.

The variables of degree `c ∈ ℤ` are `x_i^{(c)}` (`NFZ.xv K c i`), the labels are `evenLabels ℤ`.
-/

open Module
open ZinbielGradings (IsGrading IsZinbielSuperalgebra Grading trivialParity IsZinbiel)

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

namespace NFZ

open Chain (e)

/-! ### Definitions -/

/-- Section 2.1: the grading `Γ(0)` of `NF_n`, `deg e_k = k ∈ ℤ`, as a `ℤ`-grading
(`ZMod 0 = ℤ`). -/
noncomputable def Gam (K : Type*) [Field K] (n : ℕ∞) : Grading (NF.parity K n) ℤ where
  comp g := (NF.Gam K n 0).comp g
  isGrading := (NF.Gam K n 0).isGrading
  parity g := (NF.Gam K n 0).parity g

/-- `NFZ.Gam` is the grading `Γ(0)` of Section 1.2. -/
theorem Gam_comp (K : Type*) [Field K] (n : ℕ∞) (g : ℤ) :
    (Gam K n).comp g = (NF.Gam K n 0).comp g := rfl

/-- The labels of the variables: the degrees `c ∈ ℤ` (even variables). -/
abbrev Lab : Labels ℤ := evenLabels ℤ

/-- The parity of the variables (all even). -/
abbrev PL : Lab.Var → ZMod 2 := fun x => Lab.par x.1

instance : DecidableEq Lab.Var := inferInstanceAs (DecidableEq (ℤ × ℕ))

/-- The degree of a variable. -/
def deg (z : Lab.Var) : ℤ := z.1

/-- The degree `|M|_Γ` of a multiset of variables. -/
def mdeg (M : Multiset Lab.Var) : ℤ := (M.map deg).sum

/-- The variable `x_i^{(c)}` of degree `c`. -/
noncomputable def xv (K : Type*) [Field K] (c : ℤ) (i : ℕ) : Lab.F K := FreeZ.var K _ (c, i)

/-- Section 2.1: `R_{a,b} = b x^{(a)} y^{(b)} - a y^{(b)} x^{(a)}`, where `x = x_0^{(a)}`,
`y = x_1^{(b)}`. -/
noncomputable def R (K : Type*) [Field K] (a b : ℤ) : Lab.F K :=
  (b : K) • (xv K a 0 * xv K b 1) - (a : K) • (xv K b 1 * xv K a 0)

/-- Section 2.1: the generators of `I_n`: `x^{(c)}`, `c ∈ ℤ ∖ {1, …, n}`, and `R_{a,b}`,
`1 ≤ a ≤ b`, `a + b ≤ n`. -/
def gens (K : Type*) [Field K] (n : ℕ) : Set (Lab.F K) :=
  {f | ∃ c : ℤ, (c < 1 ∨ (n : ℤ) < c) ∧ f = xv K c 0} ∪
    {f | ∃ a b : ℤ, 1 ≤ a ∧ a ≤ b ∧ a + b ≤ n ∧ f = R K a b}

/-- Section 2.1: `I_n = ⟨x^{(c)} (c ∉ {1, …, n}), R_{a,b} (1 ≤ a ≤ b, a + b ≤ n)⟩^T`. -/
noncomputable def I (K : Type*) [Field K] (n : ℕ) : Submodule K (Lab.F K) :=
  Lab.tIdeal (gens K n)

/-- `T_ℤ(NF_n)`. -/
noncomputable abbrev T (K : Type*) [Field K] (n : ℕ) : Submodule K (Lab.F K) := Lab.TG (Gam K n)

/-- The right-normed monomial `[y_1 y_2 ⋯ y_m]` of a list of variables (`0` for `m = 0`). -/
noncomputable def rn (K : Type*) [Field K] : List Lab.Var → Lab.F K
  | [] => 0
  | y :: l => FreeZ.basis K _ (y, l)

/-- Lemma 8 (`lem:prop`): `c(M)`, the right-normed monomial in the elements of `M` written in a
fixed linear order `o` of the variables. -/
noncomputable def cM (K : Type*) [Field K] (o : LinearOrder Lab.Var) (M : Multiset Lab.Var) :
    Lab.F K :=
  rn K (M.sort (· ≤ ·))

/-- The structure constants of right-normed monomials in `e_{k_1}, …, e_{k_m}`:
`[e_{k_1} ⋯ e_{k_m}] = cNat (k_1, …, k_m) e_{k_1 + ⋯ + k_m}`. -/
def cNat : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | k :: b :: l => (k + (b :: l).sum - 1).choose (b :: l).sum * cNat (b :: l)

/-- The multisets `M` of Theorem 9 (C): degrees in `{1, …, n}`, `|M|_Γ ≤ n` (and `M ≠ ∅`). -/
def Idx (n : ℕ) : Type :=
  {M : Multiset Lab.Var // (∀ z ∈ M, 1 ≤ deg z ∧ deg z ≤ n) ∧ M ≠ 0 ∧ mdeg M ≤ n}

/-- The characteristic condition: `1, …, n` are non-zero in `K` (characteristic `0` or `p > n`). -/
def CharOK (K : Type*) [Field K] (n : ℕ) : Prop := ∀ k : ℕ, 0 < k → k ≤ n → (k : K) ≠ 0

variable {K : Type*} [Field K]

theorem charOK_of_charZero [CharZero K] (n : ℕ) : CharOK K n :=
  fun _ hk _ => Nat.cast_ne_zero.2 (by omega)

theorem charOK_of_charP (p : ℕ) [CharP K p] {n : ℕ} (hp : n < p) : CharOK K n := by
  intro k hk hkn h
  rw [CharP.cast_eq_zero_iff K p] at h
  have := Nat.le_of_dvd hk h
  omega

theorem CharOK.int {n : ℕ} (hK : CharOK K n) {c : ℤ} (h1 : 1 ≤ c) (h2 : c ≤ n) : (c : K) ≠ 0 := by
  have := hK c.toNat (by omega) (by omega)
  rwa [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)] at this

theorem CharOK.factorial {n : ℕ} (hK : CharOK K n) {N : ℕ} (hN : N ≤ n) :
    (N.factorial : K) ≠ 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (hK _ (by omega) hN) (ih (by omega))

theorem CharOK.choose {n : ℕ} (hK : CharOK K n) {N k : ℕ} (hk : k ≤ N) (hN : N ≤ n) :
    (N.choose k : K) ≠ 0 := by
  intro h
  have h' := Nat.choose_mul_factorial_mul_factorial hk
  have := congrArg (fun t : ℕ => (t : K)) h'
  simp only [Nat.cast_mul, h, zero_mul] at this
  exact hK.factorial hN this.symm

/-! ### Auxiliary facts on `F` -/

theorem mem_parity_zero (f : Lab.F K) : f ∈ Lab.parity K 0 := by
  have : (⊤ : Submodule K (Lab.F K)) ≤ Lab.parity K 0 := by
    rw [← (FreeZ.basis K _).span_eq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    refine FreeZ.basis_mem_wordSpan w ?_
    simp [parSum, Lab, evenLabels]
  exact this Submodule.mem_top

theorem evalLin_xv {A : Type*} [NonUnitalNonAssocRing A] [Module K A] (a : Lab.Var → A)
    (c : ℤ) (i : ℕ) : FreeZ.evalLin _ a (xv K c i) = a (c, i) := by
  rw [xv, FreeZ.var, FreeZ.evalLin_basis]
  rfl

theorem rn_cons (y : Lab.Var) {L : List Lab.Var} (hL : L ≠ []) :
    rn K (y :: L) = FreeZ.var K _ y * rn K L := by
  cases L with
  | nil => exact absurd rfl hL
  | cons b l =>
    simp only [rn]
    rw [FreeZ.basis_eq_rnorm, FreeZ.basis_eq_rnorm, List.map_cons, rnorm_cons]

theorem mdeg_coe (L : List Lab.Var) : mdeg (L : Multiset Lab.Var) = (L.map deg).sum := by
  simp [mdeg]

theorem wordSpan_mono {p q : List Lab.Var → Prop} (h : ∀ l, p l → q l) :
    FreeZ.wordSpan K (fun x : Lab.Var => Lab.par x.1) p ≤ FreeZ.wordSpan K _ q :=
  FreeZ.wordSpan_le fun w hw => FreeZ.basis_mem_wordSpan w (h _ hw)

theorem mul_mem_multi {M N : Multiset Lab.Var} {f g : Lab.F K} (hf : f ∈ FreeZ.multi K _ M)
    (hg : g ∈ FreeZ.multi K _ N) : f * g ∈ FreeZ.multi K _ (M + N) := by
  have key : ∀ w : Lab.Var × List Lab.Var, ((w.1 :: w.2 : List _) : Multiset _) = M →
      FreeZ.basis K _ w * g ∈ FreeZ.multi K _ (M + N) := by
    intro w hw
    have : FreeZ.multi K PL N ≤ (FreeZ.multi K PL (M + N)).comap
        (LinearMap.mulLeft K (FreeZ.basis K PL w)) := by
      refine FreeZ.wordSpan_le fun w' hw' => ?_
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
      refine wordSpan_mono (K := K) (fun l hl => ?_) (FreeZ.basis_mul_basis_mem w w')
      rw [Multiset.coe_eq_coe.2 hl, ← Multiset.coe_add, hw]
      exact congrArg _ hw'
    exact this hg
  have : FreeZ.multi K PL M ≤ (FreeZ.multi K PL (M + N)).comap (LinearMap.mulRight K g) :=
    FreeZ.wordSpan_le key
  exact this hf

theorem rn_mem_multi' (L : List Lab.Var) : rn K L ∈ FreeZ.multi K _ (L : Multiset Lab.Var) := by
  cases L with
  | nil => exact Submodule.zero_mem _
  | cons y l => exact FreeZ.basis_mem_wordSpan (y, l) rfl

theorem rn_mem_comp (L : List Lab.Var) :
    rn K L ∈ (Lab.grading K).comp (mdeg (L : Multiset Lab.Var)) := by
  cases L with
  | nil => exact Submodule.zero_mem _
  | cons y l =>
    refine FreeZ.basis_mem_wordSpan (par := fun x : Lab.Var => Lab.par x.1)
      (p := fun l => (l.map fun x : Lab.Var => Lab.deg x.1).sum = _) (y, l) ?_
    rw [mdeg_coe]
    rfl

theorem multi_le_comp (M : Multiset Lab.Var) :
    FreeZ.multi K _ M ≤ (Lab.grading K).comp (mdeg M) := by
  refine FreeZ.wordSpan_le fun w hw => ?_
  have hw : ((w.1 :: w.2 : List _) : Multiset _) = M := hw
  have := rn_mem_comp (K := K) (w.1 :: w.2)
  rwa [hw] at this

theorem multiProj_self {M : Multiset Lab.Var} {f : Lab.F K} (hf : f ∈ FreeZ.multi K _ M) :
    FreeZ.multiProj K _ M f = f := by
  have : FreeZ.multi K PL M ≤ LinearMap.ker (FreeZ.multiProj K PL M - LinearMap.id) := by
    refine FreeZ.wordSpan_le fun w hw => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, FreeZ.multiProj, Basis.constr_basis]
    simp [hw]
  have h := this hf
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h

theorem multiProj_ne {M N : Multiset Lab.Var} (hMN : N ≠ M) {f : Lab.F K}
    (hf : f ∈ FreeZ.multi K _ N) : FreeZ.multiProj K _ M f = 0 := by
  have : FreeZ.multi K PL N ≤ LinearMap.ker (FreeZ.multiProj K PL M) := by
    refine FreeZ.wordSpan_le fun w hw => ?_
    have hw : ((w.1 :: w.2 : List _) : Multiset _) = N := hw
    rw [LinearMap.mem_ker, FreeZ.multiProj, Basis.constr_basis]
    simp [hw, hMN]
  exact this hf

/-! ### The grading `Γ(0)` -/

theorem Gam_comp_eq (n : ℕ∞) (g : ℤ) : (Gam K n).comp g = K ∙ (e g.toNat : NF K n) := by
  change Chain.comp K _ n 0 g = _
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨k, hk, rfl⟩
    have hk' : (k : ℤ) = g := hk
    rw [← hk', Int.toNat_natCast]
    exact Submodule.mem_span_singleton_self _
  · rw [Submodule.span_singleton_le_iff_mem]
    rcases le_or_gt 0 g with h | h
    · refine Submodule.subset_span ⟨g.toNat, ?_, rfl⟩
      change ((g.toNat : ℕ) : ℤ) = g
      exact Int.toNat_of_nonneg h
    · rw [show g.toNat = 0 by omega, Chain.e_eq_zero (Or.inl rfl)]
      exact Submodule.zero_mem _

theorem mem_Gam_comp_iff {n : ℕ∞} {g : ℤ} {u : NF K n} :
    u ∈ (Gam K n).comp g ↔ ∃ s : K, u = s • e g.toNat := by
  rw [Gam_comp_eq, Submodule.mem_span_singleton]
  exact ⟨fun ⟨s, h⟩ => ⟨s, h.symm⟩, fun ⟨s, h⟩ => ⟨s, h.symm⟩⟩

theorem e_toNat_ne_zero_iff (n : ℕ) (c : ℤ) : (e c.toNat : NF K n) ≠ 0 ↔ 1 ≤ c ∧ c ≤ n := by
  constructor
  · intro h
    by_contra hc
    refine h (Chain.e_eq_zero ?_)
    rcases le_or_gt c 0 with h0 | h0
    · left; omega
    · right; exact_mod_cast (show n < c.toNat by omega)
  · rintro ⟨h1, h2⟩
    exact Chain.e_ne_zero (by omega) (by exact_mod_cast (show c.toNat ≤ n by omega))

/-- Section 2.1: the grading `Γ(0)` of `NF_n` has support `{1, …, n}`. -/
theorem Gam_supp (n : ℕ) :
    Supp (Gam K n) = {s : ℤ × ZMod 2 | 1 ≤ s.1 ∧ s.1 ≤ (n : ℤ) ∧ s.2 = 0} := by
  ext ⟨g, p⟩
  rw [mem_Supp_trivialParity, Gam_comp_eq, Ne, Submodule.span_singleton_eq_bot, ← Ne,
    e_toNat_ne_zero_iff]
  simp only [Set.mem_ofPred_eq]
  tauto

/-- Section 2.1: `NF_n` has a non-zero component of degree `c` iff `c ∈ {1, …, n}`. -/
theorem Gam_comp_ne_bot_iff (n : ℕ) (c : ℤ) : (Gam K n).comp c ≠ ⊥ ↔ 1 ≤ c ∧ c ≤ n := by
  rw [Gam_comp_eq, Ne, Submodule.span_singleton_eq_bot, ← Ne, e_toNat_ne_zero_iff]

/-- Section 2.1: every homogeneous component of `Γ(0)` is one-dimensional. -/
theorem finrank_Gam_comp (n : ℕ) {c : ℤ} (h1 : 1 ≤ c) (h2 : c ≤ n) :
    finrank K ((Gam K n).comp c) = 1 := by
  rw [Gam_comp_eq]
  exact finrank_span_singleton ((e_toNat_ne_zero_iff n c).2 ⟨h1, h2⟩)

theorem Gam_comp_eq_bot (n : ℕ) {c : ℤ} (hc : c < 1 ∨ (n : ℤ) < c) : (Gam K n).comp c = ⊥ := by
  by_contra h
  have := (Gam_comp_ne_bot_iff n c).1 h
  omega

/-- `deg (e_a e_b) = a + b` and `b e_a e_b = a e_b e_a` (`eq:ratio`). -/
theorem e_toNat_mul (n : ℕ∞) (a b : ℤ) :
    (b : K) • ((e a.toNat : NF K n) * e b.toNat) = (a : K) • (e b.toNat * e a.toNat) := by
  rcases le_or_gt a 0 with ha | ha
  · rw [show a.toNat = 0 by omega, Chain.e_eq_zero (Or.inl rfl), zero_mul, mul_zero, smul_zero,
      smul_zero]
  rcases le_or_gt b 0 with hb | hb
  · rw [show b.toNat = 0 by omega, Chain.e_eq_zero (Or.inl rfl), zero_mul, mul_zero, smul_zero,
      smul_zero]
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, a = i := ⟨a.toNat, (Int.toNat_of_nonneg ha.le).symm⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, b = j := ⟨b.toNat, (Int.toNat_of_nonneg hb.le).symm⟩
  have hi : 1 ≤ i := by omega
  have hj : 1 ≤ j := by omega
  rw [Int.toNat_natCast, Int.toNat_natCast, NF.e_mul_e K n hi hj, NF.e_mul_e K n hj hi, smul_smul,
    smul_smul, Int.cast_natCast, Int.cast_natCast, add_comm j i]
  have h := (IntegralModel.eq_ratio hi hj).1
  have h' : j * (i + j - 1).choose j = i * (i + j - 1).choose i := by exact_mod_cast h
  have h'' := congrArg (fun t : ℕ => (t : K)) h'
  push_cast at h''
  rw [h'']

/-! ### The identities `R_{a,b}` -/

/-- Section 2.1: by `eq:ratio`, `R_{a,b}` is a graded identity of `NF_n` for all `a, b`. -/
theorem R_mem_TG (n : ℕ∞) (a b : ℤ) : R K a b ∈ Lab.TG (Gam K n) := by
  intro v hv
  have hP : ∀ x, v x ∈ NF.parity K n (Lab.par x.1) := fun x => (hv x).2
  obtain ⟨s, hs⟩ := mem_Gam_comp_iff.1 (hv (a, 0)).1
  obtain ⟨t, ht⟩ := mem_Gam_comp_iff.1 (hv (b, 1)).1
  rw [R, map_sub, map_smul, map_smul, FreeZ.evalLin_mul (NF.isZinbielSuperalgebra K n) hP,
    FreeZ.evalLin_mul (NF.isZinbielSuperalgebra K n) hP, evalLin_xv, evalLin_xv]
  change (b : K) • (v (a, 0) * v (b, 1)) - (a : K) • (v (b, 1) * v (a, 0)) = 0
  have hs' : v (a, 0) = s • e a.toNat := hs
  have ht' : v (b, 1) = t • e b.toNat := ht
  rw [hs', ht', smul_mul_smul_comm, smul_mul_smul_comm, smul_comm (b : K), smul_comm (a : K),
    mul_comm t s, e_toNat_mul, sub_self]

/-- Section 2.1: if `a + b > n`, both monomials of `R_{a,b}` are graded identities. -/
theorem mul_mem_TG_of_lt (n : ℕ) {a b : ℤ} (h : (n : ℤ) < a + b) :
    xv K a 0 * xv K b 1 ∈ T K n ∧ xv K b 1 * xv K a 0 ∈ T K n := by
  have key : ∀ (a b : ℤ) (i j : ℕ), (n : ℤ) < a + b → xv K a i * xv K b j ∈ T K n := by
    intro a b i j h v hv
    have hP : ∀ x, v x ∈ NF.parity K n (Lab.par x.1) := fun x => (hv x).2
    rw [FreeZ.evalLin_mul (NF.isZinbielSuperalgebra K n) hP, evalLin_xv, evalLin_xv]
    have := (Gam K n).isGrading.mul_mem (hv (a, i)).1 (hv (b, j)).1
    rwa [show Lab.deg (a, i).1 + Lab.deg (b, j).1 = a + b from rfl, Gam_comp_eq_bot n (Or.inr h),
      Submodule.mem_bot] at this
  exact ⟨key a b 0 1 h, key b a 1 0 (by omega)⟩

/-- Theorem 9 (`thm:NFZ`), proof of (A): `I_n ⊆ T_ℤ(NF_n)`. -/
theorem I_le_T (n : ℕ) : I K n ≤ T K n := by
  refine Lab.tIdeal_le (Lab.isTIdeal_TG (NF.isZinbielSuperalgebra K n) _) ?_
  rintro _ (⟨c, hc, rfl⟩ | ⟨a, b, -, -, -, rfl⟩)
  · refine Lab.var_mem_TG _ _ ?_
    rw [Gam_supp]
    rintro ⟨h1, h2, -⟩
    change 1 ≤ c at h1
    change c ≤ (n : ℤ) at h2
    omega
  · exact R_mem_TG n a b

theorem isTIdeal_I (n : ℕ) : Lab.IsTIdeal (I K n) := Lab.isTIdeal_tIdeal _

/-- A graded endomorphism of `F` with the prescribed images of two variables. -/
theorem exists_endo₂ {x y : Lab.Var} (hxy : x ≠ y) {u v : Lab.F K}
    (hu : u ∈ (Lab.grading K).comp (deg x)) (hv : v ∈ (Lab.grading K).comp (deg y)) :
    ∃ φ : Lab.F K →ₙₐ[K] Lab.F K, Lab.IsGradedHom (Lab.grading K) φ ∧
      φ (FreeZ.var K _ x) = u ∧ φ (FreeZ.var K _ y) = v := by
  obtain ⟨φ, hφ, hφv⟩ := Lab.exists_endo (K := K)
    (fun z => if z = x then u else if z = y then v else FreeZ.var K _ z) (fun z => by
      by_cases h1 : z = x
      · subst h1; simp only [↓reduceIte]; exact ⟨hu, mem_parity_zero u⟩
      by_cases h2 : z = y
      · subst h2; simp only [h1, ↓reduceIte]; exact ⟨hv, mem_parity_zero v⟩
      simp only [h1, h2, ↓reduceIte]
      exact Lab.var_mem_comp z)
  refine ⟨φ, hφ, ?_, ?_⟩
  · rw [hφv]; simp
  · rw [hφv]; simp [Ne.symm hxy]

/-! ### Lemma 8 (`lem:prop`) -/

/-- Proof of Lemma 8 (`lem:prop`), (C1): if `u` is homogeneous of degree `a ∉ {1, …, n}`, then
`ū = 0` in `F / I_n`. -/
theorem C1 (n : ℕ) {a : ℤ} (ha : a < 1 ∨ (n : ℤ) < a) {u : Lab.F K}
    (hu : u ∈ (Lab.grading K).comp a) : u ∈ I K n := by
  obtain ⟨φ, hφ, hφx, -⟩ := exists_endo₂ (K := K) (x := (a, 0)) (y := (a, 1))
    (fun h => absurd (congrArg Prod.snd h) (by norm_num)) hu (Submodule.zero_mem _)
  have h1 : xv K a 0 ∈ I K n := Lab.subset_tIdeal _ (Or.inl ⟨a, ha, rfl⟩)
  have := (isTIdeal_I n).stable φ hφ _ h1
  rwa [xv, hφx] at this

/-- Proof of Lemma 8 (`lem:prop`), (C2): for `a + b > n` both sides vanish. -/
theorem C2_vanish (n : ℕ) {a b : ℤ} (hab : (n : ℤ) < a + b) {u v : Lab.F K}
    (hu : u ∈ (Lab.grading K).comp a) (hv : v ∈ (Lab.grading K).comp b) :
    u * v ∈ I K n ∧ v * u ∈ I K n :=
  ⟨C1 n (Or.inr hab) ((Lab.grading K).isGrading.mul_mem hu hv),
    C1 n (Or.inr (by omega)) ((Lab.grading K).isGrading.mul_mem hv hu)⟩

/-- Proof of Lemma 8 (`lem:prop`), (C2): if `u, v` are homogeneous of degrees `a, b ≥ 1`, then
`b ū v̄ = a v̄ ū` in `F / I_n`. -/
theorem C2 (n : ℕ) {a b : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) {u v : Lab.F K}
    (hu : u ∈ (Lab.grading K).comp a) (hv : v ∈ (Lab.grading K).comp b) :
    (b : K) • (u * v) - (a : K) • (v * u) ∈ I K n := by
  rcases le_or_gt (a + b) n with hn | hn
  · rcases le_total a b with hab | hab
    · obtain ⟨φ, hφ, hφx, hφy⟩ := exists_endo₂ (K := K) (x := (a, 0)) (y := (b, 1))
        (fun h => absurd (congrArg Prod.snd h) (by norm_num)) hu hv
      have h1 : R K a b ∈ I K n := Lab.subset_tIdeal _ (Or.inr ⟨a, b, ha, hab, hn, rfl⟩)
      have := (isTIdeal_I n).stable φ hφ _ h1
      rwa [R, map_sub, map_smul, map_smul, map_mul, map_mul, xv, xv, hφx, hφy] at this
    · obtain ⟨φ, hφ, hφx, hφy⟩ := exists_endo₂ (K := K) (x := (b, 0)) (y := (a, 1))
        (fun h => absurd (congrArg Prod.snd h) (by norm_num)) hv hu
      have h1 : R K b a ∈ I K n := Lab.subset_tIdeal _ (Or.inr ⟨b, a, hb, hab, by omega, rfl⟩)
      have := (isTIdeal_I n).stable φ hφ _ h1
      rw [R, map_sub, map_smul, map_smul, map_mul, map_mul, xv, xv, hφx, hφy] at this
      have := Submodule.neg_mem _ this
      rwa [neg_sub] at this
  · obtain ⟨h1, h2⟩ := C2_vanish n hn hu hv
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

/-- Proof of Lemma 8 (`lem:prop`): `Wx ∈ y_0 F_{M ∖ {y_0}}` for `W = y_0` and for
`W = y_0 W'` (by the Zinbiel identity). -/
theorem lem_prop_step_Wx (y₀ x : Lab.Var) (l : List Lab.Var) :
    rn K (y₀ :: l) * FreeZ.var K _ x ∈
      (FreeZ.multi K _ (x ::ₘ (l : Multiset Lab.Var))).map
        (LinearMap.mulLeft K (FreeZ.var K _ y₀)) := by
  have hZ : IsZinbiel (Lab.F K) := FreeZ.isZinbiel K Lab.Var
  cases l with
  | nil =>
    refine ⟨FreeZ.var K _ x, FreeZ.basis_mem_wordSpan (x, []) rfl, ?_⟩
    rfl
  | cons b l =>
    rw [rn_cons y₀ (List.cons_ne_nil b l), hZ]
    refine ⟨rn K (b :: l) * FreeZ.var K _ x + FreeZ.var K _ x * rn K (b :: l), ?_, ?_⟩
    · have h1 := mul_mem_multi (rn_mem_multi' (K := K) (b :: l))
        (FreeZ.basis_mem_wordSpan (par := PL) (x, []) rfl)
      have h2 := mul_mem_multi (FreeZ.basis_mem_wordSpan (par := PL) (x, []) rfl)
        (rn_mem_multi' (K := K) (b :: l))
      have e1 : ((b :: l : List Lab.Var) : Multiset _) + (([x] : List Lab.Var) : Multiset _) =
          x ::ₘ ((b :: l : List Lab.Var) : Multiset _) := by
        rw [add_comm]; rfl
      have e2 : (([x] : List Lab.Var) : Multiset _) + ((b :: l : List Lab.Var) : Multiset _) =
          x ::ₘ ((b :: l : List Lab.Var) : Multiset _) := rfl
      rw [e1] at h1
      rw [e2] at h2
      exact Submodule.add_mem _ h1 h2
    · rw [LinearMap.mulLeft_apply, mul_add]

/-- Proof of Lemma 8 (`lem:prop`): by (C2), `x̄ W̄ = λ W̄ x̄` with `λ = deg x / deg W` (when
`deg W ≠ 0` in `K`). -/
theorem lem_prop_step_ratio (n : ℕ) (x y : Lab.Var) (l : List Lab.Var)
    (hx : 1 ≤ deg x) (hl : ∀ z ∈ y :: l, 1 ≤ deg z) (hW : ((mdeg (y :: l : List _)) : K) ≠ 0) :
    FreeZ.var K _ x * rn K (y :: l) -
      ((deg x : K) / (mdeg (y :: l : List _) : K)) • (rn K (y :: l) * FreeZ.var K _ x) ∈ I K n := by
  have hW1 : 1 ≤ mdeg (y :: l : List _) := by
    rw [mdeg_coe, List.map_cons, List.sum_cons]
    have : 0 ≤ (l.map deg).sum := List.sum_nonneg (by
      intro c hc
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hc
      have := hl z (List.mem_cons_of_mem _ hz)
      omega)
    have := hl y (List.mem_cons_self ..)
    omega
  have h := C2 (K := K) n hx hW1 (Lab.var_mem_comp (K := K) x).1 (rn_mem_comp (y :: l))
  have h' := Submodule.smul_mem _ ((mdeg (y :: l : List _) : K))⁻¹ h
  convert h' using 1
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hW, one_smul, smul_smul, div_eq_inv_mul]

/-- Proof of Lemma 8 (`lem:prop`), induction step: `x c(M ∖ {x}) ∈ y_0 F_{M ∖ {y_0}} + I_n`, where
`y_0` is the first letter of `c(M) = [y_0 ⋯]`. -/
theorem lem_prop_step {n : ℕ} (hK : CharOK K n) {y₀ x : Lab.Var} {L' : List Lab.Var}
    (hx : x ∈ y₀ :: L') (hdeg : ∀ z ∈ y₀ :: L', 1 ≤ deg z ∧ deg z ≤ n) :
    FreeZ.var K _ x * rn K ((y₀ :: L').erase x) ∈
      (FreeZ.multi K _ (L' : Multiset Lab.Var)).map (LinearMap.mulLeft K (FreeZ.var K _ y₀)) ⊔
        I K n := by
  by_cases hxy : x = y₀
  · subst hxy
    rw [List.erase_cons_head]
    exact Submodule.mem_sup_left ⟨rn K L', rn_mem_multi' L', rfl⟩
  have hxL' : x ∈ L' := (List.mem_cons.1 hx).resolve_left hxy
  rw [List.erase_cons_tail (by simpa using Ne.symm hxy)]
  have hdx := hdeg x hx
  have hl : ∀ z ∈ y₀ :: L'.erase x, 1 ≤ deg z := fun z hz => (hdeg z (by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_of_mem_erase hz))).1
  have hW1 : 1 ≤ mdeg (y₀ :: L'.erase x : List _) := by
    rw [mdeg_coe, List.map_cons, List.sum_cons]
    have : 0 ≤ ((L'.erase x).map deg).sum := List.sum_nonneg (by
      intro c hc
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hc
      have := hl z (List.mem_cons_of_mem _ hz)
      omega)
    have := hl y₀ (List.mem_cons_self ..)
    omega
  rcases le_or_gt (mdeg (y₀ :: L'.erase x : List _)) n with hle | hlt
  · have hK' := hK.int hW1 hle
    have h1 := lem_prop_step_ratio (K := K) n x y₀ (L'.erase x) hdx.1 hl hK'
    have h2 := lem_prop_step_Wx (K := K) y₀ x (L'.erase x)
    rw [← Multiset.coe_erase, Multiset.cons_erase (Multiset.mem_coe.2 hxL')] at h2
    rw [← sub_add_cancel (FreeZ.var K _ x * rn K (y₀ :: L'.erase x))
      (((deg x : K) / (mdeg (y₀ :: L'.erase x : List _) : K)) •
        (rn K (y₀ :: L'.erase x) * FreeZ.var K _ x))]
    exact Submodule.add_mem _ (Submodule.mem_sup_right h1)
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ h2))
  · exact Submodule.mem_sup_right ((isTIdeal_I n).mul_left _ _
      (C1 n (Or.inr hlt) (rn_mem_comp _)))

/-- Lemma 8 (`lem:prop`), for every arrangement `L` of `M`: `F_M ⊆ K [L] + I_n`. -/
theorem lem_prop_list {n : ℕ} (hK : CharOK K n) {L : List Lab.Var}
    (hdeg : ∀ z ∈ L, 1 ≤ deg z ∧ deg z ≤ n) :
    FreeZ.multi K _ (L : Multiset Lab.Var) ≤ K ∙ rn K L ⊔ I K n := by
  suffices H : ∀ (m : ℕ) (L : List Lab.Var), L.length = m → (∀ z ∈ L, 1 ≤ deg z ∧ deg z ≤ n) →
      FreeZ.multi K PL (L : Multiset Lab.Var) ≤ K ∙ rn K L ⊔ I K n from H _ L rfl hdeg
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro L hm hdeg
  refine FreeZ.wordSpan_le fun w hw => ?_
  obtain ⟨x, l⟩ := w
  have hw : ((x :: l : List Lab.Var) : Multiset Lab.Var) = L := hw
  have hxL : x ∈ L := Multiset.mem_coe.1 (hw ▸ Multiset.mem_coe.2 (List.mem_cons_self ..))
  have hlen : (x :: l).length = L.length := (Multiset.coe_eq_coe.1 hw).length_eq
  cases l with
  | nil =>
    have hL : L = [x] := Multiset.coe_eq_singleton.1 hw.symm
    subst hL
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  | cons b l'' =>
    obtain ⟨y₀, L', rfl⟩ : ∃ y L', L = y :: L' := List.exists_cons_of_ne_nil (by
      rintro rfl; simp at hlen)
    have hL'ne : L' ≠ [] := by rintro rfl; simp at hlen
    have hl : ((b :: l'' : List Lab.Var) : Multiset Lab.Var) = ↑((y₀ :: L').erase x) := by
      rw [← Multiset.coe_erase, ← hw, Multiset.coe_eq_coe.2 (List.Perm.refl _)]
      simp
    have hlen' : ((y₀ :: L').erase x).length < m := by
      rw [List.length_erase_of_mem hxL, ← hm]; simp
    have hW : FreeZ.basis K PL (b, l'') ∈ K ∙ rn K ((y₀ :: L').erase x) ⊔ I K n := by
      refine ih _ hlen' _ rfl (fun z hz => hdeg z (List.mem_of_mem_erase hz)) ?_
      rw [← hl]
      exact FreeZ.basis_mem_wordSpan (b, l'') rfl
    have hx2 : FreeZ.basis K PL (x, b :: l'') =
        FreeZ.var K _ x * FreeZ.basis K PL (b, l'') := rn_cons x (List.cons_ne_nil b l'')
    rw [hx2]
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 hW
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hp
    rw [← hpq, mul_add, mul_smul_comm]
    refine Submodule.add_mem _ (Submodule.smul_mem _ c ?_)
      (Submodule.mem_sup_right ((isTIdeal_I n).mul_left _ _ hq))
    have hle : (FreeZ.multi K PL (L' : Multiset Lab.Var)).map
        (LinearMap.mulLeft K (FreeZ.var K PL y₀)) ≤ K ∙ rn K (y₀ :: L') ⊔ I K n := ?_
    · exact sup_le hle le_sup_right (lem_prop_step hK hxL hdeg)
    rintro _ ⟨f, hf, rfl⟩
    have hf' := ih L'.length (by rw [← hm]; simp) L' rfl
      (fun z hz => hdeg z (List.mem_cons_of_mem _ hz)) hf
    obtain ⟨p', hp', q', hq', rfl⟩ := Submodule.mem_sup.1 hf'
    obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hp'
    rw [LinearMap.mulLeft_apply, mul_add, mul_smul_comm, ← rn_cons y₀ hL'ne]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_right ((isTIdeal_I n).mul_left _ _ hq'))

/-- Lemma 8 (`lem:prop`): `F_M ⊆ K c(M) + I_n` (over a field of characteristic `0` or `p > n`). -/
theorem lem_prop_of {n : ℕ} (hK : CharOK K n) (o : LinearOrder Lab.Var) {M : Multiset Lab.Var}
    (hdeg : ∀ z ∈ M, 1 ≤ deg z ∧ deg z ≤ n) :
    FreeZ.multi K _ M ≤ K ∙ cM K o M ⊔ I K n := by
  let _ : LinearOrder Lab.Var := o
  have := lem_prop_list hK (L := M.sort (· ≤ ·)) (fun z hz => hdeg z ((Multiset.mem_sort _).1 hz))
  rwa [Multiset.sort_eq] at this

/-- Lemma 8 (`lem:prop`): `F_M ⊆ ℂ c(M) + I_n`. -/
theorem lem_prop {n : ℕ} (o : LinearOrder Lab.Var) {M : Multiset Lab.Var}
    (hdeg : ∀ z ∈ M, 1 ≤ deg z ∧ deg z ≤ n) :
    FreeZ.multi ℂ _ M ≤ ℂ ∙ cM ℂ o M ⊔ I ℂ n :=
  lem_prop_of (charOK_of_charZero n) o hdeg

/-- Lemma 8 (`lem:prop`) outside its hypothesis: if some element of `M` has a degree outside
`{1, …, n}`, then `F_M ⊆ I_n`. -/
theorem lem_prop_of_not (n : ℕ) {M : Multiset Lab.Var}
    (h : ∃ z ∈ M, deg z < 1 ∨ (n : ℤ) < deg z) : FreeZ.multi K _ M ≤ I K n := by
  obtain ⟨z, hzM, hz⟩ := h
  have hzI : FreeZ.var K PL z ∈ I K n := C1 n hz (Lab.var_mem_comp (K := K) z).1
  refine FreeZ.wordSpan_le fun w hw => ?_
  have hw : ((w.1 :: w.2 : List Lab.Var) : Multiset Lab.Var) = M := hw
  exact FreeZ.basis_mem_of_letter _ (isTIdeal_I n).mul_left (isTIdeal_I n).mul_right hzI
    (Multiset.mem_coe.1 (hw ▸ hzM))

/-! ### Theorem 9 (`thm:NFZ`) -/

theorem rnorm_e_cNat (n : ℕ∞) (k : ℕ) (ks : List ℕ) (hk : ∀ a ∈ k :: ks, 1 ≤ a) :
    rnorm (e k : NF K n) (ks.map e) = (cNat (k :: ks) : K) • e (k :: ks).sum := by
  induction ks generalizing k with
  | nil => simp [cNat]
  | cons b ks ih =>
    have hb : ∀ a ∈ b :: ks, 1 ≤ a := fun a ha => hk a (List.mem_cons_of_mem _ ha)
    have hs : 1 ≤ (b :: ks).sum :=
      le_trans (hb b (List.mem_cons_self ..)) (List.le_sum_of_mem (List.mem_cons_self ..))
    rw [List.map_cons, rnorm_cons, ih b hb, mul_smul_comm,
      NF.e_mul_e K n (hk k (List.mem_cons_self ..)) hs, smul_smul, List.sum_cons (a := k)]
    simp only [cNat]
    rw [Nat.cast_mul, mul_comm]

theorem toNat_mdeg (L : List Lab.Var) (hL : ∀ z ∈ L, 0 ≤ deg z) :
    (L.map fun z => (deg z).toNat).sum = (mdeg (L : Multiset Lab.Var)).toNat := by
  have : ∀ L : List Lab.Var, (∀ z ∈ L, 0 ≤ deg z) →
      (((L.map fun z => (deg z).toNat).sum : ℕ) : ℤ) = (L.map deg).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons y l ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      rw [ih (fun z hz => hL z (List.mem_cons_of_mem _ hz)),
        Int.toNat_of_nonneg (hL y (List.mem_cons_self ..))]
  rw [mdeg_coe, ← this L hL, Int.toNat_natCast]

theorem one_le_mdeg {L : List Lab.Var} (hL : L ≠ []) (hdeg : ∀ z ∈ L, 1 ≤ deg z) :
    1 ≤ mdeg (L : Multiset Lab.Var) := by
  obtain ⟨y, l, rfl⟩ := List.exists_cons_of_ne_nil hL
  rw [mdeg_coe, List.map_cons, List.sum_cons]
  have : 0 ≤ (l.map deg).sum := List.sum_nonneg (by
    intro c hc
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hc
    have := hdeg z (List.mem_cons_of_mem _ hz)
    omega)
  have := hdeg y (List.mem_cons_self ..)
  omega

theorem admissible_e (n : ℕ∞) :
    Lab.Admissible (Gam K n) (fun z : Lab.Var => (e (deg z).toNat : NF K n)) := by
  intro z
  refine ⟨mem_Gam_comp_iff.2 ⟨1, (one_smul _ _).symm⟩, ?_⟩
  change _ ∈ trivialParity K (NF K n) 0
  simp [trivialParity]

/-- Proof of Theorem 9 (`thm:NFZ`), (A): substituting `e_{deg x}` for every variable `x` maps a
right-normed monomial `[L]` to `c e_{|L|_Γ}`. -/
theorem eval_rn (n : ℕ∞) (L : List Lab.Var) (hL : ∀ z ∈ L, 1 ≤ deg z) :
    FreeZ.evalLin _ (fun z : Lab.Var => (e (deg z).toNat : NF K n)) (rn K L) =
      (cNat (L.map fun z => (deg z).toNat) : K) • e (mdeg (L : Multiset _)).toNat := by
  cases L with
  | nil => simp [rn, cNat]
  | cons y l =>
    have hpos : ∀ a ∈ (deg y).toNat :: l.map (fun z => (deg z).toNat), 1 ≤ a := by
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · have := hL y (List.mem_cons_self ..)
        omega
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
        have := hL z (List.mem_cons_of_mem _ hz)
        omega
    have hsum := toNat_mdeg (y :: l) (fun z hz => by have := hL z hz; omega)
    simp only [rn, FreeZ.evalLin_basis]
    rw [show (List.map (fun z => (e (deg z).toNat : NF K n)) l) =
      (l.map fun z => (deg z).toNat).map e by rw [List.map_map]; rfl, rnorm_e_cNat n _ _ hpos,
      ← hsum]
    rfl

/-- Proof of Theorem 9 (`thm:NFZ`), (A): the coefficient `c` is the coefficient of
Proposition 7 (`prop:coef`), so `c > 0`. -/
theorem cNat_eq_cExplicit (ks : List ℕ) (hks : ∀ k ∈ ks, 1 ≤ k) :
    (cNat ks : ℚ) = IntegralModel.cExplicit ks := by
  match ks, hks with
  | [], _ => simp [cNat, IntegralModel.cExplicit]
  | [k], _ => simp [cNat, IntegralModel.cExplicit_single]
  | k :: b :: l, h =>
    rw [IntegralModel.cExplicit_cons l (h k (List.mem_cons_self ..))
      (h b (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
      ← cNat_eq_cExplicit (b :: l) (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp only [cNat]
    push_cast
    ring

/-- Proof of Theorem 9 (`thm:NFZ`), (A): `c ≠ 0` in a field of characteristic `0` or `p > n`. -/
theorem cNat_ne_zero {n : ℕ} (hK : CharOK K n) (ks : List ℕ) (hks : ∀ k ∈ ks, 1 ≤ k)
    (hne : ks ≠ []) (hs : ks.sum ≤ n) : (cNat ks : K) ≠ 0 := by
  match ks, hks, hne, hs with
  | [k], _, _, _ => simp [cNat]
  | k :: b :: l, h, _, hs =>
    have hk := h k (List.mem_cons_self ..)
    have hS : (k :: b :: l).sum = k + (b :: l).sum := List.sum_cons
    have hb : 1 ≤ (b :: l).sum := le_trans (h b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (List.le_sum_of_mem (List.mem_cons_self ..))
    simp only [cNat, Nat.cast_mul]
    refine mul_ne_zero ?_ (cNat_ne_zero hK (b :: l) (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (List.cons_ne_nil _ _) (by omega))
    exact hK.choose (by omega) (by omega)

/-- Proof of Theorem 9 (`thm:NFZ`), (A): the three cases for `f ∈ T_ℤ(NF_n) ∩ F_M`. -/
theorem thmA_multi [Infinite K] {n : ℕ} (hK : CharOK K n) {M : Multiset Lab.Var} {f : Lab.F K}
    (hf : f ∈ T K n) (hM : f ∈ FreeZ.multi K _ M) : f ∈ I K n := by
  by_cases hout : ∃ z ∈ M, deg z < 1 ∨ (n : ℤ) < deg z
  · exact lem_prop_of_not n hout hM
  have hdeg : ∀ z ∈ M, 1 ≤ deg z ∧ deg z ≤ n := fun z hz => by
    by_contra h
    exact hout ⟨z, hz, by omega⟩
  by_cases hs : mdeg M < 1 ∨ (n : ℤ) < mdeg M
  · exact C1 n hs (multi_le_comp M hM)
  have hL : ((M.toList : List Lab.Var) : Multiset Lab.Var) = M := Multiset.coe_toList M
  have hdegL : ∀ z ∈ M.toList, 1 ≤ deg z ∧ deg z ≤ n :=
    fun z hz => hdeg z (Multiset.mem_toList.1 hz)
  have h := lem_prop_list hK hdegL
  rw [hL] at h
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 (h hM)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hp
  suffices hc : c = 0 by rw [hc, zero_smul, zero_add]; exact hq
  have hT := hf _ (admissible_e n)
  rw [map_add, I_le_T n hq _ (admissible_e n), add_zero, map_smul,
    eval_rn n _ (fun z hz => (hdegL z hz).1), hL, smul_smul] at hT
  have hsum := toNat_mdeg M.toList (fun z hz => by have := (hdegL z hz).1; omega)
  rw [hL] at hsum
  rcases smul_eq_zero.1 hT with h0 | h0
  · refine (mul_eq_zero.1 h0).resolve_right (cNat_ne_zero hK _ ?_ ?_ ?_)
    · intro a ha
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
      have := (hdegL z hz).1
      omega
    · intro h0
      rw [List.map_eq_nil_iff, Multiset.toList_eq_nil] at h0
      subst h0
      simp [mdeg] at hs
    · rw [hsum]; omega
  · exact absurd h0 ((e_toNat_ne_zero_iff n _).2 (by omega))

/-- Theorem 9 (`thm:NFZ`), part (A), over an infinite field of characteristic `0` or `p > n`:
`T_ℤ(NF_n) = I_n`. -/
theorem thmA_of [Infinite K] {n : ℕ} (hK : CharOK K n) : T K n = I K n := by
  refine le_antisymm ?_ (I_le_T n)
  change Lab.TG (Gam K n) ≤ I K n
  rw [Labels.IsTIdeal.eq_span_multihomogeneous Lab
    (Lab.isTIdeal_TG (NF.isZinbielSuperalgebra K n) (Gam K n))]
  refine Submodule.span_le.2 ?_
  rintro f ⟨hf, M, hM⟩
  exact thmA_multi hK hf hM

/-- Theorem 9 (`thm:NFZ`), part (A), over an infinite field of characteristic `p > n`. -/
theorem thmA_charP [Infinite K] (p : ℕ) [CharP K p] {n : ℕ} (hp : n < p) : T K n = I K n :=
  thmA_of (charOK_of_charP p hp)

/-- Theorem 9 (`thm:NFZ`), part (A): `T_ℤ(NF_n) = I_n`, `1 ≤ n < ∞`. -/
theorem thmA (n : ℕ) : T ℂ n = I ℂ n := thmA_of (charOK_of_charZero n)

/-! #### Part (B): the algebras `ℂu` and `B_{a,b}` -/

/-- Proof of Theorem 9 (`thm:NFZ`), (B): the one-dimensional algebra `Ku` with zero product. -/
def zTab (K : Type*) [Field K] : ZinbielGradings.Table K 1 := ⟨fun _ _ _ => 0, fun _ => 0⟩

/-- Proof of Theorem 9 (`thm:NFZ`), (B): the algebra `B_{a,b}` with basis `u, v, w` and the only
non-zero product `uv = w`. -/
def bTab (K : Type*) [Field K] : ZinbielGradings.Table K 3 :=
  ⟨fun i j k => if i = 0 ∧ j = 1 ∧ k = 2 then 1 else 0, fun _ => 0⟩

theorem tab_sub_apply {m : ℕ} {T : ZinbielGradings.Table K m} (x y : T.Alg) (k : Fin m) :
    (x - y) k = x k - y k := rfl

theorem mem_span_tab_iff {m : ℕ} (T : ZinbielGradings.Table K m) (S : Set (Fin m)) (x : T.Alg) :
    x ∈ Submodule.span K (T.e '' S) ↔ ∀ i, i ∉ S → x i = 0 := by
  rw [Basis.mem_span_image]
  have h : ∀ i, T.e.repr x i = x i := fun i => Pi.basisFun_repr (R := K) (η := Fin m) x i
  constructor
  · intro hx i hi
    by_contra h0
    exact hi (hx (Finsupp.mem_support_iff.2 ((h i).trans_ne h0)))
  · intro hx i hi
    by_contra hS
    exact Finsupp.mem_support_iff.1 hi ((h i).trans (hx i hS))

theorem tab_e_apply {m : ℕ} (T : ZinbielGradings.Table K m) (i k : Fin m) :
    T.e i k = if k = i then 1 else 0 := by
  rw [show T.e i = (Pi.single i 1 : Fin m → K) from Pi.basisFun_apply K (Fin m) i]
  simp [Pi.single_apply]

theorem zTab_mul (x y : (zTab K).Alg) : x * y = 0 := funext fun k => by
  rw [ZinbielGradings.Table.mul_apply]
  simp [zTab, ZinbielGradings.Table.zero_apply]

theorem bTab_mul_apply (x y : (bTab K).Alg) (k : Fin 3) :
    (x * y) k = if k = 2 then x 0 * y 1 else 0 := by
  rw [ZinbielGradings.Table.mul_apply]
  fin_cases k <;> simp [bTab, Fin.sum_univ_three]

theorem zTab_mul_mem (c : ℤ) (i j : Fin 1) :
    (zTab K).e i * (zTab K).e j ∈
      Submodule.span K ((zTab K).e '' {k | (fun _ : Fin 1 => c) k = c + c}) := by
  rw [zTab_mul]
  exact Submodule.zero_mem _

theorem bTab_mul_mem (a b : ℤ) (i j : Fin 3) :
    (bTab K).e i * (bTab K).e j ∈ Submodule.span K ((bTab K).e ''
      {k | ![a, b, a + b] k = ![a, b, a + b] i + ![a, b, a + b] j}) := by
  by_cases h : i = 0 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := h
    have : (bTab K).e 0 * (bTab K).e 1 = (bTab K).e 2 := funext fun k => by
      rw [bTab_mul_apply]
      fin_cases k <;> simp [tab_e_apply]
    rw [this]
    exact Submodule.subset_span ⟨2, by simp, rfl⟩
  · have : (bTab K).e i * (bTab K).e j = 0 := funext fun k => by
      rw [bTab_mul_apply]
      split_ifs
      · fin_cases i <;> fin_cases j <;>
          simp_all [tab_e_apply,
            ZinbielGradings.Table.zero_apply]
      · rfl
    rw [this]
    exact Submodule.zero_mem _

/-- The grading `deg u = c` of `Ku`. -/
noncomputable def zGam (K : Type*) [Field K] (c : ℤ) :
    Grading (trivialParity K (zTab K).Alg) ℤ :=
  ZinbielGradings.Grading.ofBasis (zTab K).e (fun _ => 0) (fun _ => by simp [trivialParity])
    (fun _ => c) (zTab_mul_mem c)

/-- The grading `deg u = a`, `deg v = b`, `deg w = a + b` of `B_{a,b}`. -/
noncomputable def bGam (K : Type*) [Field K] (a b : ℤ) :
    Grading (trivialParity K (bTab K).Alg) ℤ :=
  ZinbielGradings.Grading.ofBasis (bTab K).e (fun _ => 0) (fun _ => by simp [trivialParity])
    ![a, b, a + b] (bTab_mul_mem a b)

/-- Proof of Theorem 9 (`thm:NFZ`), (B): `Ku` is a Zinbiel algebra. -/
theorem zTab_isZinbiel : IsZinbielSuperalgebra (trivialParity K (zTab K).Alg) :=
  ZinbielGradings.isZinbielSuperalgebra_trivialParity_iff.2 fun a b c => by simp [zTab_mul]

/-- Proof of Theorem 9 (`thm:NFZ`), (B): all products of three elements of `B_{a,b}` vanish, so
`B_{a,b}` is a Zinbiel algebra. -/
theorem bTab_mul_mul (x y z : (bTab K).Alg) : x * y * z = 0 ∧ x * (y * z) = 0 := by
  constructor <;> refine funext fun k => ?_ <;>
    simp [bTab_mul_apply, ZinbielGradings.Table.zero_apply]

theorem bTab_isZinbiel : IsZinbielSuperalgebra (trivialParity K (bTab K).Alg) :=
  ZinbielGradings.isZinbielSuperalgebra_trivialParity_iff.2 fun a b c => by
    rw [(bTab_mul_mul a b c).1, (bTab_mul_mul a b c).2, (bTab_mul_mul a c b).2, add_zero]

/-- Proof of Theorem 9 (`thm:NFZ`), (B): `Ku` with `deg u = c` satisfies all generators of `I_n`
except `x^{(c)}` (in particular for `c ∉ {1, …, n}`). -/
theorem zGam_gens (n : ℕ) (c : ℤ) :
    (∀ f ∈ gens K n, f ≠ xv K c 0 → f ∈ Lab.TG (zGam K c)) ∧ xv K c 0 ∉ Lab.TG (zGam K c) := by
  constructor
  · rintro f (⟨c', -, rfl⟩ | ⟨a', b', -, -, -, rfl⟩) hne
    · intro v hv
      rw [evalLin_xv]
      have hcc : c' ≠ c := fun h => hne (by rw [h])
      have := (mem_span_tab_iff (zTab K) _ (v (c', 0))).1 (hv (c', 0)).1
      exact funext fun i => this i (fun h => hcc h.symm)
    · intro v hv
      rw [R, map_sub, map_smul, map_smul, FreeZ.evalLin_mul zTab_isZinbiel (fun x => (hv x).2),
        FreeZ.evalLin_mul zTab_isZinbiel (fun x => (hv x).2), zTab_mul, zTab_mul, smul_zero,
        smul_zero, sub_zero]
  · intro h
    have := h (fun z : Lab.Var => if deg z = c then (zTab K).e 0 else 0) (fun z => by
      refine ⟨?_, by change _ ∈ trivialParity K _ 0; simp [trivialParity]⟩
      by_cases hz : deg z = c
      · dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
        exact Submodule.subset_span ⟨0, hz.symm, rfl⟩
      · dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
        exact Submodule.zero_mem _)
    rw [evalLin_xv] at this
    have h0 := congrArg (fun x : (zTab K).Alg => x 0) this
    simp [deg, tab_e_apply, ZinbielGradings.Table.zero_apply] at h0

/-- Proof of Theorem 9 (`thm:NFZ`), (B): the support of `B_{a,b}` lies in `{1, …, n}`. -/
theorem bGam_supp {n : ℕ} {a b : ℤ} (ha : 1 ≤ a) (hab : a ≤ b) (hn : a + b ≤ n) :
    Supp (bGam K a b) ⊆ {s : ℤ × ZMod 2 | 1 ≤ s.1 ∧ s.1 ≤ (n : ℤ) ∧ s.2 = 0} := by
  rintro ⟨g, p⟩ hs
  rw [mem_Supp_trivialParity] at hs
  obtain ⟨hp, hne⟩ := hs
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, ![a, b, a + b] i = g := by
    by_contra h
    simp only [not_exists] at h
    refine hne (eq_bot_iff.2 (Submodule.span_le.2 ?_))
    rintro _ ⟨i, hi, rfl⟩
    exact absurd hi (h i)
  refine ⟨?_, ?_, hp⟩ <;> fin_cases i <;> simp at hi <;> simp only [← hi] <;> omega

/-- Proof of Theorem 9 (`thm:NFZ`), (B): a product of homogeneous elements of degrees `a'`, `b'`
of `B_{a,b}` can be non-zero only if `(a', b') = (a, b)`. -/
theorem bGam_mul_ne_zero {a b a' b' : ℤ} {p q : (bTab K).Alg} (hp : p ∈ (bGam K a b).comp a')
    (hq : q ∈ (bGam K a b).comp b') (hpq : p * q ≠ 0) : a' = a ∧ b' = b := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hpq
  change (p * q) k ≠ 0 at hk
  rw [bTab_mul_apply] at hk
  split_ifs at hk with hk2
  · have hp0 : p 0 ≠ 0 := left_ne_zero_of_mul hk
    have hq1 : q 1 ≠ 0 := right_ne_zero_of_mul hk
    have h1 : (0 : Fin 3) ∈ {i | ![a, b, a + b] i = a'} := by
      by_contra h
      exact hp0 ((mem_span_tab_iff (bTab K) _ p).1 hp 0 h)
    have h2 : (1 : Fin 3) ∈ {i | ![a, b, a + b] i = b'} := by
      by_contra h
      exact hq1 ((mem_span_tab_iff (bTab K) _ q).1 hq 1 h)
    simp only [Set.mem_ofPred_eq] at h1 h2
    exact ⟨by simpa using h1.symm, by simpa using h2.symm⟩
  · exact absurd rfl hk

/-- Proof of Theorem 9 (`thm:NFZ`), (B): `B_{a,b}` satisfies all generators of `I_n` except
`R_{a,b}`, and `R_{a,b}(u, v) = b w ≠ 0`. -/
theorem bGam_gens {n : ℕ} (hK : CharOK K n) {a b : ℤ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hn : a + b ≤ n) :
    (∀ f ∈ gens K n, f ≠ R K a b → f ∈ Lab.TG (bGam K a b)) ∧ R K a b ∉ Lab.TG (bGam K a b) := by
  constructor
  · rintro f (⟨c, hc, rfl⟩ | ⟨a', b', ha', hab', hn', rfl⟩) hne
    · intro v hv
      rw [evalLin_xv]
      have := (mem_span_tab_iff (bTab K) _ (v (c, 0))).1 (hv (c, 0)).1
      refine funext fun i => this i ?_
      intro hi
      change ![a, b, a + b] i = c at hi
      fin_cases i <;> simp at hi <;> omega
    · intro v hv
      have hne' : ¬ (a' = a ∧ b' = b) := by
        rintro ⟨rfl, rfl⟩
        exact hne rfl
      have hp := (hv (a', 0)).1
      have hq := (hv (b', 1)).1
      have h1 : v (a', 0) * v (b', 1) = 0 := by
        by_contra h
        exact hne' (bGam_mul_ne_zero hp hq h)
      have h2 : v (b', 1) * v (a', 0) = 0 := by
        by_contra h
        obtain ⟨h3, h4⟩ := bGam_mul_ne_zero hq hp h
        change b' = a at h3
        change a' = b at h4
        exact hne' ⟨by omega, by omega⟩
      rw [R, map_sub, map_smul, map_smul, FreeZ.evalLin_mul bTab_isZinbiel (fun x => (hv x).2),
        FreeZ.evalLin_mul bTab_isZinbiel (fun x => (hv x).2), evalLin_xv, evalLin_xv, h1, h2,
        smul_zero, smul_zero, sub_zero]
  · intro h
    have hb0 : (b : K) ≠ 0 := hK.int (by omega) (by omega)
    have hv : Lab.Admissible (bGam K a b) (fun z : Lab.Var => if z.2 = 0 ∧ deg z = a then
        (bTab K).e 0 else if z.2 = 1 ∧ deg z = b then (bTab K).e 1 else 0) := fun z => by
      refine ⟨?_, by change _ ∈ trivialParity K _ 0; simp [trivialParity]⟩
      by_cases h1 : z.2 = 0 ∧ deg z = a
      · dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
        exact Submodule.subset_span ⟨0, by simp [← h1.2]; rfl, rfl⟩
      dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      by_cases h2 : z.2 = 1 ∧ deg z = b
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
        exact Submodule.subset_span ⟨1, by simp [← h2.2]; rfl, rfl⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      exact Submodule.zero_mem _
    have := h _ hv
    rw [R, map_sub, map_smul, map_smul, FreeZ.evalLin_mul bTab_isZinbiel (fun x => (hv x).2),
      FreeZ.evalLin_mul bTab_isZinbiel (fun x => (hv x).2), evalLin_xv, evalLin_xv] at this
    have h2 := congrArg (fun x : (bTab K).Alg => x 2) this
    exact hb0 (by simpa [deg, tab_sub_apply, ZinbielGradings.Table.smul_apply, bTab_mul_apply,
      tab_e_apply, ZinbielGradings.Table.zero_apply] using h2)

/-- Theorem 9 (`thm:NFZ`), part (B), over a field of characteristic `0` or `p > n`: the
generating set of `I_n` is minimal. -/
theorem thmB_of {n : ℕ} (hK : CharOK K n) (f : Lab.F K) (hf : f ∈ gens K n) :
    f ∉ Lab.tIdeal (gens K n \ {f}) := by
  rcases hf with ⟨c, hc, rfl⟩ | ⟨a, b, ha, hab, hn, rfl⟩
  · intro hmem
    have hle : Lab.tIdeal (gens K n \ {xv K c 0}) ≤ Lab.TG (zGam K c) :=
      Lab.tIdeal_le (Lab.isTIdeal_TG zTab_isZinbiel _)
        (fun f hf => (zGam_gens n c).1 f hf.1 hf.2)
    exact (zGam_gens n c).2 (hle hmem)
  · intro hmem
    have hle : Lab.tIdeal (gens K n \ {R K a b}) ≤ Lab.TG (bGam K a b) :=
      Lab.tIdeal_le (Lab.isTIdeal_TG bTab_isZinbiel _)
        (fun f hf => (bGam_gens hK ha hab hn).1 f hf.1 hf.2)
    exact (bGam_gens hK ha hab hn).2 (hle hmem)

/-- Theorem 9 (`thm:NFZ`), part (B), over a field of characteristic `p > n`. -/
theorem thmB_charP (p : ℕ) [CharP K p] {n : ℕ} (hp : n < p)
    (f : Lab.F K) (hf : f ∈ gens K n) : f ∉ Lab.tIdeal (gens K n \ {f}) :=
  thmB_of (charOK_of_charP p hp) f hf

/-- Theorem 9 (`thm:NFZ`), part (B): the generating set of `I_n` is minimal. -/
theorem thmB {n : ℕ} (f : Lab.F ℂ) (hf : f ∈ gens ℂ n) :
    f ∉ Lab.tIdeal (gens ℂ n \ {f}) :=
  thmB_of (charOK_of_charZero n) f hf

/-! #### Part (C) -/

/-- Proof of Theorem 9 (`thm:NFZ`), (C): `[L]` lies in the multihomogeneous component `F_M`. -/
theorem rn_mem_multi (L : List Lab.Var) : rn K L ∈ FreeZ.multi K _ (L : Multiset Lab.Var) :=
  rn_mem_multi' L

/-- Proof of Theorem 9 (`thm:NFZ`), (C): `[L]` is not an identity if `|L|_Γ ≤ n`. -/
theorem rn_not_mem_T {n : ℕ} (hK : CharOK K n) {L : List Lab.Var} (hL : L ≠ [])
    (hdeg : ∀ z ∈ L, 1 ≤ deg z) (hs : mdeg (L : Multiset _) ≤ n) : rn K L ∉ T K n := by
  intro h
  have hT := h _ (admissible_e n)
  rw [eval_rn n L hdeg] at hT
  have h1 := one_le_mdeg hL hdeg
  rcases smul_eq_zero.1 hT with h0 | h0
  · refine cNat_ne_zero hK _ ?_ (by simpa using hL) ?_ h0
    · intro a ha
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
      have := hdeg z hz
      omega
    · rw [toNat_mdeg L (fun z hz => by have := hdeg z hz; omega)]
      omega
  · exact (e_toNat_ne_zero_iff n _).2 ⟨h1, hs⟩ h0

/-- Proof of Theorem 9 (`thm:NFZ`), (C): all right-normed monomials in `M` are proportional, with
non-zero coefficients, modulo `T_ℤ(NF_n)`. -/
theorem rn_proportional {n : ℕ} (hK : CharOK K n) {L L' : List Lab.Var}
    (hLL' : (L : Multiset Lab.Var) = L') (hL : L ≠ [])
    (hdeg : ∀ z ∈ L, 1 ≤ deg z ∧ deg z ≤ n) (hs : mdeg (L : Multiset _) ≤ n) :
    ∃ c : K, c ≠ 0 ∧ rn K L - c • rn K L' ∈ T K n := by
  have hdeg' : ∀ z ∈ L', 1 ≤ deg z ∧ deg z ≤ n := fun z hz =>
    hdeg z (Multiset.mem_coe.1 (hLL' ▸ Multiset.mem_coe.2 hz))
  have hmem : rn K L ∈ FreeZ.multi K PL (L' : Multiset Lab.Var) := by
    rw [← hLL']; exact rn_mem_multi' L
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 (lem_prop_list hK hdeg' hmem)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hp
  refine ⟨c, ?_, ?_⟩
  · rintro rfl
    rw [zero_smul, zero_add] at hpq
    exact rn_not_mem_T hK hL (fun z hz => (hdeg z hz).1) hs (hpq ▸ I_le_T n hq)
  · rw [← hpq, add_sub_cancel_left]
    exact I_le_T n hq

/-- Theorem 9 (`thm:NFZ`), part (C), over an infinite field of characteristic `0` or `p > n`:
for every choice of a right-normed monomial `[w M]` in each `M`, the images form a basis of the
relatively free algebra. -/
theorem thmC_any_of [Infinite K] {n : ℕ} (hK : CharOK K n) (w : Multiset Lab.Var → List Lab.Var)
    (hw : ∀ M, (w M : Multiset Lab.Var) = M) :
    ∃ B : Basis (Idx n) K (Lab.RelFree (Gam K n)), ∀ M, B M = (T K n).mkQ (rn K (w M.1)) := by
  classical
  have hTI : Lab.IsTIdeal (T K n) := Lab.isTIdeal_TG (NF.isZinbielSuperalgebra K n) (Gam K n)
  let v : Idx n → Lab.RelFree (Gam K n) := fun M => (T K n).mkQ (rn K (w M.1))
  have hwne : ∀ M : Idx n, w M.1 ≠ [] := fun M h => M.2.2.1 (by rw [← hw M.1, h]; rfl)
  have hwdeg : ∀ M : Idx n, ∀ z ∈ w M.1, 1 ≤ deg z ∧ deg z ≤ n := fun M z hz =>
    M.2.1 z (by rw [← hw M.1]; exact Multiset.mem_coe.2 hz)
  have hwnot : ∀ M : Idx n, rn K (w M.1) ∉ T K n := fun M =>
    rn_not_mem_T hK (hwne M) (fun z hz => (hwdeg M z hz).1) (by rw [hw]; exact M.2.2.2)
  have hwm : ∀ M : Idx n, rn K (w M.1) ∈ FreeZ.multi K PL M.1 := fun M => by
    have := rn_mem_multi' (K := K) (w M.1)
    rwa [hw] at this
  have hli : LinearIndependent K v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hsum : ∑ j ∈ s, g j • rn K (w j.1) ∈ T K n := by
      have : (T K n).mkQ (∑ j ∈ s, g j • rn K (w j.1)) = 0 := by
        rw [map_sum]
        simpa only [map_smul] using hg
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    have hproj := Labels.IsTIdeal.multiProj_mem Lab hTI hsum i.1
    rw [map_sum, Finset.sum_eq_single i] at hproj
    · rw [map_smul, multiProj_self (hwm i)] at hproj
      by_contra hgi
      exact hwnot i ((Submodule.smul_mem_iff _ hgi).1 hproj)
    · intro j _ hji
      rw [map_smul, multiProj_ne (fun h => hji (Subtype.ext h)) (hwm j), smul_zero]
    · intro hi'
      exact absurd hi hi'
  have hsp : ⊤ ≤ Submodule.span K (Set.range v) := by
    have h1 : Submodule.map (T K n).mkQ (Submodule.span K (Set.range (FreeZ.basis K PL))) ≤
        Submodule.span K (Set.range v) := by
      rw [Submodule.map_span_le]
      rintro _ ⟨⟨x, l⟩, rfl⟩
      have hbM : FreeZ.basis K PL (x, l) ∈
          FreeZ.multi K PL ((x :: l : List Lab.Var) : Multiset _) :=
        FreeZ.basis_mem_wordSpan (x, l) rfl
      by_cases hgood : (∀ z ∈ ((x :: l : List Lab.Var) : Multiset _), 1 ≤ deg z ∧ deg z ≤ n) ∧
          mdeg ((x :: l : List Lab.Var) : Multiset _) ≤ n
      · let Mi : Idx n := ⟨_, hgood.1, by simp, hgood.2⟩
        have hle := lem_prop_list hK (hwdeg Mi)
        rw [hw] at hle
        obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 (hle hbM)
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hp
        have hq0 : (T K n).mkQ q = 0 := (Submodule.Quotient.mk_eq_zero _).2 (I_le_T n hq)
        rw [← hpq, map_add, map_smul, hq0, add_zero]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Mi, rfl⟩)
      · have hT : FreeZ.basis K PL (x, l) ∈ T K n := by
          apply I_le_T n
          by_cases hout : ∃ z ∈ ((x :: l : List Lab.Var) : Multiset _), deg z < 1 ∨ (n : ℤ) < deg z
          · exact lem_prop_of_not n hout hbM
          · have hdeg : ∀ z ∈ ((x :: l : List Lab.Var) : Multiset _), 1 ≤ deg z ∧ deg z ≤ n :=
              fun z hz => by
                by_contra h
                exact hout ⟨z, hz, by omega⟩
            have hs : (n : ℤ) < mdeg ((x :: l : List Lab.Var) : Multiset _) := by
              by_contra h
              exact hgood ⟨hdeg, by omega⟩
            exact C1 n (Or.inr hs) (multi_le_comp _ hbM)
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hT]
        exact Submodule.zero_mem _
    rwa [(FreeZ.basis K PL).span_eq, Submodule.map_top, Submodule.range_mkQ] at h1
  exact ⟨Basis.mk hli hsp, fun M => Basis.mk_apply _ _ _⟩

/-- Theorem 9 (`thm:NFZ`), part (C), over an infinite field of characteristic `p > n`. -/
theorem thmC_charP [Infinite K] (p : ℕ) [CharP K p] {n : ℕ} (hp : n < p)
    (o : LinearOrder Lab.Var) :
    ∃ B : Basis (Idx n) K (Lab.RelFree (Gam K n)), ∀ M, B M = (T K n).mkQ (cM K o M.1) := by
  let _ : LinearOrder Lab.Var := o
  exact thmC_any_of (charOK_of_charP p hp) (fun M => M.sort (· ≤ ·))
    (fun M => Multiset.sort_eq M _)

/-- Theorem 9 (`thm:NFZ`), part (C), over an infinite field of characteristic `0` or `p > n`. -/
theorem thmC_of [Infinite K] {n : ℕ} (hK : CharOK K n) (o : LinearOrder Lab.Var) :
    ∃ B : Basis (Idx n) K (Lab.RelFree (Gam K n)), ∀ M, B M = (T K n).mkQ (cM K o M.1) := by
  let _ : LinearOrder Lab.Var := o
  exact thmC_any_of hK (fun M => M.sort (· ≤ ·)) (fun M => Multiset.sort_eq M _)

/-- Theorem 9 (`thm:NFZ`), part (C): the images of the `c(M)`, `|M|_Γ ≤ n`, form a basis of
`F / T_ℤ(NF_n)`. -/
theorem thmC (n : ℕ) (o : LinearOrder Lab.Var) :
    ∃ B : Basis (Idx n) ℂ (Lab.RelFree (Gam ℂ n)), ∀ M, B M = (T ℂ n).mkQ (cM ℂ o M.1) :=
  thmC_of (charOK_of_charZero n) o

/-- Theorem 9 (`thm:NFZ`), part (C): `c(M)` may be replaced by any right-normed monomial in `M`. -/
theorem thmC_any (n : ℕ) (w : Multiset Lab.Var → List Lab.Var)
    (hw : ∀ M, (w M : Multiset Lab.Var) = M) :
    ∃ B : Basis (Idx n) ℂ (Lab.RelFree (Gam ℂ n)), ∀ M, B M = (T ℂ n).mkQ (rn ℂ (w M.1)) :=
  thmC_any_of (charOK_of_charZero n) w hw

/-! ### Corollary 10 (`cor:NFZcod`) -/

/-- Corollary 10 (`cor:NFZcod`), over a field of characteristic `0` or `p > n`: modulo
`T_ℤ(NF_n)`, `P_m(x_1^{(a_1)}, …, x_m^{(a_m)})` with `a_i ≥ 1`, `a_1 + ⋯ + a_m ≤ n` has
dimension one. -/
theorem cor_dim_of {n : ℕ} (hK : CharOK K n) {m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ Lab.Var)
    (ha : ∀ i, 1 ≤ deg (x i)) (hs : ∑ i, deg (x i) ≤ n) :
    finrank K ((FreeZ.multilin K _ x).map (T K n).mkQ) = 1 := by
  have hLM : ((List.ofFn x : List Lab.Var) : Multiset Lab.Var) = Finset.univ.val.map x :=
    (Fin.univ_val_map x).symm
  have hle_n : ∀ i, deg (x i) ≤ n := fun i => le_trans
    (Finset.single_le_sum (f := fun j => deg (x j)) (fun j _ => by have := ha j; omega)
      (Finset.mem_univ i)) hs
  have hdeg : ∀ z ∈ List.ofFn x, 1 ≤ deg z ∧ deg z ≤ n := by
    intro z hz
    rw [List.mem_ofFn] at hz
    obtain ⟨i, rfl⟩ := hz
    exact ⟨ha i, hle_n i⟩
  have hLne : List.ofFn x ≠ [] := by
    rw [Ne, List.ofFn_eq_nil_iff]
    omega
  have hmd : mdeg ((List.ofFn x : List Lab.Var) : Multiset _) = ∑ i, deg (x i) := by
    rw [mdeg_coe, List.map_ofFn, List.sum_ofFn]
    rfl
  have hnot := rn_not_mem_T hK hLne (fun z hz => (hdeg z hz).1) (by rw [hmd]; exact hs)
  have hle := lem_prop_list hK hdeg
  rw [hLM] at hle
  have hV : (FreeZ.multilin K _ x).map (T K n).mkQ = K ∙ (T K n).mkQ (rn K (List.ofFn x)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 (hle hf)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hp
      have hq0 : (T K n).mkQ q = 0 := (Submodule.Quotient.mk_eq_zero _).2 (I_le_T n hq)
      rw [map_add, map_smul, hq0, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨rn K (List.ofFn x), ?_, rfl⟩
      have := rn_mem_multi' (K := K) (List.ofFn x)
      rwa [hLM] at this
  rw [hV, finrank_span_singleton]
  rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- Corollary 10 (`cor:NFZcod`): modulo `T_ℤ(NF_n)`, `P_m(x_1^{(a_1)}, …, x_m^{(a_m)})` with
`a_i ≥ 1`, `a_1 + ⋯ + a_m ≤ n` has dimension one. -/
theorem cor_dim {n : ℕ} {m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ Lab.Var)
    (ha : ∀ i, 1 ≤ deg (x i)) (hs : ∑ i, deg (x i) ≤ n) :
    finrank ℂ ((FreeZ.multilin ℂ _ x).map (T ℂ n).mkQ) = 1 :=
  cor_dim_of (charOK_of_charZero n) hm x ha hs

/-- Corollary 10 (`cor:NFZcod`), over a field of characteristic `0` or `p > n`:
`w ≡ (c_w(a) / c_{w_0}(a)) w_0` for `w = [x_{σ(1)} ⋯ x_{σ(m)}]`, `w_0 = [x_1 ⋯ x_m]`. -/
theorem cor_ratio_of {n : ℕ} (hK : CharOK K n) {m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ Lab.Var)
    (a : Fin m → ℕ) (hxa : ∀ i, deg (x i) = a i) (ha : ∀ i, 1 ≤ a i) (hs : ∑ i, a i ≤ n)
    (σ : Equiv.Perm (Fin m)) :
    rn K (List.ofFn fun j => x (σ j)) -
      ((cNat (List.ofFn fun j => a (σ j)) : K) / (cNat (List.ofFn a) : K)) •
        rn K (List.ofFn x) ∈ T K n := by
  have hperm : ((List.ofFn fun j => x (σ j) : List Lab.Var) : Multiset Lab.Var) = List.ofFn x := by
    rw [← Fin.univ_val_map, ← Fin.univ_val_map,
      show (fun j => x (σ j)) = x ∘ σ from rfl, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  have hdeg1 : ∀ z ∈ List.ofFn x, 1 ≤ deg z := by
    intro z hz
    rw [List.mem_ofFn] at hz
    obtain ⟨i, rfl⟩ := hz
    rw [hxa]
    exact_mod_cast ha i
  have hdegσ : ∀ z ∈ List.ofFn (fun j => x (σ j)), 1 ≤ deg z := fun z hz =>
    hdeg1 z (Multiset.mem_coe.1 (hperm ▸ Multiset.mem_coe.2 hz))
  have hmd : mdeg ((List.ofFn x : List Lab.Var) : Multiset _) = ∑ i, (a i : ℤ) := by
    rw [mdeg_coe, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => hxa i
  have hs' : mdeg ((List.ofFn x : List Lab.Var) : Multiset _) ≤ n := by
    rw [hmd]
    exact_mod_cast hs
  have hle_n : ∀ i, a i ≤ n := fun i => le_trans
    (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)) hs
  have hdegσ' : ∀ z ∈ List.ofFn (fun j => x (σ j)), 1 ≤ deg z ∧ deg z ≤ n := fun z hz => by
    refine ⟨hdegσ z hz, ?_⟩
    rw [List.mem_ofFn] at hz
    obtain ⟨i, rfl⟩ := hz
    rw [hxa]
    exact_mod_cast hle_n _
  have hne : List.ofFn (fun j => x (σ j)) ≠ [] := by
    rw [Ne, List.ofFn_eq_nil_iff]
    omega
  obtain ⟨c, -, hc⟩ := rn_proportional hK hperm hne hdegσ' (by rw [hperm]; exact hs')
  have hT := hc _ (admissible_e n)
  have hmap : ∀ τ : Equiv.Perm (Fin m), (List.ofFn fun j => x (τ j)).map (fun z => (deg z).toNat) =
      List.ofFn fun j => a (τ j) := fun τ => by
    rw [List.map_ofFn]
    congr 1
    funext j
    simp [hxa]
  have hmap1 := hmap 1
  simp only [Equiv.Perm.coe_one, id_eq] at hmap1
  rw [map_sub, map_smul, eval_rn n _ hdegσ, eval_rn n _ hdeg1, hmap σ, hmap1, hperm, smul_smul,
    ← sub_smul] at hT
  have he : (e (mdeg ((List.ofFn x : List Lab.Var) : Multiset _)).toNat : NF K n) ≠ 0 :=
    (e_toNat_ne_zero_iff n _).2 ⟨one_le_mdeg (by rw [Ne, List.ofFn_eq_nil_iff]; omega) hdeg1, hs'⟩
  have hcoef := sub_eq_zero.1 ((smul_eq_zero.1 hT).resolve_right he)
  have h1ne : (cNat (List.ofFn a) : K) ≠ 0 := by
    refine cNat_ne_zero hK _ (fun k hk => ?_) (by rw [Ne, List.ofFn_eq_nil_iff]; omega)
      (by rw [List.sum_ofFn]; exact hs)
    rw [List.mem_ofFn] at hk
    obtain ⟨i, rfl⟩ := hk
    exact ha i
  have : c = (cNat (List.ofFn fun j => a (σ j)) : K) / (cNat (List.ofFn a) : K) := by
    rw [hcoef, mul_div_cancel_right₀ _ h1ne]
  rw [← this]
  exact hc

/-- Corollary 10 (`cor:NFZcod`): every multilinear right-normed monomial
`w = [x_{σ(1)} ⋯ x_{σ(m)}]` satisfies `w ≡ (c_w(a) / c_{w_0}(a)) w_0` modulo `T_ℤ(NF_n)`, where
`w_0 = [x_1 ⋯ x_m]` and `c_w(a)` is given in Proposition 7 (`prop:coef`). -/
theorem cor_ratio {n : ℕ} {m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ Lab.Var) (a : Fin m → ℕ)
    (hxa : ∀ i, deg (x i) = a i) (ha : ∀ i, 1 ≤ a i) (hs : ∑ i, a i ≤ n)
    (σ : Equiv.Perm (Fin m)) :
    IntegralModel.evalWord (List.ofFn fun j => FreeZ.var ℂ _ (x (σ j))) -
      ((IntegralModel.cw σ a / IntegralModel.cw 1 a : ℝ) : ℂ) •
        IntegralModel.evalWord (List.ofFn fun j => FreeZ.var ℂ _ (x j)) ∈ T ℂ n := by
  have hw : ∀ L : List Lab.Var, IntegralModel.evalWord (L.map (FreeZ.var ℂ PL)) = rn ℂ L := by
    intro L
    cases L with
    | nil => rfl
    | cons y l => exact (FreeZ.basis_eq_rnorm y l).symm
  have hc : ∀ τ : Equiv.Perm (Fin m), (IntegralModel.cw τ a : ℂ) =
      (cNat (List.ofFn fun j => a (τ j)) : ℂ) := fun τ => by
    rw [IntegralModel.cw_eq_cExplicit hm a ha τ, ← cNat_eq_cExplicit _ (fun k hk => by
      rw [List.mem_ofFn] at hk
      obtain ⟨i, rfl⟩ := hk
      exact ha _)]
    push_cast
    rfl
  have h1 := hc 1
  simp only [Equiv.Perm.coe_one, id_eq] at h1
  rw [show (List.ofFn fun j => FreeZ.var ℂ PL (x (σ j))) =
      (List.ofFn fun j => x (σ j)).map (FreeZ.var ℂ PL) by rw [List.map_ofFn]; rfl,
    show (List.ofFn fun j => FreeZ.var ℂ PL (x j)) = (List.ofFn x).map (FreeZ.var ℂ PL) by
      rw [List.map_ofFn]; rfl, hw, hw, Complex.ofReal_div, hc σ, h1]
  exact cor_ratio_of (charOK_of_charZero n) hm x a hxa ha hs σ

/-! ### Example 11 (`n = 3`) -/

/-- Example 11: the graded identities of `NF_3` are generated by `x^{(c)}` (`c ≠ 1, 2, 3`),
`x^{(1)} y^{(1)} - y^{(1)} x^{(1)}` and `2 x^{(1)} y^{(2)} - y^{(2)} x^{(1)}`. -/
theorem example_n3 : T ℂ 3 = Lab.tIdeal
    ({f | ∃ c : ℤ, c ≠ 1 ∧ c ≠ 2 ∧ c ≠ 3 ∧ f = xv ℂ c 0} ∪
      {xv ℂ 1 0 * xv ℂ 1 1 - xv ℂ 1 1 * xv ℂ 1 0,
        (2 : ℂ) • (xv ℂ 1 0 * xv ℂ 2 1) - xv ℂ 2 1 * xv ℂ 1 0}) := by
  rw [thmA 3, I]
  congr 1
  ext f
  simp only [gens, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨c, hc, rfl⟩ | ⟨a, b, ha, hab, hn, rfl⟩)
    · exact Or.inl ⟨c, by omega, by omega, by omega, rfl⟩
    · right
      have : (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by push_cast at hn; omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; simp [R]
      · right; simp [R]
  · rintro (⟨c, h1, h2, h3, rfl⟩ | rfl | rfl)
    · exact Or.inl ⟨c, by omega, rfl⟩
    · exact Or.inr ⟨1, 1, le_refl _, le_refl _, by norm_num, by simp [R]⟩
    · exact Or.inr ⟨1, 2, le_refl _, by norm_num, by norm_num, by simp [R]⟩

/-- Example 11: `(x^{(1)} y^{(1)}) z^{(1)} = x^{(1)} (y^{(1)} z^{(1)} + z^{(1)} y^{(1)})`. -/
theorem example_n3_zinbiel :
    xv K 1 0 * xv K 1 1 * xv K 1 2 = xv K 1 0 * (xv K 1 1 * xv K 1 2 + xv K 1 2 * xv K 1 1) := by
  rw [mul_add]
  exact FreeZ.isZinbiel K Lab.Var _ _ _

theorem xv_mem (c : ℤ) (i : ℕ) : xv K c i ∈ (Lab.grading K).comp c :=
  (Lab.var_mem_comp (K := K) ((c, i) : Lab.Var)).1

/-- Example 11: for homogeneous `v, w` of degree one, `(uv)w ≡ 2 u(vw)` modulo `I_n`. -/
theorem two_mul_assoc (n : ℕ) (u : Lab.F K) {v w : Lab.F K}
    (hv : v ∈ (Lab.grading K).comp 1) (hw : w ∈ (Lab.grading K).comp 1) :
    u * v * w - (2 : K) • (u * (v * w)) ∈ I K n := by
  have hZ : IsZinbiel (Lab.F K) := FreeZ.isZinbiel K Lab.Var
  have h := C2 (K := K) n le_rfl le_rfl hw hv
  have h' := (isTIdeal_I n).mul_left u _ h
  convert h' using 1
  rw [hZ, Int.cast_one, one_smul, one_smul, mul_sub, two_smul]
  abel

/-- Example 11: `(x^{(1)} y^{(1)}) z^{(1)} = 2 x^{(1)} (y^{(1)} z^{(1)})` modulo `I_3`. -/
theorem example_n3_two :
    xv K 1 0 * xv K 1 1 * xv K 1 2 - (2 : K) • (xv K 1 0 * (xv K 1 1 * xv K 1 2)) ∈ I K 3 :=
  two_mul_assoc 3 _ (xv_mem 1 1) (xv_mem 1 2)

/-- Example 11: `x^{(1)} (y^{(1)} z^{(1)}) = y^{(1)} (x^{(1)} z^{(1)})` is a graded identity of
`NF_3`. -/
theorem example_n3_id :
    xv ℂ 1 0 * (xv ℂ 1 1 * xv ℂ 1 2) - xv ℂ 1 1 * (xv ℂ 1 0 * xv ℂ 1 2) ∈ T ℂ 3 := by
  have hx : xv ℂ 1 0 ∈ (Lab.grading ℂ).comp 1 := xv_mem 1 0
  have hy : xv ℂ 1 1 ∈ (Lab.grading ℂ).comp 1 := xv_mem 1 1
  have hz : xv ℂ 1 2 ∈ (Lab.grading ℂ).comp 1 := xv_mem 1 2
  have h1 := two_mul_assoc 3 (xv ℂ 1 0) hy hz
  have h2 := two_mul_assoc 3 (xv ℂ 1 1) hx hz
  have h3 := (isTIdeal_I 3).mul_right _ (xv ℂ 1 2) (C2 (K := ℂ) 3 le_rfl le_rfl hx hy)
  have key : (2 : ℂ) • (xv ℂ 1 0 * (xv ℂ 1 1 * xv ℂ 1 2) - xv ℂ 1 1 * (xv ℂ 1 0 * xv ℂ 1 2)) ∈
      I ℂ 3 := by
    have := Submodule.add_mem _ (Submodule.sub_mem _ h3 h1) h2
    convert this using 1
    simp only [Int.cast_one, one_smul, sub_mul, smul_sub, two_smul]
    abel
  have := Submodule.smul_mem _ (1 / 2 : ℂ) key
  rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at this
  exact I_le_T 3 this

end NFZ

end ZinbielGradedIdentities
