/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.SuperAdmissible
import ZinbielGradedIdentities.NFZ

/-!
# The `ℤ`-grading of `NF^s_n` (Section 3.1)

* `Sup.C1`, …, `Sup.C5`, `Sup.case1`, `Sup.case2`, `Sup.case3`, `Sup.lem_propS`: Lemma 22
  (`lem:propS`) and its proof;
* `Sup.thmA`, `Sup.thmB_basis`, `Sup.thmB_adm`, `Sup.thmB_nonadm`, `Sup.thmC`, `Sup.thmC_not_mem`:
  Theorem 23 (`thm:NFsZ`), also over every infinite field of characteristic `p > n`;
* `Sup.QTab`, `Sup.QGam`: the superalgebra `B` of the proof of part (C);
* `Sup.two_needed`, `Sup.two_suffice`: the identities (S5) in `P_3(x, y, z)`;
* `Sup.example_T3` and others: the example `n = 3`.
-/

open Module
open ZinbielGradings (IsGrading IsZinbielSuperalgebra Grading koszulSign)

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

namespace Sup

open Chain (e)
open NFZ (CharOK charOK_of_charZero charOK_of_charP)

/-! ### Definitions -/

/-- The parity of the variables. -/
abbrev PL : Lab.Var → ZMod 2 := fun x => Lab.par x.1

instance : DecidableEq Lab.Var := inferInstanceAs (DecidableEq ((ℤ × ZMod 2) × ℕ))

/-- The degree of a variable. -/
def deg (z : Lab.Var) : ℤ := z.1.1

/-- The degree of a multiset of variables. -/
def mdeg (M : Multiset Lab.Var) : ℤ := (M.map deg).sum

/-- The label of the variable `z` is in the support of `Γ^s(0)` (see `Sup.ok_iff`). -/
def Ok (n : ℕ) (z : Lab.Var) : Prop := 1 ≤ deg z ∧ deg z ≤ n ∧ PL z = (deg z : ZMod 2)

/-- `T_ℤ(NF^s_n)`. -/
noncomputable abbrev T (K : Type*) [Field K] (n : ℕ) : Submodule K (Lab.F K) := Lab.TG (GamZ K n)

/-- The right-normed monomial `[y_1 y_2 ⋯ y_m]` of a list of variables (`0` for `m = 0`). -/
noncomputable def rn (K : Type*) [Field K] : List Lab.Var → Lab.F K
  | [] => 0
  | y :: l => FreeZ.basis K _ (y, l)

/-- Section 3.1: the word `c(M)`: the odd elements of `M` come first, the even ones after them, each
group in the fixed linear order `o`. -/
def cList (o : LinearOrder Lab.Var) (M : Multiset Lab.Var) : List Lab.Var :=
  (M.filter fun z => PL z = 1).sort (· ≤ ·) ++ (M.filter fun z => ¬ PL z = 1).sort (· ≤ ·)

/-- Section 3.1: the right-normed monomial `c(M)`. -/
noncomputable def cM (K : Type*) [Field K] (o : LinearOrder Lab.Var) (M : Multiset Lab.Var) :
    Lab.F K := rn K (cList o M)

/-- All odd letters of the word precede all even letters. -/
def OE (L : List Lab.Var) : Prop := L.Pairwise fun y z => PL y = 0 → PL z = 0

/-- The multisets `M` of Theorem 23 (B): labels in the support, total degree `≤ n` (and `M ≠ ∅`). -/
def Idx (n : ℕ) : Type :=
  {M : Multiset Lab.Var // (∀ z ∈ M, Ok n z) ∧ M ≠ 0 ∧ mdeg M ≤ n}

/-- Section 3.1: the polynomials (S1)–(S4). -/
def gens₁₄ (K : Type*) [Field K] (n : ℕ) : Set (Lab.F K) :=
  {f | ∃ (g : ℤ) (p : ZMod 2), (g, p) ∉ Supp (GamZ K n) ∧ f = xv K g p 0} ∪
  {f | ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ Even a ∧ Odd b ∧ a + b ≤ n ∧ f = S2 K a b} ∪
  {f | ∃ a b : ℤ, 1 ≤ a ∧ a ≤ b ∧ Even a ∧ Even b ∧ a + b ≤ n ∧ f = S3 K a b} ∪
  {f | ∃ a b : ℤ, 1 ≤ a ∧ a ≤ b ∧ Odd a ∧ Odd b ∧ a + b ≤ n ∧ f = S4 K a b}

/-- The `T_ℤ`-ideal of the consequences of (S1)–(S4). -/
noncomputable def J (K : Type*) [Field K] (n : ℕ) : Submodule K (Lab.F K) :=
  Lab.tIdeal (gens₁₄ K n)

/-- Three distinct odd variables `x, y, z` of odd degrees `a, b, c ≥ 1` with `a + b + c ≤ n`. -/
def OddTriple (n : ℕ) (x : Fin 3 ↪ Lab.Var) : Prop :=
  (∀ i, 1 ≤ deg (x i) ∧ Odd (deg (x i)) ∧ PL (x i) = 1) ∧ ∑ i, deg (x i) ≤ n

/-- The monomial `x_i (x_j x_k)`. -/
noncomputable def mon (K : Type*) [Field K] (x : Fin 3 ↪ Lab.Var) (i j k : Fin 3) : Lab.F K :=
  FreeZ.var K _ (x i) * (FreeZ.var K _ (x j) * FreeZ.var K _ (x k))

/-- The identity of type (S5) in the variables `x_i, x_j, x_k`:
`(b+c) x_i (x_j x_k) - (a+c) x_j (x_i x_k)`, where `a, b, c` are the degrees of `x_i, x_j, x_k`. -/
noncomputable def Q5 (K : Type*) [Field K] (x : Fin 3 ↪ Lab.Var) (i j k : Fin 3) : Lab.F K :=
  ((deg (x j) + deg (x k) : ℤ) : K) • mon K x i j k -
    ((deg (x i) + deg (x k) : ℤ) : K) • mon K x j i k

/-- The three identities of type (S5) obtained by permuting `x, y, z`: the last letter of the
monomials is `z`, `y`, `x`. -/
noncomputable def three (K : Type*) [Field K] (x : Fin 3 ↪ Lab.Var) : Fin 3 → Lab.F K :=
  ![Q5 K x 0 1 2, Q5 K x 0 2 1, Q5 K x 1 2 0]

/-! #### The superalgebra `B` -/

/-- Proof of Theorem 23 (`thm:NFsZ`), (C): the products of the basis vectors
`u, v, w, q_1, q_2, q_3, p_1, p_2, p_3` (numbered from `0` to `8`) of `B`:
`vw = wv = p_1`, `uw = wu = p_2`, `uv = vu = p_3`, `u p_1 = q_1`, `v p_2 = q_2`, `w p_3 = q_3`. -/
def prodB (i j : Fin 9) : Option (Fin 9) :=
  if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then some 6
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then some 7
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then some 8
  else if i = 0 ∧ j = 6 then some 3
  else if i = 1 ∧ j = 7 then some 4
  else if i = 2 ∧ j = 8 then some 5
  else none

/-- Proof of Theorem 23 (`thm:NFsZ`), (C): the superalgebra `B`; `u, v, w, q_1, q_2, q_3` are odd,
`p_1, p_2, p_3` are even. -/
def QTab (K : Type*) [Field K] : ZinbielGradings.Table K 9 :=
  ⟨fun i j k => if prodB i j = some k then 1 else 0, ![1, 1, 1, 1, 1, 1, 0, 0, 0]⟩

variable {K : Type*} [Field K]

theorem Q_mul_apply (x y : (QTab K).Alg) (k : Fin 9) : (x * y) k =
    ![0, 0, 0, x 0 * y 6, x 1 * y 7, x 2 * y 8, x 1 * y 2 + x 2 * y 1, x 0 * y 2 + x 2 * y 0,
      x 0 * y 1 + x 1 * y 0] k := by
  rw [ZinbielGradings.Table.mul_apply]
  have key : ∀ i j : Fin 9, (QTab K).γ i j k = if prodB i j = some k then 1 else 0 :=
    fun _ _ => rfl
  simp only [key, mul_ite, mul_one, mul_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases k <;> simp [prodB, Fin.ext_iff]

/-- Proof of Theorem 23 (`thm:NFsZ`), (C): the products of the basis vectors of `B`. -/
theorem Q_mul (i j : Fin 9) : (QTab K).e i * (QTab K).e j =
    match prodB i j with
    | some k => (QTab K).e k
    | none => 0 := by
  have h : ∀ k, ((QTab K).e i * (QTab K).e j) k = if prodB i j = some k then 1 else 0 := by
    intro k
    rw [ZinbielGradings.Table.mul_apply]
    rw [Finset.sum_eq_single i (fun x _ hx => by simp [NFZ.tab_e_apply, hx]) (by simp),
      Finset.sum_eq_single j (fun x _ hx => by simp [NFZ.tab_e_apply, hx]) (by simp)]
    simp only [NFZ.tab_e_apply, ite_true, one_mul]
    rfl
  funext k
  rw [h]
  cases h' : prodB i j with
  | none => simp [ZinbielGradings.Table.zero_apply]
  | some m => simp [NFZ.tab_e_apply, eq_comm]

/-- The degrees `a, b, c, a+b+c, a+b+c, a+b+c, b+c, a+c, a+b` of the basis vectors of `B`. -/
def degB (a b c : ℤ) : Fin 9 → ℤ :=
  ![a, b, c, a + b + c, a + b + c, a + b + c, b + c, a + c, a + b]

theorem Q_mul_mem (a b c : ℤ) (i j : Fin 9) :
    (QTab K).e i * (QTab K).e j ∈ Submodule.span K
      ((QTab K).e '' {k | degB a b c k = degB a b c i + degB a b c j}) := by
  rw [Q_mul]
  cases h : prodB i j with
  | none => exact Submodule.zero_mem _
  | some k =>
    refine Submodule.subset_span ⟨k, ?_, rfl⟩
    change degB a b c k = degB a b c i + degB a b c j
    have key : ∀ i j k : Fin 9, prodB i j = some k →
        (i, j, k) = (1, 2, 6) ∨ (i, j, k) = (2, 1, 6) ∨ (i, j, k) = (0, 2, 7) ∨
        (i, j, k) = (2, 0, 7) ∨ (i, j, k) = (0, 1, 8) ∨ (i, j, k) = (1, 0, 8) ∨
        (i, j, k) = (0, 6, 3) ∨ (i, j, k) = (1, 7, 4) ∨ (i, j, k) = (2, 8, 5) := by decide
    rcases key i j k h with h | h | h | h | h | h | h | h | h <;> cases h
    · exact rfl
    · exact add_comm b c
    · exact rfl
    · exact add_comm a c
    · exact rfl
    · exact add_comm a b
    · exact add_assoc a b c
    · exact (by ring : a + b + c = b + (a + c))
    · exact (by ring : a + b + c = c + (a + b))

theorem Q_mem_parity (i : Fin 9) : (QTab K).e i ∈ (QTab K).parity ((QTab K).par i) := by
  rw [ZinbielGradings.Table.parity_eq_span]
  exact Submodule.subset_span ⟨i, rfl, rfl⟩

/-- Proof of Theorem 23 (`thm:NFsZ`), (C): the `ℤ`-grading of `B`. -/
noncomputable def QGam (K : Type*) [Field K] (a b c : ℤ) : Grading (QTab K).parity ℤ :=
  ZinbielGradings.Grading.ofBasis (QTab K).e (QTab K).par Q_mem_parity (degB a b c)
    (Q_mul_mem a b c)

/-! ### The word `c(M)` -/

/-- Section 3.1: `Ok n z` means that the label of `z` is in the support of `Γ^s(0)`. -/
theorem ok_iff (K : Type*) [Field K] (n : ℕ) (z : Lab.Var) :
    Ok n z ↔ (Lab.deg z.1, Lab.par z.1) ∈ Supp (GamZ K n) := by
  rw [supp_GamZ]
  change _ ↔ ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) ≤ n ∧ (deg z, PL z) = ((k : ℤ), (k : ZMod 2))
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(deg z).toNat, by omega, by exact_mod_cast (show (deg z).toNat ≤ n by omega), ?_⟩
    have h4 : (((deg z).toNat : ℕ) : ℤ) = deg z := Int.toNat_of_nonneg (by omega)
    rw [h4, h3, ← Int.cast_natCast (R := ZMod 2), h4]
  · rintro ⟨k, h1, h2, h3⟩
    have h2' : k ≤ n := by exact_mod_cast h2
    have h4 : deg z = k := congrArg Prod.fst h3
    have h5 : PL z = (k : ZMod 2) := congrArg Prod.snd h3
    exact ⟨by omega, by omega, by rw [h5, h4, Int.cast_natCast]⟩

theorem zmod2 (p : ZMod 2) : p = 0 ∨ p = 1 := by revert p; decide

/-- Section 3.1: `c(M)` is a word in the elements of `M`. -/
theorem cList_coe (o : LinearOrder Lab.Var) (M : Multiset Lab.Var) :
    (cList o M : Multiset Lab.Var) = M := by
  rw [cList, ← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq, Multiset.filter_add_not]

/-- Section 3.1: in `c(M)` the odd letters precede the even ones. -/
theorem cList_OE (o : LinearOrder Lab.Var) (M : Multiset Lab.Var) : OE (cList o M) := by
  have h1 : ∀ z ∈ (M.filter fun z => PL z = 1).sort (· ≤ ·), PL z = 1 := fun z hz =>
    (Multiset.mem_filter.1 ((Multiset.mem_sort _).1 hz)).2
  have h2 : ∀ z ∈ (M.filter fun z => ¬ PL z = 1).sort (· ≤ ·), PL z = 0 := fun z hz =>
    (zmod2 _).resolve_right (Multiset.mem_filter.1 ((Multiset.mem_sort _).1 hz)).2
  refine List.pairwise_append.2 ⟨?_, ?_, fun y _ z hz _ => h2 z hz⟩
  · exact List.pairwise_of_forall_mem_list fun y hy z _ h => by
      rw [h1 y hy] at h; exact absurd h one_ne_zero
  · exact List.pairwise_of_forall_mem_list fun y _ z hz _ => h2 z hz

theorem OE.adm {L : List Lab.Var} (h : OE L) : Adm (L.map PL) := by
  induction L with
  | nil => exact adm_nil
  | cons y l ih =>
    have h' := List.pairwise_cons.1 h
    refine adm_cons.2 ⟨fun hy => ?_, ih h'.2⟩
    rw [List.count_eq_zero.2 fun hm => ?_]
    · exact Even.zero
    · obtain ⟨z, hz, hz1⟩ := List.mem_map.1 hm
      exact one_ne_zero (hz1.symm.trans (h'.1 z hz hy))

/-- Section 3.1: by Lemma 20 (`lem:adm`), `c(M)` is admissible. -/
theorem cM_admissible (o : LinearOrder Lab.Var) (M : Multiset Lab.Var) :
    Adm ((cList o M).map PL) := (cList_OE o M).adm

/-- Proof of Lemma 22 (`lem:propS`): `c(M ∖ {x})` is obtained from `c(M)` by removing `x`. -/
theorem cList_erase (o : LinearOrder Lab.Var) (M : Multiset Lab.Var) (x : Lab.Var) :
    cList o (M.erase x) = (cList o M).erase x := by
  let r : Lab.Var → Lab.Var → Prop := fun y z => (PL y = 0 → PL z = 0) ∧ (PL y = PL z → y ≤ z)
  have hr : ∀ M, (cList o M).Pairwise r := fun M => by
    refine (cList_OE o M).and ?_
    refine List.pairwise_append.2 ⟨?_, ?_, fun y hy z hz h => ?_⟩
    · exact List.Pairwise.imp (S := fun y z => PL y = PL z → y ≤ z) (fun h _ => h)
        (Multiset.pairwise_sort _ (· ≤ ·))
    · exact List.Pairwise.imp (S := fun y z => PL y = PL z → y ≤ z) (fun h _ => h)
        (Multiset.pairwise_sort _ (· ≤ ·))
    · have h1 := (Multiset.mem_filter.1 ((Multiset.mem_sort _).1 hy)).2
      have h2 := (Multiset.mem_filter.1 ((Multiset.mem_sort _).1 hz)).2
      exact absurd (h.symm.trans h1) h2
  refine List.Perm.eq_of_pairwise (le := r) ?_ (hr _) ((hr M).sublist List.erase_sublist) ?_
  · intro y z _ _ h1 h2
    have h : PL y = PL z := by
      rcases zmod2 (PL y) with h | h
      · rw [h, h1.1 h]
      · rcases zmod2 (PL z) with h' | h'
        · rw [h', h2.1 h']
        · rw [h, h']
    exact le_antisymm (h1.2 h) (h2.2 h.symm)
  · rw [← Multiset.coe_eq_coe, cList_coe, ← Multiset.coe_erase, cList_coe]

/-- Proof of Lemma 22 (`lem:propS`): if `y_0` is the first letter of `c(M)` and `x ≠ y_0`, then
`c(M ∖ {x})` begins with `y_0`; if `x` is odd, then `y_0` is odd. -/
theorem cList_erase_head (o : LinearOrder Lab.Var) {M : Multiset Lab.Var} {x y₀ : Lab.Var}
    {l : List Lab.Var} (hM : cList o M = y₀ :: l) (hx : x ∈ M) (hne : x ≠ y₀) :
    (∃ l', cList o (M.erase x) = y₀ :: l') ∧ (PL x = 1 → PL y₀ = 1) := by
  constructor
  · rw [cList_erase, hM, List.erase_cons_tail (by simpa using Ne.symm hne)]
    exact ⟨_, rfl⟩
  · intro h1
    have hx' : x ∈ y₀ :: l := by
      rw [← hM, ← Multiset.mem_coe, cList_coe]; exact hx
    have hO := cList_OE o M
    rw [hM] at hO
    refine (zmod2 _).resolve_left fun h0 => ?_
    have := (List.pairwise_cons.1 hO).1 x ((List.mem_cons.1 hx').resolve_left hne) h0
    exact one_ne_zero (h1.symm.trans this)

/-! ### Lemma 22 (`lem:propS`) -/

theorem isTIdeal_I (n : ℕ) : Lab.IsTIdeal (I K n) := Lab.isTIdeal_tIdeal _

theorem isTIdeal_J (n : ℕ) : Lab.IsTIdeal (J K n) := Lab.isTIdeal_tIdeal _

/-- A graded endomorphism of `F` with prescribed images of three variables. -/
theorem exists_endo₃ {x y z : Lab.Var} (hxy : y ≠ x) (hxz : z ≠ x) (hyz : z ≠ y) {u v w : Lab.F K}
    (hu : u ∈ (Lab.grading K).comp (Lab.deg x.1) ⊓ Lab.parity K (Lab.par x.1))
    (hv : v ∈ (Lab.grading K).comp (Lab.deg y.1) ⊓ Lab.parity K (Lab.par y.1))
    (hw : w ∈ (Lab.grading K).comp (Lab.deg z.1) ⊓ Lab.parity K (Lab.par z.1)) :
    ∃ φ : Lab.F K →ₙₐ[K] Lab.F K, Lab.IsGradedHom (Lab.grading K) φ ∧
      φ (FreeZ.var K _ x) = u ∧ φ (FreeZ.var K _ y) = v ∧ φ (FreeZ.var K _ z) = w := by
  obtain ⟨φ, hφ, hφv⟩ := Lab.exists_endo (K := K)
    (fun t => if t = x then u else if t = y then v else if t = z then w else FreeZ.var K _ t)
    (fun t => by
      by_cases h1 : t = x
      · subst h1; rw [ite_eq_left rfl]; exact hu
      by_cases h2 : t = y
      · subst h2; rw [ite_eq_right h1, ite_eq_left rfl]; exact hv
      by_cases h3 : t = z
      · subst h3; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]; exact hw
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
      exact Lab.var_mem_comp t)
  refine ⟨φ, hφ, ?_, ?_, ?_⟩
  · rw [hφv, ite_eq_left rfl]
  · rw [hφv, ite_eq_right hxy, ite_eq_left rfl]
  · rw [hφv, ite_eq_right hxz, ite_eq_right hyz, ite_eq_left rfl]

/-- Renaming in the indices: the variables `(a, 0), (b, 1), (c, 2)` are different. -/
theorem idx_ne {s t : Lab.L} {i j : ℕ} (h : i ≠ j) : ((s, i) : Lab.Var) ≠ (t, j) :=
  fun h' => h (congrArg Prod.snd h')

/-- Homogeneous images of `x_0, x_1, x_2` in an element of a `T`-ideal. -/
theorem exists_endo_idx {s₀ s₁ s₂ : Lab.L} {u v w : Lab.F K}
    (hu : u ∈ (Lab.grading K).comp (Lab.deg s₀) ⊓ Lab.parity K (Lab.par s₀))
    (hv : v ∈ (Lab.grading K).comp (Lab.deg s₁) ⊓ Lab.parity K (Lab.par s₁))
    (hw : w ∈ (Lab.grading K).comp (Lab.deg s₂) ⊓ Lab.parity K (Lab.par s₂)) :
    ∃ φ : Lab.F K →ₙₐ[K] Lab.F K, Lab.IsGradedHom (Lab.grading K) φ ∧
      φ (FreeZ.var K _ (s₀, 0)) = u ∧ φ (FreeZ.var K _ (s₁, 1)) = v ∧
      φ (FreeZ.var K _ (s₂, 2)) = w :=
  exists_endo₃ (x := (s₀, 0)) (y := (s₁, 1)) (z := (s₂, 2)) (idx_ne (by omega)) (idx_ne (by omega))
    (idx_ne (by omega)) hu hv hw

theorem S1_sub {n : ℕ} {T' : Submodule K (Lab.F K)} (hT : Lab.IsTIdeal T')
    (h1 : gens₁₄ K n ⊆ T') {a : ℤ} {p : ZMod 2} (hp : (a, p) ∉ Supp (GamZ K n)) {u : Lab.F K}
    (hu : u ∈ (Lab.grading K).comp a ⊓ Lab.parity K p) : u ∈ T' := by
  obtain ⟨φ, hφ, hx, -, -⟩ := exists_endo_idx (K := K) (s₀ := (a, p)) (s₁ := (0, 0)) (s₂ := (0, 0))
    hu (Submodule.zero_mem _) (Submodule.zero_mem _)
  have := hT.stable φ hφ _ (h1 (Or.inl (Or.inl (Or.inl ⟨a, p, hp, rfl⟩))))
  rwa [xv, hx] at this

theorem gens₁₄_sub (n : ℕ) : gens₁₄ K n ⊆ gens K n := fun _ h => Or.inl h

theorem gens₁₄_sub_I (n : ℕ) : gens₁₄ K n ⊆ I K n :=
  (gens₁₄_sub n).trans (Lab.subset_tIdeal _)

theorem not_supp_of_parity (n : ℕ) {a : ℤ} {p : ZMod 2} (hp : p ≠ (a : ZMod 2)) :
    (a, p) ∉ Supp (GamZ K n) := fun h => hp ((ok_iff K n ((a, p), 0)).2 h).2.2

theorem not_supp_of_deg (n : ℕ) {a : ℤ} (ha : a < 1 ∨ (n : ℤ) < a) (p : ZMod 2) :
    (a, p) ∉ Supp (GamZ K n) := fun h => by
  have := (ok_iff K n ((a, p), 0)).2 h
  have h1 : 1 ≤ a := this.1
  have h2 : a ≤ n := this.2.1
  omega

/-- Proof of Lemma 22 (`lem:propS`): in `F / I^s_n` the parity of a homogeneous element is
determined by its degree. -/
theorem parity_det (n : ℕ) {a : ℤ} {p : ZMod 2} (hp : p ≠ (a : ZMod 2)) {u : Lab.F K}
    (hu : u ∈ (Lab.grading K).comp a ⊓ Lab.parity K p) : u ∈ I K n :=
  S1_sub (isTIdeal_I n) (gens₁₄_sub_I n) (not_supp_of_parity n hp) hu

/-- Every element of degree `a` is the sum of an even and an odd element of degree `a`. -/
theorem exists_parts {a : ℤ} {u : Lab.F K} (hu : u ∈ (Lab.grading K).comp a) :
    ∃ u₀ u₁, u₀ ∈ (Lab.grading K).comp a ⊓ Lab.parity K 0 ∧
      u₁ ∈ (Lab.grading K).comp a ⊓ Lab.parity K 1 ∧ u = u₀ + u₁ := by
  have h := (Lab.grading K).parity a hu
  have h2 : (⨆ p, (Lab.grading K).comp a ⊓ Lab.parity K p) ≤
      ((Lab.grading K).comp a ⊓ Lab.parity K 0) ⊔ ((Lab.grading K).comp a ⊓ Lab.parity K 1) := by
    refine iSup_le fun p => ?_
    rcases zmod2 p with rfl | rfl
    · exact le_sup_left
    · exact le_sup_right
  obtain ⟨u₀, h0, u₁, h1, rfl⟩ := Submodule.mem_sup.1 (h2 h)
  exact ⟨u₀, u₁, h0, h1, rfl⟩

/-- Modulo `I^s_n`, an element of degree `a` has the parity `a mod 2`. -/
theorem exists_rep (n : ℕ) {a : ℤ} {u : Lab.F K} (hu : u ∈ (Lab.grading K).comp a) :
    ∃ u', u' ∈ (Lab.grading K).comp a ⊓ Lab.parity K (a : ZMod 2) ∧ u - u' ∈ I K n := by
  obtain ⟨u₀, u₁, h0, h1, rfl⟩ := exists_parts hu
  rcases zmod2 (a : ZMod 2) with h | h
  · refine ⟨u₀, by rw [h]; exact h0, ?_⟩
    rw [add_sub_cancel_left]
    exact parity_det n (by rw [h]; exact one_ne_zero) h1
  · refine ⟨u₁, by rw [h]; exact h1, ?_⟩
    rw [add_sub_cancel_right]
    exact parity_det n (by rw [h]; exact zero_ne_one) h0

theorem mul_sub_mem (n : ℕ) {u u' v v' : Lab.F K} (hu : u - u' ∈ I K n) (hv : v - v' ∈ I K n) :
    u * v - u' * v' ∈ I K n := by
  have := Submodule.add_mem _ ((isTIdeal_I n).mul_right _ v hu) ((isTIdeal_I n).mul_left u' _ hv)
  convert this using 1
  rw [sub_mul, mul_sub]
  abel

/-- Proof of Lemma 22 (`lem:propS`), (C1): `ū = 0` if `a ∉ {1, …, n}`. -/
theorem C1 (n : ℕ) {a : ℤ} (ha : a < 1 ∨ (n : ℤ) < a) {u : Lab.F K}
    (hu : u ∈ (Lab.grading K).comp a) : u ∈ I K n := by
  obtain ⟨u₀, u₁, h0, h1, rfl⟩ := exists_parts hu
  exact Submodule.add_mem _
    (S1_sub (isTIdeal_I n) (gens₁₄_sub_I n) (not_supp_of_deg n ha 0) h0)
    (S1_sub (isTIdeal_I n) (gens₁₄_sub_I n) (not_supp_of_deg n ha 1) h1)

/-- Proof of Lemma 22 (`lem:propS`), (C2): `ū v̄ = 0` if `a` is even and `b` is odd. -/
theorem C2 (n : ℕ) {a b : ℤ} (ha : Even a) (hb : Odd b) {u v : Lab.F K}
    (hu : u ∈ (Lab.grading K).comp a) (hv : v ∈ (Lab.grading K).comp b) : u * v ∈ I K n := by
  by_cases hd : 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ n
  · obtain ⟨u', hu', hu1⟩ := exists_rep n hu
    obtain ⟨v', hv', hv1⟩ := exists_rep n hv
    refine (Submodule.sub_mem_iff_left _ ?_).1 (mul_sub_mem n hu1 hv1)
    obtain ⟨φ, hφ, hx, hy, -⟩ := exists_endo_idx (K := K) (s₀ := (a, (a : ZMod 2)))
      (s₁ := (b, (b : ZMod 2))) (s₂ := (0, 0)) hu' hv' (Submodule.zero_mem _)
    have := (isTIdeal_I n).stable φ hφ _ (gens₁₄_sub_I n
      (Or.inl (Or.inl (Or.inr ⟨a, b, hd.1, hd.2.1, ha, hb, hd.2.2, rfl⟩))))
    rwa [S2, map_mul, xz, xz, xv, xv, hx, hy] at this
  · by_cases h1 : 1 ≤ a
    · by_cases h2 : 1 ≤ b
      · exact C1 n (Or.inr (by omega)) ((Lab.grading K).isGrading.mul_mem hu hv)
      · exact (isTIdeal_I n).mul_left _ _ (C1 n (Or.inl (by omega)) hv)
    · exact (isTIdeal_I n).mul_right _ _ (C1 n (Or.inl (by omega)) hu)

theorem C3_le (n : ℕ) {a b : ℤ} (ha1 : 1 ≤ a) (hab : a ≤ b) (hn : a + b ≤ n) (ha : Even a)
    (hb : Even b) {u v : Lab.F K} (hu : u ∈ (Lab.grading K).comp a)
    (hv : v ∈ (Lab.grading K).comp b) : (b : K) • (u * v) - (a : K) • (v * u) ∈ I K n := by
  obtain ⟨u', hu', hu1⟩ := exists_rep n hu
  obtain ⟨v', hv', hv1⟩ := exists_rep n hv
  obtain ⟨φ, hφ, hx, hy, -⟩ := exists_endo_idx (K := K) (s₀ := (a, (a : ZMod 2)))
    (s₁ := (b, (b : ZMod 2))) (s₂ := (0, 0)) hu' hv' (Submodule.zero_mem _)
  have h := (isTIdeal_I n).stable φ hφ _ (gens₁₄_sub_I n
    (Or.inl (Or.inr ⟨a, b, ha1, hab, ha, hb, hn, rfl⟩)))
  rw [S3, map_sub, map_smul, map_smul, map_mul, map_mul, xz, xz, xv, xv, hx, hy] at h
  have h1 := Submodule.smul_mem _ (b : K) (mul_sub_mem n hu1 hv1)
  have h2 := Submodule.smul_mem _ (a : K) (mul_sub_mem n hv1 hu1)
  convert Submodule.add_mem _ h (Submodule.sub_mem _ h1 h2) using 1
  rw [smul_sub, smul_sub]
  abel

/-- Proof of Lemma 22 (`lem:propS`), (C3): `b ū v̄ = a v̄ ū` if `a, b ≥ 1` are even. -/
theorem C3 (n : ℕ) {a b : ℤ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (ha : Even a) (hb : Even b)
    {u v : Lab.F K} (hu : u ∈ (Lab.grading K).comp a) (hv : v ∈ (Lab.grading K).comp b) :
    (b : K) • (u * v) - (a : K) • (v * u) ∈ I K n := by
  rcases le_or_gt (a + b) n with hn | hn
  · rcases le_total a b with hab | hab
    · exact C3_le n ha1 hab hn ha hb hu hv
    · have := Submodule.neg_mem _ (C3_le n hb1 hab (by omega) hb ha hv hu)
      rwa [neg_sub] at this
  · exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (C1 n (Or.inr hn) ((Lab.grading K).isGrading.mul_mem hu hv)))
      (Submodule.smul_mem _ _
        (C1 n (Or.inr (by omega)) ((Lab.grading K).isGrading.mul_mem hv hu)))

/-- (S4) for elements of the right parity, in every `T`-ideal containing (S1)–(S4). -/
theorem S4_sub {n : ℕ} {T' : Submodule K (Lab.F K)} (hT : Lab.IsTIdeal T')
    (h1 : gens₁₄ K n ⊆ T') {a b : ℤ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hn : a + b ≤ n) (ha : Odd a)
    (hb : Odd b) {u v : Lab.F K} (hu : u ∈ (Lab.grading K).comp a ⊓ Lab.parity K (a : ZMod 2))
    (hv : v ∈ (Lab.grading K).comp b ⊓ Lab.parity K (b : ZMod 2)) : u * v - v * u ∈ T' := by
  have key : ∀ {a b : ℤ}, 1 ≤ a → a ≤ b → a + b ≤ n → Odd a → Odd b → ∀ {u v : Lab.F K},
      u ∈ (Lab.grading K).comp a ⊓ Lab.parity K (a : ZMod 2) →
      v ∈ (Lab.grading K).comp b ⊓ Lab.parity K (b : ZMod 2) → u * v - v * u ∈ T' := by
    intro a b ha1 hab hn ha hb u v hu hv
    obtain ⟨φ, hφ, hx, hy, -⟩ := exists_endo_idx (K := K) (s₀ := (a, (a : ZMod 2)))
      (s₁ := (b, (b : ZMod 2))) (s₂ := (0, 0)) hu hv (Submodule.zero_mem _)
    have h := hT.stable φ hφ _ (h1 (Or.inr ⟨a, b, ha1, hab, ha, hb, hn, rfl⟩))
    rwa [S4, map_sub, map_mul, map_mul, xz, xz, xv, xv, hx, hy] at h
  rcases le_total a b with hab | hab
  · exact key ha1 hab hn ha hb hu hv
  · have := Submodule.neg_mem _ (key hb1 hab (by omega) hb ha hv hu)
    rwa [neg_sub] at this

/-- Proof of Lemma 22 (`lem:propS`), (C4): `ū v̄ = v̄ ū` if `a, b` are odd. -/
theorem C4 (n : ℕ) {a b : ℤ} (ha : Odd a) (hb : Odd b) {u v : Lab.F K}
    (hu : u ∈ (Lab.grading K).comp a) (hv : v ∈ (Lab.grading K).comp b) :
    u * v - v * u ∈ I K n := by
  by_cases hd : 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ n
  · obtain ⟨u', hu', hu1⟩ := exists_rep n hu
    obtain ⟨v', hv', hv1⟩ := exists_rep n hv
    have h := S4_sub (isTIdeal_I n) (gens₁₄_sub_I n) hd.1 hd.2.1 hd.2.2 ha hb hu' hv'
    convert Submodule.add_mem _ h
      (Submodule.sub_mem _ (mul_sub_mem n hu1 hv1) (mul_sub_mem n hv1 hu1)) using 1
    abel
  · by_cases h1 : 1 ≤ a
    · by_cases h2 : 1 ≤ b
      · exact Submodule.sub_mem _
          (C1 n (Or.inr (by omega)) ((Lab.grading K).isGrading.mul_mem hu hv))
          (C1 n (Or.inr (by omega)) ((Lab.grading K).isGrading.mul_mem hv hu))
      · have h := C1 n (Or.inl (by omega)) hv
        exact Submodule.sub_mem _ ((isTIdeal_I n).mul_left _ _ h) ((isTIdeal_I n).mul_right _ _ h)
    · have h := C1 n (Or.inl (by omega)) hu
      exact Submodule.sub_mem _ ((isTIdeal_I n).mul_right _ _ h) ((isTIdeal_I n).mul_left _ _ h)

/-- (S5) for elements of the right parity, in every `T`-ideal containing it. -/
theorem S5_sub {T' : Submodule K (Lab.F K)} (hT : Lab.IsTIdeal T') {a b c : ℤ}
    (h1 : S5 K a b c ∈ T') {u v w : Lab.F K}
    (hu : u ∈ (Lab.grading K).comp a ⊓ Lab.parity K (a : ZMod 2))
    (hv : v ∈ (Lab.grading K).comp b ⊓ Lab.parity K (b : ZMod 2))
    (hw : w ∈ (Lab.grading K).comp c ⊓ Lab.parity K (c : ZMod 2)) :
    ((b + c : ℤ) : K) • (u * (v * w)) - ((a + c : ℤ) : K) • (v * (u * w)) ∈ T' := by
  obtain ⟨φ, hφ, hx, hy, hz⟩ := exists_endo_idx (K := K) (s₀ := (a, (a : ZMod 2)))
    (s₁ := (b, (b : ZMod 2))) (s₂ := (c, (c : ZMod 2))) hu hv hw
  have h := hT.stable φ hφ _ h1
  rwa [S5, map_sub, map_smul, map_smul, map_mul, map_mul, map_mul, map_mul, xz, xz, xz, xv, xv, xv,
    hx, hy, hz] at h

/-- Proof of Lemma 22 (`lem:propS`), (C5): `(b+c) ū(v̄ w̄) = (a+c) v̄(ū w̄)` if `a, b, c ≥ 1` are
odd. -/
theorem C5 (n : ℕ) {a b c : ℤ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (ha : Odd a) (hb : Odd b)
    (hc : Odd c) {u v w : Lab.F K} (hu : u ∈ (Lab.grading K).comp a)
    (hv : v ∈ (Lab.grading K).comp b) (hw : w ∈ (Lab.grading K).comp c) :
    ((b + c : ℤ) : K) • (u * (v * w)) - ((a + c : ℤ) : K) • (v * (u * w)) ∈ I K n := by
  have hG := (Lab.grading K).isGrading
  rcases le_or_gt (a + b + c) n with hn | hn
  · obtain ⟨u', hu', hu1⟩ := exists_rep n hu
    obtain ⟨v', hv', hv1⟩ := exists_rep n hv
    obtain ⟨w', hw', hw1⟩ := exists_rep n hw
    have h := S5_sub (isTIdeal_I n) (Lab.subset_tIdeal _
      (Or.inr ⟨a, b, c, ha1, hb1, hc1, ha, hb, hc, hn, rfl⟩)) hu' hv' hw'
    have h1 := Submodule.smul_mem _ ((b + c : ℤ) : K)
      (mul_sub_mem n hu1 (mul_sub_mem n hv1 hw1))
    have h2 := Submodule.smul_mem _ ((a + c : ℤ) : K)
      (mul_sub_mem n hv1 (mul_sub_mem n hu1 hw1))
    convert Submodule.add_mem _ h (Submodule.sub_mem _ h1 h2) using 1
    rw [smul_sub, smul_sub]
    abel
  · exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (C1 n (Or.inr (by omega)) (hG.mul_mem hu (hG.mul_mem hv hw))))
      (Submodule.smul_mem _ _ (C1 n (Or.inr (by omega)) (hG.mul_mem hv (hG.mul_mem hu hw))))

theorem rn_cons (y : Lab.Var) {L : List Lab.Var} (hL : L ≠ []) :
    rn K (y :: L) = FreeZ.var K _ y * rn K L := by
  cases L with
  | nil => exact absurd rfl hL
  | cons b l =>
    simp only [rn]
    rw [FreeZ.basis_eq_rnorm, FreeZ.basis_eq_rnorm, List.map_cons, rnorm_cons]

theorem mdeg_coe (L : List Lab.Var) : mdeg (L : Multiset Lab.Var) = (L.map deg).sum := by
  simp [mdeg]

theorem mdeg_cons (y : Lab.Var) (L : List Lab.Var) :
    mdeg (y :: L : List Lab.Var) = deg y + mdeg (L : Multiset Lab.Var) := by
  rw [mdeg_coe, mdeg_coe, List.map_cons, List.sum_cons]

theorem wordSpan_mono {p q : List Lab.Var → Prop} (h : ∀ l, p l → q l) :
    FreeZ.wordSpan K PL p ≤ FreeZ.wordSpan K _ q :=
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

theorem var_mem_multi (x : Lab.Var) : FreeZ.var K PL x ∈ FreeZ.multi K _ ({x} : Multiset _) :=
  FreeZ.basis_mem_wordSpan (par := PL) (x, []) rfl

theorem rn_mem_multi (L : List Lab.Var) : rn K L ∈ FreeZ.multi K _ (L : Multiset Lab.Var) := by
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

/-- Proof of Lemma 22 (`lem:propS`), Case 1: `W x ∈ y_0 F_{M ∖ {y_0}}` for `W = y_0` and for
`W = y_0 W'`. -/
theorem Wx_mem (y₀ x : Lab.Var) (l : List Lab.Var) :
    rn K (y₀ :: l) * FreeZ.var K _ x ∈
      (FreeZ.multi K _ (x ::ₘ (l : Multiset Lab.Var))).map
        (LinearMap.mulLeft K (FreeZ.var K _ y₀)) := by
  cases l with
  | nil => exact ⟨FreeZ.var K _ x, FreeZ.basis_mem_wordSpan (x, []) rfl, rfl⟩
  | cons b l =>
    have hZ := (FreeZ.isZinbielSuperalgebra K PL).zinbiel (Lab.var_mem_comp (K := K) y₀).2
      (FreeZ.basis_mem_wordSpan (K := K) (par := PL)
        (p := fun l' => parSum PL l' = parSum PL (b :: l)) (b, l) rfl)
      (Lab.var_mem_comp (K := K) x).2
    rw [rn_cons y₀ (List.cons_ne_nil b l)]
    have h1 := mul_mem_multi (rn_mem_multi (K := K) (b :: l)) (var_mem_multi x)
    have h2 := mul_mem_multi (var_mem_multi (K := K) x) (rn_mem_multi (K := K) (b :: l))
    rw [add_comm, Multiset.singleton_add] at h1
    rw [Multiset.singleton_add] at h2
    refine ⟨_, Submodule.add_mem _ h1 (zsmul_mem h2
      (koszulSign (parSum PL (b :: l)) (Lab.par x.1))), ?_⟩
    rw [LinearMap.mulLeft_apply, mul_add, mul_smul_comm]
    exact hZ.symm

theorem Ok.even {n : ℕ} {x : Lab.Var} (h : Ok n x) (h0 : PL x = 0) : Even (deg x) :=
  ZMod.intCast_eq_zero_iff_even.1 (h.2.2.symm.trans h0)

theorem Ok.odd {n : ℕ} {x : Lab.Var} (h : Ok n x) (h1 : PL x = 1) : Odd (deg x) :=
  ZMod.intCast_eq_one_iff_odd.1 (h.2.2.symm.trans h1)

theorem mdeg_nonneg {L : List Lab.Var} (hL : ∀ z ∈ L, 1 ≤ deg z) :
    0 ≤ mdeg (L : Multiset Lab.Var) := by
  rw [mdeg_coe]
  refine List.sum_nonneg fun c hc => ?_
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hc
  have := hL z hz
  omega

theorem one_le_mdeg {L : List Lab.Var} (hne : L ≠ []) (hL : ∀ z ∈ L, 1 ≤ deg z) :
    1 ≤ mdeg (L : Multiset Lab.Var) := by
  obtain ⟨y, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h1 := mdeg_nonneg (L := l) fun z hz => hL z (List.mem_cons_of_mem _ hz)
  have h2 := hL y (List.mem_cons_self ..)
  rw [mdeg_cons]
  omega

theorem mem_sup_of_ratio {V J' : Submodule K (Lab.F K)} {A B : Lab.F K} {α β : K} (hβ : β ≠ 0)
    (h : β • A - α • B ∈ J') (hB : B ∈ V) : A ∈ V ⊔ J' := by
  have h1 := Submodule.smul_mem _ β⁻¹ h
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hβ, one_smul, smul_smul] at h1
  rw [← sub_add_cancel A ((β⁻¹ * α) • B)]
  exact Submodule.add_mem _ (Submodule.mem_sup_right h1)
    (Submodule.mem_sup_left (Submodule.smul_mem _ _ hB))

/-- Proof of Lemma 22 (`lem:propS`), Case 1: `x` even. -/
theorem case1 {n : ℕ} (hK : CharOK K n) {y₀ x : Lab.Var} {l : List Lab.Var} (hx : Ok n x)
    (hl : ∀ z ∈ y₀ :: l, Ok n z) (hxe : PL x = 0) :
    FreeZ.var K _ x * rn K (y₀ :: l) ∈
      (FreeZ.multi K _ (x ::ₘ (l : Multiset Lab.Var))).map
        (LinearMap.mulLeft K (FreeZ.var K _ y₀)) ⊔ I K n := by
  have hW1 := one_le_mdeg (List.cons_ne_nil y₀ l) fun z hz => (hl z hz).1
  have hxc := (Lab.var_mem_comp (K := K) x).1
  rcases le_or_gt (mdeg (y₀ :: l : List _)) n with hle | hlt
  · rcases Int.even_or_odd (mdeg (y₀ :: l : List _)) with hW | hW
    · exact mem_sup_of_ratio (hK.int hW1 hle)
        (C3 n hx.1 hW1 (hx.even hxe) hW hxc (rn_mem_comp _)) (Wx_mem y₀ x l)
    · exact Submodule.mem_sup_right (C2 n (hx.even hxe) hW hxc (rn_mem_comp _))
  · exact Submodule.mem_sup_right ((isTIdeal_I n).mul_left _ _
      (C1 n (Or.inr hlt) (rn_mem_comp _)))

/-- Proof of Lemma 22 (`lem:propS`), Case 2: `x` odd and `W` odd. -/
theorem case2 {n : ℕ} {y₀ x : Lab.Var} {l : List Lab.Var} (hx : Ok n x)
    (hxo : PL x = 1) (hW : Odd (mdeg (y₀ :: l : List _))) :
    FreeZ.var K _ x * rn K (y₀ :: l) ∈
      (FreeZ.multi K _ (x ::ₘ (l : Multiset Lab.Var))).map
        (LinearMap.mulLeft K (FreeZ.var K _ y₀)) ⊔ I K n := by
  have h := C4 (K := K) n (hx.odd hxo) hW (Lab.var_mem_comp (K := K) x).1 (rn_mem_comp (y₀ :: l))
  exact mem_sup_of_ratio (β := 1) (α := 1) one_ne_zero (by rwa [one_smul, one_smul])
    (Wx_mem y₀ x l)

/-- Proof of Lemma 22 (`lem:propS`), Case 3: `x` odd and `W` even; then `y_0` is odd. -/
theorem case3 {n : ℕ} (hK : CharOK K n) {y₀ x : Lab.Var} {l : List Lab.Var} (hx : Ok n x)
    (hl : ∀ z ∈ y₀ :: l, Ok n z) (hxo : PL x = 1) (hy : PL y₀ = 1)
    (hW : Even (mdeg (y₀ :: l : List _))) :
    FreeZ.var K _ x * rn K (y₀ :: l) ∈
      (FreeZ.multi K _ (x ::ₘ (l : Multiset Lab.Var))).map
        (LinearMap.mulLeft K (FreeZ.var K _ y₀)) ⊔ I K n := by
  have hy₀ := hl y₀ (List.mem_cons_self ..)
  have hl' : ∀ z ∈ l, 1 ≤ deg z := fun z hz => (hl z (List.mem_cons_of_mem _ hz)).1
  have hW1 := one_le_mdeg (List.cons_ne_nil y₀ l) fun z hz => (hl z hz).1
  have hc : Odd (mdeg (l : Multiset Lab.Var)) := by
    rw [mdeg_cons] at hW
    have h1 := hy₀.odd hy
    rcases Int.even_or_odd (mdeg (l : Multiset Lab.Var)) with h | h
    · exact absurd hW (Int.not_even_iff_odd.2 (h1.add_even h))
    · exact h
  have hne : l ≠ [] := by
    rintro rfl
    simp [mdeg] at hc
  rcases le_or_gt (mdeg (y₀ :: l : List _)) n with hle | hlt
  · have hK' := hK.int hW1 hle
    rw [mdeg_cons] at hK'
    have h := C5 (K := K) n hx.1 hy₀.1 (one_le_mdeg hne hl') (hx.odd hxo) (hy₀.odd hy) hc
      (Lab.var_mem_comp (K := K) x).1 (Lab.var_mem_comp (K := K) y₀).1 (rn_mem_comp l)
    rw [rn_cons y₀ hne]
    refine mem_sup_of_ratio hK' h ⟨FreeZ.var K PL x * rn K l, ?_, rfl⟩
    have h2 := mul_mem_multi (var_mem_multi (K := K) x) (rn_mem_multi (K := K) l)
    rwa [Multiset.singleton_add] at h2
  · exact Submodule.mem_sup_right ((isTIdeal_I n).mul_left _ _
      (C1 n (Or.inr hlt) (rn_mem_comp _)))

theorem lem_step {n : ℕ} (hK : CharOK K n) {y₀ x : Lab.Var} {L' : List Lab.Var}
    (hx : x ∈ y₀ :: L') (hOE : OE (y₀ :: L')) (hL : ∀ z ∈ y₀ :: L', Ok n z) :
    FreeZ.var K _ x * rn K ((y₀ :: L').erase x) ∈
      (FreeZ.multi K _ (L' : Multiset Lab.Var)).map (LinearMap.mulLeft K (FreeZ.var K _ y₀)) ⊔
        I K n := by
  by_cases hxy : x = y₀
  · subst hxy
    rw [List.erase_cons_head]
    exact Submodule.mem_sup_left ⟨rn K L', rn_mem_multi L', rfl⟩
  have hxL' : x ∈ L' := (List.mem_cons.1 hx).resolve_left hxy
  rw [List.erase_cons_tail (by simpa using Ne.symm hxy)]
  have hl : ∀ z ∈ y₀ :: L'.erase x, Ok n z := fun z hz => hL z (by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_of_mem_erase hz))
  have hM : (L' : Multiset Lab.Var) = x ::ₘ ((L'.erase x : List Lab.Var) : Multiset Lab.Var) := by
    rw [← Multiset.coe_erase, Multiset.cons_erase (Multiset.mem_coe.2 hxL')]
  rw [hM]
  rcases zmod2 (PL x) with h0 | h1
  · exact case1 hK (hL x hx) hl h0
  · rcases Int.even_or_odd (mdeg (y₀ :: L'.erase x : List _)) with hW | hW
    · refine case3 hK (hL x hx) hl h1 ((zmod2 _).resolve_left fun h0 => ?_) hW
      exact one_ne_zero (h1.symm.trans ((List.pairwise_cons.1 hOE).1 x hxL' h0))
    · exact case2 (hL x hx) h1 hW

/-- Lemma 22 (`lem:propS`), for every arrangement `L` of `M` in which the odd letters precede the
even ones: `F_M ⊆ K [L] + I^s_n`. -/
theorem lem_propS_list {n : ℕ} (hK : CharOK K n) {L : List Lab.Var} (hOE : OE L)
    (hL : ∀ z ∈ L, Ok n z) :
    FreeZ.multi K _ (L : Multiset Lab.Var) ≤ K ∙ rn K L ⊔ I K n := by
  suffices H : ∀ (m : ℕ) (L : List Lab.Var), L.length = m → OE L → (∀ z ∈ L, Ok n z) →
      FreeZ.multi K PL (L : Multiset Lab.Var) ≤ K ∙ rn K L ⊔ I K n from H _ L rfl hOE hL
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro L hm hOE hL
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
      refine ih _ hlen' _ rfl (hOE.sublist List.erase_sublist)
        (fun z hz => hL z (List.mem_of_mem_erase hz)) ?_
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
    · exact sup_le hle le_sup_right (lem_step hK hxL hOE hL)
    rintro _ ⟨f, hf, rfl⟩
    have hf' := ih L'.length (by rw [← hm]; simp) L' rfl (List.pairwise_cons.1 hOE).2
      (fun z hz => hL z (List.mem_cons_of_mem _ hz)) hf
    obtain ⟨p', hp', q', hq', rfl⟩ := Submodule.mem_sup.1 hf'
    obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hp'
    rw [LinearMap.mulLeft_apply, mul_add, mul_smul_comm, ← rn_cons y₀ hL'ne]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_right ((isTIdeal_I n).mul_left _ _ hq'))

/-- Lemma 22 (`lem:propS`) over a field of characteristic `0` or `p > n`:
`F_M ⊆ K c(M) + I^s_n`. -/
theorem lem_propS_of {n : ℕ} (hK : CharOK K n) (o : LinearOrder Lab.Var) {M : Multiset Lab.Var}
    (hM : ∀ z ∈ M, Ok n z) : FreeZ.multi K _ M ≤ K ∙ cM K o M ⊔ I K n := by
  have := lem_propS_list hK (cList_OE o M) (fun z hz => hM z (by
    rw [← cList_coe o M]; exact Multiset.mem_coe.2 hz))
  rwa [cList_coe] at this

/-- Lemma 22 (`lem:propS`): `F_M ⊆ ℂ c(M) + I^s_n`. -/
theorem lem_propS {n : ℕ} (o : LinearOrder Lab.Var) {M : Multiset Lab.Var}
    (hM : ∀ z ∈ M, Ok n z) : FreeZ.multi ℂ _ M ≤ ℂ ∙ cM ℂ o M ⊔ I ℂ n :=
  lem_propS_of (charOK_of_charZero n) o hM

/-! ### Theorem 23 (`thm:NFsZ`), parts (A) and (B) -/

theorem multi_le_I_of_not (n : ℕ) {M : Multiset Lab.Var} (h : ∃ z ∈ M, ¬ Ok n z) :
    FreeZ.multi K _ M ≤ I K n := by
  obtain ⟨z, hzM, hz⟩ := h
  have hzI : FreeZ.var K PL z ∈ I K n :=
    S1_sub (isTIdeal_I n) (gens₁₄_sub_I n) (fun h => hz ((ok_iff K n z).2 h))
      (Lab.var_mem_comp (K := K) z)
  refine FreeZ.wordSpan_le fun w hw => ?_
  have hw : ((w.1 :: w.2 : List Lab.Var) : Multiset Lab.Var) = M := hw
  exact FreeZ.basis_mem_of_letter _ (isTIdeal_I n).mul_left (isTIdeal_I n).mul_right hzI
    (Multiset.mem_coe.1 (hw ▸ hzM))

/-- Section 1.4, Method: the non-zero structure constants `c(i, j)` with `i + j ≤ n` remain
non-zero in characteristic `p > n`. -/
theorem cNFs_ne_zero {n : ℕ} (hK : CharOK K n) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : ¬ (Even i ∧ Odd j)) (hn : i + j ≤ n) : (ZinbielGradings.cNFs i j : K) ≠ 0 := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩ <;> rcases Nat.even_or_odd' j with ⟨l, rfl | rfl⟩
  · rw [c_even_even k l (by omega) (by omega)]
    exact hK.choose (by omega) (by omega)
  · exact absurd ⟨even_two_mul k, odd_two_mul_add_one l⟩ h
  · rw [c_odd_even k l (by omega)]
    exact hK.choose (by omega) (by omega)
  · rw [c_odd_odd]
    exact hK.choose (by omega) (by omega)

/-- Proof of Theorem 23 (`thm:NFsZ`): the coefficient of Lemma 20 (`lem:adm`), (B), is non-zero in
characteristic `0` or `p > n`. -/
theorem coefS_ne_zero {n : ℕ} (hK : CharOK K n) {ks : List ℕ} (hne : ks ≠ [])
    (hk : ∀ a ∈ ks, 1 ≤ a) (h : Adm (ks.map fun k : ℕ => (k : ZMod 2))) (hs : ks.sum ≤ n) :
    (coefS ks : K) ≠ 0 := by
  induction ks with
  | nil => exact absurd rfl hne
  | cons k ks ih =>
    rcases ks with _ | ⟨b, l⟩
    · simp [coefS]
    rw [List.map_cons, adm_cons] at h
    have hb : ∀ a ∈ b :: l, 1 ≤ a := fun a ha => hk a (List.mem_cons_of_mem _ ha)
    have hs1 : 1 ≤ (b :: l).sum :=
      le_trans (hb b (List.mem_cons_self ..)) (List.le_sum_of_mem (List.mem_cons_self ..))
    rw [List.sum_cons] at hs
    simp only [coefS, Nat.cast_mul]
    refine mul_ne_zero (cNFs_ne_zero hK (hk k (List.mem_cons_self ..)) hs1 ?_ hs)
      (ih (List.cons_ne_nil _ _) hb h.2 (by omega))
    rintro ⟨h1, h2⟩
    have h3 := h.1 (ZMod.natCast_eq_zero_iff_even.2 h1)
    have h4 := sum_parity (b :: l)
    rw [ZMod.natCast_eq_one_iff_odd.2 h2, ZMod.natCast_eq_zero_iff_even.2 h3] at h4
    exact one_ne_zero h4

/-- Proof of Theorem 23 (`thm:NFsZ`): the substitution `x ↦ e_{deg x}` (and `x ↦ 0` for the
variables with labels `(g, p)`, `p ≠ g mod 2`). -/
noncomputable def sb (K : Type*) [Field K] (n : ℕ∞) (z : Lab.Var) : NFs K n :=
  if PL z = (deg z : ZMod 2) then e (deg z).toNat else 0

theorem sb_admissible (n : ℕ∞) : Lab.Admissible (GamZ K n) (sb K n) := by
  intro z
  change sb K n z ∈ (GamZ K n).comp (deg z) ⊓ NFs.parity K n (PL z)
  rw [sb]
  split_ifs with h
  · refine ⟨mem_GamZ_comp_iff.2 ⟨1, (one_smul _ _).symm⟩, ?_⟩
    rcases le_or_gt 0 (deg z) with h0 | h0
    · have h1 := Chain.e_mem_superParity (K := K) (c := ZinbielGradings.cNFs) (n := n) (deg z).toNat
      rwa [← Int.cast_natCast (R := ZMod 2), Int.toNat_of_nonneg h0, ← h] at h1
    · rw [show (deg z).toNat = 0 by omega, Chain.e_eq_zero (Or.inl rfl)]
      exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

theorem toNat_mdeg (L : List Lab.Var) (hL : ∀ z ∈ L, 0 ≤ deg z) :
    (L.map fun z => (deg z).toNat).sum = (mdeg (L : Multiset Lab.Var)).toNat := by
  have : ∀ L : List Lab.Var, (∀ z ∈ L, 0 ≤ deg z) →
      (((L.map fun z => (deg z).toNat).sum : ℕ) : ℤ) = mdeg (L : Multiset Lab.Var) := by
    intro L hL
    induction L with
    | nil => simp [mdeg]
    | cons y l ih =>
      rw [mdeg_cons, List.map_cons, List.sum_cons, Nat.cast_add,
        ih (fun z hz => hL z (List.mem_cons_of_mem _ hz)),
        Int.toNat_of_nonneg (hL y (List.mem_cons_self ..))]
  rw [← this L hL, Int.toNat_natCast]

theorem map_PL {L : List Lab.Var} (hL : ∀ z ∈ L, 1 ≤ deg z ∧ PL z = (deg z : ZMod 2)) :
    (L.map fun z => (deg z).toNat).map (fun k : ℕ => (k : ZMod 2)) = L.map PL := by
  rw [List.map_map]
  refine List.map_congr_left fun z hz => ?_
  have := hL z hz
  rw [Function.comp_apply, ← Int.cast_natCast (R := ZMod 2), Int.toNat_of_nonneg (by omega),
    this.2]

theorem one_le_of_mem_map {L : List Lab.Var} (hL : ∀ z ∈ L, 1 ≤ deg z) :
    ∀ a ∈ L.map (fun z => (deg z).toNat), 1 ≤ a := by
  intro a ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
  have := hL z hz
  omega

/-- Proof of Theorem 23 (`thm:NFsZ`): substituting `e_{deg x}` for every variable `x` maps a
right-normed monomial `[L]` to a multiple of `e_{|L|}`. -/
theorem eval_rn (n : ℕ∞) (L : List Lab.Var) (hL : ∀ z ∈ L, 1 ≤ deg z ∧ PL z = (deg z : ZMod 2)) :
    FreeZ.evalLin _ (sb K n) (rn K L) =
      (coefS (L.map fun z => (deg z).toNat) : K) • e (mdeg (L : Multiset _)).toNat := by
  cases L with
  | nil => simp [rn, coefS]
  | cons y l =>
    have hpos := one_le_of_mem_map (L := y :: l) fun z hz => (hL z hz).1
    have hsum := toNat_mdeg (y :: l) (fun z hz => by have := (hL z hz).1; omega)
    have hs : ∀ z ∈ y :: l, sb K n z = e (deg z).toNat := fun z hz => ite_eq_left (hL z hz).2
    have hm : l.map (sb K n) = (l.map fun z => (deg z).toNat).map e := by
      rw [List.map_map]
      exact List.map_congr_left fun z hz => hs z (List.mem_cons_of_mem _ hz)
    simp only [rn, FreeZ.evalLin_basis]
    rw [hm, hs y (List.mem_cons_self ..), rnorm_e n _ _ hpos, ← hsum]
    rfl

theorem eval_ne_zero {n : ℕ} (hK : CharOK K n) {L : List Lab.Var} (hne : L ≠ [])
    (hL : ∀ z ∈ L, Ok n z) (hA : Adm (L.map PL)) (hs : mdeg (L : Multiset _) ≤ n) :
    FreeZ.evalLin _ (sb K n) (rn K L) ≠ 0 := by
  have hL' : ∀ z ∈ L, 1 ≤ deg z ∧ PL z = (deg z : ZMod 2) :=
  fun z hz => ⟨(hL z hz).1, (hL z hz).2.2⟩
  rw [eval_rn n L hL']
  have h1 := one_le_mdeg hne fun z hz => (hL z hz).1
  refine smul_ne_zero (coefS_ne_zero hK (by simpa using hne)
    (one_le_of_mem_map fun z hz => (hL z hz).1) (by rwa [map_PL hL']) ?_)
    (Chain.e_ne_zero (by omega)
      (by exact_mod_cast (show (mdeg (L : Multiset _)).toNat ≤ n by omega)))
  rw [toNat_mdeg L (fun z hz => by have := (hL z hz).1; omega)]
  omega

/-- Proof of Theorem 23 (`thm:NFsZ`): an admissible monomial of total degree `≤ n` with labels in
the support is not an identity. -/
theorem rn_not_mem_T {n : ℕ} (hK : CharOK K n) {L : List Lab.Var} (hne : L ≠ [])
    (hL : ∀ z ∈ L, Ok n z) (hA : Adm (L.map PL)) (hs : mdeg (L : Multiset _) ≤ n) :
    rn K L ∉ T K n := fun h => eval_ne_zero hK hne hL hA hs (h _ (sb_admissible n))

theorem I_le_T (n : ℕ) : I K n ≤ T K n := I_le_TG n

theorem exists_OE (M : Multiset Lab.Var) : ∃ L : List Lab.Var, (L : Multiset Lab.Var) = M ∧ OE L :=
  by
  refine ⟨(M.filter fun z => PL z = 1).toList ++ (M.filter fun z => ¬ PL z = 1).toList, ?_, ?_⟩
  · rw [← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList, Multiset.filter_add_not]
  · have h1 : ∀ z ∈ (M.filter fun z => PL z = 1).toList, PL z = 1 := fun z hz =>
      (Multiset.mem_filter.1 (Multiset.mem_toList.1 hz)).2
    have h2 : ∀ z ∈ (M.filter fun z => ¬ PL z = 1).toList, PL z = 0 := fun z hz =>
      (zmod2 _).resolve_right (Multiset.mem_filter.1 (Multiset.mem_toList.1 hz)).2
    refine List.pairwise_append.2 ⟨?_, ?_, fun y _ z hz _ => h2 z hz⟩
    · exact List.pairwise_of_forall_mem_list fun y hy z _ h => by
        rw [h1 y hy] at h; exact absurd h one_ne_zero
    · exact List.pairwise_of_forall_mem_list fun y _ z hz _ => h2 z hz

/-- Proof of Theorem 23 (`thm:NFsZ`), (A): the case of a multihomogeneous identity. -/
theorem thmA_multi {n : ℕ} (hK : CharOK K n) {M : Multiset Lab.Var} {f : Lab.F K}
    (hf : f ∈ T K n) (hM : f ∈ FreeZ.multi K _ M) : f ∈ I K n := by
  by_cases hout : ∃ z ∈ M, ¬ Ok n z
  · exact multi_le_I_of_not n hout hM
  have hok : ∀ z ∈ M, Ok n z := fun z hz => by
    by_contra h
    exact hout ⟨z, hz, h⟩
  by_cases hs : mdeg M < 1 ∨ (n : ℤ) < mdeg M
  · exact C1 n hs (multi_le_comp M hM)
  obtain ⟨L, rfl, hOE⟩ := exists_OE M
  have hL : ∀ z ∈ L, Ok n z := fun z hz => hok z (Multiset.mem_coe.2 hz)
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 (lem_propS_list hK hOE hL hM)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hp
  suffices hc : c = 0 by rw [hc, zero_smul, zero_add]; exact hq
  have hT := hf _ (sb_admissible n)
  rw [map_add, I_le_T n hq _ (sb_admissible n), add_zero, map_smul] at hT
  refine (smul_eq_zero.1 hT).resolve_right (eval_ne_zero hK ?_ hL hOE.adm (by omega))
  rintro rfl
  simp [mdeg] at hs

/-- Theorem 23 (`thm:NFsZ`), part (A), over an infinite field of characteristic `0` or `p > n`. -/
theorem thmA_of [Infinite K] {n : ℕ} (hK : CharOK K n) : T K n = I K n := by
  refine le_antisymm ?_ (I_le_T n)
  change Lab.TG (GamZ K n) ≤ I K n
  rw [Labels.IsTIdeal.eq_span_multihomogeneous Lab
    (Lab.isTIdeal_TG (NFs.isZinbielSuperalgebra K n) (GamZ K n))]
  refine Submodule.span_le.2 ?_
  rintro f ⟨hf, M, hM⟩
  exact thmA_multi hK hf hM

/-- Theorem 23 (`thm:NFsZ`), part (A), over an infinite field of characteristic `p > n`. -/
theorem thmA_charP [Infinite K] (p : ℕ) [CharP K p] {n : ℕ} (hp : n < p) : T K n = I K n :=
  thmA_of (charOK_of_charP p hp)

/-- Theorem 23 (`thm:NFsZ`), part (A): `T_ℤ(NF^s_n) = I^s_n`, `1 ≤ n < ∞`. -/
theorem thmA (n : ℕ) : T ℂ n = I ℂ n := thmA_of (charOK_of_charZero n)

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

/-- Theorem 23 (`thm:NFsZ`), part (B), over an infinite field of characteristic `0` or `p > n`:
the images of the monomials `c(M)` form a basis of the relatively free algebra. -/
theorem thmB_basis_of [Infinite K] {n : ℕ} (hK : CharOK K n) (o : LinearOrder Lab.Var) :
    ∃ B : Basis (Idx n) K (Lab.RelFree (GamZ K n)), ∀ M, B M = (T K n).mkQ (cM K o M.1) := by
  classical
  have hTI : Lab.IsTIdeal (T K n) := Lab.isTIdeal_TG (NFs.isZinbielSuperalgebra K n) (GamZ K n)
  let v : Idx n → Lab.RelFree (GamZ K n) := fun M => (T K n).mkQ (cM K o M.1)
  have hwne : ∀ M : Idx n, cList o M.1 ≠ [] := fun M h =>
    M.2.2.1 (by rw [← cList_coe o M.1, h]; rfl)
  have hwok : ∀ M : Idx n, ∀ z ∈ cList o M.1, Ok n z := fun M z hz =>
    M.2.1 z (by rw [← cList_coe o M.1]; exact Multiset.mem_coe.2 hz)
  have hwnot : ∀ M : Idx n, cM K o M.1 ∉ T K n := fun M =>
    rn_not_mem_T hK (hwne M) (hwok M) (cM_admissible o M.1) (by rw [cList_coe]; exact M.2.2.2)
  have hwm : ∀ M : Idx n, cM K o M.1 ∈ FreeZ.multi K PL M.1 := fun M => by
    have := rn_mem_multi (K := K) (cList o M.1)
    rwa [cList_coe] at this
  have hli : LinearIndependent K v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hsum : ∑ j ∈ s, g j • cM K o j.1 ∈ T K n := by
      have : (T K n).mkQ (∑ j ∈ s, g j • cM K o j.1) = 0 := by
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
      by_cases hgood : (∀ z ∈ ((x :: l : List Lab.Var) : Multiset _), Ok n z) ∧
          mdeg ((x :: l : List Lab.Var) : Multiset _) ≤ n
      · let Mi : Idx n := ⟨_, hgood.1, by simp, hgood.2⟩
        obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 (lem_propS_of hK o hgood.1 hbM)
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hp
        have hq0 : (T K n).mkQ q = 0 := (Submodule.Quotient.mk_eq_zero _).2 (I_le_T n hq)
        rw [← hpq, map_add, map_smul, hq0, add_zero]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Mi, rfl⟩)
      · have hT : FreeZ.basis K PL (x, l) ∈ T K n := by
          apply I_le_T n
          by_cases hout : ∃ z ∈ ((x :: l : List Lab.Var) : Multiset _), ¬ Ok n z
          · exact multi_le_I_of_not n hout hbM
          · have hok : ∀ z ∈ ((x :: l : List Lab.Var) : Multiset _), Ok n z :=
              fun z hz => by
                by_contra h
                exact hout ⟨z, hz, h⟩
            have hs : (n : ℤ) < mdeg ((x :: l : List Lab.Var) : Multiset _) := by
              by_contra h
              exact hgood ⟨hok, by omega⟩
            exact C1 n (Or.inr hs) (multi_le_comp _ hbM)
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hT]
        exact Submodule.zero_mem _
    rwa [(FreeZ.basis K PL).span_eq, Submodule.map_top, Submodule.range_mkQ] at h1
  exact ⟨Basis.mk hli hsp, fun M => Basis.mk_apply _ _ _⟩

/-- Theorem 23 (`thm:NFsZ`), part (B), over an infinite field of characteristic `p > n`. -/
theorem thmB_basis_charP [Infinite K] (p : ℕ) [CharP K p] {n : ℕ} (hp : n < p)
    (o : LinearOrder Lab.Var) :
    ∃ B : Basis (Idx n) K (Lab.RelFree (GamZ K n)), ∀ M, B M = (T K n).mkQ (cM K o M.1) :=
  thmB_basis_of (charOK_of_charP p hp) o

/-- Theorem 23 (`thm:NFsZ`), part (B): the images of the monomials `c(M)`, where `M` runs over the
multisets of variables with labels in the support and total degree `≤ n`, form a basis of the
relatively free algebra. -/
theorem thmB_basis (n : ℕ) (o : LinearOrder Lab.Var) :
    ∃ B : Basis (Idx n) ℂ (Lab.RelFree (GamZ ℂ n)), ∀ M, B M = (T ℂ n).mkQ (cM ℂ o M.1) :=
  thmB_basis_of (charOK_of_charZero n) o

/-- Theorem 23 (`thm:NFsZ`), part (B): every admissible monomial `[L]` in `M` is congruent to a
non-zero multiple of `c(M)` (characteristic `0` or `p > n`). -/
theorem thmB_adm {n : ℕ} (hK : CharOK K n) (o : LinearOrder Lab.Var) {L : List Lab.Var}
    (hne : L ≠ []) (hL : ∀ z ∈ L, Ok n z) (hs : mdeg (L : Multiset _) ≤ n)
    (hA : Adm (L.map PL)) :
    ∃ c : K, c ≠ 0 ∧ rn K L - c • cM K o (L : Multiset _) ∈ T K n := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1
    (lem_propS_of hK o (M := L) (fun z hz => hL z (Multiset.mem_coe.1 hz)) (rn_mem_multi L))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hp
  refine ⟨c, ?_, ?_⟩
  · rintro rfl
    rw [zero_smul, zero_add] at hpq
    exact rn_not_mem_T hK hne hL hA hs (hpq ▸ I_le_T n hq)
  · rw [← hpq, add_sub_cancel_left]
    exact I_le_T n hq

/-- Theorem 23 (`thm:NFsZ`), part (B): every monomial which is not admissible lies in
`T_ℤ(NF^s_n)`. -/
theorem thmB_nonadm (n : ℕ) {L : List Lab.Var} (hA : ¬ Adm (L.map PL)) : rn K L ∈ T K n := by
  cases L with
  | nil => exact absurd adm_nil hA
  | cons y l => exact fun a ha => lem_adm_A_eval n hA a fun x => (ha x).2

/-! ### Theorem 23 (`thm:NFsZ`), part (C) -/

/-- Proof of Theorem 23 (`thm:NFsZ`), (C): `(xy)z = 0` for all `x, y, z ∈ B`. -/
theorem Q_mul_mul (x y z : (QTab K).Alg) : x * y * z = 0 := by
  funext k
  rw [Q_mul_apply]
  fin_cases k <;> simp [Q_mul_apply, ZinbielGradings.Table.zero_apply]

theorem Q_even_coord {x : (QTab K).Alg} (hx : x ∈ (QTab K).parity 0) :
    x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 :=
  ⟨hx 0 one_ne_zero, hx 1 one_ne_zero, hx 2 one_ne_zero, hx 3 one_ne_zero, hx 4 one_ne_zero,
    hx 5 one_ne_zero⟩

theorem Q_odd_coord {x : (QTab K).Alg} (hx : x ∈ (QTab K).parity 1) :
    x 6 = 0 ∧ x 7 = 0 ∧ x 8 = 0 :=
  ⟨hx 6 zero_ne_one, hx 7 zero_ne_one, hx 8 zero_ne_one⟩

theorem Q_even_mul' {x : (QTab K).Alg} (hx : x ∈ (QTab K).parity 0) (y : (QTab K).Alg) :
    x * y = 0 := by
  obtain ⟨h0, h1, h2, -⟩ := Q_even_coord hx
  funext k
  rw [Q_mul_apply]
  fin_cases k <;> simp [h0, h1, h2, ZinbielGradings.Table.zero_apply]

theorem Q_odd_comm' {x y : (QTab K).Alg} (hx : x ∈ (QTab K).parity 1)
    (hy : y ∈ (QTab K).parity 1) : x * y = y * x := by
  obtain ⟨h6, h7, h8⟩ := Q_odd_coord hx
  obtain ⟨h6', h7', h8'⟩ := Q_odd_coord hy
  funext k
  rw [Q_mul_apply, Q_mul_apply]
  fin_cases k <;> simp [h6, h7, h8, h6', h7', h8'] <;> ring

/-- `x (y z) = 0` if `z` is even. -/
theorem Q_mul_mul_even (x y : (QTab K).Alg) {z : (QTab K).Alg} (hz : z ∈ (QTab K).parity 0) :
    x * (y * z) = 0 := by
  obtain ⟨h0, h1, h2, -⟩ := Q_even_coord hz
  funext k
  rw [Q_mul_apply]
  fin_cases k <;> simp [Q_mul_apply, h0, h1, h2, ZinbielGradings.Table.zero_apply]

/-- Proof of Theorem 23 (`thm:NFsZ`), (C): `x (y ⋆ z) = 0` for all homogeneous elements of `B`. -/
theorem Q_mul_star {j k : ZMod 2} (x : (QTab K).Alg) {y z : (QTab K).Alg}
    (hy : y ∈ (QTab K).parity j) (hz : z ∈ (QTab K).parity k) : x * star j k y z = 0 := by
  rw [star, mul_add, mul_smul_comm]
  rcases zmod2 j with rfl | rfl <;> rcases zmod2 k with rfl | rfl
  · rw [Q_even_mul' hy, Q_even_mul' hz]; simp
  · rw [Q_even_mul' hy, Q_mul_mul_even _ _ hy]; simp
  · rw [Q_even_mul' hz, Q_mul_mul_even _ _ hz]; simp
  · rw [Q_odd_comm' hz hy, show koszulSign 1 1 = -1 by decide]; simp

theorem Q_mul_mem_par (i j : Fin 9) :
    (QTab K).e i * (QTab K).e j ∈ Submodule.span K
      ((QTab K).e '' {k | (QTab K).par k = (QTab K).par i + (QTab K).par j}) := by
  rw [Q_mul]
  cases h : prodB i j with
  | none => exact Submodule.zero_mem _
  | some k =>
    refine Submodule.subset_span ⟨k, ?_, rfl⟩
    have key : ∀ i j k : Fin 9, prodB i j = some k →
        (![1, 1, 1, 1, 1, 1, 0, 0, 0] : Fin 9 → ZMod 2) k =
          (![1, 1, 1, 1, 1, 1, 0, 0, 0] : Fin 9 → ZMod 2) i +
            (![1, 1, 1, 1, 1, 1, 0, 0, 0] : Fin 9 → ZMod 2) j := by decide
    exact key i j k h

theorem Q_isSuperalgebra : ZinbielGradings.IsSuperalgebra (QTab K).parity := by
  rw [show (QTab K).parity = fun p => Submodule.span K ((QTab K).e '' {i | (QTab K).par i = p}) from
    funext fun p => (QTab K).parity_eq_span p]
  exact (Grading.ofBasis (P := ZinbielGradings.trivialParity K (QTab K).Alg) (QTab K).e (fun _ => 0)
    (fun _ => by simp [ZinbielGradings.trivialParity]) _ Q_mul_mem_par).isGrading

/-- Proof of Theorem 23 (`thm:NFsZ`), (C): `B` is a Zinbiel superalgebra. -/
theorem Q_isZinbiel : IsZinbielSuperalgebra (QTab K).parity :=
  isZinbielSuperalgebra_iff_star.2 ⟨Q_isSuperalgebra, fun _ _ _ x y z _ hy hz => by
    rw [Q_mul_mul, Q_mul_star x hy hz]⟩

/-- Proof of Theorem 23 (`thm:NFsZ`), (C): the even elements of `B` annihilate everything from the
left. -/
theorem Q_even_mul {x : (QTab K).Alg} (hx : x ∈ (QTab K).parity 0) (y : (QTab K).Alg) :
    x * y = 0 := Q_even_mul' hx y

/-- Proof of Theorem 23 (`thm:NFsZ`), (C): the product of two odd elements of `B` is symmetric. -/
theorem Q_odd_comm {x y : (QTab K).Alg} (hx : x ∈ (QTab K).parity 1)
    (hy : y ∈ (QTab K).parity 1) : x * y = y * x := Q_odd_comm' hx hy

/-- Proof of Theorem 23 (`thm:NFsZ`), (C): the support of `B` lies in that of `NF^s_n`. -/
theorem Q_supp {n : ℕ} {a b c : ℤ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (ha : Odd a)
    (hb : Odd b) (hc : Odd c) (hn : a + b + c ≤ n) :
    Supp (QGam K a b c) ⊆ Supp (GamZ K n) := by
  rintro ⟨g, p⟩ hs
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu0
  have h1 : degB a b c i = g := by
    by_contra h
    exact hi ((NFZ.mem_span_tab_iff (QTab K) _ u).1 hu.1 i h)
  have h2 : (QTab K).par i = p := by
    by_contra h
    exact hi (hu.2 i h)
  have ha' : (a : ZMod 2) = 1 := ZMod.intCast_eq_one_iff_odd.2 ha
  have hb' : (b : ZMod 2) = 1 := ZMod.intCast_eq_one_iff_odd.2 hb
  have hc' : (c : ZMod 2) = 1 := ZMod.intCast_eq_one_iff_odd.2 hc
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  refine (ok_iff K n ((g, p), 0)).1 ⟨?_, ?_, ?_⟩
  · change 1 ≤ g
    rw [← h1]
    fin_cases i <;> simp [degB] <;> omega
  · change g ≤ n
    rw [← h1]
    fin_cases i <;> simp [degB] <;> omega
  · change p = (g : ZMod 2)
    rw [← h1, ← h2]
    fin_cases i <;> simp [degB, QTab, ha', hb', hc', h11]

/-- Proof of Theorem 23 (`thm:NFsZ`), (C): `B` satisfies (S1)–(S4). -/
theorem Q_gens {n : ℕ} {a b c : ℤ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (ha : Odd a)
    (hb : Odd b) (hc : Odd c) (hn : a + b + c ≤ n) :
    J K n ≤ Lab.TG (QGam K a b c) := by
  refine Lab.tIdeal_le (Lab.isTIdeal_TG Q_isZinbiel _) ?_
  have hpar : ∀ {v : Lab.Var → (QTab K).Alg} (_ : Lab.Admissible (QGam K a b c) v) (d : ℤ) (i : ℕ),
      FreeZ.evalLin _ v (xz K d i) ∈ (QTab K).parity (d : ZMod 2) := by
    intro v hv d i
    have h : FreeZ.evalLin PL v (xz K d i) = v ((d, (d : ZMod 2)), i) := by
      rw [xz, xv, FreeZ.var, FreeZ.evalLin_basis]
      rfl
    rw [h]
    exact (hv ((d, (d : ZMod 2)), i)).2
  have h0 : ∀ {d : ℤ}, Even d → (d : ZMod 2) = 0 := fun h => ZMod.intCast_eq_zero_iff_even.2 h
  have h1 : ∀ {d : ℤ}, Odd d → (d : ZMod 2) = 1 := fun h => ZMod.intCast_eq_one_iff_odd.2 h
  have hmul : ∀ {v : Lab.Var → (QTab K).Alg} (_ : Lab.Admissible (QGam K a b c) v)
      (f g : Lab.F K), FreeZ.evalLin PL v (f * g) =
        FreeZ.evalLin PL v f * FreeZ.evalLin PL v g := fun hv f g =>
    FreeZ.evalLin_mul Q_isZinbiel (fun x => (hv x).2) f g
  rintro f (((⟨g, p, h, rfl⟩ | ⟨a', b', -, -, ha', hb', -, rfl⟩) |
    ⟨a', b', -, -, ha', hb', -, rfl⟩) | ⟨a', b', -, -, ha', hb', -, rfl⟩)
  · exact Lab.var_mem_TG _ _ fun h' => h (Q_supp ha1 hb1 hc1 ha hb hc hn h')
  · intro v hv
    have h2 := hpar hv a' 0
    rw [h0 ha'] at h2
    rw [S2, hmul hv, Q_even_mul' h2]
  · intro v hv
    have h2 := hpar hv a' 0
    have h3 := hpar hv b' 1
    rw [h0 ha'] at h2
    rw [h0 hb'] at h3
    rw [S3, map_sub, map_smul, map_smul, hmul hv, hmul hv, Q_even_mul' h2, Q_even_mul' h3]
    simp
  · intro v hv
    have h2 := hpar hv a' 0
    have h3 := hpar hv b' 1
    rw [h1 ha'] at h2
    rw [h1 hb'] at h3
    rw [S4, map_sub, hmul hv, hmul hv, Q_odd_comm' h2 h3, sub_self]

theorem evalLin_var' {A : Type*} [NonUnitalNonAssocRing A] [Module K A] (a : Lab.Var → A)
    (z : Lab.Var) : FreeZ.evalLin PL a (FreeZ.var K _ z) = a z := by
  rw [FreeZ.var, FreeZ.evalLin_basis]
  rfl

/-- The values of the monomials `x_i (x_j x_k)` in `B`. -/
theorem Q_eval_mon {a b c : ℤ} {x : Fin 3 ↪ Lab.Var} {v : Lab.Var → (QTab K).Alg}
    (hv : Lab.Admissible (QGam K a b c) v) (i j k : Fin 3) :
    FreeZ.evalLin PL v (mon K x i j k) = v (x i) * (v (x j) * v (x k)) := by
  rw [mon, FreeZ.evalLin_mul Q_isZinbiel (fun x => (hv x).2),
    FreeZ.evalLin_mul Q_isZinbiel (fun x => (hv x).2), evalLin_var', evalLin_var', evalLin_var']

/-- Proof of Theorem 23 (`thm:NFsZ`), (C): the images of `x(yz)`, `y(xz)`, `z(xy)` under `x ↦ u`,
`y ↦ v`, `z ↦ w` are `q_1`, `q_2`, `q_3`. -/
theorem Q_values {n : ℕ} {x : Fin 3 ↪ Lab.Var} (hx : OddTriple n x) :
    ∃ v : Lab.Var → (QTab K).Alg,
      Lab.Admissible (QGam K (deg (x 0)) (deg (x 1)) (deg (x 2))) v ∧
      v (x 0) = (QTab K).e 0 ∧ v (x 1) = (QTab K).e 1 ∧ v (x 2) = (QTab K).e 2 ∧
      FreeZ.evalLin _ v (mon K x 0 1 2) = (QTab K).e 3 ∧
      FreeZ.evalLin _ v (mon K x 1 0 2) = (QTab K).e 4 ∧
      FreeZ.evalLin _ v (mon K x 2 0 1) = (QTab K).e 5 := by
  classical
  have h01 : x 1 ≠ x 0 := fun h => absurd (x.injective h) (by decide)
  have h02 : x 2 ≠ x 0 := fun h => absurd (x.injective h) (by decide)
  have h12 : x 2 ≠ x 1 := fun h => absurd (x.injective h) (by decide)
  let v : Lab.Var → (QTab K).Alg := fun z => if z = x 0 then (QTab K).e 0 else
    if z = x 1 then (QTab K).e 1 else if z = x 2 then (QTab K).e 2 else 0
  have hv0 : v (x 0) = (QTab K).e 0 := ite_eq_left rfl
  have hv1 : v (x 1) = (QTab K).e 1 := (ite_eq_right h01).trans (ite_eq_left rfl)
  have hv2 : v (x 2) = (QTab K).e 2 :=
    (ite_eq_right h02).trans ((ite_eq_right h12).trans (ite_eq_left rfl))
  have hm : ∀ i : Fin 9, (QTab K).e i ∈
      (QGam K (deg (x 0)) (deg (x 1)) (deg (x 2))).comp
        (degB (deg (x 0)) (deg (x 1)) (deg (x 2)) i) ⊓
        (QTab K).parity ((QTab K).par i) := fun i =>
    ⟨Submodule.subset_span ⟨i, rfl, rfl⟩, Q_mem_parity i⟩
  have hv : Lab.Admissible (QGam K (deg (x 0)) (deg (x 1)) (deg (x 2))) v := by
    intro z
    change v z ∈ (QGam K (deg (x 0)) (deg (x 1)) (deg (x 2))).comp (deg z) ⊓
      (QTab K).parity (PL z)
    by_cases h0 : z = x 0
    · subst h0; rw [hv0, (hx.1 0).2.2]; exact hm 0
    by_cases h1 : z = x 1
    · subst h1; rw [hv1, (hx.1 1).2.2]; exact hm 1
    by_cases h2 : z = x 2
    · subst h2; rw [hv2, (hx.1 2).2.2]; exact hm 2
    rw [show v z = 0 from (ite_eq_right h0).trans ((ite_eq_right h1).trans (ite_eq_right h2))]
    exact Submodule.zero_mem _
  refine ⟨v, hv, hv0, hv1, hv2, ?_, ?_, ?_⟩
  · rw [Q_eval_mon hv, hv0, hv1, hv2, Q_mul 1 2]; exact Q_mul 0 6
  · rw [Q_eval_mon hv, hv0, hv1, hv2, Q_mul 0 2]; exact Q_mul 1 7
  · rw [Q_eval_mon hv, hv0, hv1, hv2, Q_mul 0 1]; exact Q_mul 2 8

theorem OddTriple.ok {n : ℕ} {x : Fin 3 ↪ Lab.Var} (hx : OddTriple n x) (i : Fin 3) :
    Ok n (x i) := by
  obtain ⟨h, hs⟩ := hx
  rw [Fin.sum_univ_three] at hs
  have h0 := (h 0).1
  have h1 := (h 1).1
  have h2 := (h 2).1
  have hle : ∀ i : Fin 3, deg (x i) ≤ n := fun i => match i with
    | 0 => by omega
    | 1 => by omega
    | 2 => by omega
  refine ⟨(h i).1, hle i, ?_⟩
  rw [(h i).2.2, ZMod.intCast_eq_one_iff_odd.2 (h i).2.1]

theorem OddTriple.add_le {n : ℕ} {x : Fin 3 ↪ Lab.Var} (hx : OddTriple n x) {j k : Fin 3}
    (hjk : j ≠ k) : 1 ≤ deg (x j) + deg (x k) ∧ deg (x j) + deg (x k) ≤ n := by
  obtain ⟨h, hs⟩ := hx
  rw [Fin.sum_univ_three] at hs
  have h0 := (h 0).1
  have h1 := (h 1).1
  have h2 := (h 2).1
  fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | (constructor <;> simp <;> omega)

theorem var_mem_std {n : ℕ} {x : Fin 3 ↪ Lab.Var} (hx : OddTriple n x) (i : Fin 3) :
    FreeZ.var K PL (x i) ∈ (Lab.grading K).comp (deg (x i)) ⊓
      Lab.parity K ((deg (x i) : ℤ) : ZMod 2) := by
  have := Lab.var_mem_comp (K := K) (x i)
  rwa [show Lab.par (x i).1 = ((deg (x i) : ℤ) : ZMod 2) from (hx.ok i).2.2] at this

/-- Proof of Theorem 23 (`thm:NFsZ`), (C): `x(zy) ≡ x(yz)` modulo (S4). -/
theorem mon_symm {n : ℕ} {x : Fin 3 ↪ Lab.Var} (hx : OddTriple n x) (i : Fin 3) {j k : Fin 3}
    (hjk : j ≠ k) : mon K x i j k - mon K x i k j ∈ J K n := by
  have h := S4_sub (K := K) (isTIdeal_J n) (Lab.subset_tIdeal _) (hx.1 j).1 (hx.1 k).1
    (hx.add_le hjk).2 (hx.1 j).2.1 (hx.1 k).2.1 (var_mem_std hx j) (var_mem_std hx k)
  have h' := (isTIdeal_J (K := K) n).mul_left (FreeZ.var K PL (x i)) _ h
  rwa [mul_sub] at h'

theorem mon_eq_basis (x : Fin 3 ↪ Lab.Var) (i j k : Fin 3) :
    mon K x i j k = FreeZ.basis K PL (x i, [x j, x k]) := by
  rw [FreeZ.basis_eq_rnorm]; rfl

theorem univ_map (x : Fin 3 ↪ Lab.Var) :
    (Finset.univ.val.map x : Multiset Lab.Var) = ([x 0, x 1, x 2] : List Lab.Var) := by
  rw [Fin.univ_val_map]
  simp [List.ofFn_succ]

theorem mon_mem_multilin (x : Fin 3 ↪ Lab.Var) (σ : Equiv.Perm (Fin 3)) :
    mon K x (σ 0) (σ 1) (σ 2) ∈ FreeZ.multilin K PL x := by
  rw [mon_eq_basis]
  refine FreeZ.basis_mem_wordSpan _ ?_
  change (([x (σ 0), x (σ 1), x (σ 2)] : List Lab.Var) : Multiset Lab.Var) = _
  have h : ([x (σ 0), x (σ 1), x (σ 2)] : List Lab.Var) = List.ofFn (x ∘ σ) := by
    simp [List.ofFn_succ]
  rw [h, ← Fin.univ_val_map, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem perm_three {X : Type*} {a b c : X} {l : List X} (h : l.Perm [a, b, c]) :
    l = [a, b, c] ∨ l = [a, c, b] ∨ l = [b, a, c] ∨ l = [b, c, a] ∨ l = [c, a, b] ∨
      l = [c, b, a] := by
  have h2 := List.mem_permutations'.2 h
  simp only [List.permutations', List.permutations'Aux, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h2
  tauto

/-- `P_3(x, y, z)` is contained in every subspace which contains the six monomials. -/
theorem multilin_le {x : Fin 3 ↪ Lab.Var} {U : Submodule K (Lab.F K)}
    (h : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → mon K x i j k ∈ U) :
    FreeZ.multilin K PL x ≤ U := by
  refine FreeZ.wordSpan_le fun w hw => ?_
  obtain ⟨y, l⟩ := w
  have hw : ((y :: l : List Lab.Var) : Multiset Lab.Var) = Finset.univ.val.map x := hw
  rw [univ_map] at hw
  have key : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → y :: l = [x i, x j, x k] →
      FreeZ.basis K PL (y, l) ∈ U := fun i j k h1 h2 h3 he => by
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    rw [← mon_eq_basis]
    exact h i j k h1 h2 h3
  rcases perm_three (Multiset.coe_eq_coe.1 hw) with he | he | he | he | he | he
  · exact key 0 1 2 (by decide) (by decide) (by decide) he
  · exact key 0 2 1 (by decide) (by decide) (by decide) he
  · exact key 1 0 2 (by decide) (by decide) (by decide) he
  · exact key 1 2 0 (by decide) (by decide) (by decide) he
  · exact key 2 0 1 (by decide) (by decide) (by decide) he
  · exact key 2 1 0 (by decide) (by decide) (by decide) he

/-- The value at `x ↦ u`, `y ↦ v`, `z ↦ w` as a linear map on `F / J`. -/
theorem exists_val {n : ℕ} {x : Fin 3 ↪ Lab.Var} (hx : OddTriple n x) :
    ∃ ψ : (Lab.F K ⧸ J K n) →ₗ[K] (QTab K).Alg,
      ψ ((J K n).mkQ (mon K x 0 1 2)) = (QTab K).e 3 ∧
      ψ ((J K n).mkQ (mon K x 0 2 1)) = (QTab K).e 3 ∧
      ψ ((J K n).mkQ (mon K x 1 0 2)) = (QTab K).e 4 ∧
      ψ ((J K n).mkQ (mon K x 1 2 0)) = (QTab K).e 4 ∧
      ψ ((J K n).mkQ (mon K x 2 0 1)) = (QTab K).e 5 ∧
      ψ ((J K n).mkQ (mon K x 2 1 0)) = (QTab K).e 5 := by
  obtain ⟨v, hv, -, -, -, h0, h1, h2⟩ := Q_values (K := K) hx
  have hs := hx.2
  rw [Fin.sum_univ_three] at hs
  have hJ : J K n ≤ LinearMap.ker (FreeZ.evalLin PL v) := fun f hf =>
    Q_gens (hx.1 0).1 (hx.1 1).1 (hx.1 2).1 (hx.1 0).2.1 (hx.1 1).2.1 (hx.1 2).2.1 hs hf v hv
  have hsw : ∀ i j k : Fin 3, j ≠ k →
      (J K n).mkQ (mon K x i j k) = (J K n).mkQ (mon K x i k j) := fun i j k hjk =>
    (Submodule.Quotient.eq _).2 (mon_symm hx i hjk)
  refine ⟨(J K n).liftQ (FreeZ.evalLin PL v) hJ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h0
  · rw [hsw 0 2 1 (by decide)]; exact h0
  · exact h1
  · rw [hsw 1 2 0 (by decide)]; exact h1
  · exact h2
  · rw [hsw 2 1 0 (by decide)]; exact h2

/-- Theorem 23 (`thm:NFsZ`), part (C): `P_3(x, y, z)` has dimension `3` modulo the consequences of
(S1)–(S4) (over every field). -/
theorem thmC_three_of {n : ℕ} {x : Fin 3 ↪ Lab.Var} (hx : OddTriple n x) :
    finrank K ((FreeZ.multilin K _ x).map (J K n).mkQ) = 3 := by
  obtain ⟨ψ, h0, -, h1, -, h2, -⟩ := exists_val (K := K) hx
  have hsw : ∀ i j k : Fin 3, j ≠ k →
      (J K n).mkQ (mon K x i j k) = (J K n).mkQ (mon K x i k j) := fun i j k hjk =>
    (Submodule.Quotient.eq _).2 (mon_symm hx i hjk)
  let w : Fin 3 → Lab.F K ⧸ J K n := ![(J K n).mkQ (mon K x 0 1 2), (J K n).mkQ (mon K x 1 0 2),
    (J K n).mkQ (mon K x 2 0 1)]
  have hli : LinearIndependent K w := by
    refine LinearIndependent.of_comp ψ ?_
    have h : ψ ∘ w = (QTab K).e ∘ ![3, 4, 5] := by
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    rw [h]
    exact (QTab K).e.linearIndependent.comp _ (by decide)
  have hV : (FreeZ.multilin K PL x).map (J K n).mkQ = Submodule.span K (Set.range w) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rw [Submodule.map_le_iff_le_comap]
      have hw : ∀ i, w i ∈ Submodule.span K (Set.range w) := fun i =>
        Submodule.subset_span ⟨i, rfl⟩
      refine multilin_le fun i j k h1 h2 h3 => ?_
      rw [Submodule.mem_comap]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | exact absurd rfl h3
        | exact hw 0
        | exact hw 1
        | exact hw 2
        | exact (hsw 0 2 1 (by decide)).symm ▸ hw 0
        | exact (hsw 1 2 0 (by decide)).symm ▸ hw 1
        | exact (hsw 2 1 0 (by decide)).symm ▸ hw 2
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨_, mon_mem_multilin x 1, rfl⟩
      · exact ⟨_, mon_mem_multilin x (Equiv.swap 0 1), rfl⟩
      · exact ⟨mon K x 2 0 1, mon_mem_multilin x (finRotate 3).symm, rfl⟩
  rw [hV, finrank_span_eq_card hli, Fintype.card_fin]

theorem triple_list {n : ℕ} {x : Fin 3 ↪ Lab.Var} (hx : OddTriple n x) :
    (∀ z ∈ [x 0, x 1, x 2], Ok n z) ∧ OE [x 0, x 1, x 2] ∧
      mdeg ([x 0, x 1, x 2] : List Lab.Var) ≤ n := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact hx.ok 0
    · exact hx.ok 1
    · exact hx.ok 2
  · refine List.pairwise_of_forall_mem_list fun y hy z _ h => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact absurd (h.symm.trans (hx.1 0).2.2) zero_ne_one
    · exact absurd (h.symm.trans (hx.1 1).2.2) zero_ne_one
    · exact absurd (h.symm.trans (hx.1 2).2.2) zero_ne_one
  · have hs := hx.2
    rw [Fin.sum_univ_three] at hs
    rw [mdeg_coe]
    simpa [add_assoc] using hs

/-- Theorem 23 (`thm:NFsZ`), part (C): `P_3(x, y, z)` has dimension `1` modulo `T_ℤ(NF^s_n)`
(characteristic `0` or `p > n`). -/
theorem thmC_one_of {n : ℕ} (hK : CharOK K n) {x : Fin 3 ↪ Lab.Var} (hx : OddTriple n x) :
    finrank K ((FreeZ.multilin K _ x).map (T K n).mkQ) = 1 := by
  obtain ⟨hok, hOE, hs⟩ := triple_list hx
  have hnot := rn_not_mem_T hK (List.cons_ne_nil _ _) hok hOE.adm hs
  have hle := lem_propS_list hK hOE hok
  rw [← univ_map] at hle
  have hV : (FreeZ.multilin K PL x).map (T K n).mkQ = K ∙ (T K n).mkQ (rn K [x 0, x 1, x 2]) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 (hle hf)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hp
      have hq0 : (T K n).mkQ q = 0 := (Submodule.Quotient.mk_eq_zero _).2 (I_le_T n hq)
      rw [map_add, map_smul, hq0, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨rn K [x 0, x 1, x 2], ?_, rfl⟩
      have := rn_mem_multi (K := K) [x 0, x 1, x 2]
      rwa [← univ_map] at this
  rw [hV, finrank_span_singleton]
  rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- The variables `x_0^{(a)}, x_1^{(b)}, x_2^{(c)}` of (S5). -/
def stdTriple (a b c : ℤ) : Fin 3 ↪ Lab.Var :=
  ⟨![((a, (a : ZMod 2)), 0), ((b, (b : ZMod 2)), 1), ((c, (c : ZMod 2)), 2)], fun i j h => by
    have := congrArg Prod.snd h
    fin_cases i <;> fin_cases j <;> first | rfl | simp at this⟩

theorem stdTriple_odd {n : ℕ} {a b c : ℤ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (ha : Odd a)
    (hb : Odd b) (hc : Odd c) (hn : a + b + c ≤ n) : OddTriple n (stdTriple a b c) := by
  refine ⟨fun i => ?_, by rw [Fin.sum_univ_three]; exact hn⟩
  fin_cases i
  · exact ⟨ha1, ha, ZMod.intCast_eq_one_iff_odd.2 ha⟩
  · exact ⟨hb1, hb, ZMod.intCast_eq_one_iff_odd.2 hb⟩
  · exact ⟨hc1, hc, ZMod.intCast_eq_one_iff_odd.2 hc⟩

theorem S5_eq (a b c : ℤ) : S5 K a b c = Q5 K (stdTriple a b c) 0 1 2 := rfl

/-- Theorem 23 (`thm:NFsZ`), part (C), over a field of characteristic `0` or `p > n`: the identities
(S5) are not consequences of (S1)–(S4). -/
theorem thmC_not_mem_of {n : ℕ} (hK : CharOK K n) {a b c : ℤ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hc1 : 1 ≤ c) (ha : Odd a) (hb : Odd b) (hc : Odd c) (hn : a + b + c ≤ n) :
    S5 K a b c ∉ J K n := by
  have hx := stdTriple_odd ha1 hb1 hc1 ha hb hc hn
  obtain ⟨ψ, h0, -, h1, -, -, -⟩ := exists_val (K := K) hx
  intro h
  have h2 : ψ ((J K n).mkQ (S5 K a b c)) = 0 := by
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 h, map_zero]
  rw [S5_eq, Q5, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, h0, h1] at h2
  have h3 := congrArg (fun u : (QTab K).Alg => u 3) h2
  have h4 : ((b + c : ℤ) : K) ≠ 0 := hK.int (by omega) (by omega)
  refine h4 ?_
  have h5 : ((b + c : ℤ) : K) * (QTab K).e 3 3 - ((a + c : ℤ) : K) * (QTab K).e 4 3 = 0 := h3
  simpa [NFZ.tab_e_apply] using h5

/-- Theorem 23 (`thm:NFsZ`), part (C): for odd variables `x, y, z` of odd degrees `a, b, c` with
`a + b + c ≤ n`, `P_3(x, y, z)` has dimension `1` modulo `T_ℤ(NF^s_n)`, but dimension `3` modulo the
consequences of (S1)–(S4). -/
theorem thmC {n : ℕ} {x : Fin 3 ↪ Lab.Var} (hx : OddTriple n x) :
    finrank ℂ ((FreeZ.multilin ℂ _ x).map (T ℂ n).mkQ) = 1 ∧
      finrank ℂ ((FreeZ.multilin ℂ _ x).map (J ℂ n).mkQ) = 3 :=
  ⟨thmC_one_of (charOK_of_charZero n) hx, thmC_three_of hx⟩

/-- Theorem 23 (`thm:NFsZ`), part (C): the identities (S5) are not consequences of (S1)–(S4). -/
theorem thmC_not_mem {n : ℕ} {a b c : ℤ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hc1 : 1 ≤ c) (ha : Odd a) (hb : Odd b) (hc : Odd c) (hn : a + b + c ≤ n) :
    S5 ℂ a b c ∉ J ℂ n := thmC_not_mem_of (charOK_of_charZero n) ha1 hb1 hc1 ha hb hc hn

/-! ### The identities of type (S5) in `P_3(x, y, z)` -/

theorem J_le_T (n : ℕ) : J K n ≤ T K n :=
  Lab.tIdeal_le (Lab.isTIdeal_TG (NFs.isZinbielSuperalgebra K n) _)
    ((gens₁₄_sub n).trans (lem_S n))

theorem three_mem {n : ℕ} {x : Fin 3 ↪ Lab.Var} (hx : OddTriple n x) (i : Fin 3) :
    three K x i ∈ T K n ⊓ FreeZ.multilin K PL x := by
  have hT : ∀ i j k : Fin 3, Q5 K x i j k ∈ T K n := fun i j k =>
    S5_sub (Lab.isTIdeal_TG (NFs.isZinbielSuperalgebra K n) _)
      (S5_mem n (hx.1 i).2.1 (hx.1 j).2.1 (hx.1 k).2.1)
      (var_mem_std hx i) (var_mem_std hx j) (var_mem_std hx k)
  have hM : ∀ {i j k : Fin 3}, mon K x i j k ∈ FreeZ.multilin K PL x →
      mon K x j i k ∈ FreeZ.multilin K PL x → Q5 K x i j k ∈ FreeZ.multilin K PL x :=
    fun h1 h2 => Submodule.sub_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  fin_cases i
  · exact ⟨hT 0 1 2, hM (mon_mem_multilin x 1) (mon_mem_multilin x (Equiv.swap 0 1))⟩
  · exact ⟨hT 0 2 1, hM (mon_mem_multilin x (Equiv.swap 1 2))
      (mon_mem_multilin x (finRotate 3).symm)⟩
  · exact ⟨hT 1 2 0, hM (mon_mem_multilin x (finRotate 3)) (mon_mem_multilin x (Equiv.swap 0 2))⟩

/-- Linear algebra: any two of `α q_0 - β q_1`, `α q_0 - γ q_2`, `β q_1 - γ q_2` are independent. -/
theorem pairs_indep {V : Type*} [AddCommGroup V] [Module K V] {q₀ q₁ q₂ : V}
    (hq : ∀ r s t : K, r • q₀ + s • q₁ + t • q₂ = 0 → r = 0 ∧ s = 0 ∧ t = 0)
    {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (s t : K) :
    (s • (α • q₀ - β • q₁) + t • (α • q₀ - γ • q₂) = 0 → s = 0 ∧ t = 0) ∧
    (s • (α • q₀ - β • q₁) + t • (β • q₁ - γ • q₂) = 0 → s = 0 ∧ t = 0) ∧
    (s • (α • q₀ - γ • q₂) + t • (β • q₁ - γ • q₂) = 0 → s = 0 ∧ t = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨-, h1, h2⟩ := hq (s * α + t * α) (-(s * β)) (-(t * γ)) (by rw [← h]; module)
    exact ⟨(mul_eq_zero.1 (neg_eq_zero.1 h1)).resolve_right hβ,
      (mul_eq_zero.1 (neg_eq_zero.1 h2)).resolve_right hγ⟩
  · obtain ⟨h1, -, h2⟩ := hq (s * α) (t * β - s * β) (-(t * γ)) (by rw [← h]; module)
    exact ⟨(mul_eq_zero.1 h1).resolve_right hα,
      (mul_eq_zero.1 (neg_eq_zero.1 h2)).resolve_right hγ⟩
  · obtain ⟨h1, h2, -⟩ := hq (s * α) (t * β) (-(s * γ) - t * γ) (by rw [← h]; module)
    exact ⟨(mul_eq_zero.1 h1).resolve_right hα, (mul_eq_zero.1 h2).resolve_right hβ⟩

theorem q_indep (r s t : K)
    (h : r • (QTab K).e 3 + s • (QTab K).e 4 + t • (QTab K).e 5 = 0) : r = 0 ∧ s = 0 ∧ t = 0 := by
  have h' : ∀ k : Fin 9, r * (QTab K).e 3 k + s * (QTab K).e 4 k + t * (QTab K).e 5 k = 0 :=
    fun k => congrArg (fun u : (QTab K).Alg => u k) h
  refine ⟨?_, ?_, ?_⟩
  · simpa [NFZ.tab_e_apply] using h' 3
  · simpa [NFZ.tab_e_apply] using h' 4
  · simpa [NFZ.tab_e_apply] using h' 5

theorem exists_three_val {n : ℕ} {x : Fin 3 ↪ Lab.Var} (hx : OddTriple n x) :
    ∃ ψ : (Lab.F K ⧸ J K n) →ₗ[K] (QTab K).Alg,
      ψ ((J K n).mkQ (three K x 0)) = ((deg (x 1) + deg (x 2) : ℤ) : K) • (QTab K).e 3 -
        ((deg (x 0) + deg (x 2) : ℤ) : K) • (QTab K).e 4 ∧
      ψ ((J K n).mkQ (three K x 1)) = ((deg (x 1) + deg (x 2) : ℤ) : K) • (QTab K).e 3 -
        ((deg (x 0) + deg (x 1) : ℤ) : K) • (QTab K).e 5 ∧
      ψ ((J K n).mkQ (three K x 2)) = ((deg (x 0) + deg (x 2) : ℤ) : K) • (QTab K).e 4 -
        ((deg (x 0) + deg (x 1) : ℤ) : K) • (QTab K).e 5 := by
  obtain ⟨ψ, h012, h021, h102, h120, h201, h210⟩ := exists_val (K := K) hx
  refine ⟨ψ, ?_, ?_, ?_⟩
  · change ψ ((J K n).mkQ (Q5 K x 0 1 2)) = _
    rw [Q5, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, h012, h102]
  · change ψ ((J K n).mkQ (Q5 K x 0 2 1)) = _
    rw [Q5, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, h021, h201,
      add_comm (deg (x 2))]
  · change ψ ((J K n).mkQ (Q5 K x 1 2 0)) = _
    rw [Q5, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, h120, h210,
      add_comm (deg (x 2)), add_comm (deg (x 1))]

theorem three_indep {n : ℕ} (hK : CharOK K n) {x : Fin 3 ↪ Lab.Var} (hx : OddTriple n x)
    {i j : Fin 3} (hij : i ≠ j) :
    LinearIndependent K ![(J K n).mkQ (three K x i), (J K n).mkQ (three K x j)] := by
  obtain ⟨ψ, v0, v1, v2⟩ := exists_three_val (K := K) hx
  have hc : ∀ {i j : Fin 3}, i ≠ j → ((deg (x i) + deg (x j) : ℤ) : K) ≠ 0 := fun h =>
    hK.int (hx.add_le h).1 (hx.add_le h).2
  have key := pairs_indep (q_indep (K := K)) (hc (i := 1) (j := 2) (by decide))
    (hc (i := 0) (j := 2) (by decide)) (hc (i := 0) (j := 1) (by decide))
  have hψ : ∀ {i j : Fin 3} {s t : K},
      s • (J K n).mkQ (three K x i) + t • (J K n).mkQ (three K x j) = 0 →
      s • ψ ((J K n).mkQ (three K x i)) + t • ψ ((J K n).mkQ (three K x j)) = 0 := fun h => by
    have h' := congrArg ψ h
    rwa [map_add, map_smul, map_smul, map_zero ψ] at h'
  have p01 : LinearIndependent K ![(J K n).mkQ (three K x 0), (J K n).mkQ (three K x 1)] :=
    LinearIndependent.pair_iff.2 fun s t h => (key s t).1 (by
      have h' := hψ h
      rwa [v0, v1] at h')
  have p02 : LinearIndependent K ![(J K n).mkQ (three K x 0), (J K n).mkQ (three K x 2)] :=
    LinearIndependent.pair_iff.2 fun s t h => (key s t).2.1 (by
      have h' := hψ h
      rwa [v0, v2] at h')
  have p12 : LinearIndependent K ![(J K n).mkQ (three K x 1), (J K n).mkQ (three K x 2)] :=
    LinearIndependent.pair_iff.2 fun s t h => (key s t).2.2 (by
      have h' := hψ h
      rwa [v1, v2] at h')
  match i, j, hij with
  | 0, 0, h => exact absurd rfl h
  | 1, 1, h => exact absurd rfl h
  | 2, 2, h => exact absurd rfl h
  | 0, 1, _ => exact p01
  | 0, 2, _ => exact p02
  | 1, 2, _ => exact p12
  | 1, 0, _ => exact LinearIndependent.pair_symm_iff.1 p01
  | 2, 0, _ => exact LinearIndependent.pair_symm_iff.1 p02
  | 2, 1, _ => exact LinearIndependent.pair_symm_iff.1 p12

theorem two_aux {n : ℕ} (hK : CharOK K n) {x : Fin 3 ↪ Lab.Var} (hx : OddTriple n x)
    {i j : Fin 3} (hij : i ≠ j) :
    finrank K ((T K n ⊓ FreeZ.multilin K PL x).map (J K n).mkQ) = 2 ∧
      Submodule.span K {(J K n).mkQ (three K x i), (J K n).mkQ (three K x j)} =
        (T K n ⊓ FreeZ.multilin K PL x).map (J K n).mkQ := by
  have h3 := thmC_three_of (K := K) hx
  have hW : FiniteDimensional K ((FreeZ.multilin K PL x).map (J K n).mkQ) :=
    Module.finite_of_finrank_pos (by rw [h3]; norm_num)
  have hVW : (T K n ⊓ FreeZ.multilin K PL x).map (J K n).mkQ ≤
      (FreeZ.multilin K PL x).map (J K n).mkQ := Submodule.map_mono inf_le_right
  have hlt : (T K n ⊓ FreeZ.multilin K PL x).map (J K n).mkQ <
      (FreeZ.multilin K PL x).map (J K n).mkQ := by
    refine lt_of_le_of_ne hVW fun he => ?_
    obtain ⟨hok, hOE, hs⟩ := triple_list hx
    refine rn_not_mem_T hK (List.cons_ne_nil _ _) hok hOE.adm hs ?_
    have hm : rn K [x 0, x 1, x 2] ∈ FreeZ.multilin K PL x := by
      have := rn_mem_multi (K := K) [x 0, x 1, x 2]
      rwa [← univ_map] at this
    have h : (J K n).mkQ (rn K [x 0, x 1, x 2]) ∈ (FreeZ.multilin K PL x).map (J K n).mkQ :=
      ⟨_, hm, rfl⟩
    rw [← he] at h
    obtain ⟨f, hf, hfe⟩ := h
    have h' : f - rn K [x 0, x 1, x 2] ∈ T K n := J_le_T n ((Submodule.Quotient.eq _).1 hfe)
    exact (Submodule.sub_mem_iff_right _ hf.1).1 h'
  have hV : FiniteDimensional K ((T K n ⊓ FreeZ.multilin K PL x).map (J K n).mkQ) :=
    Submodule.finiteDimensional_of_le hVW
  have h2 := Submodule.finrank_lt_finrank_of_lt hlt
  rw [h3] at h2
  have hsp : Submodule.span K {(J K n).mkQ (three K x i), (J K n).mkQ (three K x j)} ≤
      (T K n ⊓ FreeZ.multilin K PL x).map (J K n).mkQ := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | rfl)
    · exact ⟨_, three_mem hx i, rfl⟩
    · exact ⟨_, three_mem hx j, rfl⟩
  have hd : finrank K (Submodule.span K
      {(J K n).mkQ (three K x i), (J K n).mkQ (three K x j)}) = 2 := by
    have := finrank_span_eq_card (three_indep hK hx hij)
    rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Fintype.card_fin] at this
  have he := Submodule.eq_of_le_of_finrank_le hsp (by rw [hd]; omega)
  exact ⟨by rw [← he, hd], he⟩

/-- Section 3.1, after Theorem 23: modulo the consequences of (S1)–(S4), the identities of
`NF^s_n` in `P_3(x, y, z)` form a space of dimension two (characteristic `0` or `p > n`). -/
theorem two_needed {n : ℕ} (hK : CharOK K n) {x : Fin 3 ↪ Lab.Var} (hx : OddTriple n x) :
    finrank K ((T K n ⊓ FreeZ.multilin K _ x).map (J K n).mkQ) = 2 := (two_aux hK hx (i := 0) (j :=
  1) (by decide)).1

/-- Section 3.1, after Theorem 23: any two of the three identities of type (S5) obtained by
permuting `x, y, z` are independent and span the identities in `P_3(x, y, z)` modulo the
consequences of (S1)–(S4). -/
theorem two_suffice {n : ℕ} (hK : CharOK K n) {x : Fin 3 ↪ Lab.Var} (hx : OddTriple n x)
    {i j : Fin 3} (hij : i ≠ j) :
    LinearIndependent K ![(J K n).mkQ (three K x i), (J K n).mkQ (three K x j)] ∧
      Submodule.span K {(J K n).mkQ (three K x i), (J K n).mkQ (three K x j)} =
        (T K n ⊓ FreeZ.multilin K _ x).map (J K n).mkQ :=
  ⟨three_indep hK hx hij, (two_aux hK hx hij).2⟩

theorem xz_mem (a : ℤ) (i : ℕ) :
    xz K a i ∈ (Lab.grading K).comp a ⊓ Lab.parity K (a : ZMod 2) :=
  Lab.var_mem_comp (K := K) (((a, (a : ZMod 2)), i) : Lab.Var)

/-- For the degrees `a, a, c` one identity of type (S5) generates, together with (S1)–(S4), all
identities of type (S5) of these degrees as a `T_ℤ`-ideal (by renaming of the variables). -/
theorem one_generates {n : ℕ} {a c : ℤ} (ha1 : 1 ≤ a) (hc1 : 1 ≤ c) (ha : Odd a) (hc : Odd c)
    (hn : a + a + c ≤ n) :
    S5 K a a c ∈ Lab.tIdeal (gens₁₄ K n ∪ {S5 K a c a}) ∧
      S5 K c a a ∈ Lab.tIdeal (gens₁₄ K n ∪ {S5 K a c a}) := by
  set T' := Lab.tIdeal (gens₁₄ K n ∪ {S5 K a c a}) with hT'
  have hT : Lab.IsTIdeal T' := Lab.isTIdeal_tIdeal _
  have h14 : gens₁₄ K n ⊆ T' := fun f hf => Lab.subset_tIdeal _ (Or.inl hf)
  have h5 : S5 K a c a ∈ T' := Lab.subset_tIdeal _ (Or.inr rfl)
  constructor
  · have h1 := S5_sub hT h5 (xz_mem a 0) (xz_mem c 2) (xz_mem a 1)
    have h2 := S5_sub hT h5 (xz_mem a 1) (xz_mem c 2) (xz_mem a 0)
    have c1 := hT.mul_left (xz K c 2) _
      (S4_sub hT h14 ha1 ha1 (by omega) ha ha (xz_mem a 0) (xz_mem a 1))
    have c2 := hT.mul_left (xz K a 0) _
      (S4_sub hT h14 ha1 hc1 (by omega) ha hc (xz_mem a 1) (xz_mem c 2))
    have c3 := hT.mul_left (xz K a 1) _
      (S4_sub hT h14 ha1 hc1 (by omega) ha hc (xz_mem a 0) (xz_mem c 2))
    have key := Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ h1 h2)
      (Submodule.smul_mem _ ((a + a : ℤ) : K) c1))
      (Submodule.smul_mem _ ((c + a : ℤ) : K) (Submodule.sub_mem _ c2 c3))
    convert key using 1
    rw [S5, add_comm a c]
    simp only [mul_sub, smul_sub]
    abel
  · have h1 := Submodule.neg_mem _ (S5_sub hT h5 (xz_mem a 1) (xz_mem c 0) (xz_mem a 2))
    rwa [neg_sub] at h1

/-- For `n ≥ 5` the generating set (S1)–(S5) is not minimal. -/
theorem gens_not_minimal {n : ℕ} (hn : 5 ≤ n) :
    ∃ f ∈ gens ℂ n, f ∈ Lab.tIdeal (gens ℂ n \ {f}) := by
  have hmem : ∀ a b c : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → Odd a → Odd b → Odd c → a + b + c ≤ 5 →
      S5 ℂ a b c ∈ gens ℂ n := fun a b c h1 h2 h3 h4 h5 h6 h7 =>
    Or.inr ⟨a, b, c, h1, h2, h3, h4, h5, h6, by omega, rfl⟩
  have o1 : Odd (1 : ℤ) := odd_one
  have o3 : Odd (3 : ℤ) := by decide
  refine ⟨S5 ℂ 3 1 1, hmem 3 1 1 (by norm_num) le_rfl le_rfl o3 o1 o1 (by norm_num), ?_⟩
  have hne : S5 ℂ 1 3 1 ≠ S5 ℂ 3 1 1 := by
    intro h
    have h' := congrArg (FreeZ.coord ℂ PL
      (stdTriple 1 3 1 0, [stdTriple 1 3 1 1, stdTriple 1 3 1 2])) h
    rw [S5_eq, S5_eq, Q5, Q5, mon_eq_basis, mon_eq_basis, mon_eq_basis, mon_eq_basis] at h'
    simp only [map_sub, map_smul, FreeZ.coord_basis] at h'
    have hw : ∀ i j k : Fin 3, ((stdTriple 3 1 1 i, [stdTriple 3 1 1 j, stdTriple 3 1 1 k]) :
        Lab.Var × List Lab.Var) ≠
        (stdTriple 1 3 1 0, [stdTriple 1 3 1 1, stdTriple 1 3 1 2]) := by decide
    have hw2 : ((stdTriple 1 3 1 1, [stdTriple 1 3 1 0, stdTriple 1 3 1 2]) :
        Lab.Var × List Lab.Var) ≠
        (stdTriple 1 3 1 0, [stdTriple 1 3 1 1, stdTriple 1 3 1 2]) := by decide
    simp only [hw, hw2, ite_true, ite_false, smul_eq_mul, mul_one] at h'
    have : ((deg (stdTriple 1 3 1 1) + deg (stdTriple 1 3 1 2) : ℤ) : ℂ) = 4 := by
      change ((3 + 1 : ℤ) : ℂ) = 4
      norm_num
    rw [this] at h'
    norm_num at h'
  have h1 : S5 ℂ 1 3 1 ∈ Lab.tIdeal (gens ℂ n \ {S5 ℂ 3 1 1}) :=
    Lab.subset_tIdeal _ ⟨hmem 1 3 1 le_rfl (by norm_num) le_rfl o1 o3 o1 (by norm_num), hne⟩
  have h2 := Submodule.neg_mem _
    (S5_sub (Lab.isTIdeal_tIdeal _) h1 (xz_mem 1 1) (xz_mem 3 0) (xz_mem 1 2))
  rwa [neg_sub] at h2

/-- Abstract and Definition 4: for `1 ≤ n < ∞` neither `T_ℤ(NF_n)` nor `T_ℤ(NF^s_n)` is generated by
a finite set (the trivial identities `x^{(g)}` have to be added). -/
theorem not_finitely_generated (n : ℕ) :
    (∀ S : Set (NFZ.Lab.F ℂ), S.Finite → NFZ.T ℂ n ≠ NFZ.Lab.tIdeal S) ∧
      ∀ S : Set (Lab.F ℂ), S.Finite → T ℂ n ≠ Lab.tIdeal S := by
  have h1 : Infinite NFZ.Lab.L := (inferInstance : Infinite ℤ)
  have h2 : Infinite Lab.L := (inferInstance : Infinite (ℤ × ZMod 2))
  have h3 : FiniteDimensional ℂ (NF ℂ n) := Chain.finite_chain (K := ℂ) (c := ZinbielGradings.cNF) n
  have h4 : FiniteDimensional ℂ (NFs ℂ n) :=
    Chain.finite_chain (K := ℂ) (c := ZinbielGradings.cNFs) n
  exact ⟨fun S hS => NFZ.Lab.TG_ne_tIdeal_of_finite (fun a b h => congrArg Prod.fst h) _
      (Supp_finite _) hS,
    fun S hS => Lab.TG_ne_tIdeal_of_finite (fun a b h => h) _ (Supp_finite _) hS⟩

/-- Abstract: the trivial identity `x^{(n+1)}` of `NF_n` is not a consequence of the binomial
identities `b x^{(a)} y^{(b)} - a y^{(b)} x^{(a)}`. -/
theorem trivial_not_from_binomial (n : ℕ) :
    FreeZ.var ℂ _ (((n : ℤ) + 1, 0) : NFZ.Lab.Var) ∈ NFZ.T ℂ n ∧
      FreeZ.var ℂ _ (((n : ℤ) + 1, 0) : NFZ.Lab.Var) ∉
        NFZ.Lab.tIdeal {f | ∃ a b : ℤ, f = NFZ.R ℂ a b} := by
  constructor
  · refine NFZ.Lab.var_mem_TG _ _ ?_
    rw [NFZ.Gam_supp]
    rintro ⟨-, h2, -⟩
    change (n : ℤ) + 1 ≤ n at h2
    omega
  · refine NFZ.Lab.var_notMem_tIdeal (fun a b h => congrArg Prod.fst h) ?_
    rintro _ ⟨a, b, rfl⟩ y -
    refine FreeZ.coord_eq_zero_of_long ?_ y
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (FreeZ.mul_mem_long _ _))
      (Submodule.smul_mem _ _ (FreeZ.mul_mem_long _ _))

/-- Abstract: modulo the trivial identities, `T_ℤ(NF_n)` and `T_ℤ(NF^s_n)` are generated by finite
sets. -/
theorem finite_mod_trivial (n : ℕ) :
    (∃ S : Set (NFZ.Lab.F ℂ), S.Finite ∧
      NFZ.T ℂ n = NFZ.Lab.tIdeal (NFZ.Lab.trivialIds (NFZ.Gam ℂ n) ∪ S)) ∧
      ∃ S : Set (Lab.F ℂ), S.Finite ∧ T ℂ n = Lab.tIdeal (Lab.trivialIds (GamZ ℂ n) ∪ S) := by
  constructor
  · refine ⟨(fun q : ℤ × ℤ => NFZ.R ℂ q.1 q.2) '' (Set.Icc 1 (n : ℤ) ×ˢ Set.Icc 1 (n : ℤ)),
      (((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image _), le_antisymm ?_ ?_⟩
    · rw [NFZ.thmA]
      refine NFZ.Lab.tIdeal_le (NFZ.Lab.isTIdeal_tIdeal _) ?_
      rintro _ (⟨c, hc, rfl⟩ | ⟨a, b, ha, hab, hn, rfl⟩)
      · refine NFZ.Lab.subset_tIdeal _ (Or.inl ⟨(c, 0), ?_, rfl⟩)
        rw [NFZ.Gam_supp]
        rintro ⟨h1, h2, -⟩
        change 1 ≤ c at h1
        change c ≤ (n : ℤ) at h2
        omega
      · exact NFZ.Lab.subset_tIdeal _ (Or.inr ⟨(a, b), ⟨⟨ha, by omega⟩, by omega, by omega⟩, rfl⟩)
    · refine NFZ.Lab.tIdeal_le (NFZ.Lab.isTIdeal_TG (NF.isZinbielSuperalgebra ℂ n) _) ?_
      rintro _ (h | ⟨q, -, rfl⟩)
      · exact NFZ.Lab.trivialIds_subset_TG _ h
      · exact NFZ.R_mem_TG n _ _
  · have hF : (Set.Icc 1 (n : ℤ)).Finite := Set.finite_Icc _ _
    refine ⟨((fun q : ℤ × ℤ => S2 ℂ q.1 q.2) ''
        {q ∈ Set.Icc 1 (n : ℤ) ×ˢ Set.Icc 1 (n : ℤ) | Even q.1 ∧ Odd q.2}) ∪
      ((fun q : ℤ × ℤ => S3 ℂ q.1 q.2) ''
        {q ∈ Set.Icc 1 (n : ℤ) ×ˢ Set.Icc 1 (n : ℤ) | Even q.1 ∧ Even q.2}) ∪
      ((fun q : ℤ × ℤ => S4 ℂ q.1 q.2) ''
        {q ∈ Set.Icc 1 (n : ℤ) ×ˢ Set.Icc 1 (n : ℤ) | Odd q.1 ∧ Odd q.2}) ∪
      ((fun q : ℤ × ℤ × ℤ => S5 ℂ q.1 q.2.1 q.2.2) ''
        {q ∈ Set.Icc 1 (n : ℤ) ×ˢ Set.Icc 1 (n : ℤ) ×ˢ Set.Icc 1 (n : ℤ) |
          Odd q.1 ∧ Odd q.2.1 ∧ Odd q.2.2}), ?_, le_antisymm ?_ ?_⟩
    · have h2 := hF.prod hF
      exact ((((h2.sep _).image _).union ((h2.sep _).image _)).union ((h2.sep _).image _)).union
        (((hF.prod h2).sep _).image _)
    · rw [thmA]
      refine Lab.tIdeal_le (Lab.isTIdeal_tIdeal _) ?_
      rintro _ ((((⟨g, p, h, rfl⟩ | ⟨a, b, h1, h2, ha, hb, hn, rfl⟩) |
        ⟨a, b, h1, h2, ha, hb, hn, rfl⟩) | ⟨a, b, h1, h2, ha, hb, hn, rfl⟩) |
        ⟨a, b, c, h1, h2, h3, ha, hb, hc, hn, rfl⟩)
      · exact Lab.subset_tIdeal _ (Or.inl ⟨((g, p), 0), h, rfl⟩)
      · exact Lab.subset_tIdeal _ (Or.inr (Or.inl (Or.inl (Or.inl
          ⟨(a, b), ⟨⟨⟨h1, by omega⟩, h2, by omega⟩, ha, hb⟩, rfl⟩))))
      · exact Lab.subset_tIdeal _ (Or.inr (Or.inl (Or.inl (Or.inr
          ⟨(a, b), ⟨⟨⟨h1, by omega⟩, by omega, by omega⟩, ha, hb⟩, rfl⟩))))
      · exact Lab.subset_tIdeal _ (Or.inr (Or.inl (Or.inr
          ⟨(a, b), ⟨⟨⟨h1, by omega⟩, by omega, by omega⟩, ha, hb⟩, rfl⟩)))
      · have hn1 : a ≤ n := by omega
        have hn2 : b ≤ n := by omega
        have hn3 : c ≤ n := by omega
        exact Lab.subset_tIdeal _ (Or.inr (Or.inr
          ⟨(a, b, c), ⟨⟨⟨h1, hn1⟩, ⟨h2, hn2⟩, h3, hn3⟩, ha, hb, hc⟩, rfl⟩))
    · refine Lab.tIdeal_le (Lab.isTIdeal_TG (NFs.isZinbielSuperalgebra ℂ n) _) ?_
      rintro _ (h | (((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩))
      · exact Lab.trivialIds_subset_TG _ h
      · exact S2_mem n hq.2.1 hq.2.2
      · exact S3_mem n hq.2.1 hq.2.2
      · exact S4_mem n hq.2.1 hq.2.2
      · exact S5_mem n hq.2.1 hq.2.2.1 hq.2.2.2

/-! ### The example `n = 3` -/

/-- Section 3.1, Example: for `n = 3` the support consists of the labels `1, 3` (odd) and `2`
(even). -/
theorem example_supp : Supp (GamZ ℂ 3) = {((1 : ℤ), (1 : ZMod 2)), (2, 0), (3, 1)} := by
  rw [supp_GamZ]
  ext ⟨g, p⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, h1, h2, h3⟩
    have h2' : k ≤ 3 := by exact_mod_cast h2
    interval_cases k
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr h3)
  · rintro (h | h | h)
    · exact ⟨1, le_rfl, by norm_num, h⟩
    · exact ⟨2, by norm_num, by norm_num, h⟩
    · exact ⟨3, by norm_num, le_rfl, h⟩

/-- Section 3.1, Example: the graded identities of `NF^s_3` are generated by the trivial ones, by
`x^{(2)} y^{(1)}`, `x^{(1)} y^{(1)} - y^{(1)} x^{(1)}` and by
`x^{(1)} (y^{(1)} z^{(1)}) - y^{(1)} (x^{(1)} z^{(1)})`. -/
theorem example_T3 : T ℂ 3 = Lab.tIdeal
    ({f | ∃ (g : ℤ) (p : ZMod 2), (g, p) ∉ Supp (GamZ ℂ 3) ∧ f = xv ℂ g p 0} ∪
      {xz ℂ 2 0 * xz ℂ 1 1, xz ℂ 1 0 * xz ℂ 1 1 - xz ℂ 1 1 * xz ℂ 1 0,
        xz ℂ 1 0 * (xz ℂ 1 1 * xz ℂ 1 2) - xz ℂ 1 1 * (xz ℂ 1 0 * xz ℂ 1 2)}) := by
  have o1 : Odd (1 : ℤ) := odd_one
  have e5 : S5 ℂ 1 1 1 = (2 : ℂ) • (xz ℂ 1 0 * (xz ℂ 1 1 * xz ℂ 1 2) -
      xz ℂ 1 1 * (xz ℂ 1 0 * xz ℂ 1 2)) := by
    rw [S5, smul_sub]
    norm_num
  refine (thmA 3).trans (le_antisymm (Lab.tIdeal_le (Lab.isTIdeal_tIdeal _) ?_)
    (Lab.tIdeal_le (Lab.isTIdeal_tIdeal _) ?_))
  · rintro f ((((⟨g, p, h, rfl⟩ | ⟨a, b, h1, h2, ha, hb, hn, rfl⟩) |
      ⟨a, b, h1, h2, ha, hb, hn, rfl⟩) | ⟨a, b, h1, h2, ha, hb, hn, rfl⟩) |
      ⟨a, b, c, h1, h2, h3, ha, hb, hc, hn, rfl⟩)
    · exact Lab.subset_tIdeal _ (Or.inl ⟨g, p, h, rfl⟩)
    · push_cast at hn
      obtain ⟨r, rfl⟩ := ha
      obtain ⟨rfl, rfl⟩ : r = 1 ∧ b = 1 := by omega
      exact Lab.subset_tIdeal _ (Or.inr (Or.inl rfl))
    · push_cast at hn
      obtain ⟨r, rfl⟩ := ha
      obtain ⟨s, rfl⟩ := hb
      omega
    · push_cast at hn
      obtain ⟨r, rfl⟩ := ha
      obtain ⟨s, rfl⟩ := hb
      obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
      exact Lab.subset_tIdeal _ (Or.inr (Or.inr (Or.inl rfl)))
    · push_cast at hn
      obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 := by omega
      rw [e5]
      exact Submodule.smul_mem _ _ (Lab.subset_tIdeal _ (Or.inr (Or.inr (Or.inr rfl))))
  · rintro f (⟨g, p, h, rfl⟩ | rfl | rfl | rfl)
    · exact Lab.subset_tIdeal _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨g, p, h, rfl⟩))))
    · exact Lab.subset_tIdeal _ (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨2, 1, by norm_num, le_rfl, even_two, o1, by norm_num, rfl⟩))))
    · exact Lab.subset_tIdeal _ (Or.inl (Or.inr ⟨1, 1, le_rfl, le_rfl, o1, o1, by norm_num, rfl⟩))
    · have h : S5 ℂ 1 1 1 ∈ I ℂ 3 := Lab.subset_tIdeal _
        (Or.inr ⟨1, 1, 1, le_rfl, le_rfl, le_rfl, o1, o1, o1, by norm_num, rfl⟩)
      rw [e5] at h
      exact (Submodule.smul_mem_iff _ (two_ne_zero)).1 h

/-- Section 3.1, Example: the even part of `NF^s_3` is `⟨e_2⟩`. -/
theorem example_even : NFs.parity ℂ 3 0 = ℂ ∙ (e 2 : NFs ℂ 3) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨k, hk, rfl⟩
    have hk' := ZMod.natCast_eq_zero_iff_even.1 hk
    by_cases h : k = 2
    · subst h; exact Submodule.mem_span_singleton_self _
    · have h0 : (e k : NFs ℂ 3) = 0 := by
        refine Chain.e_eq_zero ?_
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · exact Or.inl h0
        · obtain ⟨r, rfl⟩ := hk'
          exact Or.inr (by exact_mod_cast (show 3 < r + r by omega))
      rw [h0]
      exact Submodule.zero_mem _
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨2, by decide, rfl⟩

/-- Section 3.1, Example: `e_1 (e_1 e_1) = e_1 e_2 = e_3` in `NF^s_3`. -/
theorem example_products : (e 1 : NFs ℂ 3) * (e 1 * e 1) = e 1 * e 2 ∧
    (e 1 : NFs ℂ 3) * e 2 = e 3 := by
  have h : ∀ j, 1 ≤ j → (e 1 : NFs ℂ 3) * e j = e (1 + j) := fun j hj => by
    rw [NFs.e_mul_e ℂ 3 le_rfl hj, cNFs_one j hj, Nat.cast_one, one_smul]
  exact ⟨by rw [h 1 le_rfl], h 2 (by norm_num)⟩

end Sup

end ZinbielGradedIdentities
