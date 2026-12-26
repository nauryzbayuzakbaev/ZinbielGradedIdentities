/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.Orbits
import ZinbielGradedIdentities.RelFree
import ZinbielGradedIdentities.Standard

/-!
# Images of polynomials on `NF_n` (Theorem 37 (`thm:images`) and Example 38)

* `Im.img`: the image `f(NF_n)`; `Im.S`: the set `S(f)` of the orders of its elements;
* `Im.thmA`, `Im.thmA_space`, `Im.thmA_ideal`: Theorem 37, (A);
* `Im.thmB`, `Im.thmB_image`, `Im.thmB_space`: Theorem 37, (B);
* `Im.thmC`, `Im.thmC_space`: Theorem 37, (C);
* `Im.ex_word`, `Im.ex_comm`, `Im.ex_St`, `Im.ex_square`: Example 38.
-/

open Module Finset

namespace ZinbielGradedIdentities

namespace Im

open Chain (e)
open Der (O ord cl Vanishes)
open Cyc (Lab PL T P mono)
open Codim (canon)
open ZinbielGradings (cNF leftPow)
open _root_.ZinbielGradedIdentities.Small (X)
open _root_.ZinbielGradedIdentities.Std (St)

/-! ### Definitions -/

/-- Section 4.2: the image `f(NF_n) = {f(a_1, …, a_r) : a_i ∈ NF_n}`. -/
def img (n : ℕ) (f : (Lab 1).F ℂ) : Set (NF ℂ n) :=
  {v | ∃ a : (Lab 1).Var → NF ℂ n, FreeZ.evalLin (PL 1) a f = v}

/-- Theorem 37 (`thm:images`), (A): `S(f) = {ord(v) : 0 ≠ v ∈ f(NF_n)}`. -/
def S (n : ℕ) (f : (Lab 1).F ℂ) : Set ℕ := {N | ∃ v ∈ img n f, v ≠ 0 ∧ ord v = N}

/-- Theorem 37 (`thm:images`), (B): the smallest `N ≥ 1` such that `f` is not an identity
of `NF_N`. -/
noncomputable def Nf (f : (Lab 1).F ℂ) : ℕ := sInf {N : ℕ | 1 ≤ N ∧ f ∉ T N 1}

/-- The homogeneous component of degree `j` of a polynomial. -/
noncomputable def hc (j : ℕ) : (Lab 1).F ℂ →ₗ[ℂ] (Lab 1).F ℂ :=
  (FreeZ.basis ℂ (PL 1)).constr ℂ fun w =>
    if w.2.length + 1 = j then FreeZ.basis ℂ (PL 1) w else 0

/-- Theorem 37 (`thm:images`), (C): the smallest degree of a non-zero homogeneous component. -/
noncomputable def mind (f : (Lab 1).F ℂ) : ℕ := sInf {j | hc j f ≠ 0}

/-- Theorem 37 (`thm:images`), (C): the symmetrized product `a ∘ b = ab + ba`. -/
def circ {A : Type*} [NonUnitalNonAssocRing A] (a b : A) : A := a * b + b * a

/-- Theorem 37 (`thm:images`), (C): the power `a^{∘ d}`, `d ≥ 1`. -/
def cpow {A : Type*} [NonUnitalNonAssocRing A] (a : A) : ℕ → A
  | 0 => 0
  | 1 => a
  | d + 2 => circ a (cpow a (d + 1))

/-- The polynomials which depend on one variable `z`. -/
noncomputable def One (z : (Lab 1).Var) : Submodule ℂ ((Lab 1).F ℂ) :=
  FreeZ.wordSpan ℂ (PL 1) fun l => ∀ y ∈ l, y = z

/-- Section 4.2: the values of a polynomial in `x_1, …, x_r` depend only on the values of
`x_1, …, x_r`. -/
theorem eval_congr {n r : ℕ} {f : (Lab 1).F ℂ}
    (hf : f ∈ NonUnitalAlgebra.adjoin ℂ (Set.range fun i : Fin r => X i))
    {a b : (Lab 1).Var → NF ℂ n} (h : ∀ i : Fin r, a (canon r i) = b (canon r i)) :
    FreeZ.evalLin (PL 1) a f = FreeZ.evalLin (PL 1) b f := by
  have hf' : f ∈ FreeZ.wordSpan ℂ (PL 1) (RF.Let r) := by
    rw [← RF.Fm_eq]
    exact hf
  have h1 : FreeZ.wordSpan ℂ (PL 1) (RF.Let r) ≤
      LinearMap.ker (FreeZ.evalLin (PL 1) a - FreeZ.evalLin (PL 1) b) :=
    FreeZ.wordSpan_le fun w hw => by
      have h2 : ∀ z ∈ w.1 :: w.2, a z = b z := fun z hz => by
        obtain ⟨i, rfl⟩ := hw z hz
        exact h i
      rw [LinearMap.mem_ker, LinearMap.sub_apply, FreeZ.evalLin_basis, FreeZ.evalLin_basis,
        h2 _ List.mem_cons_self,
        List.map_congr_left fun z hz => h2 z (List.mem_cons_of_mem _ hz), sub_self]
  exact sub_eq_zero.1 (h1 hf')

/-! ### Theorem 37 (`thm:images`), (A) -/

theorem aut_rnorm {n : ℕ} (ψ : NF ℂ n ≃ₐ[ℂ] NF ℂ n) (b : NF ℂ n) (l : List (NF ℂ n)) :
    ψ (rnorm b l) = rnorm (ψ b) (l.map ψ) := by
  induction l generalizing b with
  | nil => rfl
  | cons c l ih => rw [List.map_cons, rnorm_cons, rnorm_cons, map_mul, ih]

theorem aut_eval {n : ℕ} (ψ : NF ℂ n ≃ₐ[ℂ] NF ℂ n) (a : (Lab 1).Var → NF ℂ n)
    (f : (Lab 1).F ℂ) :
    ψ (FreeZ.evalLin (PL 1) a f) = FreeZ.evalLin (PL 1) (fun z => ψ (a z)) f := by
  let ψL : NF ℂ n →ₗ[ℂ] NF ℂ n :=
    { toFun := ψ, map_add' := map_add ψ, map_smul' := map_smul ψ }
  have h : ψL ∘ₗ FreeZ.evalLin (PL 1) a = FreeZ.evalLin (PL 1) fun z => ψ (a z) :=
    (FreeZ.basis ℂ (PL 1)).ext fun w => by
      change ψ (FreeZ.evalLin (PL 1) a (FreeZ.basis ℂ (PL 1) (w.1, w.2))) =
        FreeZ.evalLin (PL 1) (fun z => ψ (a z)) (FreeZ.basis ℂ (PL 1) (w.1, w.2))
      rw [FreeZ.evalLin_basis, FreeZ.evalLin_basis, aut_rnorm, List.map_map]
      rfl
  exact LinearMap.congr_fun h f

theorem eval_zero {n : ℕ} (f : (Lab 1).F ℂ) :
    FreeZ.evalLin (PL 1) (fun _ => (0 : NF ℂ n)) f = 0 := by
  have h : FreeZ.evalLin (PL 1) (fun _ => (0 : NF ℂ n)) = 0 :=
    (FreeZ.basis ℂ (PL 1)).ext fun w => by
      change FreeZ.evalLin (PL 1) _ (FreeZ.basis ℂ (PL 1) (w.1, w.2)) = 0
      rw [FreeZ.evalLin_basis]
      cases w.2 with
      | nil => rfl
      | cons y l => rw [List.map_cons, rnorm_cons, zero_mul]
  rw [h, LinearMap.zero_apply]

/-- Proof of Theorem 37 (`thm:images`), (A): `0 ∈ f(NF_n)`, and `f(NF_n)` is stable under all
automorphisms, since `ψ(f(a_1, …, a_r)) = f(ψ(a_1), …, ψ(a_r))`. -/
theorem img_stable (n : ℕ) (f : (Lab 1).F ℂ) : (0 : NF ℂ n) ∈ img n f ∧
    ∀ ψ : NF ℂ n ≃ₐ[ℂ] NF ℂ n,
      (∀ a, ψ (FreeZ.evalLin (PL 1) a f) = FreeZ.evalLin (PL 1) (fun z => ψ (a z)) f) ∧
        ∀ v ∈ img n f, ψ v ∈ img n f := by
  refine ⟨⟨fun _ => 0, eval_zero f⟩, fun ψ => ⟨fun a => aut_eval ψ a f, ?_⟩⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨fun z => ψ (a z), (aut_eval ψ a f).symm⟩

theorem O_unique {n N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {a : NF ℂ n} (h1 : a ∈ O n N)
    (h2 : a ∈ O n M) : N = M := by
  rw [Der.O_eq n hN] at h1
  rw [Der.O_eq n hM] at h2
  exact h1.2.symm.trans h2.2

theorem mem_union {n : ℕ} {S : Set ℕ} {v : NF ℂ n} :
    v ∈ ({0} ∪ ⋃ N ∈ S, O n N : Set (NF ℂ n)) ↔ v = 0 ∨ ∃ N ∈ S, v ∈ O n N := by
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]

theorem S_subset (n : ℕ) (f : (Lab 1).F ℂ) : S n f ⊆ Set.Icc 1 n := by
  rintro N ⟨v, -, h0, rfl⟩
  obtain ⟨h1, h2, -⟩ := mem_O_ord h0
  exact ⟨h1, h2⟩

/-- Theorem 37 (`thm:images`), (A): `f(NF_n) = {0} ∪ ⋃_{N ∈ S(f)} O_N`; here
`S(f) ⊆ {1, …, n}`. -/
theorem thmA (n : ℕ) (f : (Lab 1).F ℂ) :
    img n f = {0} ∪ ⋃ N ∈ S n f, O n N ∧ S n f ⊆ Set.Icc 1 n := by
  refine ⟨?_, S_subset n f⟩
  ext v
  rw [mem_union]
  constructor
  · intro hv
    by_cases h0 : v = 0
    · exact Or.inl h0
    · exact Or.inr ⟨ord v, ⟨v, hv, h0, rfl⟩, (mem_O_ord h0).2.2⟩
  · rintro (rfl | ⟨N, ⟨u, hu, h0, rfl⟩, hv⟩)
    · exact (img_stable n f).1
    · obtain ⟨h1, h2, h3⟩ := mem_O_ord h0
      rw [← orbit_eq h1 h2 h3] at hv
      obtain ⟨ψ, rfl⟩ := hv
      exact ((img_stable n f).2 ψ).2 u hu

theorem leftPow_anti {n N M : ℕ} (hN : 1 ≤ N) (h : N ≤ M) :
    leftPow ℂ (NF ℂ n) M ≤ leftPow ℂ (NF ℂ n) N := by
  rw [Chain.leftPow_eq_tail cNF_one hN, Chain.leftPow_eq_tail cNF_one (hN.trans h)]
  exact RF.tail_mono h

/-- Proof of Theorem 37 (`thm:images`), (A): if `N < N'`, `N ∈ S` and `N' ∉ S`, then
`e_N + e_{N'}` and `e_N` lie in the union, but their difference does not. -/
theorem union_not_space {n N N' : ℕ} {S : Set ℕ} (hS : S ⊆ Set.Icc 1 n) (hN : N ∈ S)
    (hNN : N < N') (hN' : N' ≤ n) (h : N' ∉ S) :
    (e N + e N' : NF ℂ n) ∈ ({0} ∪ ⋃ N ∈ S, O n N : Set (NF ℂ n)) ∧
      (e N : NF ℂ n) ∈ ({0} ∪ ⋃ N ∈ S, O n N : Set (NF ℂ n)) ∧
      (e N + e N' - e N : NF ℂ n) ∉ ({0} ∪ ⋃ N ∈ S, O n N : Set (NF ℂ n)) := by
  have hN1 := (hS hN).1
  have h1 := e_mem_O hN1 (hNN.le.trans hN')
  have h2 := e_mem_O (hN1.trans hNN.le) hN'
  have h3 := leftPow_anti (n := n) (N := N + 1) (by omega) hNN h2.1
  rw [mem_union, mem_union, mem_union]
  refine ⟨Or.inr ⟨N, hN, Submodule.add_mem _ h1.1 (leftPow_anti hN1 (Nat.le_succ N) h3),
    fun h4 => h1.2 ?_⟩, Or.inr ⟨N, hN, h1⟩, ?_⟩
  · have h5 := Submodule.sub_mem _ h4 h3
    rwa [add_sub_cancel_right] at h5
  · rw [add_sub_cancel_left]
    rintro (h4 | ⟨M, hM, h4⟩)
    · exact ne_zero_of_mem_O h2 h4
    · exact h (O_unique (hS hM).1 (hN1.trans hNN.le) h4 h2 ▸ hM)

theorem leftPow_union {n N₀ : ℕ} (h1 : 1 ≤ N₀) : (leftPow ℂ (NF ℂ n) N₀ : Set (NF ℂ n)) =
    {0} ∪ ⋃ N ∈ Set.Icc N₀ n, O n N := by
  ext a
  rw [mem_union]
  constructor
  · intro ha
    by_cases h0 : a = 0
    · exact Or.inl h0
    · obtain ⟨h2, h3, h4⟩ := mem_O_ord h0
      refine Or.inr ⟨ord a, ⟨?_, h3⟩, h4⟩
      by_contra h5
      exact h4.2 (leftPow_anti (by omega) (by omega : ord a + 1 ≤ N₀) ha)
  · rintro (rfl | ⟨N, hN, ha⟩)
    · exact Submodule.zero_mem _
    · exact leftPow_anti h1 hN.1 ha.1

/-- Proof of Theorem 37 (`thm:images`), (A): a union `{0} ∪ ⋃_{N ∈ S} O_N` is a vector space iff it
is equal to `{0}` or to some `NF_n^{N_0}`, i.e. `S = ∅` or `S = {N_0, …, n}`. -/
theorem union_space {n : ℕ} {S : Set ℕ} (hS : S ⊆ Set.Icc 1 n) :
    (∃ U : Submodule ℂ (NF ℂ n), (U : Set (NF ℂ n)) = {0} ∪ ⋃ N ∈ S, O n N) ↔
      S = ∅ ∨ ∃ N₀, 1 ≤ N₀ ∧ N₀ ≤ n ∧ S = Set.Icc N₀ n := by
  constructor
  · rintro ⟨U, hU⟩
    by_cases h0 : S = ∅
    · exact Or.inl h0
    · have hne : S.Nonempty := Set.ne_empty_iff_nonempty.1 h0
      have hm := Nat.sInf_mem hne
      refine Or.inr ⟨sInf S, (hS hm).1, (hS hm).2, Set.Subset.antisymm
        (fun N hN => ⟨Nat.sInf_le hN, (hS hN).2⟩) fun N hN => ?_⟩
      by_contra h1
      have h2 : sInf S < N := lt_of_le_of_ne hN.1 fun h => h1 (h ▸ hm)
      obtain ⟨h3, h4, h5⟩ := union_not_space hS hm h2 hN.2 h1
      rw [← hU] at h3 h4 h5
      exact h5 (U.sub_mem h3 h4)
  · rintro (rfl | ⟨N₀, h1, -, rfl⟩)
    · refine ⟨⊥, ?_⟩
      ext a
      rw [mem_union]
      simp
    · exact ⟨_, leftPow_union h1⟩

/-- Theorem 37 (`thm:images`), (A): `f(NF_n)` is a vector space iff `S(f) = ∅` or
`S(f) = {N_0, N_0 + 1, …, n}`. -/
theorem thmA_space (n : ℕ) (f : (Lab 1).F ℂ) :
    (∃ U : Submodule ℂ (NF ℂ n), (U : Set (NF ℂ n)) = img n f) ↔
      S n f = ∅ ∨ ∃ N₀, 1 ≤ N₀ ∧ N₀ ≤ n ∧ S n f = Set.Icc N₀ n := by
  rw [(thmA n f).1]
  exact union_space (S_subset n f)

/-- Theorem 37 (`thm:images`), (A): if `S(f) = {N_0, …, n}`, then `f(NF_n) = NF_n^{N_0}`, which is
an ideal of `NF_n`; if `S(f) = ∅`, then `f(NF_n) = {0}`. -/
theorem thmA_ideal (n : ℕ) (f : (Lab 1).F ℂ) :
    (∀ N₀, 1 ≤ N₀ → N₀ ≤ n → S n f = Set.Icc N₀ n →
      img n f = leftPow ℂ (NF ℂ n) N₀ ∧ IsIdeal (leftPow ℂ (NF ℂ n) N₀)) ∧
      (S n f = ∅ → img n f = {0}) := by
  constructor
  · intro N₀ h1 _ h
    refine ⟨?_, ?_⟩
    · rw [(thmA n f).1, h, leftPow_union h1]
    · rw [Chain.leftPow_eq_tail cNF_one h1]
      exact Chain.isIdeal_tail h1
  · intro h
    rw [(thmA n f).1, h]
    ext a
    rw [mem_union]
    simp

/-! ### Theorem 37 (`thm:images`), (B) -/

/-- Proof of Theorem 37 (`thm:images`), (B): for `a_i = ∑_j α_{ij} e_j`,
`f(a_1, …, a_m) = ∑_k α_{1k_1} ⋯ α_{mk_m} c_f(k) e_{|k|}`. -/
theorem B_value (n : ℕ) {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (α : Fin m → ℕ → ℂ) (a : (Lab 1).Var → NF ℂ n)
    (ha : ∀ i, a (x i) = ∑ j ∈ Icc 1 n, α i j • e j) : FreeZ.evalLin (PL 1) a f =
      ∑ k ∈ Fintype.piFinset fun _ : Fin m => Icc 1 n,
        ((∏ i, α i (k i)) * cl x f k) • e (∑ i, k i) := by
  rcases Der.cases_P hf with ⟨-, rfl⟩ | ⟨hm, β, rfl⟩
  · rw [map_zero, Finset.sum_eq_zero]
    intro k _
    rw [Der.cl_zero, mul_zero, zero_smul]
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    let F : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (m' + 1) => NF ℂ n) (NF ℂ n) :=
      ∑ σ, β σ • (Cyc.mulW n m').domDomCongr σ
    have hF : ∀ b, F b = ∑ σ, β σ • IntegralModel.evalWord (List.ofFn fun j => b (σ j)) :=
      fun b => by
        simp only [F, sum_apply, smul_apply, MultilinearMap.domDomCongr_apply, Cyc.mulW_apply]
    rw [Cyc.evalLin_poly, ← hF fun i => a (x i), funext ha, F.map_sum_finset]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : ∀ i, 1 ≤ k i := fun i => (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hk i)).1
    rw [F.map_smul_univ, hF, Der.sum_word_e n hm β hk1, ← Der.cl_poly hm x β hk1, smul_smul]
    rfl

theorem one_le_of_notMem {n m : ℕ} {x : Fin m ↪ (Lab 1).Var} {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (h : f ∉ T n 1) : 1 ≤ m := by
  rcases Der.cases_P hf with ⟨-, rfl⟩ | ⟨hm, -⟩
  · exact absurd (Submodule.zero_mem _) h
  · exact hm

theorem notMem_iff {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) (N : ℕ) :
    f ∉ T N 1 ↔ ∃ k : Fin m → ℕ, (∀ i, 1 ≤ k i) ∧ cl x f k ≠ 0 ∧ ∑ i, k i = N := by
  rw [Der.mem_T_iff_level x hf, Vanishes]
  constructor
  · intro h
    by_contra h1
    refine h fun k h2 h3 => ?_
    by_contra h4
    exact h1 ⟨k, h2, h4, h3⟩
  · rintro ⟨k, h1, h2, h3⟩ h
    exact h2 (h k h1 h3)

theorem mem_T_mono {m N M : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (h : N ≤ M) (hM : f ∈ T M 1) : f ∈ T N 1 :=
  (Der.mem_T_iff_level x hf).2 (Der.vanish_le x hf h ((Der.mem_T_iff_level x hf).1 hM))

/-- Theorem 37 (`thm:images`), (B) and its proof: for a multilinear `f` of degree `m` which is not
an identity of `NF_n`, `N(f) = min{|k| : c_f(k) ≠ 0}` and `m ≤ N(f) ≤ n`; moreover, `f`
is an identity of `NF_N` iff `N < N(f)`. -/
theorem thmB {n m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (h : f ∉ T n 1) :
    IsLeast {N | ∃ k : Fin m → ℕ, (∀ i, 1 ≤ k i) ∧ cl x f k ≠ 0 ∧ ∑ i, k i = N} (Nf f) ∧
      IsLeast {N : ℕ | 1 ≤ N ∧ f ∉ T N 1} (Nf f) ∧ m ≤ Nf f ∧ Nf f ≤ n ∧
        ∀ N : ℕ, f ∈ T N 1 ↔ N < Nf f := by
  have hm := one_le_of_notMem hf h
  have hset : {N | ∃ k : Fin m → ℕ, (∀ i, 1 ≤ k i) ∧ cl x f k ≠ 0 ∧ ∑ i, k i = N} =
      {N : ℕ | 1 ≤ N ∧ f ∉ T N 1} := by
    ext N
    refine ⟨fun h1 => ⟨?_, (notMem_iff x hf N).2 h1⟩, fun h1 => (notMem_iff x hf N).1 h1.2⟩
    obtain ⟨k, h2, -, rfl⟩ := h1
    exact Der.one_le_sum hm h2
  have hn : n ∈ {N : ℕ | 1 ≤ N ∧ f ∉ T N 1} := by
    rw [← hset]
    exact (notMem_iff x hf n).1 h
  have hl : IsLeast {N : ℕ | 1 ≤ N ∧ f ∉ T N 1} (Nf f) :=
    ⟨Nat.sInf_mem ⟨n, hn⟩, fun N hN => Nat.sInf_le hN⟩
  refine ⟨hset ▸ hl, hl, ?_, hl.2 hn, fun N => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · obtain ⟨k, h2, -, h3⟩ := (notMem_iff x hf (Nf f)).1 hl.1.2
    have h4 : ∑ _i : Fin m, 1 ≤ ∑ i, k i := Finset.sum_le_sum fun i _ => h2 i
    rw [h3] at h4
    simpa using h4
  · by_contra h2
    exact hl.1.2 (mem_T_mono x hf (not_lt.1 h2) h1)
  · by_contra h2
    have h3 : N ∈ {N : ℕ | 1 ≤ N ∧ f ∉ T N 1} := by
      rw [← hset]
      exact (notMem_iff x hf N).1 h2
    exact absurd (hl.2 h3) (not_le.2 h1)

theorem smul_mem_O {n N : ℕ} {c : ℂ} (hc : c ≠ 0) {a : NF ℂ n} (ha : a ∈ O n N) : c • a ∈ O n N :=
  ⟨Submodule.smul_mem _ c ha.1, fun h => ha.2 ((Submodule.smul_mem_iff _ hc).1 h)⟩

/-- Proof of Theorem 37 (`thm:images`), (B): for `N_0 ≤ N ≤ n` there is `k` with `|k| = N` and
`c_f(k) ≠ 0`, and `f(e_{k_1}, …, e_{k_m}) = c_f(k) e_N ∈ O_N`. -/
theorem B_level {n m N : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (h : f ∉ T n 1) (h1 : Nf f ≤ N) (h2 : N ≤ n) :
    ∃ k : Fin m → ℕ, (∀ i, 1 ≤ k i) ∧ ∑ i, k i = N ∧ cl x f k ≠ 0 ∧
      FreeZ.evalLin (PL 1) (Der.ev n x k) f = cl x f k • e N ∧
        (cl x f k • e N : NF ℂ n) ∈ O n N := by
  have h3 : f ∉ T N 1 := fun h3 => absurd (((thmB x hf h).2.2.2.2 N).1 h3) (not_lt.2 h1)
  obtain ⟨k, h4, h5, h6⟩ := (notMem_iff x hf N).1 h3
  have hN : 1 ≤ N := by
    rw [← h6]
    exact Der.one_le_sum (one_le_of_notMem hf h) h4
  refine ⟨k, h4, h6, h5, ?_, smul_mem_O h5 (e_mem_O hN h2)⟩
  have h7 := Der.multilinear_mdeg x k
  have h8 := Der.eval_eq_cf n x (fun _ => 1) (h7.1 ▸ hf) k h4
  rw [h7.2, h6] at h8
  exact h8

/-- Theorem 37 (`thm:images`), (B): `f(NF_n) = NF_n^{N(f)} = ⟨e_{N(f)}, …, e_n⟩`, and
`S(f) = {N(f), …, n}`. -/
theorem thmB_image {n m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x)
    (h : f ∉ T n 1) :
    img n f = leftPow ℂ (NF ℂ n) (Nf f) ∧
      leftPow ℂ (NF ℂ n) (Nf f) = Submodule.span ℂ {u | ∃ k ∈ Set.Icc (Nf f) n, u = e k} ∧
        S n f = Set.Icc (Nf f) n := by
  obtain ⟨h1, h2, h3, h4, -⟩ := thmB x hf h
  have hN : 1 ≤ Nf f := h2.1.1
  have hS : S n f = Set.Icc (Nf f) n := by
    refine Set.Subset.antisymm ?_ fun N hN' => ?_
    · rintro _ ⟨_, ⟨a, rfl⟩, h0, rfl⟩
      obtain ⟨h5, h6, h7⟩ := mem_O_ord h0
      refine ⟨?_, h6⟩
      have h8 : FreeZ.evalLin (PL 1) a f ∈ leftPow ℂ (NF ℂ n) (Nf f) := by
        rw [B_value n x hf (fun i j => RF.co n j (a (x i))) a fun i => RF.eq_sum_co _]
        refine Submodule.sum_mem _ fun k hk => ?_
        have hk1 : ∀ i, 1 ≤ k i := fun i => (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hk i)).1
        by_cases hc : cl x f k = 0
        · rw [hc, mul_zero, zero_smul]
          exact Submodule.zero_mem _
        · refine Submodule.smul_mem _ _ ?_
          rw [Chain.leftPow_eq_tail cNF_one hN]
          exact Chain.e_mem_tail (h1.2 ⟨k, hk1, hc, rfl⟩)
      by_contra h9
      exact h7.2 (leftPow_anti (by omega) (by omega) h8)
    · obtain ⟨k, -, -, -, h5, h6⟩ := B_level x hf h hN'.1 hN'.2
      refine ⟨_, ⟨_, h5⟩, ne_zero_of_mem_O h6, ?_⟩
      rw [Der.O_eq n (hN.trans hN'.1)] at h6
      exact h6.2
  refine ⟨((thmA_ideal n f).1 _ hN h4 hS).1, ?_, hS⟩
  rw [Der.leftPow_eq_span n hN]
  congr 1
  ext u
  constructor
  · rintro ⟨k, h5, h6, h7⟩
    exact ⟨k, ⟨h5, by exact_mod_cast h6⟩, h7⟩
  · rintro ⟨k, ⟨h5, h6⟩, h7⟩
    exact ⟨k, h5, by exact_mod_cast h6, h7⟩

theorem img_of_mem {n : ℕ} {f : (Lab 1).F ℂ} (h : f ∈ T n 1) : img n f = {0} := by
  ext v
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact (Cyc.mem_T_one_iff _ _).1 h a
  · rintro rfl
    exact (img_stable n f).1

/-- Theorem 37 (`thm:images`), (B): the image of every multilinear polynomial on `NF_n` is a vector
space. -/
theorem thmB_space (n : ℕ) {m : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ} (hf : f ∈ P x) :
    ∃ U : Submodule ℂ (NF ℂ n), (U : Set (NF ℂ n)) = img n f := by
  by_cases h : f ∈ T n 1
  · exact ⟨⊥, by rw [img_of_mem h]; rfl⟩
  · exact ⟨_, (thmB_image x hf h).1.symm⟩

/-! ### Theorem 37 (`thm:images`), (C) -/

/-- Theorem 37 (`thm:images`), (C): the symmetrized product is associative and commutative. -/
theorem circ_assoc_comm {A : Type*} [NonUnitalNonAssocRing A] (hA : ZinbielGradings.IsZinbiel A) :
    (∀ a b : A, circ a b = circ b a) ∧
      ∀ a b c : A, circ (circ a b) c = circ a (circ b c) := by
  refine ⟨fun a b => add_comm _ _, fun a b c => ?_⟩
  simp only [circ, mul_add, add_mul, hA a b c, hA b a c, hA b c a, hA c b a]
  abel

theorem basis_rep (z : (Lab 1).Var) (k : ℕ) :
    FreeZ.basis ℂ (PL 1) (z, List.replicate k z) =
      rnormList (List.replicate (k + 1) (FreeZ.var ℂ (PL 1) z)) := by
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

/-- Proof of Theorem 37 (`thm:images`), (C): the homogeneous component of degree `j` of the free
Zinbiel algebra on one generator `x` is spanned by `[x^j]`; the components of `f` lie there, and `f`
is their sum. -/
theorem C_component (z : (Lab 1).Var) :
    (∀ j, 1 ≤ j → One z ⊓ FreeZ.wordSpan ℂ (PL 1) (fun l => l.length = j) =
      Submodule.span ℂ {rnormList (List.replicate j (FreeZ.var ℂ (PL 1) z))}) ∧
      ∀ f ∈ One z, (∀ j, hc j f ∈ One z ⊓ FreeZ.wordSpan ℂ (PL 1) (fun l => l.length = j)) ∧
        ∃ J, ∀ J' ≥ J, f = ∑ j ∈ Icc 1 J', hc j f := by
  refine ⟨fun j hj => ?_, fun f hf => ⟨fun j => ?_, ?_⟩⟩
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [One, RF.ws_inf, ← basis_rep]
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
  · have h : One z ≤ (One z ⊓ FreeZ.wordSpan ℂ (PL 1) fun l => l.length = j).comap (hc j) :=
      FreeZ.wordSpan_le fun w hw => by
        rw [Submodule.mem_comap, hc_basis]
        split_ifs with h
        · exact ⟨FreeZ.basis_mem_wordSpan w hw, FreeZ.basis_mem_wordSpan w h⟩
        · exact Submodule.zero_mem _
    exact h hf
  · have h : f ∈ Submodule.span ℂ (Set.range (FreeZ.basis ℂ (PL 1))) := by
      rw [Basis.span_eq]
      exact Submodule.mem_top
    clear hf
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

/-- Proof of Theorem 37 (`thm:images`), (C): in the model,
`a · a^{j-1}/(j-1)! = ∫ a' a^{j-1}/(j-1)! = a^j/j!`. -/
theorem C_model_power {g : PowerSeries ℂ} (hg : PowerSeries.constantCoeff g = 0) {j : ℕ}
    (hj : 1 ≤ j) : pmul g ((((j - 1).factorial : ℂ)⁻¹) • g ^ (j - 1)) =
      ((j.factorial : ℂ)⁻¹) • g ^ j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [deriv_pmul, Derivation.map_smul, PowerSeries.derivative_pow, Nat.add_sub_cancel,
      PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    have h1 : ((k + 1).factorial : ℂ)⁻¹ * ((k + 1 : ℕ) : ℂ) = (k.factorial : ℂ)⁻¹ := by
      have h2 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ h2,
        one_mul]
    have h3 : ((k + 1 : ℕ) : PowerSeries ℂ) = PowerSeries.C ((k + 1 : ℕ) : ℂ) :=
      (map_natCast PowerSeries.C _).symm
    rw [h3, ← h1, map_mul]
    ring
  · rw [cc_pmul, PowerSeries.smul_eq_C_mul, map_mul, map_pow, hg, zero_pow (Nat.succ_ne_zero k),
      mul_zero]

/-- Proof of Theorem 37 (`thm:images`), (C): the ordinary product of the model is `a ∘ b`. -/
theorem C_model_circ (n : ℕ) {g h : PowerSeries ℂ} (hg : PowerSeries.constantCoeff g = 0)
    (hh : PowerSeries.constantCoeff h = 0) : rd n (g * h) = circ (rd n g) (rd n h) := by
  have h1 : g * h = pmul g h + pmul h g := by
    refine PowerSeries.derivative.ext ?_ ?_
    · rw [map_add, deriv_pmul, deriv_pmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    · rw [map_add, cc_pmul, cc_pmul, map_mul, hg, zero_mul, add_zero]
  rw [h1, map_add, rd_pmul n g h hh, rd_pmul n h g hg]
  rfl

theorem cc_pow {g : PowerSeries ℂ} (hg : PowerSeries.constantCoeff g = 0) (k : ℕ) :
    PowerSeries.constantCoeff (g ^ (k + 1)) = 0 := by
  rw [map_pow, hg, zero_pow (Nat.succ_ne_zero k)]

theorem cpow_rd (n : ℕ) {g : PowerSeries ℂ} (hg : PowerSeries.constantCoeff g = 0) (k : ℕ) :
    cpow (rd n g) (k + 1) = rd n (g ^ (k + 1)) := by
  induction k with
  | zero => rw [zero_add, pow_one]; rfl
  | succ k ih =>
    change circ (rd n g) (cpow (rd n g) (k + 1)) = _
    rw [ih, ← C_model_circ n hg (cc_pow hg k), ← pow_succ']

theorem rnorm_rd (n : ℕ) {g : PowerSeries ℂ} (hg : PowerSeries.constantCoeff g = 0) (k : ℕ) :
    rnormList (List.replicate (k + 1) (rd n g)) =
      rd n ((((k + 1).factorial : ℂ)⁻¹) • g ^ (k + 1)) := by
  induction k with
  | zero => rw [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]; rfl
  | succ k ih =>
    change rd n g * rnormList (List.replicate (k + 1) (rd n g)) = _
    have h1 : PowerSeries.constantCoeff ((((k + 1).factorial : ℂ)⁻¹) • g ^ (k + 1)) = 0 := by
      rw [PowerSeries.smul_eq_C_mul, map_mul, cc_pow hg, mul_zero]
    rw [ih, ← rd_pmul n _ _ h1]
    exact congrArg (rd n) (C_model_power hg (j := k + 2) (by omega))

/-- Proof of Theorem 37 (`thm:images`), (C): `[a^j] = a^{∘ j}/j!`. -/
theorem C_power {n : ℕ} (a : NF ℂ n) {j : ℕ} (hj : 1 ≤ j) :
    rnormList (List.replicate j a) = ((j.factorial : ℂ)⁻¹) • cpow a j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [← rd_md n a, rnorm_rd n (cc_md n a), cpow_rd n (cc_md n a), map_smul]

theorem eval_rep {n : ℕ} (z : (Lab 1).Var) (a : (Lab 1).Var → NF ℂ n) {j : ℕ} (hj : 1 ≤ j) :
    FreeZ.evalLin (PL 1) a (rnormList (List.replicate j (FreeZ.var ℂ (PL 1) z))) =
      ((j.factorial : ℂ)⁻¹) • cpow (a z) j := by
  rw [← C_power (a z) hj]
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [← basis_rep, FreeZ.evalLin_basis, List.map_replicate]
  rfl

theorem cpow_big {n : ℕ} (a : NF ℂ n) {j : ℕ} (hj : n < j) : cpow a j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨r, hr⟩ := X_dvd (cc_md n a)
  rw [← rd_md n a, cpow_rd n (cc_md n a), hr, mul_pow, rd_eq_zero hj]

/-- Proof of Theorem 37 (`thm:images`), (C): `f(a) = p(a)`, where `p(z) = ∑_{j ≥ d} β_j z^j` with
`β_d ≠ 0` and the powers are computed with respect to `∘`. -/
theorem C_poly {z : (Lab 1).Var} {f : (Lab 1).F ℂ} (hf : f ∈ One z) (h0 : f ≠ 0) :
    1 ≤ mind f ∧ ∃ β : ℕ → ℂ, β (mind f) ≠ 0 ∧ ∀ (n : ℕ) (a : (Lab 1).Var → NF ℂ n),
      FreeZ.evalLin (PL 1) a f = ∑ j ∈ Icc (mind f) n, β j • cpow (a z) j := by
  obtain ⟨h1, h2⟩ := C_component z
  obtain ⟨h3, J, hJ⟩ := h2 f hf
  have hne : {j | hc j f ≠ 0}.Nonempty := by
    by_contra hc0
    refine h0 ?_
    rw [hJ J le_rfl]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_contra h4
    exact hc0 ⟨j, h4⟩
  have hd : hc (mind f) f ≠ 0 := Nat.sInf_mem hne
  have hd1 : 1 ≤ mind f := by
    by_contra h4
    have h5 : mind f = 0 := by omega
    rw [h5] at hd
    exact hd (hc_zero f)
  have h4 : ∀ j, ∃ b : ℂ, 1 ≤ j →
      hc j f = b • rnormList (List.replicate j (FreeZ.var ℂ (PL 1) z)) := fun j => by
    by_cases hj : 1 ≤ j
    · have h5 := h3 j
      rw [h1 j hj, Submodule.mem_span_singleton] at h5
      obtain ⟨b, hb⟩ := h5
      exact ⟨b, fun _ => hb.symm⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose b hb using h4
  refine ⟨hd1, fun j => b j * (j.factorial : ℂ)⁻¹, ?_, fun n a => ?_⟩
  · refine mul_ne_zero (fun h5 => hd ?_)
      (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))
    rw [hb _ hd1, h5, zero_smul]
  · have h6 := congrArg (FreeZ.evalLin (PL 1) a) (hJ (max J n) (le_max_left _ _))
    rw [h6, map_sum]
    symm
    refine Finset.sum_subset_zero_on_sdiff ?_ (fun j hj => ?_) fun j hj => ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      exact ⟨hd1.trans hj.1, hj.2.trans (le_max_right _ _)⟩
    · rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hj
      rcases Nat.lt_or_ge n j with h7 | h7
      · rw [hb j hj.1.1, map_smul, eval_rep z a hj.1.1, cpow_big _ h7, smul_zero, smul_zero]
      · have h8 : hc j f = 0 := by
          by_contra h8
          exact hj.2 ⟨Nat.sInf_le h8, h7⟩
        rw [h8, map_zero]
    · have hj1 : 1 ≤ j := hd1.trans (Finset.mem_Icc.1 hj).1
      rw [hb j hj1, map_smul, eval_rep z a hj1, smul_smul]

/-- Proof of Theorem 37 (`thm:images`), (C): if `ord(a) = k`, then `p(a)` has the order `dk` if
`dk ≤ n` and vanishes otherwise. -/
theorem C_ord {n d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) {β : ℕ → ℂ} (hβ : β d ≠ 0) {a : NF ℂ n}
    (ha : a ∈ O n k) :
    (d * k ≤ n → ∑ j ∈ Icc d n, β j • cpow a j ∈ O n (d * k)) ∧
      (n < d * k → ∑ j ∈ Icc d n, β j • cpow a j = 0) := by
  have hdn : d * k ≤ n → d ≤ n := fun h => (Nat.le_mul_of_pos_right d hk).trans h
  by_cases hkn : k ≤ n
  swap
  · exact absurd ha.1 fun h => ne_zero_of_mem_O ha (by
      rw [Chain.leftPow_eq_tail cNF_one hk, Chain.tail_eq_bot (by exact_mod_cast not_le.1 hkn)] at h
      exact (Submodule.mem_bot ℂ).1 h)
  obtain ⟨r, hr, rfl⟩ := O_form hk hkn ha
  have hg : PowerSeries.constantCoeff (PowerSeries.X ^ k * r) = 0 := by
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul]
  let R : PowerSeries ℂ := ∑ j ∈ Icc d n, β j • (PowerSeries.X ^ (k * (j - d)) * r ^ j)
  have h1 : ∑ j ∈ Icc d n, β j • cpow (rd n (PowerSeries.X ^ k * r)) j =
      rd n (PowerSeries.X ^ (d * k) * R) := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 := (Finset.mem_Icc.1 hj).1
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [cpow_rd n hg, ← map_smul, mul_smul_comm, ← mul_assoc, ← pow_add, mul_pow, ← pow_mul]
    congr 4
    rw [mul_comm d k, ← mul_add, Nat.add_sub_cancel' hj1]
  rw [h1]
  refine ⟨fun h => rd_mem_O (Nat.mul_pos hd hk) h ?_, fun h => rd_eq_zero h R⟩
  have h2 : PowerSeries.constantCoeff R = β d * PowerSeries.constantCoeff r ^ d := by
    rw [map_sum, Finset.sum_eq_single d]
    · rw [Nat.sub_self, mul_zero, pow_zero, one_mul, PowerSeries.smul_eq_C_mul, map_mul,
        PowerSeries.constantCoeff_C, map_pow]
    · intro j hj hjd
      have hj1 := (Finset.mem_Icc.1 hj).1
      have h3 : k * (j - d) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      rw [PowerSeries.smul_eq_C_mul, map_mul, map_mul, map_pow, PowerSeries.constantCoeff_X,
        zero_pow h3, zero_mul, mul_zero]
    · exact fun h3 => absurd (Finset.mem_Icc.2 ⟨le_rfl, hdn h⟩) h3
  rw [h2]
  exact mul_ne_zero hβ (pow_ne_zero _ hr)

theorem aut_cpow {n : ℕ} (ψ : NF ℂ n ≃ₐ[ℂ] NF ℂ n) (a : NF ℂ n) (k : ℕ) :
    ψ (cpow a (k + 1)) = cpow (ψ a) (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ψ (a * cpow a (k + 1) + cpow a (k + 1) * a) =
      ψ a * cpow (ψ a) (k + 1) + cpow (ψ a) (k + 1) * ψ a
    rw [map_add, map_mul, map_mul, ih]

theorem cpow_zero' {n : ℕ} {d : ℕ} (hd : 1 ≤ d) : cpow (0 : NF ℂ n) d = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have h := cpow_rd n (g := 0) (map_zero _) k
  rwa [zero_pow (Nat.succ_ne_zero k), map_zero] at h

theorem cpow_ord {n d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) {a : NF ℂ n} (ha : a ∈ O n k) :
    (d * k ≤ n → cpow a d ∈ O n (d * k)) ∧ (n < d * k → cpow a d = 0) := by
  by_cases hdn : d ≤ n
  · have h := C_ord hd hk (β := Pi.single d 1) (by rw [Pi.single_eq_same]; exact one_ne_zero) ha
    have h1 : ∑ j ∈ Icc d n, (Pi.single d 1 : ℕ → ℂ) j • cpow a j = cpow a d := by
      rw [Finset.sum_eq_single d, Pi.single_eq_same, one_smul]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, zero_smul]
      · exact fun h3 => absurd (Finset.mem_Icc.2 ⟨le_rfl, hdn⟩) h3
    rwa [h1] at h
  · exact ⟨fun h => absurd ((Nat.le_mul_of_pos_right d hk).trans h) hdn,
      fun _ => cpow_big a (not_le.1 hdn)⟩

/-- Theorem 37 (`thm:images`), (C): for a non-zero polynomial `f` in one variable and the smallest
degree `d` of a non-zero homogeneous component of `f`,
`f(NF_n) = {a^{∘ d} : a ∈ NF_n} = {0} ∪ ⋃_{d ∣ N} O_N`. -/
theorem thmC (n : ℕ) {z : (Lab 1).Var} {f : (Lab 1).F ℂ} (hf : f ∈ One z) (h0 : f ≠ 0) :
    img n f = {v | ∃ a : NF ℂ n, v = cpow a (mind f)} ∧
      img n f = {0} ∪ ⋃ N ∈ {N | 1 ≤ N ∧ N ≤ n ∧ mind f ∣ N}, O n N ∧
        S n f = {N | 1 ≤ N ∧ N ≤ n ∧ mind f ∣ N} := by
  obtain ⟨hd, β, hβ, hev⟩ := C_poly hf h0
  have hS : S n f = {N | 1 ≤ N ∧ N ≤ n ∧ mind f ∣ N} := by
    ext N
    constructor
    · rintro ⟨v, ⟨a, rfl⟩, h1, rfl⟩
      obtain ⟨h2, h3, h4⟩ := mem_O_ord h1
      refine ⟨h2, h3, ?_⟩
      rw [hev n a] at h1 h2 h4 ⊢
      have h5 : a z ≠ 0 := fun h5 => h1 (Finset.sum_eq_zero fun j hj => by
        rw [h5, cpow_zero' (hd.trans (Finset.mem_Icc.1 hj).1), smul_zero])
      obtain ⟨h6, -, h7⟩ := mem_O_ord h5
      have h8 := C_ord hd h6 hβ h7
      rcases Nat.lt_or_ge n (mind f * ord (a z)) with h9 | h9
      · exact absurd (h8.2 h9) h1
      · exact ⟨_, O_unique h2 (Nat.mul_pos hd h6) h4 (h8.1 h9)⟩
    · rintro ⟨h1, h2, k, rfl⟩
      have hk : 1 ≤ k := Nat.pos_of_mul_pos_left h1
      have h3 := (C_ord hd hk hβ
        (e_mem_O hk ((Nat.le_mul_of_pos_left k hd).trans h2))).1 h2
      refine ⟨_, ⟨fun _ => e k, hev n _⟩, ne_zero_of_mem_O h3, ?_⟩
      exact O_unique (mem_O_ord (ne_zero_of_mem_O h3)).1 h1
        (mem_O_ord (ne_zero_of_mem_O h3)).2.2 h3
  have hU := (thmA n f).1
  rw [hS] at hU
  refine ⟨?_, hU, hS⟩
  rw [hU]
  ext v
  rw [mem_union]
  constructor
  · rintro (rfl | ⟨N, ⟨h1, h2, k, rfl⟩, hv⟩)
    · exact ⟨0, (cpow_zero' hd).symm⟩
    · have hk : 1 ≤ k := Nat.pos_of_mul_pos_left h1
      have h3 := (cpow_ord hd hk (e_mem_O hk ((Nat.le_mul_of_pos_left k hd).trans h2))).1 h2
      rw [← orbit_eq h1 h2 h3] at hv
      obtain ⟨ψ, rfl⟩ := hv
      obtain ⟨i, hi⟩ : ∃ i, mind f = i + 1 := ⟨mind f - 1, by omega⟩
      exact ⟨ψ (e k), by rw [hi, aut_cpow]⟩
  · rintro ⟨a, rfl⟩
    by_cases h1 : a = 0
    · exact Or.inl (by rw [h1, cpow_zero' hd])
    · obtain ⟨h2, -, h3⟩ := mem_O_ord h1
      have h4 := cpow_ord hd h2 h3
      rcases Nat.lt_or_ge n (mind f * ord a) with h5 | h5
      · exact Or.inl (h4.2 h5)
      · exact Or.inr ⟨_, ⟨Nat.mul_pos hd h2, h5, dvd_mul_right _ _⟩, h4.1 h5⟩

/-- Theorem 37 (`thm:images`), (C): `f(NF_n)` is a vector space iff `d = 1` or `d ≥ n`. -/
theorem thmC_space (n : ℕ) {z : (Lab 1).Var} {f : (Lab 1).F ℂ} (hf : f ∈ One z) (h0 : f ≠ 0) :
    (∃ U : Submodule ℂ (NF ℂ n), (U : Set (NF ℂ n)) = img n f) ↔ mind f = 1 ∨ n ≤ mind f := by
  have hd := (C_poly hf h0).1
  rw [thmA_space, (thmC n hf h0).2.2]
  constructor
  · rintro (h | ⟨N₀, h1, h2, h⟩)
    · right
      by_contra h3
      have h4 : mind f ∈ {N | 1 ≤ N ∧ N ≤ n ∧ mind f ∣ N} := ⟨hd, by omega, dvd_rfl⟩
      rw [h] at h4
      exact h4
    · by_contra h3
      rw [not_or] at h3
      have h4 : mind f ∈ {N | 1 ≤ N ∧ N ≤ n ∧ mind f ∣ N} := ⟨hd, by omega, dvd_rfl⟩
      rw [h] at h4
      have h5 : mind f + 1 ∈ Set.Icc N₀ n := ⟨h4.1.trans (Nat.le_succ _), by omega⟩
      rw [← h] at h5
      exact h3.1 (Nat.dvd_one.1 ((Nat.dvd_add_right dvd_rfl).1 h5.2.2))
  · intro h
    rcases Nat.lt_or_ge n (mind f) with h1 | h1
    · left
      ext N
      refine ⟨fun h2 => ?_, fun h2 => absurd h2 (Set.notMem_empty N)⟩
      have := Nat.le_of_dvd h2.1 h2.2.2
      have := h2.2.1
      omega
    · right
      refine ⟨mind f, hd, h1, ?_⟩
      ext N
      constructor
      · exact fun h2 => ⟨Nat.le_of_dvd h2.1 h2.2.2, h2.2.1⟩
      · rintro ⟨h2, h3⟩
        refine ⟨hd.trans h2, h3, ?_⟩
        rcases h with h | h
        · rw [h]
          exact one_dvd N
        · rw [show N = mind f by omega]

/-! ### Example 38 -/

theorem img_eq_of_level (n : ℕ) {m M : ℕ} (x : Fin m ↪ (Lab 1).Var) {f : (Lab 1).F ℂ}
    (hf : f ∈ P x) (hM : 1 ≤ M) (h : ∀ N : ℕ, f ∈ T N 1 ↔ N < M) :
    img n f = leftPow ℂ (NF ℂ n) M := by
  by_cases h1 : f ∈ T n 1
  · rw [img_of_mem h1, Chain.leftPow_eq_tail cNF_one hM,
      Chain.tail_eq_bot (by exact_mod_cast (h n).1 h1)]
    rfl
  · have h2 : IsLeast {N : ℕ | 1 ≤ N ∧ f ∉ T N 1} M :=
      ⟨⟨hM, fun h3 => lt_irrefl M ((h M).1 h3)⟩, fun N hN => not_lt.1 fun h3 => hN.2 ((h N).2 h3)⟩
    rw [(thmB_image x hf h1).1, (thmB x hf h1).2.1.unique h2]

/-- Example 38: `[x_1 ⋯ x_m](NF_n) = NF_n^m`. -/
theorem ex_word (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab 1).Var) :
    img n (mono x 1) = leftPow ℂ (NF ℂ n) m := by
  have h1 : mono x 1 ∈ P x := by
    rw [Small.mono_eq_poly]
    exact Cyc.poly_mem hm x _
  refine img_eq_of_level n x h1 hm fun N => ?_
  have h2 := Cyc.mono_mem_T_iff (n := (N : ℕ∞)) hm (fun j => x ((1 : Equiv.Perm (Fin m)) j))
    (fun _ => 1) (fun _ => Subsingleton.elim _ _) (fun _ => le_rfl) fun _ => le_rfl
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  exact h2.trans Nat.cast_lt

theorem comm_mem_P : X 0 * X 1 - X 1 * X 0 ∈ P (canon 2) := by
  have h : mono (canon 2) 1 - mono (canon 2) (Equiv.swap 0 1) = X 0 * X 1 - X 1 * X 0 := by
    rw [Cyc.mono_one, Cyc.mono_swap]
    rfl
  rw [← h, Small.mono_eq_poly, Small.mono_eq_poly]
  exact Submodule.sub_mem _ (Cyc.poly_mem (by norm_num) _ _) (Cyc.poly_mem (by norm_num) _ _)

/-- The variable `x_i`. -/
def vr (i : ℕ) : (Lab 1).Var := ((0 : ZMod 1), i)

theorem eval_mul {n : ℕ} (a : (Lab 1).Var → NF ℂ n) (i j : ℕ) :
    FreeZ.evalLin (PL 1) a (X i * X j) = a (vr i) * a (vr j) := by
  have h : X i * X j = FreeZ.basis ℂ (PL 1) (vr i, [vr j]) := by
    rw [FreeZ.basis_eq_rnorm]
    rfl
  rw [h, FreeZ.evalLin_basis]
  rfl

/-- Example 38: the image of `x_1x_2 - x_2x_1` is `NF_n^3`. -/
theorem ex_comm (n : ℕ) : img n (X 0 * X 1 - X 1 * X 0) = leftPow ℂ (NF ℂ n) 3 := by
  refine img_eq_of_level n (canon 2) comm_mem_P (by norm_num) fun N => ?_
  have hxy : canon 2 0 ≠ canon 2 1 := (canon 2).injective.ne (by decide)
  constructor
  · intro h
    by_contra h1
    have h2 := (Cyc.mem_T_one_iff _ _).1 (mem_T_mono (canon 2) comm_mem_P (not_lt.1 h1) h)
      fun z => if z.2 = 0 then e 1 else e 2
    rw [map_sub, eval_mul, eval_mul] at h2
    change (e 1 : NF ℂ (3 : ℕ)) * e 2 - e 2 * e 1 = 0 at h2
    rw [NF.e_mul_e ℂ _ le_rfl (by norm_num), NF.e_mul_e ℂ _ (by norm_num) le_rfl, ← sub_smul] at h2
    rcases smul_eq_zero.1 h2 with h3 | h3
    · norm_num at h3
    · exact Chain.e_ne_zero (by norm_num) (by norm_num) h3
  · intro h
    refine mem_T_mono (canon 2) comm_mem_P (M := 2) (by omega) ?_
    have h1 : X 0 * X 1 - X 1 * X 0 ∈ Cyc.P2 (canon 2 0) (canon 2 1) ⊓ T ((2 : ℕ) : ℕ∞) 1 := by
      rw [Small.deg_two_NF_two hxy]
      exact Submodule.mem_span_singleton_self _
    exact h1.2

/-- Example 38: the image of the standard polynomial `St_m` is `NF_n^{m(m+1)/2}`, and it is `{0}` if
`m(m+1)/2 > n`. -/
theorem ex_St (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab 1).Var) :
    img n (St x) = leftPow ℂ (NF ℂ n) (m * (m + 1) / 2) ∧
      (n < m * (m + 1) / 2 → img n (St x) = {0}) := by
  have hM : 1 ≤ m * (m + 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith
  refine ⟨img_eq_of_level n x ?_ hM fun N => (Std.thm_St_trivial hm x).trans Nat.cast_lt,
    fun h => img_of_mem ((Std.thm_St_trivial hm x).2 (by exact_mod_cast h))⟩
  rw [Std.St_eq_poly]
  exact Cyc.poly_mem hm x _

/-- Example 38: for `n ≥ 3` the image of `x · x` on `NF_n` is the set of the elements of even order
together with `0`; it contains `e_2` but not `e_3`, and it is not a vector space. The polynomial
`x · x` is homogeneous of degree `2`. -/
theorem ex_square {n : ℕ} (hn : 3 ≤ n) :
    img n (X 0 * X 0) = {a | a = 0 ∨ Even (ord a)} ∧ (e 2 : NF ℂ n) ∈ img n (X 0 * X 0) ∧
      (e 3 : NF ℂ n) ∉ img n (X 0 * X 0) ∧
        (¬ ∃ U : Submodule ℂ (NF ℂ n), (U : Set (NF ℂ n)) = img n (X 0 * X 0)) ∧
          X 0 * X 0 ∈ FreeZ.wordSpan ℂ (PL 1) fun l => l.length = 2 := by
  have hb : X 0 * X 0 = FreeZ.basis ℂ (PL 1) (vr 0, [vr 0]) := by
    rw [FreeZ.basis_eq_rnorm]
    rfl
  have h1 : X 0 * X 0 ∈ One (vr 0) := by
    rw [hb]
    refine FreeZ.basis_mem_wordSpan _ fun y hy => ?_
    simpa using hy
  have h0 : X 0 * X 0 ≠ 0 := by
    rw [hb]
    exact (FreeZ.basis ℂ (PL 1)).ne_zero _
  have hd : mind (X 0 * X 0) = 2 := by
    have h2 : {j | hc j (X 0 * X 0) ≠ 0} = {2} := by
      ext j
      rw [Set.mem_ofPred_eq, hb, hc_basis, Set.mem_singleton_iff]
      split_ifs with h
      · exact ⟨fun _ => h.symm, fun _ => (FreeZ.basis ℂ (PL 1)).ne_zero _⟩
      · exact ⟨fun h3 => absurd rfl h3, fun h3 => absurd h3.symm h⟩
    rw [mind, h2, csInf_singleton]
  have hI : img n (X 0 * X 0) = {a | a = 0 ∨ Even (ord a)} := by
    rw [(thmC n h1 h0).2.1, hd]
    ext a
    rw [mem_union]
    constructor
    · rintro (h | ⟨N, ⟨h2, -, h3⟩, h4⟩)
      · exact Or.inl h
      · rw [Der.O_eq n h2] at h4
        exact Or.inr (by rw [h4.2]; exact even_iff_two_dvd.2 h3)
    · intro h
      by_cases h2 : a = 0
      · exact Or.inl h2
      · obtain ⟨h3, h4, h5⟩ := mem_O_ord h2
        exact Or.inr ⟨ord a, ⟨h3, h4, even_iff_two_dvd.1 (h.resolve_left h2)⟩, h5⟩
  have ho : ∀ N, 1 ≤ N → N ≤ n → (e N : NF ℂ n) ≠ 0 ∧ ord (e N : NF ℂ n) = N := fun N h2 h3 => by
    have h4 := e_mem_O h2 h3
    rwa [Der.O_eq n h2] at h4
  refine ⟨hI, ?_, ?_, ?_, ?_⟩
  · rw [hI]
    exact Or.inr (by rw [(ho 2 (by norm_num) (by omega)).2]; exact even_two)
  · rw [hI]
    have h2 := ho 3 (by norm_num) hn
    rintro (h | h)
    · exact h2.1 h
    · rw [h2.2] at h
      exact absurd h (by decide)
  · rw [thmC_space n h1 h0, hd]
    omega
  · rw [hb]
    exact FreeZ.basis_mem_wordSpan _ rfl

end Im

end ZinbielGradedIdentities
