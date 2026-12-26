/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.Specht
import ZinbielGradedIdentities.Simplex

/-!
# Cyclic gradings of `NF_n` (Section 2.2): the moment criterion, monomials, degree two

* `Cyc.Gam_comp_ne_bot`, `Cyc.Gam_comp_eq_span`, `Cyc.exists_unique_rep`: the grading `Γ(d)`;
* `Cyc.moment`, `Cyc.moment_orthogonal`, `Cyc.codim_eq_rank`: Proposition 12 (`prop:moment`);
* `Cyc.mono_mem_T_iff`: Corollary 13 (`cor:mono`);
* `Cyc.top_codim`, `Cyc.top_mem_iff`, `Cyc.top_congr`, `Cyc.top_trivial`:
  Proposition 14 (`prop:top`);
* `Cyc.deg2_A`, `Cyc.deg2_B`, `Cyc.deg2_C`: Proposition 15 (`prop:deg2`).

The variables of degree `g ∈ ℤ_d` are `x_i^{(g)}`; the labels are `evenLabels (ZMod d)`.
-/

open Module MeasureTheory Set
open ZinbielGradings (IsGrading IsZinbielSuperalgebra Grading trivialParity IsZinbiel)

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

namespace Cyc

open Chain (e)
open IntegralModel (evalWord cw deltaW sPow cExplicit)

/-! ### Definitions -/

/-- The labels of the variables: the degrees `g ∈ ℤ_d` (even variables). -/
abbrev Lab (d : ℕ) : Labels (ZMod d) := evenLabels (ZMod d)

/-- The parity of the variables (all even). -/
abbrev PL (d : ℕ) : (Lab d).Var → ZMod 2 := fun x => (Lab d).par x.1

/-- The degree of a variable. -/
def deg {d : ℕ} (z : (Lab d).Var) : ZMod d := z.1

/-- `T_{ℤ_d}(NF_n)` for the grading `Γ(d)`. -/
noncomputable abbrev T (n : ℕ∞) (d : ℕ) : Submodule ℂ ((Lab d).F ℂ) :=
  (Lab d).TG (NF.Gam ℂ n d)

/-- The multilinear component `P_m(x_1, …, x_m)`. -/
noncomputable abbrev P {d m : ℕ} (x : Fin m ↪ (Lab d).Var) : Submodule ℂ ((Lab d).F ℂ) :=
  FreeZ.multilin ℂ (PL d) x

/-- The right-normed monomial `[y_1 y_2 ⋯ y_m]` (the variables may be repeated). -/
noncomputable def word {d m : ℕ} (y : Fin m → (Lab d).Var) : (Lab d).F ℂ :=
  evalWord (List.ofFn fun j => FreeZ.var ℂ (PL d) (y j))

/-- The multilinear right-normed monomial `w = [x_{σ(1)} ⋯ x_{σ(m)}]`. -/
noncomputable def mono {d m : ℕ} (x : Fin m ↪ (Lab d).Var) (σ : Equiv.Perm (Fin m)) :
    (Lab d).F ℂ := word fun j => x (σ j)

/-- The polynomial `f = ∑_w α_w w`. -/
noncomputable def poly {d m : ℕ} (x : Fin m ↪ (Lab d).Var) (α : Equiv.Perm (Fin m) → ℂ) :
    (Lab d).F ℂ := ∑ σ, α σ • mono x σ

/-- Section 2.2: `K_n(r) = {k ∈ ℕ^m : k_i ≥ 1, k_i ≡ r_i (mod d), |k| ≤ n}`. -/
def Kn (n : ℕ∞) (d : ℕ) {m : ℕ} (r : Fin m → ℕ) : Set (Fin m → ℕ) :=
  {k | (∀ i, 1 ≤ k i) ∧ (∀ i, k i ≡ r i [MOD d]) ∧ ((∑ i, k i : ℕ) : ℕ∞) ≤ n}

/-- The cube `(0,1)^m`. -/
def cube (m : ℕ) : Set (Fin m → ℝ) := {s | ∀ i, s i ∈ Ioo 0 1}

/-- Proposition 12 (`prop:moment`): the piecewise constant function `Φ_f = ∑_w α_w 1_{Δ_w}`. -/
noncomputable def Phi {m : ℕ} (α : Equiv.Perm (Fin m) → ℂ) (s : Fin m → ℝ) : ℂ :=
  ∑ σ, α σ * (deltaW σ).indicator (fun _ => (1 : ℂ)) s

/-- Proposition 12 (`prop:moment`): the matrix `(∫_{Δ_w} s^{k-1} ds)_{k ∈ K_n(r), w}`. -/
noncomputable def momentMatrix (n : ℕ∞) (d : ℕ) {m : ℕ} (r : Fin m → ℕ) :
    Matrix (Kn n d r) (Equiv.Perm (Fin m)) ℝ :=
  fun k σ => ∫ s in deltaW σ, sPow k.1 s

/-- The codimension `dim P_m / (P_m ∩ T_{ℤ_d}(NF_n))`. -/
noncomputable def codim (n : ℕ∞) {d m : ℕ} (x : Fin m ↪ (Lab d).Var) : ℕ :=
  finrank ℂ (P x ⧸ (T n d).submoduleOf (P x))

/-- `P_2(x, y) = ⟨xy, yx⟩`. -/
noncomputable def P2 {d : ℕ} (x y : (Lab d).Var) : Submodule ℂ ((Lab d).F ℂ) :=
  Submodule.span ℂ {FreeZ.var ℂ (PL d) x * FreeZ.var ℂ (PL d) y,
    FreeZ.var ℂ (PL d) y * FreeZ.var ℂ (PL d) x}

/-! ### The grading `Γ(d)` -/

theorem admissible_iff {n : ℕ∞} {d : ℕ} {a : (Lab d).Var → NF ℂ n} :
    (Lab d).Admissible (NF.Gam ℂ n d) a ↔ ∀ z, a z ∈ (NF.Gam ℂ n d).comp (deg z) := by
  refine forall_congr' fun z => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  change _ ∈ trivialParity ℂ (NF ℂ n) 0
  simp [trivialParity]

/-- Section 2.2: for `d = 1` the graded identities are the ordinary polynomial identities. -/
theorem mem_T_one_iff (n : ℕ∞) (f : (Lab 1).F ℂ) :
    f ∈ T n 1 ↔ ∀ a : (Lab 1).Var → NF ℂ n, FreeZ.evalLin _ a f = 0 := by
  refine ⟨fun h a => h a (admissible_iff.2 fun z => ?_), fun h a _ => h a⟩
  rw [NF.Gam_one]
  exact Submodule.mem_top

/-- Section 2.2: the component of degree `r̄` is spanned by the `e_k` with `k ≡ r (mod d)`. -/
theorem Gam_comp_eq_span (n : ℕ∞) (d r : ℕ) : (NF.Gam ℂ n d).comp (r : ZMod d) =
    Submodule.span ℂ {u | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) ≤ n ∧ k ≡ r [MOD d] ∧ u = e k} := by
  change Chain.comp ℂ _ n d _ = _
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨k, hk, rfl⟩
    by_cases h : 1 ≤ k ∧ (k : ℕ∞) ≤ n
    · exact Submodule.subset_span ⟨k, h.1, h.2, (ZMod.natCast_eq_natCast_iff _ _ _).1 hk, rfl⟩
    · rw [Chain.e_eq_zero (by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (not_le.1 fun h' => h ⟨h0, h'⟩))]
      exact Submodule.zero_mem _
  · rintro _ ⟨k, -, -, hk, rfl⟩
    exact ⟨k, (ZMod.natCast_eq_natCast_iff _ _ _).2 hk, rfl⟩

/-- Section 2.2: every residue class is represented by exactly one `r ∈ {1, …, d}`. -/
theorem exists_unique_rep {d : ℕ} (hd : 1 ≤ d) (g : ZMod d) :
    ∃! r : ℕ, (1 ≤ r ∧ r ≤ d) ∧ (r : ZMod d) = g := by
  have : NeZero d := ⟨by omega⟩
  have huniq : ∀ r r' : ℕ, (1 ≤ r ∧ r ≤ d) → (1 ≤ r' ∧ r' ≤ d) → (r : ZMod d) = r' → r ≤ r' := by
    intro r r' h h' he
    by_contra hlt
    have hdvd := (Nat.modEq_iff_dvd' (by omega)).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 he.symm)
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hex : ∃ r : ℕ, (1 ≤ r ∧ r ≤ d) ∧ (r : ZMod d) = g := by
    by_cases h0 : g.val = 0
    · refine ⟨d, ⟨hd, le_rfl⟩, ?_⟩
      rw [ZMod.natCast_self, (ZMod.val_eq_zero g).1 h0]
    · exact ⟨g.val, ⟨by omega, (ZMod.val_lt g).le⟩, ZMod.natCast_zmod_val g⟩
  obtain ⟨r, hr, hg⟩ := hex
  exact ⟨r, ⟨hr, hg⟩, fun r' h' => le_antisymm (huniq _ _ h'.1 hr (h'.2.trans hg.symm))
    (huniq _ _ hr h'.1 (hg.trans h'.2.symm))⟩

/-- Section 2.2: the support of `Γ(d)` is the whole group `ℤ_d` (for `1 ≤ d ≤ n`, in particular
for `1 ≤ d ≤ n - 1`). -/
theorem Gam_supp {n : ℕ∞} {d : ℕ} (hd : 1 ≤ d) (hdn : (d : ℕ∞) ≤ n) :
    Supp (NF.Gam ℂ n d) = {s | s.2 = 0} := by
  ext ⟨g, p⟩
  rw [mem_Supp_trivialParity]
  refine ⟨fun h => h.1, fun h => ⟨h, fun h0 => ?_⟩⟩
  obtain ⟨r, ⟨⟨h1, h2⟩, rfl⟩, -⟩ := exists_unique_rep hd g
  have hr := NF.e_mem_Gam ℂ n d r
  rw [h0, Submodule.mem_bot] at hr
  exact Chain.e_ne_zero h1 ((Nat.cast_le.2 h2).trans hdn) hr

/-- For `d > n` the support of `Γ(d)` is not the whole group: the component of degree `0̄` is
zero. -/
theorem Gam_comp_eq_bot {n d : ℕ} (hd : n < d) : (NF.Gam ℂ n d).comp 0 = ⊥ := by
  rw [← Nat.cast_zero, Gam_comp_eq_span, Submodule.span_eq_bot]
  rintro _ ⟨k, h1, h2, hk, rfl⟩
  have := Nat.le_of_dvd (by omega) ((Nat.modEq_zero_iff_dvd).1 hk)
  have := Nat.cast_le.1 h2
  omega

/-- Section 2.2: `r ∈ {1, …, d}` is the smallest index of a basis vector of degree `r̄`. -/
theorem rep_le {d r k : ℕ} (hr : r ≤ d) (hk : 1 ≤ k) (h : k ≡ r [MOD d]) : r ≤ k := by
  by_contra hlt
  have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).1 h)
  omega

/-! ### Proposition 12 (`prop:moment`) -/

theorem evalWord_eq_rnormList {A : Type*} [NonUnitalNonAssocRing A] (L : List A) :
    evalWord L = rnormList L := by cases L <;> rfl

/-- The linear map `α ↦ ∑_w α_w w`. -/
noncomputable def polyL {d m : ℕ} (x : Fin m ↪ (Lab d).Var) :
    (Equiv.Perm (Fin m) → ℂ) →ₗ[ℂ] (Lab d).F ℂ := Fintype.linearCombination ℂ (mono x)

theorem polyL_apply {d m : ℕ} (x : Fin m ↪ (Lab d).Var) (α : Equiv.Perm (Fin m) → ℂ) :
    polyL x α = poly x α := rfl

theorem exists_basis {d m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var) :
    ∃ b : Basis (Equiv.Perm (Fin m)) ℂ (P x),
      ∀ α, ((b.equivFun.symm α : P x) : (Lab d).F ℂ) = poly x α := by
  obtain ⟨b, hb⟩ := FreeZ.exists_multilin_basis (K := ℂ) (par := PL d) hm x
  refine ⟨b, fun α => ?_⟩
  rw [Basis.equivFun_symm_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Submodule.coe_smul, hb, mono, word, evalWord_eq_rnormList]

theorem poly_injective {d m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var) :
    Function.Injective (poly x) := by
  obtain ⟨b, hb⟩ := exists_basis hm x
  intro α β h
  rw [← hb, ← hb] at h
  exact b.equivFun.symm.injective (Subtype.ext h)

theorem poly_mem {d m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var) (α : Equiv.Perm (Fin m) → ℂ) :
    poly x α ∈ P x := by
  obtain ⟨b, hb⟩ := exists_basis hm x
  rw [← hb]
  exact Subtype.property _

/-- The polynomials `f = ∑_w α_w w` are the elements of `P_m(x_1, …, x_m)`, and `f` determines
the coefficients. -/
theorem mem_P_iff {d m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var) (f : (Lab d).F ℂ) :
    f ∈ P x ↔ ∃! α, f = poly x α := by
  constructor
  · intro hf
    obtain ⟨b, hb⟩ := exists_basis hm x
    refine ⟨b.equivFun ⟨f, hf⟩, ?_, fun β hβ => poly_injective hm x ?_⟩
    · change f = poly x _
      rw [← hb, LinearEquiv.symm_apply_apply]
    · rw [← hβ, ← hb, LinearEquiv.symm_apply_apply]
  · rintro ⟨α, rfl, -⟩
    exact poly_mem hm x α

/-- The product `[a_0 a_1 ⋯ a_m]` as a multilinear map. -/
noncomputable def mulW (n : ℕ∞) :
    (m : ℕ) → MultilinearMap (RingHom.id ℂ) (fun _ : Fin (m + 1) => NF ℂ n) (NF ℂ n)
  | 0 => MultilinearMap.ofSubsingleton (ι := Fin 1) (RingHom.id ℂ) _ _ 0 LinearMap.id
  | m + 1 => LinearMap.uncurryLeft (M := fun _ : Fin (m + 1 + 1) => NF ℂ n)
      { toFun := fun a => (LinearMap.mulLeft ℂ a).compMultilinearMap (mulW n m)
        map_add' := fun a b => by ext v; simp [add_mul]
        map_smul' := fun c a => by ext v; exact smul_mul_assoc c a _ }

theorem mulW_apply (n : ℕ∞) (m : ℕ) (b : Fin (m + 1) → NF ℂ n) :
    mulW n m b = evalWord (List.ofFn b) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, IntegralModel.evalWord_cons_ofFn, ← ih]
    rfl

/-- A multilinear map which maps the tuples of elements of `S_i` into a subspace `U` maps the tuples
of elements of the spans of `S_i` into `U`. -/
theorem multilinear_mem {m : ℕ} {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] (F : MultilinearMap (RingHom.id ℂ) (fun _ : Fin m => A) B) (S : Fin m → Set A)
    (U : Submodule ℂ B) (h : ∀ b, (∀ i, b i ∈ S i) → F b ∈ U) (b : Fin m → A)
    (hb : ∀ i, b i ∈ Submodule.span ℂ (S i)) : F b ∈ U := by
  choose N c g hg using fun i => Submodule.mem_span_set'.1 (hb i)
  have hb' : b = fun i => ∑ j ∈ Finset.univ, c i j • (g i j : A) := funext fun i => (hg i).symm
  rw [hb', F.map_sum_finset]
  refine Submodule.sum_mem _ fun ρ _ => ?_
  rw [F.map_smul_univ]
  exact Submodule.smul_mem _ _ (h _ fun i => (g i (ρ i)).2)

theorem evalLin_word {n : ℕ∞} {d m : ℕ} (a : (Lab d).Var → NF ℂ n) (y : Fin m → (Lab d).Var) :
    FreeZ.evalLin (PL d) a (word y) = evalWord (List.ofFn fun j => a (y j)) := by
  cases m with
  | zero =>
    simp only [word, List.ofFn_zero]
    exact map_zero _
  | succ m =>
    have : word y = FreeZ.basis ℂ (PL d) (y 0, List.ofFn fun j : Fin m => y j.succ) := by
      rw [FreeZ.basis_eq_rnorm, List.map_ofFn, word, List.ofFn_succ]
      rfl
    rw [this, FreeZ.evalLin_basis, List.map_ofFn, List.ofFn_succ]
    rfl

theorem evalLin_poly {n : ℕ∞} {d m : ℕ} (a : (Lab d).Var → NF ℂ n) (x : Fin m ↪ (Lab d).Var)
    (α : Equiv.Perm (Fin m) → ℂ) : FreeZ.evalLin (PL d) a (poly x α) =
      ∑ σ, α σ • evalWord (List.ofFn fun j => a (x (σ j))) := by
  rw [poly, map_sum]
  exact Finset.sum_congr rfl fun σ _ => by rw [map_smul, mono, evalLin_word]

/-- Proof of Proposition 12 (`prop:moment`): it suffices to consider the tuples
`(e_{k_1}, …, e_{k_m})` with `k_i ≡ r_i (mod d)`. Here `f(a_1, …, a_m)` is the value of `f` at
`x_i = a_i`. -/
theorem mem_T_iff_basis {n : ℕ∞} {d m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var) (r : Fin m → ℕ)
    (hx : ∀ i, deg (x i) = r i) (α : Equiv.Perm (Fin m) → ℂ) :
    poly x α ∈ T n d ↔ ∀ k : Fin m → ℕ, (∀ i, 1 ≤ k i) → (∀ i, k i ≡ r i [MOD d]) →
      ∑ σ, α σ • evalWord (List.ofFn fun j => (e (k (σ j)) : NF ℂ n)) = 0 := by
  constructor
  · intro h k _ hk
    have ha : (Lab d).Admissible (NF.Gam ℂ n d)
        (Function.extend x (fun i => (e (k i) : NF ℂ n)) 0) := by
      refine admissible_iff.2 fun z => ?_
      by_cases hz : ∃ i, x i = z
      · obtain ⟨i, rfl⟩ := hz
        rw [x.injective.extend_apply, hx, ← (ZMod.natCast_eq_natCast_iff _ _ _).2 (hk i)]
        exact NF.e_mem_Gam ℂ n d _
      · rw [Function.extend_apply' _ _ _ hz]
        exact Submodule.zero_mem _
    have := h _ ha
    rw [evalLin_poly] at this
    simpa only [x.injective.extend_apply] using this
  · intro h a ha
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [evalLin_poly]
    let F : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (m' + 1) => NF ℂ n) (NF ℂ n) :=
      ∑ σ, α σ • (mulW n m').domDomCongr σ
    have hF : ∀ b, F b = ∑ σ, α σ • evalWord (List.ofFn fun j => b (σ j)) := fun b => by
      simp only [F, sum_apply, smul_apply,
        MultilinearMap.domDomCongr_apply, mulW_apply]
    have hmem := multilinear_mem F
      (fun i => {u | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) ≤ n ∧ k ≡ r i [MOD d] ∧ u = e k}) ⊥ (by
        intro b hb
        choose k h1 _ h3 h4 using hb
        rw [Submodule.mem_bot, hF, ← h k h1 h3]
        simp only [h4]) (fun i => a (x i)) (fun i => by
          rw [← Gam_comp_eq_span, ← hx]
          exact admissible_iff.1 ha (x i))
    rwa [Submodule.mem_bot, hF] at hmem

/-- Proof of Proposition 12 (`prop:moment`):
`f(e_{k_1}, …, e_{k_m}) = |k|!/∏(k_i-1)! ∑_w α_w ∫_{Δ_w} s^{k-1} ds e_{|k|}`. -/
theorem poly_e {n : ℕ∞} {m : ℕ} (hm : 1 ≤ m) (α : Equiv.Perm (Fin m) → ℂ) (k : Fin m → ℕ)
    (hk : ∀ i, 1 ≤ k i) :
    ∑ σ, α σ • evalWord (List.ofFn fun j => (e (k (σ j)) : NF ℂ n)) =
      ((((∑ i, k i).factorial : ℂ) / ∏ i, ((k i - 1).factorial : ℂ)) *
        ∑ σ, α σ * ((∫ s in deltaW σ, sPow k s : ℝ) : ℂ)) • e (∑ i, k i) := by
  simp only [IntegralModel.prop_coef_b hm k hk, smul_smul, ← Finset.sum_smul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [cw]
  push_cast
  ring

/-- Proof of Proposition 12 (`prop:moment`): `e_{|k|} ≠ 0` iff `|k| ≤ n`. -/
theorem e_ne_zero_iff {n : ℕ∞} {m : ℕ} (hm : 1 ≤ m) (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i) :
    (e (∑ i, k i) : NF ℂ n) ≠ 0 ↔ ((∑ i, k i : ℕ) : ℕ∞) ≤ n := by
  have h1 : 1 ≤ ∑ i, k i := (hk ⟨0, by omega⟩).trans
    (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  exact ⟨fun h => not_lt.1 fun h' => h (Chain.e_eq_zero (Or.inr h')), Chain.e_ne_zero h1⟩

theorem coef_ne_zero {m : ℕ} (k : Fin m → ℕ) :
    ((∑ i, k i).factorial : ℂ) / ∏ i, ((k i - 1).factorial : ℂ) ≠ 0 :=
  div_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))

/-- Proposition 12 (`prop:moment`), (eq:moment): `f = ∑_w α_w w` is a graded identity of `NF_n` iff
`∑_w α_w ∫_{Δ_w} s^{k-1} ds = 0` for all `k ∈ K_n(r)`. -/
theorem moment {n : ℕ∞} {d m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var) (r : Fin m → ℕ)
    (hx : ∀ i, deg (x i) = r i) (α : Equiv.Perm (Fin m) → ℂ) :
    poly x α ∈ T n d ↔
      ∀ k ∈ Kn n d r, ∑ σ, α σ * ((∫ s in deltaW σ, sPow k s : ℝ) : ℂ) = 0 := by
  rw [mem_T_iff_basis hm x r hx]
  constructor
  · rintro h k ⟨h1, h2, h3⟩
    have := h k h1 h2
    rw [poly_e hm α k h1] at this
    exact (mul_eq_zero.1 ((smul_eq_zero.1 this).resolve_right
      ((e_ne_zero_iff hm k h1).2 h3))).resolve_left (coef_ne_zero k)
  · intro h k h1 h2
    rw [poly_e hm α k h1]
    by_cases h3 : ((∑ i, k i : ℕ) : ℕ∞) ≤ n
    · rw [h k ⟨h1, h2, h3⟩, mul_zero, zero_smul]
    · rw [Chain.e_eq_zero (Or.inr (not_le.1 h3)), smul_zero]

theorem continuous_sPow {m : ℕ} (k : Fin m → ℕ) : Continuous (sPow k) :=
  continuous_finsetProd _ fun i _ => (continuous_apply i).pow _

theorem integrableOn_sPow {m : ℕ} (k : Fin m → ℕ) :
    IntegrableOn (fun s => (sPow k s : ℂ)) (cube m) := by
  have hc : Continuous fun s => (sPow k s : ℂ) := Complex.continuous_ofReal.comp (continuous_sPow k)
  refine (hc.continuousOn.integrableOn_compact
    (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := 1))).mono_set
    fun s hs => ⟨fun i => (hs i).1.le, fun i => (hs i).2.le⟩

theorem deltaW_subset_cube {m : ℕ} (σ : Equiv.Perm (Fin m)) : deltaW σ ⊆ cube m :=
  fun _ hs => hs.1

/-- The scalar product of `Φ_f` and `s^{k-1}` on the cube. -/
theorem integral_Phi {m : ℕ} (α : Equiv.Perm (Fin m) → ℂ) (k : Fin m → ℕ) :
    ∫ s in cube m, Phi α s * (sPow k s : ℂ) =
      ∑ σ, α σ * ((∫ s in deltaW σ, sPow k s : ℝ) : ℂ) := by
  have h1 : ∀ s, Phi α s * (sPow k s : ℂ) =
      ∑ σ, α σ * (deltaW σ).indicator (fun s => (sPow k s : ℂ)) s := fun s => by
    rw [Phi, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : s ∈ deltaW σ
    · rw [indicator_of_mem h, indicator_of_mem h, mul_one]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero, zero_mul]
  simp only [h1]
  rw [integral_finsetSum _ fun σ _ => ((integrableOn_sPow k).indicator
    (IntegralModel.measurableSet_deltaW σ)).const_mul _]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul, setIntegral_indicator (IntegralModel.measurableSet_deltaW σ),
    inter_eq_self_of_subset_right (deltaW_subset_cube σ), integral_complex_ofReal]

/-- Proposition 12 (`prop:moment`), second form: `f` is a graded identity iff `Φ_f` is orthogonal to
all monomials `s^{k-1}`, `k ∈ K_n(r)`, on the cube `(0,1)^m`. -/
theorem moment_orthogonal {n : ℕ∞} {d m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var)
    (r : Fin m → ℕ) (hx : ∀ i, deg (x i) = r i) (α : Equiv.Perm (Fin m) → ℂ) :
    poly x α ∈ T n d ↔ ∀ k ∈ Kn n d r, ∫ s in cube m, Phi α s * (sPow k s : ℂ) = 0 := by
  rw [moment hm x r hx]
  simp only [integral_Phi]

/-- The codimension of `P_m ∩ T` is the rank of every linear map `φ` with the kernel
`{α : ∑_w α_w w ∈ T}`. -/
theorem codim_eq_finrank_range {n : ℕ∞} {d m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (φ : (Equiv.Perm (Fin m) → ℂ) →ₗ[ℂ] W)
    (hφ : ∀ α, poly x α ∈ T n d ↔ φ α = 0) : codim n x = finrank ℂ (LinearMap.range φ) := by
  let L : (Equiv.Perm (Fin m) → ℂ) →ₗ[ℂ] (P x ⧸ (T n d).submoduleOf (P x)) :=
    ((T n d).submoduleOf (P x)).mkQ ∘ₗ (polyL x).codRestrict (P x) (poly_mem hm x)
  have hL : Function.Surjective L := by
    refine (Submodule.mkQ_surjective _).comp fun f => ?_
    obtain ⟨α, hα, -⟩ := (mem_P_iff hm x f.1).1 f.2
    exact ⟨α, Subtype.ext hα.symm⟩
  have hker : LinearMap.ker L = LinearMap.ker φ := by
    ext α
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← hφ]
    exact Submodule.Quotient.mk_eq_zero _
  exact ((L.quotKerEquivOfSurjective hL).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans φ.quotKerEquivRange)).finrank_eq

/-- A complex subspace of `ℂ^ι` which is the complexification of a real subspace of `ℝ^ι` has the
same dimension. -/
theorem finrank_complexification {ι : Type*} [Finite ι] (W : Submodule ℂ (ι → ℂ))
    (V : Submodule ℝ (ι → ℝ))
    (h : ∀ α, α ∈ W ↔ (fun i => (α i).re) ∈ V ∧ (fun i => (α i).im) ∈ V) :
    finrank ℂ W = finrank ℝ V := by
  let E : W ≃ₗ[ℝ] V × V :=
    { toFun := fun α => (⟨_, ((h α.1).1 α.2).1⟩, ⟨_, ((h α.1).1 α.2).2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun c α => by
        refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun i => ?_))
        · exact Complex.smul_re c (α.1 i)
        · exact Complex.smul_im c (α.1 i)
      invFun := fun p => ⟨fun i => ⟨p.1.1 i, p.2.1 i⟩, (h _).2 ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 := E.finrank_eq
  rw [finrank_real_of_complex, finrank_prod] at h1
  omega

theorem sum_ofReal_eq_zero_iff {ι : Type*} [Fintype ι] (α : ι → ℂ) (c : ι → ℝ) :
    ∑ i, α i * (c i : ℂ) = 0 ↔ ∑ i, c i * (α i).re = 0 ∧ ∑ i, c i * (α i).im = 0 := by
  rw [Complex.ext_iff, Complex.re_sum, Complex.im_sum]
  simp only [Complex.re_mul_ofReal, Complex.im_mul_ofReal, Complex.zero_re, Complex.zero_im,
    mul_comm]

/-- Proposition 12 (`prop:moment`), third part: the codimension is the rank of the matrix
`(∫_{Δ_w} s^{k-1} ds)_{k ∈ K_n(r), w}`. -/
theorem codim_eq_rank {n : ℕ∞} {d m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var)
    (r : Fin m → ℕ) (hx : ∀ i, deg (x i) = r i) :
    codim n x = (momentMatrix n d r).rank := by
  let φ : (Equiv.Perm (Fin m) → ℂ) →ₗ[ℂ] (Kn n d r → ℂ) :=
    { toFun := fun α k => ∑ σ, α σ * (momentMatrix n d r k σ : ℂ)
      map_add' := fun α β => funext fun k => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c α => funext fun k => by simp [Finset.mul_sum, mul_assoc] }
  have hφ : ∀ α, poly x α ∈ T n d ↔ φ α = 0 := fun α => by
    rw [moment hm x r hx, funext_iff]
    exact ⟨fun h k => h k.1 k.2, fun h k hk => h ⟨k, hk⟩⟩
  rw [codim_eq_finrank_range hm x φ hφ]
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 := LinearMap.finrank_range_add_finrank_ker (momentMatrix n d r).mulVecLin
  have h3 : finrank ℂ (LinearMap.ker φ) =
      finrank ℝ (LinearMap.ker (momentMatrix n d r).mulVecLin) := by
    refine finrank_complexification _ _ fun α => ?_
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply, funext_iff, funext_iff, funext_iff, ← forall_and]
    exact forall_congr' fun k => sum_ofReal_eq_zero_iff α _
  rw [finrank_fintype_fun_eq_card] at h1 h2
  rw [← Matrix.finrank_range_mulVecLin]
  omega

/-! ### Corollary 13 (`cor:mono`) -/

/-- Proof of Corollary 13 (`cor:mono`): the value at `e_{r_1}, …, e_{r_m}` is a positive multiple
of `e_{|r|}`. -/
theorem word_e_pos {n : ℕ∞} {m : ℕ} (hm : 1 ≤ m) (r : Fin m → ℕ) (hr : ∀ i, 1 ≤ r i) :
    ∃ c : ℝ, 0 < c ∧
      evalWord (List.ofFn fun j => (e (r j) : NF ℂ n)) = (c : ℂ) • e (∑ i, r i) := by
  obtain ⟨c, hc, h⟩ := IntegralModel.evalWord_e_pos (K := ℂ) (n := n) hm r hr 1
  refine ⟨c, Rat.cast_pos.2 hc, ?_⟩
  rw [Complex.ofReal_ratCast, ← h]
  rfl

/-- Proof of Corollary 13 (`cor:mono`): every homogeneous substitution gives a linear combination of
the `e_{|k|}` with `k_i ≥ r_i`, `k_i ≡ r_i (mod d)`. -/
theorem word_mem_span {n : ℕ∞} {d m : ℕ} (hm : 1 ≤ m) (r : Fin m → ℕ) (hr : ∀ i, r i ≤ d)
    (a : Fin m → NF ℂ n) (ha : ∀ i, a i ∈ (NF.Gam ℂ n d).comp (r i : ZMod d)) :
    evalWord (List.ofFn a) ∈ Submodule.span ℂ {u : NF ℂ n | ∃ k : Fin m → ℕ,
      (∀ i, r i ≤ k i) ∧ (∀ i, k i ≡ r i [MOD d]) ∧ u = e (∑ i, k i)} := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [← mulW_apply]
  refine multilinear_mem _
    (fun i => {u | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) ≤ n ∧ k ≡ r i [MOD d] ∧ u = e k}) _ (fun b hb => ?_) _
    fun i => by rw [← Gam_comp_eq_span]; exact ha i
  choose k h1 _ h3 h4 using hb
  obtain ⟨c, -, hc⟩ := word_e_pos (n := n) hm k h1
  rw [mulW_apply, show b = fun i => e (k i) from funext h4, hc]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨k, fun i => rep_le (hr i) (h1 i) (h3 i), h3, rfl⟩)

/-- Corollary 13 (`cor:mono`): a right-normed monomial (not necessarily multilinear) in variables of
degrees `r̄_1, …, r̄_m`, `1 ≤ r_i ≤ d`, is a graded identity of `NF_n` iff `r_1 + ⋯ + r_m > n`. -/
theorem mono_mem_T_iff {n : ℕ∞} {d m : ℕ} (hm : 1 ≤ m) (y : Fin m → (Lab d).Var) (r : Fin m → ℕ)
    (hy : ∀ i, deg (y i) = r i) (h1 : ∀ i, 1 ≤ r i) (h2 : ∀ i, r i ≤ d) :
    word y ∈ T n d ↔ n < ((∑ i, r i : ℕ) : ℕ∞) := by
  constructor
  · intro h
    by_contra hle
    have hd : 1 ≤ d := (h1 ⟨0, by omega⟩).trans (h2 _)
    choose ρ hρ hρu using exists_unique_rep hd
    have hρy : ∀ i, ρ (deg (y i)) = r i := fun i =>
      (hρu _ (r i) ⟨⟨h1 i, h2 i⟩, (hy i).symm⟩).symm
    have h0 := h (fun z => (e (ρ (deg z)) : NF ℂ n)) (admissible_iff.2 fun z => by
      have := NF.e_mem_Gam ℂ n d (ρ (deg z))
      rwa [(hρ (deg z)).2] at this)
    rw [evalLin_word] at h0
    simp only [hρy] at h0
    obtain ⟨c, hc, h'⟩ := word_e_pos (n := n) hm r h1
    rw [h'] at h0
    exact (smul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne')
      ((e_ne_zero_iff hm r h1).2 (not_lt.1 hle))) h0
  · intro h a ha
    have h' := word_mem_span hm r h2 (fun i => a (y i)) fun i => by
      rw [← hy]; exact admissible_iff.1 ha (y i)
    rw [evalLin_word]
    refine (Submodule.mem_bot ℂ).1 ((Submodule.span_le.2 ?_) h')
    rintro _ ⟨k, hk, -, rfl⟩
    exact Chain.e_eq_zero (Or.inr (h.trans_le (Nat.cast_le.2 (Finset.sum_le_sum fun i _ => hk i))))

/-! ### Proposition 14 (`prop:top`) -/

/-- Proof of Proposition 14 (`prop:top`): if `k ∈ K_n(r)`, `k ≠ r`, then `k_i ≥ r_i + d` for some
`i`. -/
theorem exists_add_le {n : ℕ∞} {d m : ℕ} {r k : Fin m → ℕ} (h2 : ∀ i, r i ≤ d)
    (hk : k ∈ Kn n d r) (hkr : k ≠ r) :
    (∃ i, r i + d ≤ k i) ∧ ∑ i, r i + d ≤ ∑ i, k i := by
  have hle : ∀ i, r i ≤ k i := fun i => rep_le (h2 i) (hk.1 i) (hk.2.1 i)
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ r i := by
    by_contra! h
    exact hkr (funext h)
  have hi' : r i + d ≤ k i := by
    have h1 := hle i
    have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h1).1 (hk.2.1 i).symm)
    omega
  refine ⟨⟨i, hi'⟩, ?_⟩
  calc ∑ j, r j + d = ∑ j, (r j + if j = i then d else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
        simp
    _ ≤ ∑ j, k j := Finset.sum_le_sum fun j _ => by
        split_ifs with h
        · rw [h]; exact hi'
        · exact hle j

/-- Proof of Proposition 14 (`prop:top`): `K_n(r) = {r}`. -/
theorem Kn_eq_singleton {n d m : ℕ} {r : Fin m → ℕ} (h1 : ∀ i, 1 ≤ r i) (h2 : ∀ i, r i ≤ d)
    (hlo : n < ∑ i, r i + d) (hhi : ∑ i, r i ≤ n) : Kn n d r = {r} := by
  ext k
  rw [mem_singleton_iff]
  constructor
  · intro hk
    by_contra hkr
    have := (exists_add_le h2 hk hkr).2
    have := Nat.cast_le.1 hk.2.2
    omega
  · rintro rfl
    exact ⟨h1, fun _ => rfl, Nat.cast_le.2 hhi⟩

theorem cw_pos {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i) :
    0 < cw σ k := by
  rw [IntegralModel.cw_eq σ k hk]
  refine mul_pos (by positivity) (Finset.prod_pos fun j _ => inv_pos.2 (Nat.cast_pos.2 ?_))
  exact (hk _).trans (Finset.single_le_sum (f := fun j => k (σ j)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.2 ⟨Finset.mem_univ j, le_rfl⟩))

/-- Proof of Proposition 14 (`prop:top`): `c_w(1, …, 1) = m! vol(Δ_w) = 1`. -/
theorem cw_one {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    cw σ (fun _ => 1) = m.factorial * volume.real (deltaW σ) ∧ cw σ (fun _ => 1) = 1 := by
  constructor
  · simp [cw, sPow]
  · rw [IntegralModel.cw_eq σ _ fun _ => le_rfl]
    have h1 : ∀ j : Fin m, IntegralModel.sufSum (fun _ : Fin m => 1) j = m - j := fun j => by
      rw [IntegralModel.sufSum, Finset.sum_const, smul_eq_mul, mul_one, ← Fin.card_Ici]
      congr 1
      ext i
      simp
    have h2 : ∏ j : Fin m, (m - (j : ℕ)) = m.factorial := by
      rw [Fin.prod_univ_eq_prod_range (fun j => m - j) m, ← Nat.descFactorial_eq_prod_range,
        Nat.descFactorial_self]
    simp only [h1, Finset.prod_inv_distrib, ← Nat.cast_prod, h2]
    simp [Nat.factorial_ne_zero]

/-- Proposition 14 (`prop:top`): `P_m ∩ T_{ℤ_d}(NF_n)` consists of the polynomials `∑_w α_w w` with
`∑_w α_w c_w(r) = 0`. -/
theorem top_mem_iff {n d m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var) (r : Fin m → ℕ)
    (hx : ∀ i, deg (x i) = r i) (h1 : ∀ i, 1 ≤ r i) (h2 : ∀ i, r i ≤ d)
    (hlo : n < ∑ i, r i + d) (hhi : ∑ i, r i ≤ n) (α : Equiv.Perm (Fin m) → ℂ) :
    poly x α ∈ T n d ↔ ∑ σ, α σ * (cw σ r : ℂ) = 0 := by
  rw [moment hm x r hx, Kn_eq_singleton h1 h2 hlo hhi]
  simp only [mem_singleton_iff, forall_eq]
  have : ∑ σ, α σ * (cw σ r : ℂ) =
      (((∑ i, r i).factorial : ℂ) / ∏ i, ((r i - 1).factorial : ℂ)) *
        ∑ σ, α σ * ((∫ s in deltaW σ, sPow r s : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [cw]
    push_cast
    ring
  rw [this, mul_eq_zero, or_iff_right (coef_ne_zero r)]

/-- The functional `α ↦ ∑_w α_w c_w(r)`. -/
noncomputable def cwL {m : ℕ} (r : Fin m → ℕ) : (Equiv.Perm (Fin m) → ℂ) →ₗ[ℂ] ℂ where
  toFun α := ∑ σ, α σ * (cw σ r : ℂ)
  map_add' α β := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c α := by simp [Finset.mul_sum, mul_assoc]

theorem cwL_apply {m : ℕ} (r : Fin m → ℕ) (α : Equiv.Perm (Fin m) → ℂ) :
    cwL r α = ∑ σ, α σ * (cw σ r : ℂ) := rfl

theorem cwL_single {m : ℕ} (r : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    cwL r (Pi.single σ 1) = cw σ r := by
  rw [cwL_apply, Finset.sum_eq_single σ (fun τ _ h => by rw [Pi.single_eq_of_ne h, zero_mul])
    (fun h => absurd (Finset.mem_univ σ) h), Pi.single_eq_same, one_mul]

theorem poly_single {d m : ℕ} (x : Fin m ↪ (Lab d).Var) (σ : Equiv.Perm (Fin m)) :
    polyL x (Pi.single σ 1) = mono x σ := by
  rw [polyL_apply, poly, Finset.sum_eq_single σ
    (fun τ _ h => by rw [Pi.single_eq_of_ne h, zero_smul])
    (fun h => absurd (Finset.mem_univ σ) h), Pi.single_eq_same, one_smul]

/-- `w - (c_w(r) / c_{w'}(r)) w'` as a polynomial `∑_w α_w w` with `∑_w α_w c_w(r) = 0`. -/
theorem congr_eq {d m : ℕ} (x : Fin m ↪ (Lab d).Var) (r : Fin m → ℕ)
    (h1 : ∀ i, 1 ≤ r i) (σ τ : Equiv.Perm (Fin m)) : ∃ β, cwL r β = 0 ∧
      polyL x β = mono x σ - ((cw σ r / cw τ r : ℝ) : ℂ) • mono x τ := by
  refine ⟨Pi.single σ 1 - ((cw σ r / cw τ r : ℝ) : ℂ) • Pi.single τ 1, ?_, ?_⟩
  · rw [map_sub, map_smul, cwL_single, cwL_single, smul_eq_mul, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ (cw_pos τ r h1).ne', sub_self]
  · rw [map_sub, map_smul, poly_single, poly_single]

/-- Proposition 14 (`prop:top`): if `n - d < r_1 + ⋯ + r_m ≤ n`, then `P_m ∩ T_{ℤ_d}(NF_n)` has
codimension one in `P_m`. -/
theorem top_codim {n d m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var) (r : Fin m → ℕ)
    (hx : ∀ i, deg (x i) = r i) (h1 : ∀ i, 1 ≤ r i) (h2 : ∀ i, r i ≤ d)
    (hlo : n < ∑ i, r i + d) (hhi : ∑ i, r i ≤ n) : codim n x = 1 := by
  rw [codim_eq_finrank_range hm x (cwL r) fun α => by
      exact top_mem_iff hm x r hx h1 h2 hlo hhi α,
    LinearMap.range_eq_top.2 ?_, finrank_top, finrank_self]
  refine LinearMap.surjective ?_
  intro h
  have := cwL_single r 1
  rw [h, LinearMap.zero_apply] at this
  exact (cw_pos 1 r h1).ne' (Complex.ofReal_eq_zero.1 this.symm)

/-- Proposition 14 (`prop:top`): `w ≡ (c_w(r) / c_{w'}(r)) w'` for all multilinear monomials
`w`, `w'`. -/
theorem top_congr {n d m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var) (r : Fin m → ℕ)
    (hx : ∀ i, deg (x i) = r i) (h1 : ∀ i, 1 ≤ r i) (h2 : ∀ i, r i ≤ d)
    (hlo : n < ∑ i, r i + d) (hhi : ∑ i, r i ≤ n) (σ τ : Equiv.Perm (Fin m)) :
    mono x σ - ((cw σ r / cw τ r : ℝ) : ℂ) • mono x τ ∈ T n d := by
  obtain ⟨β, h0, hβ⟩ := congr_eq x r h1 σ τ
  rw [← hβ, polyL_apply, top_mem_iff hm x r hx h1 h2 hlo hhi]
  exact h0

/-- Proposition 14 (`prop:top`), "equivalently": the congruences `w ≡ (c_w(r) / c_{w'}(r)) w'` and
the condition `∑_w α_w c_w(r) = 0` determine the same subspace of `P_m`. -/
theorem top_equiv {d m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var) (r : Fin m → ℕ)
    (h1 : ∀ i, 1 ≤ r i) (α : Equiv.Perm (Fin m) → ℂ) :
    poly x α ∈ Submodule.span ℂ {f | ∃ σ τ : Equiv.Perm (Fin m),
      f = mono x σ - ((cw σ r / cw τ r : ℝ) : ℂ) • mono x τ} ↔
        ∑ σ, α σ * (cw σ r : ℂ) = 0 := by
  constructor
  · intro h
    have hle : Submodule.span ℂ {f | ∃ σ τ : Equiv.Perm (Fin m),
        f = mono x σ - ((cw σ r / cw τ r : ℝ) : ℂ) • mono x τ} ≤
          (LinearMap.ker (cwL r)).map (polyL x) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨σ, τ, rfl⟩
      obtain ⟨β, h0, hβ⟩ := congr_eq x r h1 σ τ
      exact ⟨β, h0, hβ⟩
    obtain ⟨β, h0, hβ⟩ := hle h
    rw [← poly_injective hm x hβ]
    exact h0
  · intro h
    have h' : poly x α = ∑ σ, α σ • (mono x σ - ((cw σ r / cw 1 r : ℝ) : ℂ) • mono x 1) := by
      simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
      have : ∑ σ, α σ * ((cw σ r / cw 1 r : ℝ) : ℂ) = 0 := by
        simp only [Complex.ofReal_div, ← mul_div_assoc, ← Finset.sum_div, h, zero_div]
      rw [this, zero_smul, sub_zero]
      rfl
    rw [h']
    exact Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨σ, 1, rfl⟩)

/-- Proposition 14 (`prop:top`), "in particular": for the trivial grading all multilinear
right-normed monomials of degree `n` are congruent modulo `T(NF_n)`. -/
theorem top_trivial {n : ℕ} (hn : 1 ≤ n) (x : Fin n ↪ (Lab 1).Var) (σ τ : Equiv.Perm (Fin n)) :
    mono x σ - mono x τ ∈ T n 1 := by
  have h := top_congr (n := n) (d := 1) hn x (fun _ => 1) (fun _ => Subsingleton.elim _ _)
    (fun _ => le_rfl) (fun _ => le_rfl) (by simp) (by simp) σ τ
  rwa [(cw_one σ).2, (cw_one τ).2, div_one, Complex.ofReal_one, one_smul] at h

/-! ### Proposition 15 (`prop:deg2`) -/

theorem mono_one {d : ℕ} (x : Fin 2 ↪ (Lab d).Var) :
    mono x 1 = FreeZ.var ℂ (PL d) (x 0) * FreeZ.var ℂ (PL d) (x 1) := rfl

theorem mono_swap {d : ℕ} (x : Fin 2 ↪ (Lab d).Var) :
    mono x (Equiv.swap 0 1) = FreeZ.var ℂ (PL d) (x 1) * FreeZ.var ℂ (PL d) (x 0) := rfl

theorem sum_perm_two {B : Type*} [AddCommMonoid B] (g : Equiv.Perm (Fin 2) → B) :
    ∑ σ, g σ = g 1 + g (Equiv.swap 0 1) := by
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide)]

/-- The embedding `(x, y)` of two distinct variables. -/
def pair {d : ℕ} {x y : (Lab d).Var} (hxy : x ≠ y) : Fin 2 ↪ (Lab d).Var where
  toFun := ![x, y]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h hxy | exact absurd h.symm hxy

theorem poly_two {d : ℕ} (x : Fin 2 ↪ (Lab d).Var) (α : Equiv.Perm (Fin 2) → ℂ) :
    poly x α = α 1 • (FreeZ.var ℂ (PL d) (x 0) * FreeZ.var ℂ (PL d) (x 1)) +
      α (Equiv.swap 0 1) • (FreeZ.var ℂ (PL d) (x 1) * FreeZ.var ℂ (PL d) (x 0)) :=
  sum_perm_two _

/-- `P_2(x, y)` is the multilinear component of the variables `x ≠ y`. -/
theorem P2_eq {d : ℕ} (x : Fin 2 ↪ (Lab d).Var) : P2 (x 0) (x 1) = P x := by
  ext f
  rw [P2, Submodule.mem_span_pair, mem_P_iff (by norm_num)]
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ExistsUnique.intro (fun σ => if σ = 1 then a else b) ?_ fun β hβ => ?_
    · rw [poly_two]
      simp
    · refine poly_injective (by norm_num) x (hβ.symm.trans ?_)
      rw [poly_two]
      simp
  · rintro ⟨α, h, -⟩
    exact ⟨_, _, ((h : f = poly x α).trans (poly_two x α)).symm⟩

/-- `j binom(i+j-1, j) = i binom(i+j-1, i)`. -/
theorem choose_mul {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    j * (i + j - 1).choose j = i * (i + j - 1).choose i := by
  exact_mod_cast (IntegralModel.eq_ratio hi hj).1

theorem choose_pos' {i j : ℕ} (hj : 1 ≤ j) : 0 < (i + j - 1).choose i :=
  Nat.choose_pos (by omega)

/-- Proof of Proposition 15 (`prop:deg2`): `binom(i+j-1, j) / binom(i+j-1, i) = i / j`. -/
theorem choose_ratio {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ((i + j - 1).choose j : ℚ) / (i + j - 1).choose i = i / j := by
  have h1 : ((i + j - 1).choose i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (choose_pos' hj).ne'
  have h2 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [div_eq_div_iff h1 h2, mul_comm]
  exact_mod_cast choose_mul hi hj

/-- Proof of Proposition 15 (`prop:deg2`): `α xy + β yx` is a graded identity iff
`α binom(i+j-1, j) + β binom(i+j-1, i) = 0` for all admissible `(i, j)`. -/
theorem deg2_iff {n : ℕ∞} {d r s : ℕ} {x y : (Lab d).Var} (hxy : x ≠ y) (hx : deg x = r)
    (hy : deg y = s) (α β : ℂ) :
    α • (FreeZ.var ℂ (PL d) x * FreeZ.var ℂ (PL d) y) +
        β • (FreeZ.var ℂ (PL d) y * FreeZ.var ℂ (PL d) x) ∈ T n d ↔
      ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i ≡ r [MOD d] → j ≡ s [MOD d] → ((i + j : ℕ) : ℕ∞) ≤ n →
        α * ((i + j - 1).choose j : ℂ) + β * ((i + j - 1).choose i : ℂ) = 0 := by
  have hp := poly_two (pair hxy) fun σ => if σ = 1 then α else β
  have hs : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
  simp only [ite_true, hs, ite_false] at hp
  change α • (FreeZ.var ℂ (PL d) (pair hxy 0) * FreeZ.var ℂ (PL d) (pair hxy 1)) +
    β • (FreeZ.var ℂ (PL d) (pair hxy 1) * FreeZ.var ℂ (PL d) (pair hxy 0)) ∈ _ ↔ _
  rw [← hp, mem_T_iff_basis (by norm_num) (pair hxy) ![r, s] (by
    intro i
    fin_cases i
    · exact hx
    · exact hy)]
  have hval : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      (∑ σ : Equiv.Perm (Fin 2), (if σ = 1 then α else β) •
        evalWord (List.ofFn fun l => (e (![i, j] (σ l)) : NF ℂ n))) =
        (α * ((i + j - 1).choose j : ℂ) + β * ((i + j - 1).choose i : ℂ)) • e (i + j) := by
    intro i j hi hj
    obtain ⟨h1, h2⟩ := IntegralModel.e_mul_e_two (K := ℂ) (n := n) i j hi hj
    rw [sum_perm_two]
    simp only [ite_true, hs, ite_false]
    change α • ((e i : NF ℂ n) * e j) + β • ((e j : NF ℂ n) * e i) = _
    rw [h1, h2, smul_smul, smul_smul, ← add_smul]
  constructor
  · intro h i j hi hj hir hjs hij
    have := h ![i, j] (by intro l; fin_cases l <;> assumption) (by
      intro l; fin_cases l <;> assumption)
    rw [hval i j hi hj] at this
    exact (smul_eq_zero.1 this).resolve_right (Chain.e_ne_zero (by omega) hij)
  · intro h k h1 h2
    have hk : k = ![k 0, k 1] := by
      funext l
      fin_cases l <;> rfl
    rw [hk, hval _ _ (h1 0) (h1 1)]
    by_cases hij : ((k 0 + k 1 : ℕ) : ℕ∞) ≤ n
    · rw [h _ _ (h1 0) (h1 1) (h2 0) (h2 1) hij, zero_smul]
    · rw [Chain.e_eq_zero (Or.inr (not_le.1 hij)), smul_zero]

/-- Proposition 15 (`prop:deg2`), part (A): if `r + s > n`, all of `P_2(x, y)` are identities. -/
theorem deg2_A {n : ℕ∞} {d r s : ℕ} {x y : (Lab d).Var} (hx : deg x = r)
    (hy : deg y = s) (hr1 : 1 ≤ r) (hrd : r ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (h : n < ((r + s : ℕ) : ℕ∞)) : P2 x y ⊓ T n d = P2 x y := by
  refine inf_eq_left.2 (Submodule.span_le.2 ?_)
  rintro _ (rfl | rfl)
  · refine (mono_mem_T_iff (n := n) (m := 2) (by norm_num) ![x, y] ![r, s] ?_ ?_ ?_).2 ?_
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption
    · simpa using h
  · refine (mono_mem_T_iff (n := n) (m := 2) (by norm_num) ![y, x] ![s, r] ?_ ?_ ?_).2 ?_
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption
    · rw [add_comm] at h; simpa using h

/-- For `(i, j)` the condition of `deg2_iff` is `α i + β j = 0`. -/
theorem deg2_cond {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (α β : ℂ) :
    α * ((i + j - 1).choose j : ℂ) + β * ((i + j - 1).choose i : ℂ) = 0 ↔ α * i + β * j = 0 := by
  have h1 : ((i + j - 1).choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (choose_pos' hj).ne'
  have h2 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h3 : (j : ℂ) * ((i + j - 1).choose j : ℂ) = i * ((i + j - 1).choose i : ℂ) := by
    exact_mod_cast choose_mul hi hj
  have h4 : j * (α * ((i + j - 1).choose j : ℂ) + β * ((i + j - 1).choose i : ℂ)) =
      ((i + j - 1).choose i : ℂ) * (α * i + β * j) := by linear_combination α * h3
  constructor
  · intro h
    rw [h, mul_zero] at h4
    exact (mul_eq_zero.1 h4.symm).resolve_left h1
  · intro h
    rw [h, mul_zero] at h4
    exact (mul_eq_zero.1 h4).resolve_left h2

/-- Proposition 15 (`prop:deg2`), part (B): if `r + s ≤ n < r + s + d`, the identities in
`P_2(x, y)` are the vector space spanned by `s xy - r yx`. -/
theorem deg2_B {n d r s : ℕ} {x y : (Lab d).Var} (hxy : x ≠ y) (hx : deg x = r)
    (hy : deg y = s) (hr1 : 1 ≤ r) (hrd : r ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (h1 : r + s ≤ n) (h2 : n < r + s + d) :
    P2 x y ⊓ T n d = Submodule.span ℂ {(s : ℂ) • (FreeZ.var ℂ (PL d) x * FreeZ.var ℂ (PL d) y) -
      (r : ℂ) • (FreeZ.var ℂ (PL d) y * FreeZ.var ℂ (PL d) x)} := by
  have hs0 : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine le_antisymm ?_ ?_
  · rintro f ⟨hf, hfT⟩
    obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hf
    have h := (deg2_cond hr1 hs1 α β).1 ((deg2_iff hxy hx hy α β).1 hfT r s hr1 hs1 rfl rfl
      (Nat.cast_le.2 h1))
    refine Submodule.mem_span_singleton.2 ⟨α / s, ?_⟩
    have hβ : β = -(α / s * r) := by
      field_simp
      linear_combination h
    rw [smul_sub, smul_smul, smul_smul, div_mul_cancel₀ _ hs0, hβ, neg_smul, sub_eq_add_neg]
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨Submodule.mem_span_pair.2 ⟨s, -r, by rw [neg_smul, ← sub_eq_add_neg]⟩, ?_⟩
    rw [sub_eq_add_neg, ← neg_smul]
    refine (deg2_iff hxy hx hy _ _).2 fun i j hi hj hir hjs hij => ?_
    have hij' := Nat.cast_le.1 hij
    have hi' := rep_le hrd hi hir
    have hj' := rep_le hsd hj hjs
    have hir' : i = r := by
      by_contra hne
      have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hi').1 hir.symm)
      omega
    have hjs' : j = s := by
      by_contra hne
      have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hj').1 hjs.symm)
      omega
    subst hir' hjs'
    exact (deg2_cond hi hj _ _).2 (by ring)

/-- Proposition 15 (`prop:deg2`), part (C): if `r + s + d ≤ n`, there are no non-zero identities in
`P_2(x, y)`. -/
theorem deg2_C {n : ℕ∞} {d r s : ℕ} {x y : (Lab d).Var} (hxy : x ≠ y) (hx : deg x = r)
    (hy : deg y = s) (hr1 : 1 ≤ r) (hrd : r ≤ d) (hs1 : 1 ≤ s)
    (h : ((r + s + d : ℕ) : ℕ∞) ≤ n) : P2 x y ⊓ T n d = ⊥ := by
  rw [eq_bot_iff]
  rintro f ⟨hf, hfT⟩
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hf
  have h' := (deg2_iff hxy hx hy α β).1 hfT
  have e1 := (deg2_cond hr1 hs1 α β).1 (h' r s hr1 hs1 rfl rfl
    ((Nat.cast_le.2 (by omega)).trans h))
  have e2 := (deg2_cond (by omega) hs1 α β).1 (h' (r + d) s (by omega) hs1 (by simp) rfl
    ((Nat.cast_le.2 (by omega)).trans h))
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hs0 : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast at e2
  have hα : α = 0 := (mul_eq_zero.1 (by linear_combination e2 - e1 : α * d = 0)).resolve_right hd0
  rw [hα, zero_mul, zero_add] at e1
  rw [hα, (mul_eq_zero.1 e1).resolve_right hs0, zero_smul, zero_smul, add_zero]
  exact Submodule.zero_mem _

/-- Section 2.2, after Proposition 15: for the trivial grading and `n ≥ 3`, `NF_n` has no non-zero
identities of degree two (multilinear or not, in any variables). -/
theorem no_identities_deg2 {n : ℕ∞} (hn : 3 ≤ n) :
    FreeZ.wordSpan ℂ (PL 1) (fun l => l.length = 2) ⊓ T n 1 = ⊥ := by
  classical
  rw [eq_bot_iff]
  rintro f ⟨hf, hfT⟩
  refine (Submodule.mem_bot ℂ).2 (FreeZ.ext_coord fun w => ?_)
  rw [map_zero]
  by_contra hw
  have hlen := FreeZ.coord_of_mem_wordSpan hf hw
  obtain ⟨u, l⟩ := w
  obtain ⟨v, rfl⟩ : ∃ v, l = [v] := List.length_eq_one_iff.1 (by simpa using hlen)
  have hT := (Lab 1).isTIdeal_TG (NF.isZinbielSuperalgebra ℂ n) (NF.Gam ℂ n 1)
  have hpT := Labels.IsTIdeal.multiProj_mem _ hT hfT (([u, v] : List (Lab 1).Var) : Multiset _)
  have hpM := FreeZ.multiProj_mem_multi (([u, v] : List (Lab 1).Var) : Multiset _) f
  have hpw : FreeZ.coord ℂ (PL 1) (u, [v])
      (FreeZ.multiProj ℂ (PL 1) (([u, v] : List (Lab 1).Var) : Multiset _) f) ≠ 0 := by
    rw [FreeZ.multiProj_eq_diag, FreeZ.coord_diag]
    simpa using hw
  refine hpw ?_
  have h2 : FreeZ.multi ℂ (PL 1) (([u, v] : List (Lab 1).Var) : Multiset _) ≤ P2 u v := by
    refine FreeZ.wordSpan_le ?_
    rintro ⟨a, l⟩ hl
    have hl : (a :: l).Perm [u, v] := Multiset.coe_eq_coe.1 hl
    have key : a = u ∧ l = [v] ∨ a = v ∧ l = [u] := by
      rcases List.mem_pair.1 (hl.subset List.mem_cons_self) with rfl | rfl
      · exact Or.inl ⟨rfl, List.perm_singleton.1 hl.cons_inv⟩
      · exact Or.inr ⟨rfl, List.perm_singleton.1 (hl.trans (List.Perm.swap _ _ _)).cons_inv⟩
    rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [FreeZ.basis_eq_rnorm]
      exact Submodule.subset_span (Or.inl rfl)
    · rw [FreeZ.basis_eq_rnorm]
      exact Submodule.subset_span (Or.inr rfl)
  have hz : FreeZ.multiProj ℂ (PL 1) (([u, v] : List (Lab 1).Var) : Multiset _) f = 0 := by
    by_cases huv : u = v
    · subst huv
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 (h2 hpM)
      rw [← add_smul] at hab
      rw [← hab] at hpT ⊢
      by_cases hc : a + b = 0
      · rw [hc, zero_smul]
      · have := (Submodule.smul_mem_iff _ hc).1 hpT
        have := (mono_mem_T_iff (n := n) (d := 1) (m := 2) (by norm_num) ![u, u] ![1, 1]
          (fun _ => Subsingleton.elim _ _) (by intro i; fin_cases i <;> rfl)
          (by intro i; fin_cases i <;> rfl)).1 this
        exact absurd (this.trans_le (le_trans (by simp; norm_num) hn)) (lt_irrefl _)
    · have := deg2_C (n := n) (d := 1) (r := 1) (s := 1) huv (Subsingleton.elim _ _)
        (Subsingleton.elim _ _) le_rfl le_rfl le_rfl hn
      exact (Submodule.mem_bot ℂ).1 (this ▸ ⟨h2 hpM, hpT⟩)
  rw [hz, map_zero]

theorem evalLin_mul' {n : ℕ∞} {d : ℕ} (a : (Lab d).Var → NF ℂ n) (f g : (Lab d).F ℂ) :
    FreeZ.evalLin (PL d) a (f * g) = FreeZ.evalLin (PL d) a f * FreeZ.evalLin (PL d) a g :=
  FreeZ.evalLin_mul (NF.isZinbielSuperalgebra ℂ n) (fun x => by
    change _ ∈ trivialParity ℂ (NF ℂ n) 0
    simp [trivialParity]) f g

/-- In `NF_2` all products `x y` are multiples of `e_2`, and `x y = y x`. -/
theorem NF2_mul (x y : NF ℂ 2) : x * y = y * x ∧ x * y ∈ Chain.tail ℂ ZinbielGradings.cNF 2 2 := by
  have hx : x ∈ Chain.tail ℂ ZinbielGradings.cNF 2 1 := by
    rw [Chain.tail_one]; exact Submodule.mem_top
  have hy : y ∈ Chain.tail ℂ ZinbielGradings.cNF 2 1 := by
    rw [Chain.tail_one]; exact Submodule.mem_top
  refine ⟨?_, Chain.tail_mul_le le_rfl le_rfl (Submodule.apply_mem_map₂ _ hx hy)⟩
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul, mul_zero]
  | add a b _ _ h1 h2 => rw [add_mul, mul_add, h1, h2]
  | smul c a _ h1 => rw [smul_mul_assoc, mul_smul_comm, h1]
  | mem a h =>
    obtain ⟨i, hi, rfl⟩ := h
    induction hy using Submodule.span_induction with
    | zero => rw [zero_mul, mul_zero]
    | add a b _ _ h1 h2 => rw [add_mul, mul_add, h1, h2]
    | smul c a _ h1 => rw [smul_mul_assoc, mul_smul_comm, h1]
    | mem b h =>
      obtain ⟨j, hj, rfl⟩ := h
      rw [NF.e_mul_e ℂ 2 hi hj, NF.e_mul_e ℂ 2 hj hi, add_comm j i]
      by_cases h : i = 1 ∧ j = 1
      · rw [h.1, h.2]
      · have : (e (i + j) : NF ℂ 2) = 0 := Chain.e_eq_zero (Or.inr (by
          exact_mod_cast (show 2 < i + j by omega)))
        rw [this, smul_zero, smul_zero]

theorem NF2_mul_tail {x y : NF ℂ 2} (hy : y ∈ Chain.tail ℂ ZinbielGradings.cNF 2 2) :
    x * y = 0 := by
  have hx : x ∈ Chain.tail ℂ ZinbielGradings.cNF 2 1 := by
    rw [Chain.tail_one]; exact Submodule.mem_top
  have := Chain.tail_mul_le le_rfl (by norm_num) (Submodule.apply_mem_map₂ _ hx hy)
  rwa [Chain.tail_eq_bot (by norm_num), Submodule.mem_bot] at this

/-- Section 2.2, after Proposition 15: `NF_2` satisfies `xy = yx`. -/
theorem NF2_comm (f g : (Lab 1).F ℂ) : f * g - g * f ∈ T 2 1 := fun a _ => by
  rw [map_sub, evalLin_mul', evalLin_mul', (NF2_mul _ _).1, sub_self]

/-- Section 2.2, after Proposition 15: `NF_2` satisfies all monomials of degree three. -/
theorem NF2_deg3 (f g h : (Lab 1).F ℂ) : f * (g * h) ∈ T 2 1 ∧ f * g * h ∈ T 2 1 := by
  refine ⟨fun a _ => ?_, fun a _ => ?_⟩
  · rw [evalLin_mul', evalLin_mul']
    exact NF2_mul_tail (NF2_mul _ _).2
  · rw [evalLin_mul', evalLin_mul', (NF2_mul _ _).1]
    exact NF2_mul_tail (NF2_mul _ _).2

end Cyc

end ZinbielGradedIdentities
