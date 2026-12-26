/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.GradedIdentities

/-!
# Nilpotent graded algebras, equivalence and the Specht property (Section 1.3)

* `Labels.TG_eq_tIdeal_nilp`, `Labels.rnorm_mem_TG`: Lemma 2 (`lem:nilp`);
* `Labels.exists_supp_equiv`, `Labels.mem_TG_iff_rename`, `Labels.TG_eq_tIdeal_supp`:
  Lemma 3 (`lem:equiv`) and the remarks after it;
* `Labels.Specht`, `Labels.SpechtMod`, `Labels.HasSpechtProperty`: Definition 4;
* `Labels.hasSpechtProperty_of_nilpotent`, `NF.hasSpechtProperty`, `NFs.hasSpechtProperty`:
  Proposition 5 (`prop:specht`).
-/

open Module
open ZinbielGradings (IsGrading IsZinbielSuperalgebra Grading)

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

/-! ### Auxiliary facts -/

section Aux

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

theorem rnorm_mem_of_tail (U : Submodule K A) (hU : ∀ f g, g ∈ U → f * g ∈ U) (a b : A)
    (l₁ l₂ : List A) (h : rnorm b l₂ ∈ U) : rnorm a (l₁ ++ b :: l₂) ∈ U := by
  induction l₁ generalizing a with
  | nil => rw [List.nil_append, rnorm_cons]; exact hU _ _ h
  | cons c l₁ ih => rw [List.cons_append, rnorm_cons]; exact hU _ _ (ih c)

theorem rnorm_map_lin {B : Type*} [NonUnitalNonAssocRing B] [Module K B] (φ : A →ₗ[K] B)
    (hφ : ∀ x y, φ (x * y) = φ x * φ y) (a : A) (l : List A) :
    φ (rnorm a l) = rnorm (φ a) (l.map φ) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => rw [rnorm_cons, hφ, ih, List.map_cons, rnorm_cons]

end Aux

namespace FreeZ

variable {K : Type*} [Field K] {X : Type*} {par : X → ZMod 2}

theorem wordSpan_le {p : List X → Prop} {U : Submodule K (FreeZ K par)}
    (h : ∀ w : X × List X, p (w.1 :: w.2) → basis K par w ∈ U) : wordSpan K par p ≤ U :=
  Submodule.span_le.2 fun _ ⟨w, hw, e⟩ => e ▸ h w hw

theorem evalLin_var (f : FreeZ K par) : evalLin par (var K par) f = f := by
  have : evalLin par (var K par) = (LinearMap.id : FreeZ K par →ₗ[K] FreeZ K par) :=
    (basis K par).ext fun w => by
      change evalLin par (var K par) (basis K par (w.1, w.2)) = basis K par (w.1, w.2)
      rw [evalLin_basis, basis_eq_rnorm]
  exact LinearMap.congr_fun this f

variable {Y : Type*} {par' : Y → ZMod 2}

theorem evalLin_basis_var (ν : X → Y) (x : X) (l : List X) :
    evalLin par (fun z => var K par' (ν z)) (basis K par (x, l)) = basis K par' (ν x, l.map ν) := by
  rw [evalLin_basis, basis_eq_rnorm, List.map_map]
  rfl

theorem evalLin_evalLin_var {A : Type*} [NonUnitalNonAssocRing A] [Module K A] (ν : X → Y)
    (b : Y → A) (f : FreeZ K par) :
    evalLin par' b (evalLin par (fun z => var K par' (ν z)) f) =
      evalLin par (fun z => b (ν z)) f := by
  have : (evalLin par' b).comp (evalLin par fun z => var K par' (ν z)) =
      evalLin par fun z => b (ν z) :=
    (basis K par).ext fun w => by
      change evalLin par' b (evalLin par _ (basis K par (w.1, w.2))) =
        evalLin par _ (basis K par (w.1, w.2))
      rw [evalLin_basis_var, evalLin_basis, evalLin_basis, List.map_map]
      rfl
  exact LinearMap.congr_fun this f

theorem evalLin_congr {A : Type*} [NonUnitalNonAssocRing A] [Module K A] {p : X → Prop}
    {a a' : X → A} (h : ∀ z, p z → a z = a' z) {f : FreeZ K par}
    (hf : f ∈ wordSpan K par fun l => ∀ z ∈ l, p z) : evalLin par a f = evalLin par a' f := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add f g _ _ h1 h2 => rw [map_add, map_add, h1, h2]
  | smul c f _ h1 => rw [map_smul, map_smul, h1]
  | mem f hf =>
    obtain ⟨⟨x, l⟩, hw, rfl⟩ := hf
    have hw : ∀ z ∈ x :: l, p z := hw
    rw [evalLin_basis, evalLin_basis, h x (hw x List.mem_cons_self)]
    congr 1
    exact List.map_congr_left fun z hz => h z (hw z (List.mem_cons_of_mem _ hz))

theorem map_evalLin {A B : Type*} [NonUnitalNonAssocRing A] [Module K A] [NonUnitalNonAssocRing B]
    [Module K B] (φ : A →ₗ[K] B) (hφ : ∀ x y, φ (x * y) = φ x * φ y) (a : X → A)
    (f : FreeZ K par) : φ (evalLin par a f) = evalLin par (fun z => φ (a z)) f := by
  have : φ.comp (evalLin par a) = evalLin par fun z => φ (a z) :=
    (basis K par).ext fun w => by
      change φ (evalLin par a (basis K par (w.1, w.2))) = evalLin par _ (basis K par (w.1, w.2))
      rw [evalLin_basis, evalLin_basis, rnorm_map_lin φ hφ, List.map_map]
      rfl
  exact LinearMap.congr_fun this f

theorem evalLin_var_mem_multi (ν : X → Y) {M : Multiset X} {f : FreeZ K par}
    (hf : f ∈ multi K par M) :
    evalLin par (fun z => var K par' (ν z)) f ∈ multi K par' (M.map ν) := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add f g _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul c f _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
  | mem f hf =>
    obtain ⟨⟨x, l⟩, hw, rfl⟩ := hf
    have hw : ((x :: l : List X) : Multiset X) = M := hw
    rw [evalLin_basis_var]
    refine Submodule.subset_span ⟨(ν x, l.map ν), ?_, rfl⟩
    change ((ν x :: l.map ν : List Y) : Multiset Y) = M.map ν
    rw [← hw, Multiset.map_coe]
    rfl

theorem multi_le_letters (M : Multiset X) :
    multi K par M ≤ wordSpan K par fun l => ∀ z ∈ l, z ∈ M :=
  wordSpan_le fun w hw => Submodule.subset_span ⟨w, fun z hz => by
    have hw : ((w.1 :: w.2 : List X) : Multiset X) = M := hw
    rw [← hw]
    exact Multiset.mem_coe.2 hz, rfl⟩

theorem basis_mem_of_letter (U : Submodule K (FreeZ K par)) (hl : ∀ f g, g ∈ U → f * g ∈ U)
    (hr : ∀ f g, f ∈ U → f * g ∈ U) {z : X} (hz : var K par z ∈ U) {x : X} {l : List X}
    (hm : z ∈ x :: l) : basis K par (x, l) ∈ U := by
  rw [basis_eq_rnorm]
  have key : ∀ L : List (FreeZ K par), rnorm (var K par z) L ∈ U := fun L => by
    cases L with
    | nil => exact hz
    | cons c L => rw [rnorm_cons]; exact hr _ _ hz
  rcases List.mem_cons.1 hm with rfl | hm
  · exact key _
  · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm
    rw [List.map_append, List.map_cons]
    exact rnorm_mem_of_tail U hl _ _ _ _ (key _)

theorem eq_smul_basis {p : List X → Prop} {f : FreeZ K par} (hf : f ∈ wordSpan K par p)
    {w₀ : X × List X} (h : ∀ w : X × List X, p (w.1 :: w.2) → w = w₀) :
    f = coord K par w₀ f • basis K par w₀ := by
  classical
  refine ext_coord fun w => ?_
  rw [map_smul, coord_basis, smul_eq_mul]
  by_cases e : w = w₀
  · subst e
    rw [ite_eq_left rfl, mul_one]
  · rw [ite_eq_right (Ne.symm e), mul_zero]
    by_contra hw
    exact e (h w (coord_of_mem_wordSpan hf hw))

theorem mul_mem_long (f g : FreeZ K par) : f * g ∈ wordSpan K par fun l => 2 ≤ l.length := by
  rw [eq_sum f, eq_sum g, Finset.sum_mul]
  refine Submodule.sum_mem _ fun w _ => ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun w' _ => ?_
  rw [smul_mul_assoc, mul_smul_comm]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  refine Submodule.span_mono (Set.image_mono fun v hv => ?_) (basis_mul_basis_mem w w')
  have hv : (v.1 :: v.2).Perm ((w.1 :: w.2) ++ (w'.1 :: w'.2)) := hv
  change 2 ≤ (v.1 :: v.2).length
  rw [hv.length_eq]
  simp only [List.length_append, List.length_cons]
  omega

theorem coord_eq_zero_of_long {h : FreeZ K par} (hh : h ∈ wordSpan K par fun l => 2 ≤ l.length)
    (y : X) : coord K par (y, []) h = 0 := by
  by_contra hc
  have := coord_of_mem_wordSpan hh hc
  simp at this

end FreeZ

namespace Labels

variable {G : Type*} [AddCommGroup G] (Λ : Labels G) {K : Type*} [Field K]

/-- The label `(g, p)` of a variable. -/
def lab (x : Λ.Var) : G × ZMod 2 := (Λ.deg x.1, Λ.par x.1)

/-- The renaming of the variables `x ↦ ν x` (substitution of variables for variables). -/
noncomputable def rename {H : Type*} [AddCommGroup H] (Λ' : Labels H) (ν : Λ.Var → Λ'.Var) :
    Λ.F K →ₗ[K] Λ'.F K :=
  FreeZ.evalLin _ fun x => FreeZ.var K _ (ν x)

omit [AddCommGroup G] in
theorem rename_basis {H : Type*} [AddCommGroup H] (Λ' : Labels H) (ν : Λ.Var → Λ'.Var)
    (x : Λ.Var) (l : List Λ.Var) :
    Λ.rename Λ' ν (FreeZ.basis K _ (x, l)) = FreeZ.basis K _ (ν x, l.map ν) :=
  FreeZ.evalLin_basis_var ν x l

/-- The elements of `J` which are multilinear of degree `m`, `lo ≤ m ≤ hi`, in variables with labels
in `S`. -/
def multilinIn (J : Submodule K (Λ.F K)) (S : Set (G × ZMod 2)) (lo hi : ℕ) : Set (Λ.F K) :=
  {f | f ∈ J ∧ ∃ (m : ℕ) (x : Fin m ↪ Λ.Var), lo ≤ m ∧ m ≤ hi ∧ (∀ i, Λ.lab (x i) ∈ S) ∧
    f ∈ FreeZ.multilin K _ x}

/-- The polynomials in the variables with labels in `S`. -/
noncomputable def polyIn (K : Type*) [Field K] (S : Set (G × ZMod 2)) : Submodule K (Λ.F K) :=
  FreeZ.wordSpan K _ fun l => ∀ z ∈ l, Λ.lab z ∈ S

/-- The canonical variables `x_i = (l_i, i)` of a sequence of labels. -/
def canonEmb {m : ℕ} (l : Fin m → Λ.L) : Fin m ↪ Λ.Var :=
  ⟨fun i => (l i, (i : ℕ)), fun _ _ h => Fin.ext (congrArg Prod.snd h)⟩

omit [AddCommGroup G] in
theorem basis_mem_multilinIn (J : Submodule K (Λ.F K)) (S : Set (G × ZMod 2)) {lo hi : ℕ}
    {b : Λ.Var} {l : List Λ.Var} (hnd : (b :: l).Nodup) (hS : ∀ z ∈ b :: l, Λ.lab z ∈ S)
    (hJ : FreeZ.basis K _ (b, l) ∈ J) (hlo : lo ≤ l.length + 1) (hhi : l.length + 1 ≤ hi) :
    FreeZ.basis K _ (b, l) ∈ Λ.multilinIn J S lo hi := by
  refine ⟨hJ, (b :: l).length, ⟨(b :: l).get, List.nodup_iff_injective_get.1 hnd⟩, hlo, hhi,
    fun i => hS _ (List.get_mem _ _), ?_⟩
  change _ ∈ FreeZ.multi K _ (Finset.univ.val.map (b :: l).get)
  rw [Fin.univ_val_map, List.ofFn_get]
  exact Submodule.subset_span ⟨(b, l), rfl, rfl⟩

/-- A renaming of the variables which preserves the labels is a graded endomorphism. -/
theorem exists_endo_rename (g : Λ.Var → Λ.Var) (hg : ∀ z, (g z).1 = z.1) :
    ∃ φ : Λ.F K →ₙₐ[K] Λ.F K, Λ.IsGradedHom (Λ.grading K) φ ∧ ∀ f, φ f = Λ.rename Λ g f := by
  obtain ⟨φ, hφ, hv⟩ := Λ.exists_endo (K := K) (fun z => FreeZ.var K _ (g z)) (fun z => by
    have := Λ.var_mem_comp (K := K) (g z)
    rwa [hg z] at this)
  refine ⟨φ, hφ, fun f => ?_⟩
  rw [FreeZ.hom_eq_evalLin, funext hv]
  rfl

/-- Renaming the variables of a multilinear component into the canonical variables and back. -/
theorem canon_rename {m : ℕ} (x : Fin m ↪ Λ.Var) :
    ∃ g g' : Λ.Var → Λ.Var, (∀ z, (g z).1 = z.1) ∧ (∀ z, (g' z).1 = z.1) ∧
      (∀ f ∈ FreeZ.multilin K _ x,
        Λ.rename Λ g' f ∈ FreeZ.multilin K _ (Λ.canonEmb fun i => (x i).1) ∧
          Λ.rename Λ g (Λ.rename Λ g' f) = f) ∧
      ∀ f ∈ FreeZ.multilin K _ (Λ.canonEmb fun i => (x i).1),
        Λ.rename Λ g f ∈ FreeZ.multilin K _ x := by
  set y := Λ.canonEmb fun i => (x i).1
  refine ⟨Function.extend y x id, Function.extend x y id, fun z => ?_, fun z => ?_, fun f hf => ?_,
    fun f hf => ?_⟩
  · by_cases h : ∃ i, y i = z
    · obtain ⟨i, rfl⟩ := h
      rw [y.injective.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ h]
      rfl
  · by_cases h : ∃ i, x i = z
    · obtain ⟨i, rfl⟩ := h
      rw [x.injective.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ h]
      rfl
  · refine ⟨?_, ?_⟩
    · have := FreeZ.evalLin_var_mem_multi (par' := fun z : Λ.Var => Λ.par z.1)
        (Function.extend x y id) hf
      rwa [Multiset.map_map, show Function.extend x y id ∘ x = y from
        funext fun i => x.injective.extend_apply _ _ _] at this
    · change FreeZ.evalLin _ (fun z => FreeZ.var K _ (Function.extend y x id z))
        (FreeZ.evalLin _ (fun z => FreeZ.var K _ (Function.extend x y id z)) f) = f
      rw [FreeZ.evalLin_evalLin_var]
      conv_rhs => rw [← FreeZ.evalLin_var f]
      refine FreeZ.evalLin_congr (fun z hz => ?_) (FreeZ.multi_le_letters _ hf)
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
      rw [x.injective.extend_apply, y.injective.extend_apply]
  · have := FreeZ.evalLin_var_mem_multi (par' := fun z : Λ.Var => Λ.par z.1)
      (Function.extend y x id) hf
    rwa [Multiset.map_map, show Function.extend y x id ∘ y = x from
      funext fun i => y.injective.extend_apply _ _ _] at this

/-! ### Definition 4: the Specht property -/

/-- Definition 4: every `T_G`-ideal `J ⊇ T` is finitely generated. -/
def Specht (T : Submodule K (Λ.F K)) : Prop :=
  ∀ J : Submodule K (Λ.F K), Λ.IsTIdeal J → T ≤ J → ∃ S : Set (Λ.F K), S.Finite ∧ J = Λ.tIdeal S

/-- Definition 4 (following [cff]): every `T_G`-ideal `J ⊇ T` is generated by `Triv` and finitely
many further polynomials. -/
def SpechtMod (T : Submodule K (Λ.F K)) (Triv : Set (Λ.F K)) : Prop :=
  ∀ J : Submodule K (Λ.F K), Λ.IsTIdeal J → T ≤ J →
    ∃ S : Set (Λ.F K), S.Finite ∧ J = Λ.tIdeal (Triv ∪ S)

section Algebra

variable {A : Type*} [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
  [SMulCommClass K A A] {P : ZMod 2 → Submodule K A}

open Classical in
/-- Definition 4: the Specht property of `T_G(A)`; if the support is finite and `G` is infinite,
it is understood modulo the trivial identities. -/
def HasSpechtProperty (Γ : Grading P G) : Prop :=
  if (Supp Γ).Finite ∧ Infinite G then Λ.SpechtMod (Λ.TG Γ) (Λ.trivialIds Γ)
  else Λ.Specht (Λ.TG Γ)

/-! ### Lemma 2 (`lem:nilp`) -/

/-- Lemma 2 (`lem:nilp`), second claim: if `A^k = 0`, every right-normed monomial of length `k` is a
graded identity of `A`. -/
theorem rnorm_mem_TG (Γ : Grading P G) {k : ℕ} (hk : ZinbielGradings.leftPow K A k = ⊥)
    (x : Λ.Var) (l : List Λ.Var) (hl : l.length + 1 = k) :
    rnorm (FreeZ.var K _ x) (l.map (FreeZ.var K _)) ∈ Λ.TG Γ := by
  intro a _
  rw [← FreeZ.basis_eq_rnorm, FreeZ.evalLin_basis]
  have := rnorm_mem_leftPow (K := K) (a x) (l.map a)
  rw [List.length_map, hl, hk] at this
  exact (Submodule.mem_bot K).1 this

/-! ### Lemma 3 (`lem:equiv`) -/

variable {B : Type*} [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B]
  [SMulCommClass K B B] {Q : ZMod 2 → Submodule K B} {H : Type*} [AddCommGroup H]

omit [IsScalarTower K A A] [SMulCommClass K A A] [IsScalarTower K B B] [SMulCommClass K B B] in
theorem map_parity_eq (φ : A ≃ₐ[K] B) (hφ : ∀ i x, φ x ∈ Q i ↔ x ∈ P i) (i : ZMod 2) :
    (P i).map (φ : A →ₗ[K] B) = Q i := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hφ i x).2 hx
  · intro hy
    refine ⟨φ.symm y, (hφ i _).1 ?_, ?_⟩
    · simpa using hy
    · simp

omit [IsScalarTower K A A] [SMulCommClass K A A] [IsScalarTower K B B] [SMulCommClass K B B] in
theorem map_inf_eq (φ : A ≃ₐ[K] B) (V W : Submodule K A) :
    (V ⊓ W).map (φ : A →ₗ[K] B) = V.map (φ : A →ₗ[K] B) ⊓ W.map (φ : A →ₗ[K] B) :=
  Submodule.map_inf _ φ.injective

/-- Lemma 3 (`lem:equiv`): an equivalence induces a bijection `β : Supp(A) → Supp(B)`,
`β(g, p) = (h, p)`, with `φ(A_g ∩ A_p) = B_h ∩ B_p`. -/
theorem exists_supp_equiv {Γ : Grading P G} {Γ' : Grading Q H} (h : Equivalent Γ Γ') :
    ∃ φ : A ≃ₐ[K] B, (∀ i x, φ x ∈ Q i ↔ x ∈ P i) ∧ ∃ β : Supp Γ ≃ Supp Γ', ∀ s,
      (β s).1.2 = s.1.2 ∧
        (Γ.comp s.1.1 ⊓ P s.1.2).map (φ : A →ₗ[K] B) = Γ'.comp (β s).1.1 ⊓ Q s.1.2 := by
  obtain ⟨φ, hφ, σ, hσ⟩ := h
  have hne : ∀ s : Supp Γ, Γ.comp s.1.1 ≠ ⊥ := fun s =>
    (comp_ne_bot_iff Γ s.1.1).2 ⟨s.1.2, s.2⟩
  have hne' : ∀ s : Supp Γ', Γ'.comp s.1.1 ≠ ⊥ := fun s =>
    (comp_ne_bot_iff Γ' s.1.1).2 ⟨s.1.2, s.2⟩
  have key : ∀ (g : {g // Γ.comp g ≠ ⊥}) (p : ZMod 2),
      (Γ.comp g.1 ⊓ P p).map (φ : A →ₗ[K] B) = Γ'.comp (σ g).1 ⊓ Q p := fun g p => by
    rw [map_inf_eq, hσ, map_parity_eq φ hφ]
  have key' : ∀ (h : {h // Γ'.comp h ≠ ⊥}) (p : ZMod 2),
      (Γ'.comp h.1 ⊓ Q p).map (φ.symm : B →ₗ[K] A) = Γ.comp (σ.symm h).1 ⊓ P p := fun h p => by
    have := key (σ.symm h) p
    rw [Equiv.apply_symm_apply] at this
    rw [← this]
    ext x
    constructor
    · rintro ⟨y, ⟨x', hx', rfl⟩, rfl⟩
      simpa using hx'
    · intro hx
      exact ⟨φ x, ⟨x, hx, rfl⟩, by simp⟩
  refine ⟨φ, hφ, {
    toFun := fun s => ⟨((σ ⟨s.1.1, hne s⟩).1, s.1.2), by
      change _ ≠ ⊥
      rw [← key]
      exact map_ne_bot φ s.2⟩
    invFun := fun s => ⟨((σ.symm ⟨s.1.1, hne' s⟩).1, s.1.2), by
      change _ ≠ ⊥
      rw [← key']
      exact map_ne_bot φ.symm s.2⟩
    left_inv := fun s => by
      ext
      · simp
      · rfl
    right_inv := fun s => by
      ext
      · simp
      · rfl }, fun s => ⟨rfl, key ⟨s.1.1, hne s⟩ s.1.2⟩⟩

omit [IsScalarTower K A A] [SMulCommClass K A A] [IsScalarTower K B B] [SMulCommClass K B B] in
/-- Lemma 3 (`lem:equiv`): a polynomial in variables with labels in `Supp(A)` is a graded identity
of `A` iff the polynomial obtained by replacing every variable with label `s` by a variable with
label `β(s)` (distinct variables by distinct ones) is a graded identity of `B`. -/
theorem mem_TG_iff_rename (Λ' : Labels H) {Γ : Grading P G} {Γ' : Grading Q H}
    (φ : A ≃ₐ[K] B) (β : Supp Γ → Supp Γ')
    (hβ : ∀ s, (β s).1.2 = s.1.2 ∧
      (Γ.comp s.1.1 ⊓ P s.1.2).map (φ : A →ₗ[K] B) = Γ'.comp (β s).1.1 ⊓ Q s.1.2)
    (ν : Λ.Var → Λ'.Var) (hν : Set.InjOn ν {x | Λ.lab x ∈ Supp Γ})
    (hνl : ∀ x (hx : Λ.lab x ∈ Supp Γ), Λ'.lab (ν x) = (β ⟨_, hx⟩).1)
    {f : Λ.F K} (hf : f ∈ Λ.polyIn K (Supp Γ)) :
    f ∈ Λ.TG Γ ↔ Λ.rename Λ' ν f ∈ Λ'.TG Γ' := by
  classical
  have hlab : ∀ x (hx : Λ.lab x ∈ Supp Γ),
      Γ'.comp (Λ'.deg (ν x).1) ⊓ Q (Λ'.par (ν x).1) =
        (Γ.comp (Λ.deg x.1) ⊓ P (Λ.par x.1)).map (φ : A →ₗ[K] B) := fun x hx => by
    have e := hνl x hx
    have e1 : Λ'.deg (ν x).1 = (β ⟨_, hx⟩).1.1 := congrArg Prod.fst e
    have e2 : Λ'.par (ν x).1 = (β ⟨_, hx⟩).1.2 := congrArg Prod.snd e
    rw [e1, e2, (hβ _).1, ← (hβ _).2]
    rfl
  have hpoly : f ∈ FreeZ.wordSpan K _ fun l => ∀ z ∈ l, Λ.lab z ∈ Supp Γ := hf
  have hmul : ∀ x y : A, (φ : A →ₗ[K] B) (x * y) = (φ : A →ₗ[K] B) x * (φ : A →ₗ[K] B) y :=
    fun x y => map_mul φ x y
  constructor
  · intro hT b hb
    change FreeZ.evalLin _ b (FreeZ.evalLin _ (fun x => FreeZ.var K _ (ν x)) f) = 0
    rw [FreeZ.evalLin_evalLin_var]
    let a : Λ.Var → A := fun x => if Λ.lab x ∈ Supp Γ then φ.symm (b (ν x)) else 0
    have ha : Λ.Admissible Γ a := fun x => by
      change (if Λ.lab x ∈ Supp Γ then φ.symm (b (ν x)) else 0) ∈ _
      by_cases hx : Λ.lab x ∈ Supp Γ
      · rw [ite_eq_left hx]
        have := hb (ν x)
        rw [hlab x hx] at this
        obtain ⟨y, hy, hyeq⟩ := this
        rw [← hyeq]
        simpa using hy
      · rw [ite_eq_right hx]
        exact zero_mem _
    have hc : FreeZ.evalLin _ (fun z => b (ν z)) f =
        FreeZ.evalLin _ (fun z => (φ : A →ₗ[K] B) (a z)) f :=
      FreeZ.evalLin_congr (fun z hz => by
        change b (ν z) = φ (if Λ.lab z ∈ Supp Γ then φ.symm (b (ν z)) else 0)
        rw [ite_eq_left hz]
        simp) hpoly
    rw [hc, ← FreeZ.map_evalLin _ hmul, hT a ha, map_zero]
  · intro hR a ha
    let b : Λ'.Var → B := fun y =>
      if h : ∃ x, Λ.lab x ∈ Supp Γ ∧ ν x = y then φ (a h.choose) else 0
    have hb : Λ'.Admissible Γ' b := fun y => by
      change (if h : ∃ x, Λ.lab x ∈ Supp Γ ∧ ν x = y then φ (a h.choose) else 0) ∈ _
      by_cases h : ∃ x, Λ.lab x ∈ Supp Γ ∧ ν x = y
      · rw [dite_eq_left h]
        obtain ⟨hx, hνx⟩ := h.choose_spec
        have := hlab _ hx
        rw [hνx] at this
        rw [this]
        exact ⟨a h.choose, ha _, rfl⟩
      · rw [dite_eq_right h]
        exact zero_mem _
    have h1 := hR b hb
    change FreeZ.evalLin _ b (FreeZ.evalLin _ (fun x => FreeZ.var K _ (ν x)) f) = 0 at h1
    have hc : FreeZ.evalLin _ (fun z => b (ν z)) f =
        FreeZ.evalLin _ (fun z => (φ : A →ₗ[K] B) (a z)) f :=
      FreeZ.evalLin_congr (fun z hz => by
        have hex : ∃ x, Λ.lab x ∈ Supp Γ ∧ ν x = ν z := ⟨z, hz, rfl⟩
        change (if h : ∃ x, Λ.lab x ∈ Supp Γ ∧ ν x = ν z then φ (a h.choose) else 0) = φ (a z)
        rw [dite_eq_left hex, hν hex.choose_spec.1 hz hex.choose_spec.2]) hpoly
    rw [FreeZ.evalLin_evalLin_var, hc, ← FreeZ.map_evalLin _ hmul] at h1
    have := congrArg φ.symm h1
    simpa using this

/-- Section 1.3, after Lemma 3: modulo the trivial identities, `T_G(A)` is determined by its
elements in the variables with labels in `Supp(A)` (which correspond under an equivalence by
Lemma 3). -/
theorem TG_eq_tIdeal_supp (hP : IsZinbielSuperalgebra P) (Γ : Grading P G) :
    Λ.TG Γ = Λ.tIdeal (Λ.trivialIds Γ ∪ (Λ.TG Γ ⊓ Λ.polyIn K (Supp Γ) : Submodule K _)) := by
  classical
  set U := Λ.tIdeal (Λ.trivialIds Γ ∪ (Λ.TG Γ ⊓ Λ.polyIn K (Supp Γ) : Submodule K _)) with hUdef
  have hU := Λ.isTIdeal_tIdeal (Λ.trivialIds Γ ∪ (Λ.TG Γ ⊓ Λ.polyIn K (Supp Γ) : Submodule K _))
  have hUT : U ≤ Λ.TG Γ := Λ.tIdeal_le (Λ.isTIdeal_TG hP Γ)
    (Set.union_subset (Λ.trivialIds_subset_TG Γ) fun f hf => hf.1)
  refine le_antisymm (fun f hf => ?_) hUT
  let p : Λ.Var × List Λ.Var → Prop := fun w => ∀ z ∈ w.1 :: w.2, Λ.lab z ∈ Supp Γ
  set f₁ := FreeZ.diag K _ p f with hf₁
  set f₂ := FreeZ.diag K _ (fun w => ¬ p w) f with hf₂
  have hsum : f = f₁ + f₂ := FreeZ.ext_coord fun w => by
    rw [map_add, FreeZ.coord_diag, FreeZ.coord_diag]
    by_cases h : p w <;> simp [h]
  have h₂ : f₂ ∈ U := by
    have : f₂ ∈ FreeZ.wordSpan K _ fun l => ¬ ∀ z ∈ l, Λ.lab z ∈ Supp Γ :=
      FreeZ.mem_wordSpan_of_coord fun w hw => by
        rw [FreeZ.coord_diag] at hw
        intro h
        exact hw (ite_eq_right (not_not.2 h))
    refine FreeZ.wordSpan_le (fun w hw => ?_) this
    simp only [not_forall] at hw
    obtain ⟨z, hz, hzS⟩ := hw
    exact FreeZ.basis_mem_of_letter U hU.mul_left hU.mul_right
      (Λ.subset_tIdeal _ (Or.inl ⟨z, hzS, rfl⟩)) hz
  have h₁ : f₁ ∈ U := by
    refine Λ.subset_tIdeal _ (Or.inr ⟨?_, ?_⟩)
    · have e : f₁ = f - f₂ := by rw [eq_sub_iff_add_eq, ← hsum]
      rw [e]
      exact sub_mem hf (hUT h₂)
    · exact FreeZ.mem_wordSpan_of_coord fun w hw => by
        rw [FreeZ.coord_diag] at hw
        by_contra h
        exact hw (ite_eq_right h)
  rw [hsum]
  exact add_mem h₁ h₂

/-! ### Definition 4: independent trivial identities -/

/-- If no element of `S` has a linear term in a variable with the label `l`, then the variable
`x^{(l)}` does not lie in `⟨S⟩^T`. -/
theorem var_notMem_tIdeal (hΛ : Function.Injective fun l => (Λ.deg l, Λ.par l)) {l : Λ.L}
    {S : Set (Λ.F K)} (hS : ∀ f ∈ S, ∀ y : Λ.Var, y.1 = l → FreeZ.coord K _ (y, []) f = 0) :
    FreeZ.var K _ ((l, 0) : Λ.Var) ∉ Λ.tIdeal S := by
  intro hmem
  let V : Submodule K (Λ.F K) :=
    { carrier := {g | ∀ y : Λ.Var, y.1 = l → FreeZ.coord K _ (y, []) g = 0}
      add_mem' := fun ha hb y hy => by
        rw [map_add, ha y hy, hb y hy, add_zero]
      zero_mem' := fun y _ => map_zero _
      smul_mem' := fun c g hg y hy => by
        rw [map_smul, hg y hy, smul_zero] }
  have hV : Λ.IsTIdeal V := by
    refine ⟨fun f g _ y _ => FreeZ.coord_eq_zero_of_long (FreeZ.mul_mem_long f g) y,
      fun f g _ y _ => FreeZ.coord_eq_zero_of_long (FreeZ.mul_mem_long f g) y,
      fun φ hφ g hg y hy => ?_⟩
    set g₁ := FreeZ.diag K _ (fun w : Λ.Var × List Λ.Var => w.2 = []) g
    set g₂ := FreeZ.diag K _ (fun w : Λ.Var × List Λ.Var => w.2 ≠ []) g
    have hsum : g = g₁ + g₂ := FreeZ.ext_coord fun w => by
      rw [map_add, FreeZ.coord_diag, FreeZ.coord_diag]
      by_cases h : w.2 = [] <;> simp [h]
    have hlong : ∀ h ∈ FreeZ.wordSpan K (fun x : Λ.Var => Λ.par x.1) (fun L => L.tail ≠ []),
        φ h ∈ FreeZ.wordSpan K (fun x : Λ.Var => Λ.par x.1) (fun L => 2 ≤ L.length) := by
      intro h hh
      induction hh using Submodule.span_induction with
      | zero => rw [map_zero]; exact zero_mem _
      | add a b _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
      | smul c a _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
      | mem a ha =>
        obtain ⟨⟨x, L⟩, hw, rfl⟩ := ha
        cases L with
        | nil => exact absurd rfl hw
        | cons c L =>
          rw [FreeZ.basis_eq_rnorm, List.map_cons, rnorm_cons, ← FreeZ.basis_eq_rnorm, map_mul]
          exact FreeZ.mul_mem_long _ _
    have h₂ : FreeZ.coord K _ (y, []) (φ g₂) = 0 := by
      refine FreeZ.coord_eq_zero_of_long (hlong _ (FreeZ.mem_wordSpan_of_coord fun w hw => ?_)) y
      rw [FreeZ.coord_diag] at hw
      intro h
      exact hw (ite_eq_right (not_not.2 h))
    have h₁ : FreeZ.coord K _ (y, []) (φ g₁) = 0 := by
      rw [FreeZ.eq_sum g₁, map_sum, map_sum]
      refine Finset.sum_eq_zero fun w hw => ?_
      have hw' := FreeZ.mem_wsupp.1 hw
      rw [FreeZ.coord_diag] at hw'
      by_cases h2 : w.2 = []
      · rw [ite_eq_left h2] at hw'
        obtain ⟨x, L⟩ := w
        simp only at h2
        subst h2
        have hx : x.1 ≠ l := fun e => hw' (hg x e)
        rw [map_smul, map_smul, smul_eq_mul]
        suffices hc : FreeZ.coord K _ (y, []) (φ (FreeZ.var K _ x)) = 0 by
          change _ * FreeZ.coord K _ (y, []) (φ (FreeZ.var K _ x)) = 0
          rw [hc, mul_zero]
        have hmem := hφ _ _ _ (Λ.var_mem_comp (K := K) x)
        have hm1 : φ (FreeZ.var K _ x) ∈ FreeZ.wordSpan K (fun x : Λ.Var => Λ.par x.1)
            (fun L => (L.map fun z : Λ.Var => Λ.deg z.1).sum = Λ.deg x.1) := hmem.1
        have hm2 : φ (FreeZ.var K _ x) ∈ FreeZ.wordSpan K (fun x : Λ.Var => Λ.par x.1)
            (fun L => parSum (fun z : Λ.Var => Λ.par z.1) L = Λ.par x.1) := hmem.2
        by_contra hc
        have e1 := FreeZ.coord_of_mem_wordSpan hm1 hc
        have e2 := FreeZ.coord_of_mem_wordSpan hm2 hc
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          parSum] at e1 e2
        have e3 : (Λ.deg y.1, Λ.par y.1) = (Λ.deg x.1, Λ.par x.1) := Prod.ext e1 e2
        exact hx (hy ▸ hΛ e3).symm
      · rw [ite_eq_right h2] at hw'
        exact absurd rfl hw'
    rw [hsum, map_add, map_add, h₁, h₂, add_zero]
  have := Λ.tIdeal_le hV (S := S) (fun f hf => hS f hf) hmem (l, 0) rfl
  change FreeZ.coord K _ ((l, 0), []) (FreeZ.basis K _ ((l, 0), [])) = 0 at this
  classical
  rw [FreeZ.coord_basis, ite_eq_left rfl] at this
  exact one_ne_zero this

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- Definition 4: if the support is finite and there are infinitely many labels (for `F^G`: `G` is
infinite), `T_G(A)` contains infinitely many independent trivial identities. -/
theorem trivialIds_independent (hΛ : Function.Injective fun l => (Λ.deg l, Λ.par l))
    [Infinite Λ.L] (Γ : Grading P G) (hfin : (Supp Γ).Finite) :
    ∃ I ⊆ Λ.trivialIds Γ, I.Infinite ∧ ∀ f ∈ I, f ∉ Λ.tIdeal (I \ {f}) := by
  classical
  set I : Set (Λ.F K) :=
    {f | ∃ l : Λ.L, (Λ.deg l, Λ.par l) ∉ Supp Γ ∧ f = FreeZ.var K _ (l, 0)} with hIdef
  refine ⟨I, fun f ⟨l, hl, hf⟩ => ⟨(l, 0), hl, hf⟩, ?_, ?_⟩
  · have hL : {l : Λ.L | (Λ.deg l, Λ.par l) ∉ Supp Γ}.Infinite :=
      (hfin.preimage hΛ.injOn).infinite_compl
    have hinj : Function.Injective fun l : Λ.L =>
        FreeZ.var K (fun x : Λ.Var => Λ.par x.1) (l, 0) := fun a b h => by
      have := (FreeZ.basis K (fun x : Λ.Var => Λ.par x.1)).injective h
      simpa using this
    have hIeq : I = (fun l : Λ.L => FreeZ.var K (fun x : Λ.Var => Λ.par x.1) (l, 0)) ''
        {l : Λ.L | (Λ.deg l, Λ.par l) ∉ Supp Γ} := by
      ext f
      constructor
      · rintro ⟨l, hl, rfl⟩
        exact ⟨l, hl, rfl⟩
      · rintro ⟨l, hl, rfl⟩
        exact ⟨l, hl, rfl⟩
    rw [hIeq]
    exact Set.Infinite.image hinj.injOn hL
  · rintro _ ⟨l, hl, rfl⟩ hmem
    refine Λ.var_notMem_tIdeal hΛ (S := I \ {FreeZ.var K _ ((l, 0) : Λ.Var)}) ?_ hmem
    rintro _ ⟨⟨l', hl', rfl⟩, hne⟩ y hy
    change FreeZ.coord K _ (y, []) (FreeZ.basis K _ ((l', 0), [])) = 0
    rw [FreeZ.coord_basis, ite_eq_right]
    intro e
    have : l' = l := by rw [← hy]; exact congrArg (fun w : Λ.Var × List Λ.Var => w.1.1) e
    exact hne (Set.mem_singleton_iff.2 (by rw [this]))

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- Definition 4: if the support is finite and there are infinitely many labels, `T_G(A)` is not
finitely generated as a `T_G`-ideal. -/
theorem TG_ne_tIdeal_of_finite (hΛ : Function.Injective fun l => (Λ.deg l, Λ.par l))
    [Infinite Λ.L] (Γ : Grading P G) (hfin : (Supp Γ).Finite) {S : Set (Λ.F K)} (hS : S.Finite) :
    Λ.TG Γ ≠ Λ.tIdeal S := by
  intro h
  have hB : (⋃ f ∈ S, (fun w : Λ.Var × List Λ.Var => w.1.1) ''
      (FreeZ.wsupp f : Set (Λ.Var × List Λ.Var))).Finite :=
    hS.biUnion fun f _ => (Finset.finite_toSet _).image _
  obtain ⟨l, hl⟩ := ((hfin.preimage hΛ.injOn).union hB).infinite_compl.nonempty
  rw [Set.compl_union] at hl
  refine Λ.var_notMem_tIdeal hΛ (l := l) (S := S) (fun f hf y hy => ?_)
    (h ▸ Λ.var_mem_TG Γ (l, 0) hl.1)
  by_contra hc
  exact hl.2 (Set.mem_biUnion hf ⟨(y, []), FreeZ.mem_wsupp.2 hc, hy⟩)

/-! ### Proposition 5 (`prop:specht`) -/

/-- Proof of Proposition 5, first step: if `A^k = 0` and `J ⊇ T_G(A)` is a `T_G`-ideal, then `J` is
generated by the trivial identities and its multilinear elements of degrees `≤ k` in variables with
labels in `Supp(A)`. -/
theorem eq_tIdeal_multilinIn [CharZero K] (_hP : IsZinbielSuperalgebra P) (Γ : Grading P G) {k : ℕ}
    (hk : ZinbielGradings.leftPow K A k = ⊥) {J : Submodule K (Λ.F K)} (hJ : Λ.IsTIdeal J)
    (hTJ : Λ.TG Γ ≤ J) : J = Λ.tIdeal (Λ.trivialIds Γ ∪ Λ.multilinIn J (Supp Γ) 0 k) := by
  set U := Λ.tIdeal (Λ.trivialIds Γ ∪ Λ.multilinIn J (Supp Γ) 0 k) with hUdef
  have hU := Λ.isTIdeal_tIdeal (Λ.trivialIds Γ ∪ Λ.multilinIn J (Supp Γ) 0 k)
  refine le_antisymm ?_ (Λ.tIdeal_le hJ (Set.union_subset
    ((Λ.trivialIds_subset_TG Γ).trans hTJ) fun f hf => hf.1))
  rw [IsTIdeal.eq_tIdeal_multilinear Λ hJ]
  refine Λ.tIdeal_le hU fun f ⟨hfJ, m, x, hfx⟩ => ?_
  have hwords : ∀ w : Λ.Var × List Λ.Var,
      ((w.1 :: w.2 : List Λ.Var) : Multiset Λ.Var) = Finset.univ.val.map x →
      ∀ i, x i ∈ w.1 :: w.2 := fun w hw i => by
    rw [← Multiset.mem_coe, hw]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  by_cases hS : ∀ i, Λ.lab (x i) ∈ Supp Γ
  · by_cases hmk : m ≤ k
    · exact Λ.subset_tIdeal _ (Or.inr ⟨hfJ, m, x, Nat.zero_le _, hmk, hS, hfx⟩)
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      have hA : (⊤ : Submodule K A) = ⊥ := hk
      exact hS ⟨0, by omega⟩ (eq_bot_iff.2 (le_top.trans hA.le))
    refine FreeZ.wordSpan_le (fun w hw => ?_) hfx
    have hw : ((w.1 :: w.2 : List Λ.Var) : Multiset Λ.Var) = Finset.univ.val.map x := hw
    have hlen : w.2.length + 1 = m := by
      have := congrArg Multiset.card hw
      simpa using this
    have hnd : (w.1 :: w.2).Nodup := by
      rw [← Multiset.coe_nodup, hw]
      exact Finset.univ.nodup.map x.injective
    have hlab : ∀ z ∈ w.1 :: w.2, Λ.lab z ∈ Supp Γ := fun z hz => by
      rw [← Multiset.mem_coe, hw] at hz
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
      exact hS i
    set j := w.2.length - k
    obtain ⟨b, l₂, hd⟩ : ∃ b l₂, w.2.drop j = b :: l₂ := by
      cases h : w.2.drop j with
      | nil =>
        have := congrArg List.length h
        rw [List.length_drop] at this
        simp at this
        omega
      | cons b l₂ => exact ⟨b, l₂, rfl⟩
    have hl₂ : l₂.length + 1 = k := by
      have := congrArg List.length hd
      rw [List.length_drop] at this
      simp at this
      omega
    have hsub : (b :: l₂).Sublist (w.1 :: w.2) := hd ▸ (List.drop_sublist j w.2).cons w.1
    have ht : FreeZ.basis K _ (b, l₂) ∈ U := by
      refine Λ.subset_tIdeal _ (Or.inr (Λ.basis_mem_multilinIn J (Supp Γ) (hnd.sublist hsub)
        (fun z hz => hlab z (hsub.subset hz)) (hTJ ?_) (Nat.zero_le _) hl₂.le))
      rw [FreeZ.basis_eq_rnorm]
      exact Λ.rnorm_mem_TG Γ hk b l₂ hl₂
    have hL : w.2 = w.2.take j ++ b :: l₂ := by rw [← hd]; exact (List.take_append_drop j w.2).symm
    change FreeZ.basis K _ (w.1, w.2) ∈ U
    rw [FreeZ.basis_eq_rnorm, hL, List.map_append, List.map_cons]
    rw [FreeZ.basis_eq_rnorm] at ht
    exact rnorm_mem_of_tail U hU.mul_left _ _ _ _ ht
  · simp only [not_forall] at hS
    obtain ⟨i, hi⟩ := hS
    have hv : FreeZ.var K _ (x i) ∈ U := Λ.subset_tIdeal _ (Or.inl ⟨x i, hi, rfl⟩)
    refine FreeZ.wordSpan_le (fun w hw => ?_) hfx
    exact FreeZ.basis_mem_of_letter U hU.mul_left hU.mul_right hv (hwords w hw i)

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- A multilinear graded identity of degree one in a variable with label in `Supp` is zero. -/
theorem eq_zero_of_multilin_one (Γ : Grading P G) {x : Fin 1 ↪ Λ.Var} {f : Λ.F K}
    (hfx : f ∈ FreeZ.multilin K _ x) (hfT : f ∈ Λ.TG Γ) (hS : Λ.lab (x 0) ∈ Supp Γ) : f = 0 := by
  classical
  set z := x 0
  have hM : Finset.univ.val.map x = {z} := by
    rw [Fin.univ_val_map]
    rfl
  have hf : f ∈ FreeZ.multi K _ {z} := hM ▸ hfx
  have he := FreeZ.eq_smul_basis hf (w₀ := (z, [])) fun w hw => by
    have hw : ((w.1 :: w.2 : List Λ.Var) : Multiset Λ.Var) = {z} := hw
    rw [Multiset.coe_eq_singleton] at hw
    simp only [List.cons.injEq] at hw
    exact Prod.ext hw.1 hw.2
  obtain ⟨a₀, ha₀, ha₀0⟩ := (Submodule.ne_bot_iff _).1 hS
  have hadm : Λ.Admissible Γ fun y => if y = z then a₀ else 0 := fun y => by
    change (if y = z then a₀ else 0) ∈ _
    by_cases h : y = z
    · rw [ite_eq_left h, h]
      exact ha₀
    · rw [ite_eq_right h]
      exact zero_mem _
  have h0 := hfT _ hadm
  rw [he, map_smul, FreeZ.evalLin_basis, List.map_nil, rnorm_nil, ite_eq_left rfl,
    smul_eq_zero] at h0
  rcases h0 with h0 | h0
  · rw [he, h0, zero_smul]
  · exact absurd h0 ha₀0

/-- Lemma 2 (`lem:nilp`), first claim: if `A^k = 0`, then `T_G(A)` is generated by the trivial
identities and the multilinear graded identities of degrees `2, …, k` in variables with labels in
`Supp`. -/
theorem TG_eq_tIdeal_nilp [CharZero K] (hP : IsZinbielSuperalgebra P) (Γ : Grading P G) {k : ℕ}
    (hk : ZinbielGradings.leftPow K A k = ⊥) :
    Λ.TG Γ = Λ.tIdeal (Λ.trivialIds Γ ∪ Λ.multilinIn (Λ.TG Γ) (Supp Γ) 2 k) := by
  have h1 := Λ.eq_tIdeal_multilinIn hP Γ hk (Λ.isTIdeal_TG hP Γ) le_rfl
  refine le_antisymm (h1.le.trans (Λ.tIdeal_le (Λ.isTIdeal_tIdeal _) ?_))
    (Λ.tIdeal_le (Λ.isTIdeal_TG hP Γ) (Set.union_subset (Λ.trivialIds_subset_TG Γ)
      fun f hf => hf.1))
  refine Set.union_subset (fun f hf => Λ.subset_tIdeal _ (Or.inl hf)) ?_
  rintro f ⟨hfT, m, x, -, hmk, hS, hfx⟩
  match m, x, hmk, hS, hfx with
  | 0, x, _, _, hfx =>
    rw [FreeZ.multilin_zero, Submodule.mem_bot] at hfx
    rw [hfx]
    exact zero_mem _
  | 1, x, _, hS, hfx =>
    rw [Λ.eq_zero_of_multilin_one Γ hfx hfT (hS 0)]
    exact zero_mem _
  | m + 2, x, hmk, hS, hfx =>
    exact Λ.subset_tIdeal _ (Or.inr ⟨hfT, m + 2, x, by omega, hmk, hS, hfx⟩)

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- Proof of Proposition 5, second step: up to renaming the variables there are only finitely many
multilinear components of degrees `≤ k` in variables with labels in `Supp(A)`: the components of
the canonical variables `canonEmb l`. -/
theorem finite_canon (hΛ : Function.Injective fun l => (Λ.deg l, Λ.par l)) (Γ : Grading P G)
    (hfin : (Supp Γ).Finite) (k : ℕ) :
    {p : Σ m : Fin (k + 1), (Fin m → Λ.L) |
      ∀ i, (Λ.deg (p.2 i), Λ.par (p.2 i)) ∈ Supp Γ}.Finite := by
  have hLS : {l : Λ.L | (Λ.deg l, Λ.par l) ∈ Supp Γ}.Finite := hfin.preimage hΛ.injOn
  have := hLS.to_subtype
  let F : (Σ m : Fin (k + 1), (Fin m → {l : Λ.L | (Λ.deg l, Λ.par l) ∈ Supp Γ})) →
      Σ m : Fin (k + 1), (Fin m → Λ.L) := fun q => ⟨q.1, fun i => (q.2 i).1⟩
  exact (Set.finite_range F).subset fun p hp => ⟨⟨p.1, fun i => ⟨p.2 i, hp i⟩⟩, rfl⟩

/-- Proof of Proposition 5, second step: every multilinear component is obtained from the
component of the canonical variables with the same labels by a renaming of the variables which
preserves the labels. -/
theorem multilin_eq_map_canon {m : ℕ} (x : Fin m ↪ Λ.Var) :
    ∃ g : Λ.Var → Λ.Var, (∀ z, (g z).1 = z.1) ∧
      (FreeZ.multilin K _ (Λ.canonEmb fun i => (x i).1)).map (Λ.rename Λ g) =
        FreeZ.multilin K _ x := by
  obtain ⟨g, g', hg, -, h3, h4⟩ := Λ.canon_rename (K := K) x
  refine ⟨g, hg, le_antisymm ?_ fun f hf => ⟨_, (h3 f hf).1, (h3 f hf).2⟩⟩
  rintro _ ⟨f, hf, rfl⟩
  exact h4 f hf

omit [AddCommGroup G] in
/-- Proof of Proposition 5, second step: each multilinear component is finite-dimensional. -/
theorem finiteDimensional_multilin {m : ℕ} (x : Fin m ↪ Λ.Var) :
    FiniteDimensional K (FreeZ.multilin K (fun x : Λ.Var => Λ.par x.1) x) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [FreeZ.multilin_zero]
    infer_instance
  · obtain ⟨b, -⟩ := FreeZ.exists_multilin_basis (K := K) (par := fun x : Λ.Var => Λ.par x.1) hm x
    exact Module.Finite.of_basis b

/-- Proof of Proposition 5, third step: spanning sets (e.g. bases) of the intersections of `J` with
the canonical components, together with the trivial identities, generate `J`. -/
theorem eq_tIdeal_canon [CharZero K] (hP : IsZinbielSuperalgebra P) (Γ : Grading P G) {k : ℕ}
    (hk : ZinbielGradings.leftPow K A k = ⊥) {J : Submodule K (Λ.F K)} (hJ : Λ.IsTIdeal J)
    (hTJ : Λ.TG Γ ≤ J) (b : (Σ m : Fin (k + 1), (Fin m → Λ.L)) → Set (Λ.F K))
    (hb : ∀ p, (∀ i, (Λ.deg (p.2 i), Λ.par (p.2 i)) ∈ Supp Γ) →
      Submodule.span K (b p) = J ⊓ FreeZ.multilin K _ (Λ.canonEmb p.2)) :
    J = Λ.tIdeal (Λ.trivialIds Γ ∪
      ⋃ p ∈ {p : Σ m : Fin (k + 1), (Fin m → Λ.L) |
        ∀ i, (Λ.deg (p.2 i), Λ.par (p.2 i)) ∈ Supp Γ}, b p) := by
  set I := {p : Σ m : Fin (k + 1), (Fin m → Λ.L) |
    ∀ i, (Λ.deg (p.2 i), Λ.par (p.2 i)) ∈ Supp Γ} with hI
  set U := Λ.tIdeal (Λ.trivialIds Γ ∪ ⋃ p ∈ I, b p) with hUdef
  have hU := Λ.isTIdeal_tIdeal (Λ.trivialIds Γ ∪ ⋃ p ∈ I, b p)
  refine le_antisymm ?_ (Λ.tIdeal_le hJ (Set.union_subset ((Λ.trivialIds_subset_TG Γ).trans hTJ)
    (Set.iUnion₂_subset fun p hp y hy => ?_)))
  · rw [Λ.eq_tIdeal_multilinIn hP Γ hk hJ hTJ]
    refine Λ.tIdeal_le hU (Set.union_subset (fun f hf => Λ.subset_tIdeal _ (Or.inl hf)) ?_)
    rintro f ⟨hfJ, m, x, -, hmk, hS, hfx⟩
    obtain ⟨g, g', hg, hg', h3, -⟩ := Λ.canon_rename (K := K) x
    obtain ⟨φ, hφ, hφe⟩ := Λ.exists_endo_rename (K := K) g hg
    obtain ⟨φ', hφ', hφe'⟩ := Λ.exists_endo_rename (K := K) g' hg'
    let p₀ : Σ m : Fin (k + 1), (Fin m → Λ.L) := ⟨⟨m, by omega⟩, fun i => (x i).1⟩
    have hp : p₀ ∈ I := fun i => hS i
    have hf' : Λ.rename Λ g' f ∈ J ⊓ FreeZ.multilin K _ (Λ.canonEmb fun i => (x i).1) :=
      ⟨by rw [← hφe']; exact hJ.stable φ' hφ' f hfJ, (h3 f hfx).1⟩
    have hf'' : Λ.rename Λ g' f ∈ Submodule.span K (b p₀) := by
      rw [hb p₀ hp]
      exact hf'
    have hmem : Λ.rename Λ g' f ∈ U := Submodule.span_le.2 (fun z hz =>
      Λ.subset_tIdeal _ (Or.inr (Set.mem_iUnion₂.2 ⟨_, hp, hz⟩))) hf''
    rw [← (h3 f hfx).2, ← hφe]
    exact hU.stable φ hφ _ hmem
  · have := hb p hp ▸ Submodule.subset_span hy
    exact this.1

/-- Proposition 5 (`prop:specht`), with the Specht property modulo the trivial identities. -/
theorem spechtMod_TG [CharZero K] (hP : IsZinbielSuperalgebra P) (Γ : Grading P G)
    (hΛ : Function.Injective fun l => (Λ.deg l, Λ.par l))
    (hnil : ∃ k, ZinbielGradings.leftPow K A k = ⊥) (hfin : (Supp Γ).Finite) :
    Λ.SpechtMod (Λ.TG Γ) (Λ.trivialIds Γ) := by
  obtain ⟨k, hk⟩ := hnil
  intro J hJ hTJ
  have hfg : ∀ p : Σ m : Fin (k + 1), (Fin m → Λ.L), ∃ S : Set (Λ.F K), S.Finite ∧
      Submodule.span K S = J ⊓ FreeZ.multilin K _ (Λ.canonEmb p.2) := fun p => by
    have := Λ.finiteDimensional_multilin (K := K) (Λ.canonEmb p.2)
    have : FiniteDimensional K ↥(J ⊓ FreeZ.multilin K _ (Λ.canonEmb p.2)) :=
      Submodule.finiteDimensional_of_le inf_le_right
    exact Submodule.fg_def.1 ((Submodule.fg_iff_finiteDimensional _).2 inferInstance)
  choose b hbfin hb using hfg
  exact ⟨_, (Λ.finite_canon hΛ Γ hfin k).biUnion fun p _ => hbfin p,
    Λ.eq_tIdeal_canon hP Γ hk hJ hTJ b fun p _ => hb p⟩

/-- Proposition 5 (`prop:specht`) for finitely many labels. -/
theorem specht_TG [CharZero K] [Finite Λ.L] (hP : IsZinbielSuperalgebra P) (Γ : Grading P G)
    (hΛ : Function.Injective fun l => (Λ.deg l, Λ.par l))
    (hnil : ∃ k, ZinbielGradings.leftPow K A k = ⊥) (hfin : (Supp Γ).Finite) :
    Λ.Specht (Λ.TG Γ) := by
  classical
  intro J hJ hTJ
  obtain ⟨S, hS, hJS⟩ := Λ.spechtMod_TG hP Γ hΛ hnil hfin J hJ hTJ
  set T₀ : Set (Λ.F K) :=
    {f | ∃ l : Λ.L, (Λ.deg l, Λ.par l) ∉ Supp Γ ∧ f = FreeZ.var K _ (l, 0)} with hT₀def
  have hT₀ : T₀.Finite :=
    (Set.finite_range fun l : Λ.L => FreeZ.var K (fun x : Λ.Var => Λ.par x.1) (l, 0)).subset
      fun f ⟨l, _, hf⟩ => ⟨l, hf.symm⟩
  refine ⟨T₀ ∪ S, hT₀.union hS, hJS.trans (le_antisymm ?_ ?_)⟩
  · refine Λ.tIdeal_le (Λ.isTIdeal_tIdeal _)
      (Set.union_subset ?_ fun f hf => Λ.subset_tIdeal _ (Or.inr hf))
    rintro _ ⟨⟨l, i⟩, hx, rfl⟩
    let g : Λ.Var → Λ.Var := fun z => if z = (l, 0) then (l, i) else z
    obtain ⟨φ, hφ, hφe⟩ := Λ.exists_endo_rename (K := K) g fun z => by
      by_cases h : z = (l, 0)
      · simp [g, h]
      · simp [g, h]
    have h0 : FreeZ.var K _ ((l, 0) : Λ.Var) ∈ Λ.tIdeal (T₀ ∪ S) :=
      Λ.subset_tIdeal _ (Or.inl ⟨l, hx, rfl⟩)
    have := (Λ.isTIdeal_tIdeal _).stable φ hφ _ h0
    rw [hφe] at this
    change Λ.rename Λ g (FreeZ.basis K _ ((l, 0), [])) ∈ _ at this
    have e : g (l, 0) = (l, i) := by simp [g]
    rw [Λ.rename_basis, e, List.map_nil] at this
    exact this
  · exact Λ.tIdeal_le (Λ.isTIdeal_tIdeal _) (Set.union_subset
      (fun f ⟨l, hl, hf⟩ => Λ.subset_tIdeal _ (Or.inl ⟨(l, 0), hl, hf⟩))
      fun f hf => Λ.subset_tIdeal _ (Or.inr hf))

end Algebra

end Labels

section Prop5

variable {K A : Type*} [Field K] [CharZero K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] {P : ZMod 2 → Submodule K A}
  {G : Type*} [AddCommGroup G]

/-- Proposition 5 (`prop:specht`): a nilpotent `G`-graded Zinbiel superalgebra with finite support
has the Specht property (free superalgebra `F^G` on the variables `X_{g,p}`). -/
theorem hasSpechtProperty_of_nilpotent (hP : IsZinbielSuperalgebra P) (Γ : Grading P G)
    (hnil : ∃ k, ZinbielGradings.leftPow K A k = ⊥) (hfin : (Supp Γ).Finite) :
    (superLabels G).HasSpechtProperty Γ := by
  have hΛ : Function.Injective fun l : (superLabels G).L =>
      ((superLabels G).deg l, (superLabels G).par l) := fun a b h => h
  unfold Labels.HasSpechtProperty
  split_ifs with h
  · exact (superLabels G).spechtMod_TG hP Γ hΛ hnil hfin
  · have : Finite G := by
      by_contra hG
      exact h ⟨hfin, not_finite_iff_infinite.1 hG⟩
    have : Finite (superLabels G).L := (inferInstance : Finite (G × ZMod 2))
    exact (superLabels G).specht_TG hP Γ hΛ hnil hfin

/-- Proposition 5 (`prop:specht`) for algebras, with even variables `X_g` only. -/
theorem hasSpechtProperty_of_nilpotent_even (hP : IsZinbielSuperalgebra P) (Γ : Grading P G)
    (hnil : ∃ k, ZinbielGradings.leftPow K A k = ⊥) (hfin : (Supp Γ).Finite) :
    (evenLabels G).HasSpechtProperty Γ := by
  have hΛ : Function.Injective fun l : (evenLabels G).L =>
      ((evenLabels G).deg l, (evenLabels G).par l) := fun a b h => congrArg Prod.fst h
  unfold Labels.HasSpechtProperty
  split_ifs with h
  · exact (evenLabels G).spechtMod_TG hP Γ hΛ hnil hfin
  · have : Finite G := by
      by_contra hG
      exact h ⟨hfin, not_finite_iff_infinite.1 hG⟩
    have : Finite (evenLabels G).L := (inferInstance : Finite G)
    exact (evenLabels G).specht_TG hP Γ hΛ hnil hfin

omit [CharZero K] [IsScalarTower K A A] [SMulCommClass K A A] in
/-- Definition 4 for `F^G`: if the support is finite and `G` is infinite, `T_G(A)` contains
infinitely many independent trivial identities. -/
theorem trivialIds_independent_superLabels [Infinite G] (Γ : Grading P G) (hfin : (Supp Γ).Finite) :
    ∃ I ⊆ (superLabels G).trivialIds (K := K) Γ, I.Infinite ∧
      ∀ f ∈ I, f ∉ (superLabels G).tIdeal (I \ {f}) := by
  have hΛ : Function.Injective fun l : (superLabels G).L =>
      ((superLabels G).deg l, (superLabels G).par l) := fun a b h => h
  have : Infinite (superLabels G).L := (inferInstance : Infinite (G × ZMod 2))
  exact (superLabels G).trivialIds_independent hΛ Γ hfin

omit [CharZero K] in
/-- A finite-dimensional graded superalgebra has finite support. -/
theorem Supp_finite [FiniteDimensional K A] (Γ : Grading P G) : (Supp Γ).Finite := by
  have := Γ.isGrading.indep.fintypeNeBotOfFiniteDimensional
  have h1 : {g | Γ.comp g ≠ ⊥}.Finite :=
    Set.finite_coe_iff.1 (Finite.of_fintype {g // Γ.comp g ≠ ⊥})
  exact (h1.prod (Set.finite_univ (α := ZMod 2))).subset fun s hs =>
    ⟨(comp_ne_bot_iff Γ s.1).2 ⟨s.2, hs⟩, trivial⟩

end Prop5

/-- Proposition 5 (`prop:specht`): every grading of a finite-dimensional null-filiform Zinbiel
(super)algebra has the Specht property. -/
theorem hasSpechtProperty_of_isNullFiliform {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] {P : ZMod 2 → Submodule ℂ A}
    (hP : IsZinbielSuperalgebra P) {n : ℕ} (hA : ZinbielGradings.IsNullFiliform ℂ A n)
    {G : Type*} [AddCommGroup G] (Γ : Grading P G) :
    (superLabels G).HasSpechtProperty Γ ∧ (evenLabels G).HasSpechtProperty Γ := by
  have := hA.finite
  have hnil : ∃ k, ZinbielGradings.leftPow ℂ A k = ⊥ := ⟨n + 1, by
    have := hA.finrank_leftPow (n + 1) (by omega) le_rfl
    rw [Nat.sub_self] at this
    exact Submodule.finrank_eq_zero.1 this⟩
  exact ⟨hasSpechtProperty_of_nilpotent hP Γ hnil (Supp_finite Γ),
    hasSpechtProperty_of_nilpotent_even hP Γ hnil (Supp_finite Γ)⟩

/-- Proposition 5 (`prop:specht`): every grading of `NF_n`, `1 ≤ n < ∞`, has the Specht property. -/
theorem NF.hasSpechtProperty {n : ℕ} {G : Type*} [AddCommGroup G]
    (Γ : Grading (NF.parity ℂ n) G) :
    (superLabels G).HasSpechtProperty Γ ∧ (evenLabels G).HasSpechtProperty Γ := by
  have : FiniteDimensional ℂ (NF ℂ n) := Chain.finite_chain (K := ℂ) (c := ZinbielGradings.cNF) n
  have hP := NF.isZinbielSuperalgebra (K := ℂ) (n := (n : ℕ∞))
  have hnil : ∃ k, ZinbielGradings.leftPow ℂ (NF ℂ n) k = ⊥ := ⟨n + 1, NF.leftPow_succ_eq_bot ℂ n⟩
  exact ⟨hasSpechtProperty_of_nilpotent hP Γ hnil (Supp_finite Γ),
    hasSpechtProperty_of_nilpotent_even hP Γ hnil (Supp_finite Γ)⟩

/-- Proposition 5 (`prop:specht`): every grading of `NF^s_n`, `1 ≤ n < ∞`, has the Specht
property. -/
theorem NFs.hasSpechtProperty {n : ℕ} {G : Type*} [AddCommGroup G]
    (Γ : Grading (NFs.parity ℂ n) G) : (superLabels G).HasSpechtProperty Γ := by
  have : FiniteDimensional ℂ (NFs ℂ n) := Chain.finite_chain (K := ℂ) (c := ZinbielGradings.cNFs) n
  have hP := NFs.isZinbielSuperalgebra (K := ℂ) (n := (n : ℕ∞))
  have hnil : ∃ k, ZinbielGradings.leftPow ℂ (NFs ℂ n) k = ⊥ :=
    ⟨n + 1, NFs.leftPow_succ_eq_bot ℂ n⟩
  exact hasSpechtProperty_of_nilpotent hP Γ hnil (Supp_finite Γ)

end ZinbielGradedIdentities
