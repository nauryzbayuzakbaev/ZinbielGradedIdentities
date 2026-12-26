/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.NullFiliform

/-!
# Gradings by abelian groups (Section 1.2)

A `G`-grading of a superalgebra `(A, P)` is `ZinbielGradings.Grading P G` from the formalization of
[ukt]. This file contains the support `Supp ⊆ G × ℤ₂`, the equivalence of gradings of two
superalgebras, the gradings `Γ(d)` of `NF_n` and `Γ^s(d)` of `NF^s_n`, `1 ≤ n ≤ ∞`, and the
classification of the gradings of `NF_n` and `NF^s_n` for a finite `n`.
-/

open Module
open ZinbielGradings (IsGrading IsGradedSubspace IsZinbiel IsSuperalgebra trivialParity cNF cNFs
  Grading SuperIsomorphic superAut)

set_option linter.style.numericProjections false
set_option linter.unusedSectionVars false

namespace ZinbielGradedIdentities

section General

variable {K A B C : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
  [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
  [NonUnitalNonAssocRing C] [Module K C] [IsScalarTower K C C] [SMulCommClass K C C]
  {P : ZMod 2 → Submodule K A} {Q : ZMod 2 → Submodule K B} {R : ZMod 2 → Submodule K C}
  {G H L : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup L]

/-- Section 1.2: the support `Supp = {(g, p) | Z_g ∩ Z_p ≠ 0} ⊆ G × ℤ₂`. -/
def Supp (Γ : Grading P G) : Set (G × ZMod 2) := {s | Γ.comp s.1 ⊓ P s.2 ≠ ⊥}

/-- `Z_g ≠ 0` iff `(g, p)` is in the support for some parity `p`. -/
theorem comp_ne_bot_iff (Γ : Grading P G) (g : G) : Γ.comp g ≠ ⊥ ↔ ∃ p, (g, p) ∈ Supp Γ := by
  constructor
  · intro h
    by_contra! hcon
    refine h (eq_bot_iff.2 ((Γ.parity g).trans (iSup_le fun p => ?_)))
    exact (not_not.1 (hcon p)).le
  · rintro ⟨p, hp⟩ h
    exact hp (by simp [h])

/-- Section 1.2: for algebras `Z_1 = 0`, and the support is (identified with) the subset
`{g | Z_g ≠ 0}` of `G`. -/
theorem mem_Supp_trivialParity (Γ : Grading (trivialParity K A) G) (g : G) (p : ZMod 2) :
    (g, p) ∈ Supp Γ ↔ p = 0 ∧ Γ.comp g ≠ ⊥ := by
  change Γ.comp g ⊓ trivialParity K A p ≠ ⊥ ↔ _
  by_cases h : p = 0 <;> simp [trivialParity, h]

/-- Section 1.2: equivalence of gradings: an isomorphism `φ` of superalgebras which induces a
bijection of the sets of homogeneous components. The groups may be different. See
`equivalent_iff_maps_components` for the formulation with "every component onto some component". -/
def Equivalent (Γ : Grading P G) (Γ' : Grading Q H) : Prop :=
  ∃ φ : A ≃ₐ[K] B, (∀ i x, φ x ∈ Q i ↔ x ∈ P i) ∧
    ∃ σ : {g // Γ.comp g ≠ ⊥} ≃ {h // Γ'.comp h ≠ ⊥},
      ∀ g, (Γ.comp g.1).map (φ : A →ₗ[K] B) = Γ'.comp (σ g).1

theorem map_ne_bot (φ : A ≃ₐ[K] B) {W : Submodule K A} (h : W ≠ ⊥) :
    W.map (φ : A →ₗ[K] B) ≠ ⊥ := fun h0 =>
  h ((map_eq_bot_iff (Submodule.orderIsoMapComap φ.toLinearEquiv)).1 h0)

/-- Section 1.2: two gradings are equivalent iff there is an isomorphism of superalgebras mapping
every homogeneous component `Z_g ≠ 0` onto some homogeneous component `Z'_h`. -/
theorem equivalent_iff_maps_components (Γ : Grading P G) (Γ' : Grading Q H) :
    Equivalent Γ Γ' ↔ ∃ φ : A ≃ₐ[K] B, (∀ i x, φ x ∈ Q i ↔ x ∈ P i) ∧
      ∀ g, Γ.comp g ≠ ⊥ → ∃ h, (Γ.comp g).map (φ : A →ₗ[K] B) = Γ'.comp h := by
  constructor
  · rintro ⟨φ, hφ, σ, hσ⟩
    exact ⟨φ, hφ, fun g hg => ⟨_, hσ ⟨g, hg⟩⟩⟩
  · rintro ⟨φ, hφ, h⟩
    choose f hf using h
    have hinj : Function.Injective fun W : Submodule K A => W.map (φ : A →ₗ[K] B) :=
      Submodule.map_injective_of_injective φ.injective
    let σ : {g // Γ.comp g ≠ ⊥} → {h // Γ'.comp h ≠ ⊥} := fun g =>
      ⟨f g.1 g.2, by rw [← hf]; exact map_ne_bot φ g.2⟩
    refine ⟨φ, hφ, Equiv.ofBijective σ ⟨fun g g' hgg => ?_, fun h => ?_⟩, fun g => hf g.1 g.2⟩
    · have e1 : Γ'.comp (f g.1 g.2) = Γ'.comp (f g'.1 g'.2) := by
        rw [show f g.1 g.2 = f g'.1 g'.2 from congrArg Subtype.val hgg]
      rw [← hf, ← hf] at e1
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot g.2
      exact Subtype.ext (Γ.isGrading.degree_unique hv0 hv (hinj e1 ▸ hv))
    · by_contra! hcon
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2
      have hle : ∀ g, Γ.comp g ≤ (LinearMap.ker (Γ'.isGrading.component h.1)).comap
          (φ : A →ₗ[K] B) := by
        intro g x hx
        by_cases hg : Γ.comp g = ⊥
        · rw [hg, Submodule.mem_bot] at hx
          rw [hx]; exact Submodule.zero_mem _
        · have hx' : φ x ∈ Γ'.comp (f g hg) := hf g hg ▸ Submodule.mem_map_of_mem hx
          exact Γ'.isGrading.component_of_mem_ne hx' fun e => hcon ⟨g, hg⟩ (Subtype.ext e)
      have htop := iSup_le hle
      rw [Γ.isGrading.iSup_eq_top] at htop
      have h0 : Γ'.isGrading.component h.1 (φ (φ.symm v)) = 0 := htop Submodule.mem_top
      rw [φ.apply_symm_apply, Γ'.isGrading.component_of_mem hv] at h0
      exact hv0 h0

/-- For two gradings of the same superalgebra this is the equivalence of [ukt]. -/
theorem equivalent_iff_ukt (Γ : Grading P G) (Γ' : Grading P H) :
    Equivalent Γ Γ' ↔ Γ.Equivalent Γ' := Iff.rfl

theorem Equivalent.refl (Γ : Grading P G) : Equivalent Γ Γ :=
  ZinbielGradings.Grading.Equivalent.refl Γ

theorem Equivalent.symm {Γ : Grading P G} {Γ' : Grading Q H} (h : Equivalent Γ Γ') :
    Equivalent Γ' Γ := by
  obtain ⟨φ, hφ, σ, hσ⟩ := h
  refine ⟨φ.symm, fun i x => by rw [← hφ i, φ.apply_symm_apply], σ.symm, fun g => ?_⟩
  have h := hσ (σ.symm g)
  rw [Equiv.apply_symm_apply] at h
  rw [← h]
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    change φ.symm (φ y) ∈ _
    rwa [φ.symm_apply_apply]
  · exact fun hx => ⟨φ x, ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩

theorem Equivalent.trans {Γ : Grading P G} {Γ' : Grading Q H} {Γ'' : Grading R L}
    (h : Equivalent Γ Γ') (h' : Equivalent Γ' Γ'') : Equivalent Γ Γ'' := by
  obtain ⟨φ, hφ, σ, hσ⟩ := h
  obtain ⟨ψ, hψ, τ, hτ⟩ := h'
  refine ⟨φ.trans ψ, fun i x => (hψ i (φ x)).trans (hφ i x), σ.trans τ, fun g => ?_⟩
  rw [Equiv.trans_apply, ← hτ, ← hσ, ← Submodule.map_comp]
  rfl

/-- The grading of `B` obtained from a grading of `A` by an isomorphism of superalgebras. -/
def transport (Γ : Grading P G) (φ : A ≃ₐ[K] B) (hφ : ∀ i x, φ x ∈ Q i ↔ x ∈ P i) :
    Grading Q G where
  comp g := (Γ.comp g).map (φ : A →ₗ[K] B)
  isGrading := by
    let o := Submodule.orderIsoMapComap φ.toLinearEquiv
    refine ⟨Γ.isGrading.indep.map_orderIso o, ?_, ?_⟩
    · change ⨆ g, o (Γ.comp g) = ⊤
      rw [← o.map_iSup, Γ.isGrading.iSup_eq_top, o.map_top]
    · rintro g h _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x * y, Γ.isGrading.mul_mem hx hy, map_mul φ x y⟩
  parity g := by
    let o := Submodule.orderIsoMapComap φ.toLinearEquiv
    have hP : ∀ i, o (P i) = Q i := fun i => by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (hφ i y).2 hy
      · exact fun hx => ⟨φ.symm x, (hφ i _).1 (by rwa [φ.apply_symm_apply]),
          φ.apply_symm_apply x⟩
    have h := o.monotone (Γ.parity g)
    rw [o.map_iSup] at h
    simp only [map_inf, hP] at h
    exact h

theorem equivalent_transport (Γ : Grading P G) (φ : A ≃ₐ[K] B)
    (hφ : ∀ i x, φ x ∈ Q i ↔ x ∈ P i) : Equivalent Γ (transport Γ φ hφ) :=
  (equivalent_iff_maps_components _ _).2 ⟨φ, hφ, fun g _ => ⟨g, rfl⟩⟩

end General

/-! ### The gradings `Γ(d)` and `Γ^s(d)` -/

open Chain (e)

/-- Section 1.2: the grading `Γ(d)` of `NF_n`: `deg e_k = k ∈ ℤ` if `d = 0` and
`deg e_k = k̄ ∈ ℤ_d` if `d ≥ 1` (here `ZMod 0 = ℤ`). -/
noncomputable def NF.Gam (K : Type*) [Field K] (n : ℕ∞) (d : ℕ) :
    Grading (NF.parity K n) (ZMod d) where
  comp := Chain.comp K cNF n d
  isGrading := Chain.isGrading_comp d
  parity _ := ZinbielGradings.isGradedSubspace_trivialParity _

/-- Section 1.2: the grading `Γ^s(d)` of the superalgebra `NF^s_n`: `deg e_k = k ∈ ℤ` if `d = 0`
and `deg e_k = k̄ ∈ ℤ_d` if `d ≥ 1`. -/
noncomputable def NFs.Gam (K : Type*) [Field K] (n : ℕ∞) (d : ℕ) :
    Grading (NFs.parity K n) (ZMod d) where
  comp := Chain.comp K cNFs n d
  isGrading := Chain.isGrading_comp d
  parity g := Submodule.span_le.2 <| by
    rintro _ ⟨k, hk, rfl⟩
    exact Submodule.mem_iSup_of_mem (k : ZMod 2)
      ⟨Submodule.subset_span ⟨k, hk, rfl⟩, Chain.e_mem_superParity k⟩

/-- `deg e_k = k̄` in `Γ(d)`. -/
theorem NF.e_mem_Gam (K : Type*) [Field K] (n : ℕ∞) (d k : ℕ) :
    e k ∈ (NF.Gam K n d).comp (k : ZMod d) := Chain.e_mem_comp d k

/-- `deg e_k = k̄` in `Γ^s(d)`. -/
theorem NFs.e_mem_Gam (K : Type*) [Field K] (n : ℕ∞) (d k : ℕ) :
    e k ∈ (NFs.Gam K n d).comp (k : ZMod d) := Chain.e_mem_comp d k

theorem Chain.comp_one (K : Type*) [Field K] (c : ℕ → ℕ → ℕ) (n : ℕ∞) (g : ZMod 1) :
    Chain.comp K c n 1 g = ⊤ := by
  rw [eq_top_iff, ← Chain.span_e_eq_top]
  refine Submodule.span_mono ?_
  rintro _ ⟨k, -, rfl⟩
  exact ⟨k, Subsingleton.elim _ _, rfl⟩

/-- Section 1.2: `Γ(1)` is the trivial grading: the whole algebra is one component. -/
theorem NF.Gam_one (K : Type*) [Field K] (n : ℕ∞) (g : ZMod 1) : (NF.Gam K n 1).comp g = ⊤ :=
  Chain.comp_one K cNF n g

/-- Section 1.2: `Γ^s(1)` is the trivial grading: the whole superalgebra is one component. -/
theorem NFs.Gam_one (K : Type*) [Field K] (n : ℕ∞) (g : ZMod 1) : (NFs.Gam K n 1).comp g = ⊤ :=
  Chain.comp_one K cNFs n g

/-! ### Comparison with the tables of [ukt] -/

section Bridge

variable (K : Type*) [Field K] (n : ℕ)

theorem NF.exists_iso_table : ∃ φ : NF K n ≃ₐ[K] (ZinbielGradings.NF K n).Alg,
    (∀ i x, φ x ∈ (ZinbielGradings.NF K n).parity i ↔ x ∈ NF.parity K n i) ∧
      ∀ k, 1 ≤ k → φ (e k) = (ZinbielGradings.NF K n).vec k := by
  refine Chain.exists_iso (c := cNF) (NF.isZinbielSuperalgebra K n).isSuperalgebra
    ZinbielGradings.NF.isSuperalgebra (ZinbielGradings.NF K n).e _
    (fun i => ((ZinbielGradings.NF K n).vec_succ i).symm)
    (fun k hk => (ZinbielGradings.NF K n).vec_eq_zero (Or.inr hk))
    (fun i j hi hj => ZinbielGradings.NF_mul K n hi hj) (fun _ => 0)
    (fun _ _ => by simp [trivialParity]) fun _ _ => ZinbielGradings.NF.mem_parity_zero _

theorem NFs.exists_iso_table : ∃ φ : NFs K n ≃ₐ[K] (ZinbielGradings.NFs K n).Alg,
    (∀ i x, φ x ∈ (ZinbielGradings.NFs K n).parity i ↔ x ∈ NFs.parity K n i) ∧
      ∀ k, 1 ≤ k → φ (e k) = (ZinbielGradings.NFs K n).vec k := by
  refine Chain.exists_iso (c := cNFs) (NFs.isZinbielSuperalgebra K n).isSuperalgebra
    ZinbielGradings.NFs.isSuperalgebra (ZinbielGradings.NFs K n).e _
    (fun i => ((ZinbielGradings.NFs K n).vec_succ i).symm)
    (fun k hk => (ZinbielGradings.NFs K n).vec_eq_zero (Or.inr hk))
    (fun i j hi hj => ZinbielGradings.NFs_mul K n hi hj) (fun k => k)
    (fun k _ => Chain.e_mem_superParity k) fun k hk => ZinbielGradings.NFs.vec_mem_parity hk

/-- `φ` maps the components of `Γ(d)`, `Γ^s(d)` onto the components of the gradings of the
tables. -/
theorem map_comp_eq {c : ℕ → ℕ → ℕ} {T : ZinbielGradings.Table K n} (φ : Chain K c n ≃ₐ[K] T.Alg)
    (hφ : ∀ k, 1 ≤ k → φ (e k) = T.vec k) (d : ℕ) (g : ZMod d) :
    (Chain.comp K c n d g).map (φ : Chain K c n →ₗ[K] T.Alg) =
      Submodule.span K (T.e '' {l : Fin n | (((l : ℕ) + 1 : ℕ) : ZMod d) = g}) := by
  rw [Chain.comp, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    change φ (e k) ∈ Submodule.span K _
    by_cases h : 1 ≤ k ∧ k ≤ n
    · rw [hφ k h.1, T.vec_eq_e h.1 h.2]
      refine Submodule.subset_span ⟨_, ?_, rfl⟩
      simpa only [Set.mem_ofPred_eq, Nat.sub_add_cancel h.1] using hk
    · have h0 : (e k : Chain K c n) = 0 := Chain.e_eq_zero (by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (by exact_mod_cast not_le.1 fun h' => h ⟨h0, h'⟩))
      rw [h0, map_zero]
      exact Submodule.zero_mem _
  · rintro _ ⟨l, hl, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨l + 1, hl, rfl⟩, by
      rw [← T.vec_succ]; exact hφ _ (by omega)⟩

theorem NF.Gam_equivalent_table (d : ℕ) :
    Equivalent (NF.Gam K n d) (ZinbielGradings.NF.grading K n d) := by
  obtain ⟨φ, hφ, hv⟩ := NF.exists_iso_table K n
  exact (equivalent_iff_maps_components _ _).2 ⟨φ, hφ, fun g _ => ⟨g, map_comp_eq K n φ hv d g⟩⟩

theorem NFs.Gam_equivalent_table (d : ℕ) :
    Equivalent (NFs.Gam K n d) (ZinbielGradings.NFs.grading K n d) := by
  obtain ⟨φ, hφ, hv⟩ := NFs.exists_iso_table K n
  exact (equivalent_iff_maps_components _ _).2 ⟨φ, hφ, fun g _ => ⟨g, map_comp_eq K n φ hv d g⟩⟩

end Bridge

/-- Section 1.1: for a finite `n ≥ 1`, `NF^s_n` is the unique null-filiform Zinbiel superalgebra of
dimension `n` with a non-zero odd part, up to isomorphism. -/
theorem NFs.unique {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] {P : ZMod 2 → Submodule K A} {n : ℕ}
    (hP : ZinbielGradings.IsZinbielSuperalgebra P) (hA : ZinbielGradings.IsNullFiliform K A n)
    (hodd : P 1 ≠ ⊥) : SuperIsomorphic (NFs.parity K n) P := by
  obtain ⟨φ, hφ, -⟩ := NFs.exists_iso_table K n
  obtain ⟨ψ, hψ⟩ := ZinbielGradings.NFs.unique hP hA hodd
  exact ⟨φ.trans ψ, fun i x => (hψ i (φ x)).trans (hφ i x)⟩

/-! ### The classification -/

section Classification

/-- Section 1.2: for `1 ≤ n < ∞` every grading of `NF_n` by an abelian group is equivalent to
exactly one of the gradings `Γ(d)`, `0 ≤ d ≤ n - 1` (over any field of characteristic zero). -/
theorem NF.gradings_classification {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    {G : Type*} [AddCommGroup G] (Γ : Grading (NF.parity K n) G) :
    ∃! d : Fin n, Equivalent Γ (NF.Gam K n d) := by
  obtain ⟨φ, hφ, -⟩ := NF.exists_iso_table K n
  have h1 := equivalent_transport Γ φ hφ
  obtain ⟨d, hd, hu⟩ := ZinbielGradings.NF.gradings_classification hn (transport Γ φ hφ)
  refine ⟨d, (h1.trans hd).trans (NF.Gam_equivalent_table K n d).symm, fun d' hd' => hu d' ?_⟩
  exact (h1.symm.trans hd').trans (NF.Gam_equivalent_table K n d')

/-- Section 1.2: for `1 ≤ n < ∞` every grading of the superalgebra `NF^s_n` by an abelian group is
equivalent to exactly one of the gradings `Γ^s(d)`, `0 ≤ d ≤ n - 1` (over any field). -/
theorem NFs.gradings_classification {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {G : Type*} [AddCommGroup G] (Γ : Grading (NFs.parity K n) G) :
    ∃! d : Fin n, Equivalent Γ (NFs.Gam K n d) := by
  obtain ⟨φ, hφ, -⟩ := NFs.exists_iso_table K n
  have h1 := equivalent_transport Γ φ hφ
  obtain ⟨d, hd, hu⟩ := ZinbielGradings.NFs.gradings_classification hn (transport Γ φ hφ)
  refine ⟨d, (h1.trans hd).trans (NFs.Gam_equivalent_table K n d).symm, fun d' hd' => hu d' ?_⟩
  exact (h1.symm.trans hd').trans (NFs.Gam_equivalent_table K n d')

/-- Section 1.2 over `ℂ`: every grading of `NF_n` is equivalent to exactly one of `Γ(d)`,
`0 ≤ d ≤ n - 1`. -/
theorem NF.gradings_classification_complex {n : ℕ} (hn : 1 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (NF.parity ℂ n) G) : ∃! d : Fin n, Equivalent Γ (NF.Gam ℂ n d) :=
  NF.gradings_classification hn Γ

/-- Section 1.2 over `ℂ`: every grading of the superalgebra `NF^s_n` is equivalent to exactly one of
`Γ^s(d)`, `0 ≤ d ≤ n - 1`. -/
theorem NFs.gradings_classification_complex {n : ℕ} (hn : 1 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (NFs.parity ℂ n) G) : ∃! d : Fin n, Equivalent Γ (NFs.Gam ℂ n d) :=
  NFs.gradings_classification hn Γ

/-- The gradings `Γ(d)`, `0 ≤ d ≤ n - 1`, are pairwise non-equivalent. -/
theorem NF.Gam_equivalent_iff {K : Type*} [Field K] [CharZero K] {n d d' : ℕ} (hd : d < n)
    (hd' : d' < n) : Equivalent (NF.Gam K n d) (NF.Gam K n d') ↔ d = d' := by
  refine ⟨fun h => ?_, fun h => h ▸ Equivalent.refl _⟩
  exact congrArg Fin.val ((NF.gradings_classification (by omega) (NF.Gam K n d)).unique
    (y₁ := ⟨d, hd⟩) (y₂ := ⟨d', hd'⟩) (Equivalent.refl _) h)

/-- The gradings `Γ^s(d)`, `0 ≤ d ≤ n - 1`, are pairwise non-equivalent. -/
theorem NFs.Gam_equivalent_iff {K : Type*} [Field K] {n d d' : ℕ} (hd : d < n) (hd' : d' < n) :
    Equivalent (NFs.Gam K n d) (NFs.Gam K n d') ↔ d = d' := by
  refine ⟨fun h => ?_, fun h => h ▸ Equivalent.refl _⟩
  exact congrArg Fin.val ((NFs.gradings_classification (by omega) (NFs.Gam K n d)).unique
    (y₁ := ⟨d, hd⟩) (y₂ := ⟨d', hd'⟩) (Equivalent.refl _) h)

/-- In particular, for `n ≥ 3` the gradings `Γ^s(1)` and `Γ^s(2)` are not equivalent: the
components `Z_g` of `Γ^s(1)` and of `Γ^s(2)` are different. -/
theorem NFs.Gam_one_not_equivalent_Gam_two {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    ¬ Equivalent (NFs.Gam K n 1) (NFs.Gam K n 2) := by
  rw [NFs.Gam_equivalent_iff (by omega) (by omega)]
  decide

/-- The case `n = 1`: the only grading in the list is `Γ(0)`, and `Γ(1)` is equivalent to it. -/
theorem NF.Gam_one_equivalent_Gam_zero (K : Type*) [Field K] [CharZero K] :
    Equivalent (NF.Gam K (1 : ℕ) 1) (NF.Gam K (1 : ℕ) 0) := by
  obtain ⟨d, hd, -⟩ := NF.gradings_classification le_rfl (NF.Gam K (1 : ℕ) 1)
  have h0 : (d : ℕ) = 0 := by omega
  rwa [h0] at hd

end Classification

end ZinbielGradedIdentities
