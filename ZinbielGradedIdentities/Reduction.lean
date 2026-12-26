/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.GradingsInfinite
import ZinbielGradedIdentities.SuperImages

/-!
# The reduction to the gradings `Γ(d)` and `Γ^s(d)` (Introduction)

* `Labels.exists_renaming`, `Labels.exists_renaming_even`: equivalent gradings have the same graded
  identities in the variables with labels in the support, up to a renaming of the variables;
* `NF.reduction`, `NFs.reduction`: it suffices to consider the gradings `Γ(d)` and `Γ^s(d)`;
* `Im.multilinear_ideal`, `SIm.multilinear_space`: Main results (E) and (F), the images of all
  multilinear polynomials.
-/

open ZinbielGradings (Grading cNF cNFs leftPow)

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

namespace Labels

variable {K A B : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
  [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
  {P : ZMod 2 → Submodule K A} {Q : ZMod 2 → Submodule K B}
  {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Introduction and Lemma 3 (`lem:equiv`): if two gradings are equivalent, then there is a renaming
`ν` of the variables which is a parity preserving bijection between the variables with labels in the
two supports, and `f` is a graded identity of the first algebra iff the renamed polynomial is a
graded identity of the second one. -/
theorem exists_renaming {Γ : Grading P G} {Γ' : Grading Q H} (h : Equivalent Γ Γ') :
    ∃ ν : (superLabels G).Var → (superLabels H).Var,
      Set.BijOn ν {x | (superLabels G).lab x ∈ Supp Γ} {y | (superLabels H).lab y ∈ Supp Γ'} ∧
      (∀ x, (superLabels G).lab x ∈ Supp Γ → (ν x).1.2 = x.1.2) ∧
      ∀ f ∈ (superLabels G).polyIn K (Supp Γ),
        (f ∈ (superLabels G).TG Γ ↔
          (superLabels G).rename (superLabels H) ν f ∈ (superLabels H).TG Γ') := by
  classical
  obtain ⟨φ, -, β, hβ⟩ := exists_supp_equiv h
  let ν : (superLabels G).Var → (superLabels H).Var := fun x =>
    if h : (superLabels G).lab x ∈ Supp Γ then ((β ⟨_, h⟩).1, x.2) else ((0, 0), x.2)
  have hν : ∀ x (hx : (superLabels G).lab x ∈ Supp Γ), ν x = ((β ⟨_, hx⟩).1, x.2) :=
    fun x hx => dite_eq_left hx
  have hinj : Set.InjOn ν {x | (superLabels G).lab x ∈ Supp Γ} := by
    intro x hx y hy hxy
    rw [hν x hx, hν y hy] at hxy
    have h1 := congrArg Subtype.val (β.injective (Subtype.ext (Prod.ext_iff.1 hxy).1))
    exact Prod.ext h1 (Prod.ext_iff.1 hxy).2
  refine ⟨ν, ⟨fun x hx => ?_, hinj, fun y hy => ?_⟩, fun x hx => ?_, fun f hf => ?_⟩
  · change (superLabels H).lab (ν x) ∈ Supp Γ'
    rw [hν x hx]
    exact (β ⟨_, hx⟩).2
  · have h2 := (β.symm ⟨_, hy⟩).2
    let x : (superLabels G).Var := ((β.symm ⟨_, hy⟩).1, y.2)
    refine ⟨x, h2, (hν x h2).trans ?_⟩
    exact Prod.ext (congrArg Subtype.val (β.apply_symm_apply ⟨_, hy⟩)) rfl
  · rw [hν x hx]
    exact (hβ _).1
  · exact (superLabels G).mem_TG_iff_rename (superLabels H) φ β hβ ν hinj
      (fun x hx => by rw [hν x hx]; rfl) hf

/-- Introduction and Lemma 3 (`lem:equiv`) for algebras, where only even variables are used. -/
theorem exists_renaming_even {Γ : Grading P G} {Γ' : Grading Q H} (h : Equivalent Γ Γ') :
    ∃ ν : (evenLabels G).Var → (evenLabels H).Var,
      Set.BijOn ν {x | (evenLabels G).lab x ∈ Supp Γ} {y | (evenLabels H).lab y ∈ Supp Γ'} ∧
      ∀ f ∈ (evenLabels G).polyIn K (Supp Γ),
        (f ∈ (evenLabels G).TG Γ ↔
          (evenLabels G).rename (evenLabels H) ν f ∈ (evenLabels H).TG Γ') := by
  classical
  obtain ⟨φ, -, β, hβ⟩ := exists_supp_equiv h
  let ν : (evenLabels G).Var → (evenLabels H).Var := fun x =>
    if h : (evenLabels G).lab x ∈ Supp Γ then ((β ⟨_, h⟩).1.1, x.2) else ((0 : H), x.2)
  have hν : ∀ x (hx : (evenLabels G).lab x ∈ Supp Γ), ν x = ((β ⟨_, hx⟩).1.1, x.2) :=
    fun x hx => dite_eq_left hx
  have hlab : ∀ x (hx : (evenLabels G).lab x ∈ Supp Γ),
      (evenLabels H).lab (ν x) = (β ⟨_, hx⟩).1 := fun x hx => by
    rw [hν x hx]
    exact Prod.ext rfl (hβ ⟨_, hx⟩).1.symm
  have hinj : Set.InjOn ν {x | (evenLabels G).lab x ∈ Supp Γ} := by
    intro x hx y hy hxy
    have h0 := congrArg (evenLabels H).lab hxy
    rw [hlab x hx, hlab y hy] at h0
    have h1 := congrArg Subtype.val (β.injective (Subtype.ext h0))
    rw [hν x hx, hν y hy] at hxy
    exact Prod.ext (Prod.ext_iff.1 h1).1 (Prod.ext_iff.1 hxy).2
  refine ⟨ν, ⟨fun x hx => ?_, hinj, fun y hy => ?_⟩, fun f hf => ?_⟩
  · change (evenLabels H).lab (ν x) ∈ Supp Γ'
    rw [hlab x hx]
    exact (β ⟨_, hx⟩).2
  · have h3 : β (β.symm ⟨_, hy⟩) = ⟨_, hy⟩ := β.apply_symm_apply _
    have h4 : (β.symm ⟨_, hy⟩).1.2 = 0 := by
      rw [← (hβ (β.symm ⟨_, hy⟩)).1, h3]
      rfl
    let x : (evenLabels G).Var := ((β.symm ⟨_, hy⟩).1.1, y.2)
    have h5 : (evenLabels G).lab x = (β.symm ⟨_, hy⟩).1 := Prod.ext rfl h4.symm
    have h2 : (evenLabels G).lab x ∈ Supp Γ := by
      rw [h5]
      exact (β.symm ⟨_, hy⟩).2
    refine ⟨x, h2, ?_⟩
    rw [hν x h2, show (⟨_, h2⟩ : Supp Γ) = β.symm ⟨_, hy⟩ from Subtype.ext h5, h3]
    rfl
  · exact (evenLabels G).mem_TG_iff_rename (evenLabels H) φ β hβ ν hinj hlab hf

end Labels

/-- Introduction: "it suffices to consider these gradings", for `NF_n`, `1 ≤ n ≤ ∞`: for every
grading `Γ` by an abelian group there is exactly one `d < n` with `Γ` equivalent to `Γ(d)`; modulo
the trivial identities `T_G` is determined by the identities in variables with labels in the
support, and these are obtained from the identities of `Γ(d)` by a renaming of the variables. -/
theorem NF.reduction {n : ℕ∞} (hn : 1 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (NF.parity ℂ n) G) :
    (∃! d : ℕ, (d : ℕ∞) < n ∧ Equivalent Γ (NF.Gam ℂ n d)) ∧
    ∃ d : ℕ, (d : ℕ∞) < n ∧ ∃ ν : (evenLabels G).Var → (evenLabels (ZMod d)).Var,
      Set.BijOn ν {x | (evenLabels G).lab x ∈ Supp Γ}
        {y | (evenLabels (ZMod d)).lab y ∈ Supp (NF.Gam ℂ n d)} ∧
      (∀ f ∈ (evenLabels G).polyIn ℂ (Supp Γ), (f ∈ (evenLabels G).TG Γ ↔
        (evenLabels G).rename (evenLabels (ZMod d)) ν f ∈
          (evenLabels (ZMod d)).TG (NF.Gam ℂ n d))) ∧
      (evenLabels G).TG Γ = (evenLabels G).tIdeal ((evenLabels G).trivialIds Γ ∪
        ((evenLabels G).TG Γ ⊓ (evenLabels G).polyIn ℂ (Supp Γ) : Submodule ℂ _)) := by
  have hu := NF.gradings_classification_all hn Γ
  refine ⟨hu, ?_⟩
  obtain ⟨d, ⟨hd, he⟩, -⟩ := hu
  obtain ⟨ν, h1, h2⟩ := Labels.exists_renaming_even he
  exact ⟨d, hd, ν, h1, h2, (evenLabels G).TG_eq_tIdeal_supp (NF.isZinbielSuperalgebra ℂ n) Γ⟩

/-- Introduction: "it suffices to consider these gradings", for `NF^s_n`, `1 ≤ n ≤ ∞`. -/
theorem NFs.reduction {n : ℕ∞} (hn : 1 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (NFs.parity ℂ n) G) :
    (∃! d : ℕ, (d : ℕ∞) < n ∧ Equivalent Γ (NFs.Gam ℂ n d)) ∧
    ∃ d : ℕ, (d : ℕ∞) < n ∧ ∃ ν : (superLabels G).Var → (superLabels (ZMod d)).Var,
      Set.BijOn ν {x | (superLabels G).lab x ∈ Supp Γ}
        {y | (superLabels (ZMod d)).lab y ∈ Supp (NFs.Gam ℂ n d)} ∧
      (∀ x, (superLabels G).lab x ∈ Supp Γ → (ν x).1.2 = x.1.2) ∧
      (∀ f ∈ (superLabels G).polyIn ℂ (Supp Γ), (f ∈ (superLabels G).TG Γ ↔
        (superLabels G).rename (superLabels (ZMod d)) ν f ∈
          (superLabels (ZMod d)).TG (NFs.Gam ℂ n d))) ∧
      (superLabels G).TG Γ = (superLabels G).tIdeal ((superLabels G).trivialIds Γ ∪
        ((superLabels G).TG Γ ⊓ (superLabels G).polyIn ℂ (Supp Γ) : Submodule ℂ _)) := by
  have hu := NFs.gradings_classification_all hn Γ
  refine ⟨hu, ?_⟩
  obtain ⟨d, ⟨hd, he⟩, -⟩ := hu
  obtain ⟨ν, h1, h2, h3⟩ := Labels.exists_renaming he
  exact ⟨d, hd, ν, h1, h2, h3,
    (superLabels G).TG_eq_tIdeal_supp (NFs.isZinbielSuperalgebra ℂ n) Γ⟩

/-- Introduction, Main results (E): the image of every multilinear polynomial on `NF_n` (also of an
identity, with `N = n + 1`) is an ideal `NF_n^N`. -/
theorem Im.multilinear_ideal (n : ℕ) {m : ℕ} (x : Fin m ↪ (Cyc.Lab 1).Var)
    {f : (Cyc.Lab 1).F ℂ} (hf : f ∈ Cyc.P x) :
    ∃ N : ℕ, 1 ≤ N ∧ N ≤ n + 1 ∧ Im.img n f = leftPow ℂ (NF ℂ n) N ∧
      IsIdeal (leftPow ℂ (NF ℂ n) N) := by
  have hid : ∀ N, 1 ≤ N → IsIdeal (leftPow ℂ (NF ℂ n) N) := fun N hN => by
    rw [Chain.leftPow_eq_tail cNF_one hN]
    exact Chain.isIdeal_tail hN
  by_cases h : f ∈ Cyc.T n 1
  · refine ⟨n + 1, by omega, le_rfl, ?_, hid _ (by omega)⟩
    rw [Im.img_of_mem h, NF.leftPow_succ_eq_bot]
    rfl
  · obtain ⟨-, h2, -, h4, -⟩ := Im.thmB x hf h
    exact ⟨_, h2.1.1, by omega, (Im.thmB_image x hf h).1, hid _ h2.1.1⟩

/-- Introduction, Main results (F): the image of every multilinear superpolynomial on `NF^s_n` (also
of an identity) is a space `⟨e_N, e_{N+2}, e_{N+4}, …⟩`. -/
theorem SIm.multilinear_space (n : ℕ) {m : ℕ} (x : Fin m ↪ (SCyc.Lab 1).Var)
    {f : (SCyc.Lab 1).F ℂ} (hf : f ∈ SDer.P x) :
    ∃ N : ℕ, 1 ≤ N ∧ N ≤ n + 1 ∧ SIm.img n f = SIm.V n N := by
  by_cases h : f ∈ SCyc.T n 1
  · refine ⟨n + 1, by omega, le_rfl, ?_⟩
    have hV : SIm.V n (n + 1) = ⊥ := by
      refine Submodule.span_eq_bot.2 ?_
      rintro _ ⟨j, hj, -⟩
      omega
    rw [hV]
    refine Set.ext fun v => ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      exact (Submodule.mem_bot ℂ).2 ((SDer.mem_T n f).1 h a ha)
    · intro h1
      rw [(Submodule.mem_bot ℂ).1 h1]
      exact (SIm.img_stable n f).1
  · obtain ⟨h1, -, h3, -⟩ := SIm.thmB x hf h
    refine ⟨_, ?_, by omega, (SIm.thmB_image x hf h).1⟩
    obtain ⟨k, hk, -, hs⟩ := h1.1
    rcases SDer.cases_P hf with ⟨-, rfl⟩ | ⟨hm, -⟩
    · exact absurd (Submodule.zero_mem _) h
    · have h5 := Finset.single_le_sum (f := k) (fun i _ => Nat.zero_le _)
        (Finset.mem_univ (⟨0, hm⟩ : Fin m))
      have h6 := (hk ⟨0, hm⟩).1
      omega

end ZinbielGradedIdentities
