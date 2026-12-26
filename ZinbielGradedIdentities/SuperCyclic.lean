/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.NFsZ

/-!
# Section 3.2: cyclic gradings of `NF^s_n`

The grading `Γ^s(d)` of the superalgebra `NF^s_n`, `deg e_k = k̄ ∈ ℤ_d`: the support, the numbers
`κ(r̄, p)`, Proposition 25 (`prop:supercyc`) and the remarks after it.
-/

open Module
open ZinbielGradings (IsGrading IsZinbielSuperalgebra Grading cNFs)

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

namespace SCyc

open Chain (e)
open Sup (Adm coefS xv evenOdd)

/-! ### Definitions -/

/-- The labels `(r̄, p) ∈ ℤ_d × ℤ₂` of the variables. -/
abbrev Lab (d : ℕ) : Labels (ZMod d) := superLabels (ZMod d)

/-- The parity of a variable. -/
abbrev PL (d : ℕ) : (Lab d).Var → ZMod 2 := fun x => (Lab d).par x.1

/-- The label of a variable. -/
def lab {d : ℕ} (z : (Lab d).Var) : ZMod d × ZMod 2 := z.1

/-- `T_{ℤ_d}(NF^s_n)` for the grading `Γ^s(d)`. -/
noncomputable abbrev T (n : ℕ∞) (d : ℕ) : Submodule ℂ ((Lab d).F ℂ) :=
  (Lab d).TG (NFs.Gam ℂ n d)

/-- `k ≥ 1`, `k ≡ r (mod d)` and `k ≡ p (mod 2)`, where `ℓ = (r̄, p)`. -/
def Fits {d : ℕ} (ℓ : ZMod d × ZMod 2) (k : ℕ) : Prop :=
  1 ≤ k ∧ (k : ZMod d) = ℓ.1 ∧ (k : ZMod 2) = ℓ.2

/-- Section 3.2: `κ(r̄, p)`, the smallest `k ≥ 1` with `k ≡ r (mod d)` and `k ≡ p (mod 2)`. -/
noncomputable def kap {d : ℕ} (ℓ : ZMod d × ZMod 2) : ℕ := sInf {k | Fits ℓ k}

/-- The multilinear right-normed monomial `[x_{σ(1)} ⋯ x_{σ(m)}]`. -/
noncomputable def mono {d m : ℕ} (x : Fin m ↪ (Lab d).Var) (σ : Equiv.Perm (Fin m)) :
    (Lab d).F ℂ := rnormList (List.ofFn fun j => FreeZ.var ℂ (PL d) (x (σ j)))

/-- The monomial `[x_{σ(1)} ⋯ x_{σ(m)}]` is admissible. -/
def AdmPerm {d m : ℕ} (x : Fin m ↪ (Lab d).Var) (σ : Equiv.Perm (Fin m)) : Prop :=
  Adm (List.ofFn fun j => PL d (x (σ j)))

/-- The coefficient `c_w(κ)` of Lemma 20 (B): the value of `w = [x_{σ(1)} ⋯ x_{σ(m)}]` at
`x_i ↦ e_{κ(ℓ_i)}` is `c_w(κ) e_{κ(ℓ_1) + ⋯ + κ(ℓ_m)}`. -/
noncomputable def cwk {d m : ℕ} (x : Fin m ↪ (Lab d).Var) (σ : Equiv.Perm (Fin m)) : ℕ :=
  coefS (List.ofFn fun j => kap (lab (x (σ j))))

/-- The renaming `(0̄, p) ↦ (p̄, p)` of the labels of `Γ^s(1)`. -/
def ren (z : (Lab 1).Var) : (Lab 2).Var := (((lab z).2, (lab z).2), z.2)

/-- The substitution `x_i^{(0̄, p)} ↦ x_i^{(p̄, p)}`. -/
noncomputable def renF : (Lab 1).F ℂ →ₗ[ℂ] (Lab 2).F ℂ :=
  FreeZ.evalLin (PL 1) fun z => FreeZ.var ℂ (PL 2) (ren z)

/-- Section 3.2: the polynomials `x^{(odd)} y^{(odd)} - y^{(odd)} x^{(odd)}`. -/
def oddComm (d : ℕ) : Set ((Lab d).F ℂ) :=
  {f | ∃ a b : ZMod d, f = xv ℂ a 1 0 * xv ℂ b 1 1 - xv ℂ b 1 1 * xv ℂ a 1 0}

/-! ### The support of `Γ^s(d)` and the numbers `κ(r̄, p)` -/

/-- Section 3.2: the homogeneous component with the label `(r̄, p)` is spanned by the `e_k`,
`k ≤ n`, with `k ≡ r (mod d)` and `k ≡ p (mod 2)`. -/
theorem comp_inf_parity (n : ℕ∞) {d : ℕ} (ℓ : ZMod d × ZMod 2) :
    (NFs.Gam ℂ n d).comp ℓ.1 ⊓ NFs.parity ℂ n ℓ.2 =
      Submodule.span ℂ {u | ∃ k : ℕ, Fits ℓ k ∧ (k : ℕ∞) ≤ n ∧ u = e k} := by
  change Chain.comp ℂ cNFs n d ℓ.1 ⊓ Chain.comp ℂ cNFs n 2 ℓ.2 = _
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro u ⟨h1, h2⟩
    rw [SetLike.mem_coe, Chain.comp_eq_span_basis, Basis.mem_span_image] at h1 h2
    rw [← (Chain.basis ℂ cNFs n).linearCombination_repr u, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨k, ⟨k.2.1, h1 hk, h2 hk⟩, k.2.2, (Chain.e_eq_basis k).symm⟩
  · rintro _ ⟨k, ⟨-, h1, h2⟩, -, rfl⟩
    exact ⟨Submodule.subset_span ⟨k, h1, rfl⟩, Submodule.subset_span ⟨k, h2, rfl⟩⟩

/-- Section 3.2: the label `(r̄, p)` lies in the support iff there is `k ≤ n` with `k ≡ r (mod d)`
and `k ≡ p (mod 2)`. -/
theorem mem_supp_iff (n : ℕ∞) {d : ℕ} (ℓ : ZMod d × ZMod 2) :
    ℓ ∈ Supp (NFs.Gam ℂ n d) ↔ ∃ k : ℕ, Fits ℓ k ∧ (k : ℕ∞) ≤ n := by
  change (NFs.Gam ℂ n d).comp ℓ.1 ⊓ NFs.parity ℂ n ℓ.2 ≠ ⊥ ↔ _
  rw [comp_inf_parity, Ne, Submodule.span_eq_bot]
  constructor
  · intro h
    by_contra hc
    exact h fun u ⟨k, h1, h2, _⟩ => absurd ⟨k, h1, h2⟩ hc
  · rintro ⟨k, h1, h2⟩ h
    exact Chain.e_ne_zero h1.1 h2 (h _ ⟨k, h1, h2, rfl⟩)

/-- Section 3.2: for a label of the support, `κ(r̄, p)` is the smallest index of a basis vector with
this label. -/
theorem kap_isLeast {n : ℕ∞} {d : ℕ} {ℓ : ZMod d × ZMod 2} (h : ℓ ∈ Supp (NFs.Gam ℂ n d)) :
    IsLeast {k : ℕ | Fits ℓ k ∧ (k : ℕ∞) ≤ n} (kap ℓ) := by
  obtain ⟨k, h1, h2⟩ := (mem_supp_iff n ℓ).1 h
  have h3 : Fits ℓ (kap ℓ) := Nat.sInf_mem (s := {k | Fits ℓ k}) ⟨k, h1⟩
  have h4 : ∀ j, Fits ℓ j → kap ℓ ≤ j := fun j hj => Nat.sInf_le hj
  exact ⟨⟨h3, le_trans (Nat.cast_le.2 (h4 k h1)) h2⟩, fun j hj => h4 j hj.1⟩

/-- Section 3.2: if `d` is even, the parity is determined by `r̄`. -/
theorem parity_of_even {n : ℕ∞} {d : ℕ} (hd : Even d) {r : ZMod d} {p p' : ZMod 2}
    (h : (r, p) ∈ Supp (NFs.Gam ℂ n d)) (h' : (r, p') ∈ Supp (NFs.Gam ℂ n d)) : p = p' := by
  obtain ⟨k, h1, -⟩ := (mem_supp_iff n _).1 h
  obtain ⟨k', h2, -⟩ := (mem_supp_iff n _).1 h'
  have h3 : (k : ZMod d) = k' := h1.2.1.trans h2.2.1.symm
  have h4 := ((ZMod.natCast_eq_natCast_iff _ _ _).1 h3).of_dvd hd.two_dvd
  rw [← show (k : ZMod 2) = p from h1.2.2, ← show (k' : ZMod 2) = p' from h2.2.2]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h4

theorem fits_add {d : ℕ} {ℓ : ZMod d × ZMod 2} {a k : ℕ} (ha : Fits ℓ a) (hk : Fits ℓ k)
    (hak : a ≤ k) : ∃ j : ℕ, k = a + j * Nat.lcm d 2 := by
  have h1 := (Nat.modEq_iff_dvd' hak).1
    ((ZMod.natCast_eq_natCast_iff _ _ _).1 (ha.2.1.trans hk.2.1.symm))
  have h2 := (Nat.modEq_iff_dvd' hak).1
    ((ZMod.natCast_eq_natCast_iff _ _ _).1 (ha.2.2.trans hk.2.2.symm))
  obtain ⟨j, hj⟩ := Nat.lcm_dvd h1 h2
  exact ⟨j, by rw [mul_comm, ← hj]; omega⟩

/-- Section 3.2: the indices of the basis vectors with a given label form an arithmetic progression
with the difference `d' = lcm(d, 2)`. -/
theorem index_progression {n : ℕ∞} {d : ℕ} {ℓ : ZMod d × ZMod 2}
    (h : ℓ ∈ Supp (NFs.Gam ℂ n d)) (k : ℕ) :
    (Fits ℓ k ∧ (k : ℕ∞) ≤ n) ↔ (∃ j : ℕ, k = kap ℓ + j * Nat.lcm d 2) ∧ (k : ℕ∞) ≤ n := by
  have hκ := kap_isLeast h
  constructor
  · intro hk
    exact ⟨fits_add hκ.1.1 hk.1 (hκ.2 hk), hk.2⟩
  · rintro ⟨⟨j, rfl⟩, hn⟩
    have hz : ∀ m : ℕ, m ∣ Nat.lcm d 2 → ((j * Nat.lcm d 2 : ℕ) : ZMod m) = 0 := fun m hm =>
      (ZMod.natCast_eq_zero_iff _ _).2 (hm.mul_left j)
    obtain ⟨h1, h2, h3⟩ := hκ.1.1
    exact ⟨⟨by omega, by rw [Nat.cast_add, hz d (Nat.dvd_lcm_left ..), add_zero, h2],
      by rw [Nat.cast_add, hz 2 (Nat.dvd_lcm_right ..), add_zero, h3]⟩, hn⟩

/-! ### Proposition 25 (`prop:supercyc`), part (A) -/

/-- A homogeneous element with the label `ℓ` is `t e_{κ(ℓ)}` plus a combination of the `e_k` with
`k ≥ κ(ℓ) + d'`. -/
theorem exists_lead {n : ℕ∞} {d : ℕ} {ℓ : ZMod d × ZMod 2} (h : ℓ ∈ Supp (NFs.Gam ℂ n d))
    {u : NFs ℂ n} (hu : u ∈ (NFs.Gam ℂ n d).comp ℓ.1 ⊓ NFs.parity ℂ n ℓ.2) :
    ∃ t : ℂ, u - t • e (kap ℓ) ∈ Chain.tail ℂ cNFs n (kap ℓ + Nat.lcm d 2) := by
  have hκ := kap_isLeast h
  rw [comp_inf_parity] at hu
  induction hu using Submodule.span_induction with
  | zero => exact ⟨0, by rw [zero_smul, sub_zero]; exact Submodule.zero_mem _⟩
  | add u v _ _ h1 h2 =>
    obtain ⟨s, hs⟩ := h1
    obtain ⟨t, ht⟩ := h2
    refine ⟨s + t, ?_⟩
    have := Submodule.add_mem _ hs ht
    rwa [show u - s • e (kap ℓ) + (v - t • e (kap ℓ)) = u + v - (s + t) • e (kap ℓ) by
      rw [add_smul]; abel] at this
  | smul c u _ h1 =>
    obtain ⟨s, hs⟩ := h1
    refine ⟨c * s, ?_⟩
    have := Submodule.smul_mem _ c hs
    rwa [smul_sub, smul_smul] at this
  | mem u hu =>
    obtain ⟨k, hk, hkn, rfl⟩ := hu
    obtain ⟨j, hj⟩ := fits_add hκ.1.1 hk (hκ.2 ⟨hk, hkn⟩)
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [zero_mul, add_zero] at hj
      exact ⟨1, by rw [one_smul, hj, sub_self]; exact Submodule.zero_mem _⟩
    · refine ⟨0, ?_⟩
      rw [zero_smul, sub_zero]
      refine Chain.e_mem_tail ?_
      rw [hj]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hj0) _

theorem tail_anti {n : ℕ∞} {M N : ℕ} (h : M ≤ N) :
    Chain.tail ℂ cNFs n N ≤ Chain.tail ℂ cNFs n M :=
  Submodule.span_mono fun _ ⟨k, hk, he⟩ => ⟨k, h.trans hk, he⟩

theorem tail_mul {n : ℕ∞} {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) {u v : NFs ℂ n}
    (hu : u ∈ Chain.tail ℂ cNFs n M) (hv : v ∈ Chain.tail ℂ cNFs n N) :
    u * v ∈ Chain.tail ℂ cNFs n (M + N) :=
  Chain.tail_mul_le hM hN (Submodule.apply_mem_map₂ _ hu hv)

/-- The leading term of a right-normed product: if `u_i ≡ t_i e_{k_i}` modulo the `e_k` with
`k ≥ k_i + D`, then `[u_1 ⋯ u_m] ≡ c t_1 ⋯ t_m e_{k_1 + ⋯ + k_m}` modulo the `e_k` with
`k ≥ k_1 + ⋯ + k_m + D`, where `c` is the coefficient of Lemma 20 (B). -/
theorem rnorm_lead {n : ℕ∞} {X : Type*} (D : ℕ) (u : X → NFs ℂ n) (t : X → ℂ) (k : X → ℕ)
    (y : X) (l : List X) (hk : ∀ z ∈ y :: l, 1 ≤ k z)
    (hu : ∀ z ∈ y :: l, u z - t z • e (k z) ∈ Chain.tail ℂ cNFs n (k z + D)) :
    rnorm (u y) (l.map u) - (((coefS ((y :: l).map k) : ℕ) : ℂ) * ((y :: l).map t).prod) •
      e ((y :: l).map k).sum ∈ Chain.tail ℂ cNFs n (((y :: l).map k).sum + D) := by
  induction l generalizing y with
  | nil =>
    have := hu y (List.mem_cons_self ..)
    simpa [coefS] using this
  | cons b l ih =>
    have hb := ih b (fun z hz => hk z (List.mem_cons_of_mem _ hz))
      fun z hz => hu z (List.mem_cons_of_mem _ hz)
    have hy := hu y (List.mem_cons_self ..)
    have hky := hk y (List.mem_cons_self ..)
    have hkb : 1 ≤ ((b :: l).map k).sum :=
      (hk b (List.mem_cons_of_mem _ (List.mem_cons_self ..))).trans
        (List.le_sum_of_mem (List.mem_map_of_mem (List.mem_cons_self ..)))
    rw [show rnorm (u y) ((b :: l).map u) = u y * rnorm (u b) (l.map u) from rfl]
    set W := rnorm (u b) (l.map u)
    set s := ((b :: l).map k).sum with hs
    set c := (((coefS ((b :: l).map k) : ℕ) : ℂ) * ((b :: l).map t).prod) with hc
    have e1 : ((y :: b :: l).map k).sum = k y + s := by rw [List.map_cons, List.sum_cons]
    have e2 : coefS ((y :: b :: l).map k) = cNFs (k y) s * coefS ((b :: l).map k) := rfl
    have e3 : ((y :: b :: l).map t).prod = t y * ((b :: l).map t).prod := by
      rw [List.map_cons, List.prod_cons]
    have e4 : (e (k y) : NFs ℂ n) * e s = ((cNFs (k y) s : ℕ) : ℂ) • e (k y + s) :=
      NFs.e_mul_e ℂ n hky hkb
    have e5 : u y * W - (((coefS ((y :: b :: l).map k) : ℕ) : ℂ) *
        ((y :: b :: l).map t).prod) • e (k y + s) =
        (u y - t y • e (k y)) * W + (t y • e (k y)) * (W - c • e s) := by
      rw [mul_sub, sub_mul, smul_mul_smul_comm, e4, smul_smul, e2, e3, hc]
      rw [show t y * (((coefS ((b :: l).map k) : ℕ) : ℂ) * ((b :: l).map t).prod) *
          ((cNFs (k y) s : ℕ) : ℂ) = ((cNFs (k y) s * coefS ((b :: l).map k) : ℕ) : ℂ) *
            (t y * ((b :: l).map t).prod) by push_cast; ring]
      abel
    have hW : W ∈ Chain.tail ℂ cNFs n s := by
      have h1 := tail_anti (Nat.le_add_right s D) hb
      have h2 : c • (e s : NFs ℂ n) ∈ Chain.tail ℂ cNFs n s :=
        Submodule.smul_mem _ _ (Chain.e_mem_tail le_rfl)
      have := Submodule.add_mem _ h1 h2
      rwa [sub_add_cancel] at this
    rw [e1, e5]
    refine Submodule.add_mem _ ?_ ?_
    · have := tail_mul (by omega) hkb hy hW
      rwa [show k y + D + s = k y + s + D by ring] at this
    · have := tail_mul hky (by omega)
        (Submodule.smul_mem _ (t y) (Chain.e_mem_tail (le_refl (k y)))) hb
      rwa [← add_assoc] at this

/-- The substitution `x ↦ e_{κ(x)}` (and `x ↦ 0` for labels outside the support). -/
noncomputable def sbk (n : ℕ∞) (d : ℕ) (z : (Lab d).Var) : NFs ℂ n := by
  classical exact if lab z ∈ Supp (NFs.Gam ℂ n d) then e (kap (lab z)) else 0

theorem sbk_admissible (n : ℕ∞) (d : ℕ) : (Lab d).Admissible (NFs.Gam ℂ n d) (sbk n d) := by
  intro z
  change sbk n d z ∈ (NFs.Gam ℂ n d).comp (lab z).1 ⊓ NFs.parity ℂ n (lab z).2
  by_cases h : lab z ∈ Supp (NFs.Gam ℂ n d)
  · rw [sbk, ite_eq_left h, comp_inf_parity]
    obtain ⟨h1, h2⟩ := (kap_isLeast h).1
    exact Submodule.subset_span ⟨_, h1, h2, rfl⟩
  · rw [sbk, ite_eq_right h]
    exact Submodule.zero_mem _

theorem eval_sbk {n : ℕ∞} {d : ℕ} (y : (Lab d).Var) (l : List (Lab d).Var)
    (hl : ∀ z ∈ y :: l, lab z ∈ Supp (NFs.Gam ℂ n d)) :
    FreeZ.evalLin (PL d) (sbk n d) (FreeZ.basis ℂ (PL d) (y, l)) =
      ((coefS ((y :: l).map fun z => kap (lab z)) : ℕ) : ℂ) •
        e ((y :: l).map fun z => kap (lab z)).sum := by
  have hs : ∀ z ∈ y :: l, sbk n d z = e (kap (lab z)) := fun z hz => ite_eq_left (hl z hz)
  have hk : ∀ a ∈ (y :: l).map (fun z => kap (lab z)), 1 ≤ a := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    exact (kap_isLeast (hl z hz)).1.1.1
  have h := Sup.rnorm_e (K := ℂ) n _ _ (by rwa [List.map_cons] at hk)
  rw [FreeZ.evalLin_basis, hs y (List.mem_cons_self ..),
    List.map_congr_left fun z hz => hs z (List.mem_cons_of_mem _ hz)]
  rw [List.map_map] at h
  exact h

theorem coefS_kap_pos {n : ℕ∞} {d : ℕ} {L : List (Lab d).Var} (hne : L ≠ [])
    (hL : ∀ z ∈ L, lab z ∈ Supp (NFs.Gam ℂ n d)) (hA : Adm (L.map (PL d))) :
    0 < coefS (L.map fun z => kap (lab z)) := by
  refine Sup.coefS_pos (by simpa using hne) ?_ ?_
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    exact (kap_isLeast (hL z hz)).1.1.1
  · rw [List.map_map]
    have h : L.map ((fun k : ℕ => (k : ZMod 2)) ∘ fun z => kap (lab z)) = L.map (PL d) :=
      List.map_congr_left fun z hz => (kap_isLeast (hL z hz)).1.1.2.2
    rwa [h]

/-- Proposition 25 (`prop:supercyc`), part (A): a right-normed monomial `[y_1 ⋯ y_m]` in variables
with labels in the support is a graded identity of `(NF^s_n, Γ^s(d))` iff it is not admissible or
`κ(ℓ_1) + ⋯ + κ(ℓ_m) > n`. -/
theorem supercyc_A {n : ℕ∞} {d : ℕ} (y : (Lab d).Var) (l : List (Lab d).Var)
    (hl : ∀ z ∈ y :: l, lab z ∈ Supp (NFs.Gam ℂ n d)) :
    FreeZ.basis ℂ (PL d) (y, l) ∈ T n d ↔
      ¬ Adm ((y :: l).map (PL d)) ∨ n < ((((y :: l).map fun z => kap (lab z)).sum : ℕ) : ℕ∞) := by
  constructor
  · intro h
    by_contra hc
    rw [not_or, not_not, not_lt] at hc
    have h0 := h _ (sbk_admissible n d)
    rw [eval_sbk y l hl] at h0
    have hpos := coefS_kap_pos (List.cons_ne_nil _ _) hl hc.1
    have hs : 1 ≤ ((y :: l).map fun z => kap (lab z)).sum :=
      (kap_isLeast (hl y (List.mem_cons_self ..))).1.1.1.trans
        (List.le_sum_of_mem (List.mem_map_of_mem (List.mem_cons_self ..)))
    exact smul_ne_zero (Nat.cast_ne_zero.2 hpos.ne') (Chain.e_ne_zero hs hc.2) h0
  · rintro (h | h)
    · exact Sup.lem_adm_A_mem_TG n d h
    · intro a ha
      choose! t ht using fun z (hz : z ∈ y :: l) => exists_lead (hl z hz) (ha z)
      have h1 := rnorm_lead _ a t (fun z => kap (lab z)) y l
        (fun z hz => (kap_isLeast (hl z hz)).1.1.1) ht
      rw [Chain.tail_eq_bot (h.trans_le (Nat.cast_le.2 (Nat.le_add_right _ _))),
        Submodule.mem_bot, Chain.e_eq_zero (Or.inr h), smul_zero, sub_zero] at h1
      rw [FreeZ.evalLin_basis]
      exact h1

/-! ### Proposition 25 (`prop:supercyc`), part (B) -/

theorem mono_eq {d m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var) (σ : Equiv.Perm (Fin m)) :
    ∃ y l, y :: l = List.ofFn (fun j => x (σ j)) ∧ mono x σ = FreeZ.basis ℂ (PL d) (y, l) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨x (σ 0), List.ofFn fun j : Fin k => x (σ j.succ), by rw [List.ofFn_succ], ?_⟩
  rw [mono, List.ofFn_succ, FreeZ.basis_eq_rnorm, List.map_ofFn]
  rfl

theorem sum_ofFn_perm {d m : ℕ} (x : Fin m ↪ (Lab d).Var) (σ : Equiv.Perm (Fin m)) :
    ((List.ofFn fun j => x (σ j)).map fun z => kap (lab z)).sum = ∑ i, kap (lab (x i)) := by
  rw [List.map_ofFn, List.sum_ofFn]
  exact Equiv.sum_comp σ fun i => kap (lab (x i))

theorem mem_ofFn_supp {n : ℕ∞} {d m : ℕ} {x : Fin m ↪ (Lab d).Var}
    (hx : ∀ i, lab (x i) ∈ Supp (NFs.Gam ℂ n d)) (σ : Equiv.Perm (Fin m)) :
    ∀ z ∈ List.ofFn fun j => x (σ j), lab z ∈ Supp (NFs.Gam ℂ n d) := by
  intro z hz
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hz
  exact hx _

theorem cwk_eq {d m : ℕ} (x : Fin m ↪ (Lab d).Var) (σ : Equiv.Perm (Fin m)) :
    cwk x σ = coefS ((List.ofFn fun j => x (σ j)).map fun z => kap (lab z)) := by
  rw [cwk, List.map_ofFn]; rfl

theorem admPerm_iff {d m : ℕ} (x : Fin m ↪ (Lab d).Var) (σ : Equiv.Perm (Fin m)) :
    AdmPerm x σ ↔ Adm ((List.ofFn fun j => x (σ j)).map (PL d)) := by
  rw [AdmPerm, List.map_ofFn]; rfl

/-- Proposition 25 (`prop:supercyc`), part (B): if `n - d' < κ(ℓ_1) + ⋯ + κ(ℓ_m) ≤ n`, then for
admissible multilinear monomials `w`, `w'` one has `w ≡ (c_w(κ) / c_{w'}(κ)) w'` modulo the graded
identities, and `c_w(κ), c_{w'}(κ) > 0`; admissible monomials are not identities. -/
theorem supercyc_B {n d m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var)
    (hx : ∀ i, lab (x i) ∈ Supp (NFs.Gam ℂ (n : ℕ∞) d))
    (hlo : n < ∑ i, kap (lab (x i)) + Nat.lcm d 2) (hhi : ∑ i, kap (lab (x i)) ≤ n)
    (σ τ : Equiv.Perm (Fin m)) (hσ : AdmPerm x σ) (hτ : AdmPerm x τ) :
    0 < cwk x σ ∧ 0 < cwk x τ ∧
      mono x σ - ((cwk x σ : ℂ) / cwk x τ) • mono x τ ∈ T n d ∧ mono x σ ∉ T n d := by
  have hpos : ∀ σ, AdmPerm x σ → 0 < cwk x σ := fun σ h => by
    obtain ⟨y, l, hyl, -⟩ := mono_eq hm x σ
    rw [cwk_eq]
    exact coefS_kap_pos (by rw [← hyl]; exact List.cons_ne_nil _ _) (mem_ofFn_supp hx σ)
      ((admPerm_iff x σ).1 h)
  refine ⟨hpos σ hσ, hpos τ hτ, ?_, ?_⟩
  · intro a ha
    choose t ht using fun i => exists_lead (hx i) (ha (x i))
    have key : ∀ ρ : Equiv.Perm (Fin m), FreeZ.evalLin (PL d) a (mono x ρ) =
        ((cwk x ρ : ℂ) * ∏ i, t i) • e (∑ i, kap (lab (x i))) := fun ρ => by
      obtain ⟨y, l, hyl, hb⟩ := mono_eq hm x ρ
      have hinv : ∀ i, Function.extend x t 0 (x i) = t i := fun i =>
        x.injective.extend_apply _ _ _
      have h1 := rnorm_lead (Nat.lcm d 2) a (Function.extend x t 0) (fun z => kap (lab z)) y l
        (by
          rw [hyl]
          exact fun z hz => (kap_isLeast (mem_ofFn_supp hx ρ z hz)).1.1.1)
        (by
          rw [hyl]
          intro z hz
          obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hz
          rw [hinv]
          exact ht _)
      rw [hyl, sum_ofFn_perm, ← cwk_eq, Chain.tail_eq_bot (by exact_mod_cast hlo),
        Submodule.mem_bot, List.map_ofFn, List.prod_ofFn] at h1
      rw [hb, FreeZ.evalLin_basis, sub_eq_zero.1 h1]
      congr 2
      rw [← Equiv.prod_comp ρ t]
      exact Finset.prod_congr rfl fun j _ => hinv _
    rw [map_sub, map_smul, key, key, smul_smul, ← sub_smul, ← mul_assoc,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (hpos τ hτ).ne'), sub_self, zero_smul]
  · obtain ⟨y, l, hyl, hb⟩ := mono_eq hm x σ
    rw [hb, supercyc_A y l (by rw [hyl]; exact mem_ofFn_supp hx σ), hyl, sum_ofFn_perm]
    rintro (h | h)
    · exact h ((admPerm_iff x σ).1 hσ)
    · exact absurd (Nat.cast_lt.1 h) (not_lt.2 hhi)

/-- Proposition 25 (`prop:supercyc`), part (B): `c_w(κ)` is the coefficient of Lemma 20 (B). -/
theorem cwk_eval {n d m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var)
    (hx : ∀ i, lab (x i) ∈ Supp (NFs.Gam ℂ (n : ℕ∞) d)) (σ : Equiv.Perm (Fin m)) :
    FreeZ.evalLin (PL d) (fun z => (e (kap (lab z)) : NFs ℂ n)) (mono x σ) =
      (cwk x σ : ℂ) • e (∑ i, kap (lab (x i))) := by
  obtain ⟨y, l, hyl, hb⟩ := mono_eq hm x σ
  have hs := mem_ofFn_supp hx σ
  have h := Sup.rnorm_e (K := ℂ) (n : ℕ∞) (kap (lab y)) (l.map fun z => kap (lab z)) (by
    rw [← List.map_cons (f := fun z => kap (lab z)), hyl]
    intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    exact (kap_isLeast (hs z hz)).1.1.1)
  rw [← List.map_cons (f := fun z => kap (lab z)), hyl, sum_ofFn_perm, ← cwk_eq, List.map_map] at h
  rw [hb, FreeZ.evalLin_basis]
  exact h

/-- Proposition 25 (`prop:supercyc`), part (B): the monomials which are not admissible are
identities. -/
theorem supercyc_B_nonadm (n : ℕ∞) {d m : ℕ} (x : Fin m ↪ (Lab d).Var) (σ : Equiv.Perm (Fin m))
    (hσ : ¬ AdmPerm x σ) : mono x σ ∈ T n d := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [mono, List.ofFn_zero]
    exact Submodule.zero_mem _
  · obtain ⟨y, l, hyl, hb⟩ := mono_eq hm x σ
    rw [hb]
    refine Sup.lem_adm_A_mem_TG n d ?_
    rw [hyl]
    exact fun h => hσ ((admPerm_iff x σ).2 h)

/-- The monomials `[x_{σ(1)} ⋯ x_{σ(m)}]` form a basis of `P_m(x_1, …, x_m)`. -/
theorem mono_basis {d m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ (Lab d).Var) :
    ∃ b : Basis (Equiv.Perm (Fin m)) ℂ (FreeZ.multilin ℂ (PL d) x),
      ∀ σ, (b σ : (Lab d).F ℂ) = mono x σ := FreeZ.exists_multilin_basis hm x

/-! ### Proposition 25 (`prop:supercyc`), part (C) -/

/-- Proposition 25 (`prop:supercyc`), part (C): the homogeneous subspaces of the superalgebra for
`Γ^s(1)` are the even and the odd part. -/
theorem supercyc_C_one (n : ℕ∞) (g : ZMod 1) (p : ZMod 2) :
    (NFs.Gam ℂ n 1).comp g ⊓ NFs.parity ℂ n p = NFs.parity ℂ n p := by
  rw [NFs.Gam_one, top_inf_eq]

/-- Proposition 25 (`prop:supercyc`), part (C): the homogeneous subspaces of the superalgebra for
`Γ^s(2)` are the even and the odd part (and zero). -/
theorem supercyc_C_two (n : ℕ∞) (g p : ZMod 2) :
    (NFs.Gam ℂ n 2).comp g = NFs.parity ℂ n g ∧
      (NFs.Gam ℂ n 2).comp g ⊓ NFs.parity ℂ n p = if g = p then NFs.parity ℂ n p else ⊥ := by
  refine ⟨rfl, ?_⟩
  change NFs.parity ℂ n g ⊓ NFs.parity ℂ n p = _
  split_ifs with h
  · rw [h, inf_idem]
  · exact disjoint_iff.1
      ((NFs.isZinbielSuperalgebra ℂ n).isSuperalgebra.indep.pairwiseDisjoint h)

/-- Proposition 25 (`prop:supercyc`), part (C): the gradings `Γ^s(1)` and `Γ^s(2)` have the same
non-zero homogeneous subspaces `Z_g ∩ Z_p`. -/
theorem supercyc_C_subspaces (n : ℕ∞) :
    {V : Submodule ℂ (NFs ℂ n) | V ≠ ⊥ ∧
        ∃ g p, V = (NFs.Gam ℂ n 1).comp g ⊓ NFs.parity ℂ n p} =
      {V | V ≠ ⊥ ∧ ∃ g p, V = (NFs.Gam ℂ n 2).comp g ⊓ NFs.parity ℂ n p} := by
  ext V
  simp only [Set.mem_ofPred_eq, supercyc_C_one]
  refine and_congr_right fun hV => ⟨?_, ?_⟩
  · rintro ⟨-, p, rfl⟩
    exact ⟨p, p, by rw [(supercyc_C_two n p p).2, ite_eq_left rfl]⟩
  · rintro ⟨g, p, rfl⟩
    rw [(supercyc_C_two n g p).2] at hV ⊢
    by_cases h : g = p
    · exact ⟨0, p, ite_eq_left h⟩
    · exact absurd (ite_eq_right h) hV

/-- Proposition 25 (`prop:supercyc`), part (C): the renaming `(0̄, p) ↦ (p̄, p)` is a bijection of
the supports of `Γ^s(1)` and `Γ^s(2)`. -/
theorem supercyc_C_supp (n : ℕ∞) :
    Set.BijOn (fun ℓ : ZMod 1 × ZMod 2 => (ℓ.2, ℓ.2)) (Supp (NFs.Gam ℂ n 1))
      (Supp (NFs.Gam ℂ n 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨g, p⟩ h
    change (NFs.Gam ℂ n 1).comp g ⊓ NFs.parity ℂ n p ≠ ⊥ at h
    change (NFs.Gam ℂ n 2).comp p ⊓ NFs.parity ℂ n p ≠ ⊥
    rwa [(supercyc_C_two n p p).2, ite_eq_left rfl, ← supercyc_C_one n g p]
  · rintro ⟨g, p⟩ - ⟨g', p'⟩ - h
    exact Prod.ext (Subsingleton.elim _ _) (congrArg (fun q : ZMod 2 × ZMod 2 => q.2) h)
  · rintro ⟨g, p⟩ h
    change (NFs.Gam ℂ n 2).comp g ⊓ NFs.parity ℂ n p ≠ ⊥ at h
    rw [(supercyc_C_two n g p).2] at h
    have hgp : g = p := by
      by_contra hc
      exact h (ite_eq_right hc)
    subst hgp
    refine ⟨(0, g), ?_, rfl⟩
    change (NFs.Gam ℂ n 1).comp 0 ⊓ NFs.parity ℂ n g ≠ ⊥
    rwa [supercyc_C_one, ← (ite_eq_left rfl : (if g = g then NFs.parity ℂ n g else ⊥) = _)]

theorem renF_eval {n : ℕ∞} (a : (Lab 2).Var → NFs ℂ n) (f : (Lab 1).F ℂ) :
    FreeZ.evalLin (PL 2) a (renF f) = FreeZ.evalLin (PL 1) (fun z => a (ren z)) f :=
  FreeZ.evalLin_evalLin_var ren a f

/-- Proposition 25 (`prop:supercyc`), part (C): `Γ^s(1)` and `Γ^s(2)` have the same graded
identities up to the renaming `(0̄, p) ↦ (p̄, p)` of the labels. -/
theorem supercyc_C_identities (n : ℕ∞) (f : (Lab 1).F ℂ) : f ∈ T n 1 ↔ renF f ∈ T n 2 := by
  constructor
  · intro h a ha
    rw [renF_eval]
    refine h _ fun z => ?_
    change a (ren z) ∈ (NFs.Gam ℂ n 1).comp (lab z).1 ⊓ NFs.parity ℂ n (lab z).2
    rw [supercyc_C_one]
    exact (ha (ren z)).2
  · intro h b hb
    classical
    let a : (Lab 2).Var → NFs ℂ n := fun z =>
      if (lab z).1 = (lab z).2 then b (((0 : ZMod 1), (lab z).2), z.2) else 0
    have ha : (Lab 2).Admissible (NFs.Gam ℂ n 2) a := by
      intro z
      change a z ∈ (NFs.Gam ℂ n 2).comp (lab z).1 ⊓ NFs.parity ℂ n (lab z).2
      by_cases hz : (lab z).1 = (lab z).2
      · rw [show a z = _ from ite_eq_left hz, (supercyc_C_two n _ _).2, ite_eq_left hz]
        exact (hb (((0 : ZMod 1), (lab z).2), z.2)).2
      · rw [show a z = _ from ite_eq_right hz]
        exact Submodule.zero_mem _
    have h1 := h a ha
    rw [renF_eval] at h1
    rwa [show (fun z => a (ren z)) = b from funext fun z => by
      refine (ite_eq_left rfl).trans (congrArg b ?_)
      exact Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl] at h1

/-- The variables with the labels `(g, p)`, `g ≠ p`, are replaced by zero, `(p̄, p) ↦ (0̄, p)`. -/
noncomputable def backF : (Lab 2).F ℂ →ₗ[ℂ] (Lab 1).F ℂ :=
  FreeZ.evalLin (PL 2) fun z =>
    if (lab z).1 = (lab z).2 then FreeZ.var ℂ (PL 1) (((0 : ZMod 1), (lab z).2), z.2) else 0

theorem ren_admissible {z : (Lab 1).Var} : (FreeZ.var ℂ (PL 2) (ren z) : (Lab 2).F ℂ) ∈
    FreeZ.parity ℂ (PL 2) (PL 1 z) := FreeZ.var_mem_parity (ren z)

theorem renF_mul (f g : (Lab 1).F ℂ) : renF (f * g) = renF f * renF g :=
  FreeZ.evalLin_mul (FreeZ.isZinbielSuperalgebra ℂ (PL 2)) (fun _ => ren_admissible) f g

theorem sub_renF_backF (n : ℕ∞) (f : (Lab 2).F ℂ) :
    f - renF (backF f) ∈ (Lab 2).tIdeal ((Lab 2).trivialIds (NFs.Gam ℂ n 2)) := by
  have hT := (Lab 2).isTIdeal_tIdeal ((Lab 2).trivialIds (K := ℂ) (NFs.Gam ℂ n 2))
  have hvar : ∀ z : (Lab 2).Var, FreeZ.var ℂ (PL 2) z - renF (backF (FreeZ.var ℂ (PL 2) z)) ∈
      (Lab 2).tIdeal ((Lab 2).trivialIds (K := ℂ) (NFs.Gam ℂ n 2)) := fun z => by
    have h1 : backF (FreeZ.var ℂ (PL 2) z) = if (lab z).1 = (lab z).2 then
        FreeZ.var ℂ (PL 1) (((0 : ZMod 1), (lab z).2), z.2) else 0 := FreeZ.evalLin_basis _ z []
    by_cases hz : (lab z).1 = (lab z).2
    · have h2 : renF (FreeZ.var ℂ (PL 1) (((0 : ZMod 1), (lab z).2), z.2)) =
          FreeZ.var ℂ (PL 2) (ren (((0 : ZMod 1), (lab z).2), z.2)) := FreeZ.evalLin_basis _ _ []
      have h3 : ren (((0 : ZMod 1), (lab z).2), z.2) = z := Prod.ext (Prod.ext hz.symm rfl) rfl
      rw [h1, ite_eq_left hz, h2, h3, sub_self]
      exact Submodule.zero_mem _
    · rw [h1, ite_eq_right hz, map_zero, sub_zero]
      refine (Lab 2).subset_tIdeal _ ⟨z, fun h => h ?_, rfl⟩
      exact ((supercyc_C_two n (lab z).1 (lab z).2).2).trans (ite_eq_right hz)
  suffices h : ∀ w : (Lab 2).Var × List (Lab 2).Var,
      FreeZ.basis ℂ (PL 2) w - renF (backF (FreeZ.basis ℂ (PL 2) w)) ∈
        (Lab 2).tIdeal ((Lab 2).trivialIds (K := ℂ) (NFs.Gam ℂ n 2)) by
    have hf := (FreeZ.basis ℂ (PL 2)).mem_span f
    induction hf using Submodule.span_induction with
    | zero => rw [map_zero, map_zero, sub_zero]; exact Submodule.zero_mem _
    | add f g _ _ h1 h2 =>
      rw [map_add, map_add, add_sub_add_comm]
      exact Submodule.add_mem _ h1 h2
    | smul c f _ h1 =>
      rw [map_smul, map_smul, ← smul_sub]
      exact Submodule.smul_mem _ _ h1
    | mem f hf =>
      obtain ⟨w, rfl⟩ := hf
      exact h w
  rintro ⟨y, l⟩
  induction l generalizing y with
  | nil => exact hvar y
  | cons b l ih =>
    have e1 : FreeZ.basis ℂ (PL 2) (y, b :: l) =
        FreeZ.var ℂ (PL 2) y * FreeZ.basis ℂ (PL 2) (b, l) := by
      rw [FreeZ.basis_eq_rnorm, FreeZ.basis_eq_rnorm, List.map_cons, rnorm_cons]
    have e2 : backF (FreeZ.basis ℂ (PL 2) (y, b :: l)) =
        backF (FreeZ.var ℂ (PL 2) y) * backF (FreeZ.basis ℂ (PL 2) (b, l)) := by
      rw [backF, FreeZ.var, FreeZ.evalLin_basis, FreeZ.evalLin_basis, FreeZ.evalLin_basis,
        List.map_cons, rnorm_cons, List.map_nil, rnorm_nil]
    rw [e2, renF_mul, e1]
    have h1 := hT.mul_right _ (FreeZ.basis ℂ (PL 2) (b, l)) (hvar y)
    have h2 := hT.mul_left (renF (backF (FreeZ.var ℂ (PL 2) y))) _ (ih b)
    have h3 := Submodule.add_mem _ h1 h2
    rwa [sub_mul, mul_sub, sub_add_sub_cancel] at h3

/-- Proposition 25 (`prop:supercyc`), part (C): the graded identities for `Γ^s(2)` are generated by
the renamed graded identities for `Γ^s(1)` and the trivial identities. -/
theorem supercyc_C_generated (n : ℕ∞) :
    T n 2 = (Lab 2).tIdeal ((Lab 2).trivialIds (NFs.Gam ℂ n 2) ∪ renF '' (T n 1)) := by
  refine le_antisymm (fun f hf => ?_) ?_
  · have hmono : (Lab 2).tIdeal ((Lab 2).trivialIds (NFs.Gam ℂ n 2)) ≤
        (Lab 2).tIdeal ((Lab 2).trivialIds (NFs.Gam ℂ n 2) ∪ renF '' (T n 1)) :=
      (Lab 2).tIdeal_le ((Lab 2).isTIdeal_tIdeal _)
        (Set.subset_union_left.trans ((Lab 2).subset_tIdeal _))
    have hT := (Lab 2).isTIdeal_TG (NFs.isZinbielSuperalgebra ℂ n) (NFs.Gam ℂ n 2)
    have h1 := sub_renF_backF n f
    have h2 : renF (backF f) ∈ T n 2 := (Submodule.sub_mem_iff_right _ hf).1
      ((Lab 2).tIdeal_le hT ((Lab 2).trivialIds_subset_TG _) h1)
    have h3 : renF (backF f) ∈ (Lab 2).tIdeal
        ((Lab 2).trivialIds (NFs.Gam ℂ n 2) ∪ renF '' (T n 1)) :=
      (Lab 2).subset_tIdeal _ (Or.inr ⟨_, (supercyc_C_identities n _).2 h2, rfl⟩)
    have h4 := Submodule.add_mem _ (hmono h1) h3
    rwa [sub_add_cancel] at h4
  · refine (Lab 2).tIdeal_le ((Lab 2).isTIdeal_TG (NFs.isZinbielSuperalgebra ℂ n) _) ?_
    rintro _ (h | ⟨f, hf, rfl⟩)
    · exact (Lab 2).trivialIds_subset_TG _ h
    · exact (supercyc_C_identities n f).1 hf

/-! ### The remarks after Proposition 25 -/

theorem eval_xv {n : ℕ∞} {d : ℕ} (v : (Lab d).Var → NFs ℂ n) (a : ZMod d) (p : ZMod 2) (i : ℕ) :
    FreeZ.evalLin (PL d) v (xv ℂ a p i) = v ((a, p), i) := FreeZ.evalLin_basis _ _ []

/-- Two odd elements of `NF^s_n` commute, `n ≤ ∞`. -/
theorem odd_mul_comm (n : ℕ∞) {u v : NFs ℂ n} (hu : u ∈ NFs.parity ℂ n 1)
    (hv : v ∈ NFs.parity ℂ n 1) : u * v = v * u := by
  induction hu using Submodule.span_induction with
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ h1 h2 => rw [add_mul, mul_add, h1, h2]
  | smul c x _ h1 => rw [smul_mul_assoc, mul_smul_comm, h1]
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    induction hv using Submodule.span_induction with
    | zero => rw [zero_mul, mul_zero]
    | add x y _ _ h1 h2 => rw [add_mul, mul_add, h1, h2]
    | smul c x _ h1 => rw [smul_mul_assoc, mul_smul_comm, h1]
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      obtain ⟨k, rfl⟩ := ZMod.natCast_eq_one_iff_odd.1 hi
      obtain ⟨l, rfl⟩ := ZMod.natCast_eq_one_iff_odd.1 hj
      rw [NFs.e_mul_e ℂ n (by omega) (by omega), NFs.e_mul_e ℂ n (by omega) (by omega),
        (Sup.odd_symm k l).1, (Sup.odd_symm k l).2, add_comm (2 * k + 1)]

/-- Section 3.2: `x^{(even)} y^{(odd)}` is a graded identity for every grading `Γ^s(d)`,
`n ≤ ∞`. -/
theorem evenOdd_mem (n : ℕ∞) (d : ℕ) : evenOdd (ZMod d) ℂ ⊆ T n d := by
  rintro _ ⟨a, b, rfl⟩ v hv
  rw [FreeZ.evalLin_mul (NFs.isZinbielSuperalgebra ℂ n) (fun x => (hv x).2), eval_xv, eval_xv]
  exact Sup.even_mul_odd n (hv ((a, 0), 0)).2 (hv ((b, 1), 0)).2

/-- Section 3.2: `x^{(odd)} y^{(odd)} - y^{(odd)} x^{(odd)}` is a graded identity for every grading
`Γ^s(d)`, `n ≤ ∞`. -/
theorem oddComm_mem (n : ℕ∞) (d : ℕ) : oddComm d ⊆ T n d := by
  rintro _ ⟨a, b, rfl⟩ v hv
  rw [map_sub, FreeZ.evalLin_mul (NFs.isZinbielSuperalgebra ℂ n) (fun x => (hv x).2),
    FreeZ.evalLin_mul (NFs.isZinbielSuperalgebra ℂ n) (fun x => (hv x).2), eval_xv, eval_xv,
    odd_mul_comm n (hv ((a, 1), 0)).2 (hv ((b, 1), 1)).2, sub_self]

/-- Section 3.2: for even `d` the trivial identity `x^{(0̄, 1)}` of `NF^s_∞` does not follow from
`x^{(even)} y^{(odd)}` and `x^{(odd)} y^{(odd)} - y^{(odd)} x^{(odd)}`. -/
theorem trivial_not_from_U {d : ℕ} (hd : Even d) :
    xv ℂ (0 : ZMod d) 1 0 ∈ T ⊤ d ∧
      xv ℂ (0 : ZMod d) 1 0 ∉ (Lab d).tIdeal (evenOdd (ZMod d) ℂ ∪ oddComm d) := by
  constructor
  · refine (Lab d).var_mem_TG _ _ fun h => ?_
    obtain ⟨k, ⟨-, h1, h2⟩, -⟩ := (mem_supp_iff ⊤ ((0 : ZMod d), (1 : ZMod 2))).1 h
    have h3 := hd.two_dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 h1)
    rw [(ZMod.natCast_eq_zero_iff _ _).2 h3] at h2
    exact zero_ne_one h2
  · refine (Lab d).var_notMem_tIdeal (l := ((0 : ZMod d), (1 : ZMod 2))) (fun a b h => h) ?_
    rintro _ (⟨a, b, rfl⟩ | ⟨a, b, rfl⟩) y -
    · exact FreeZ.coord_eq_zero_of_long (FreeZ.mul_mem_long _ _) y
    · exact FreeZ.coord_eq_zero_of_long
        (Submodule.sub_mem _ (FreeZ.mul_mem_long _ _) (FreeZ.mul_mem_long _ _)) y

theorem kap_one (d : ℕ) : kap ((1 : ZMod d), (1 : ZMod 2)) = 1 := by
  have h1 : Fits ((1 : ZMod d), (1 : ZMod 2)) 1 := ⟨le_rfl, Nat.cast_one, Nat.cast_one⟩
  exact le_antisymm (Nat.sInf_le h1) (Nat.sInf_mem (s := {k | Fits _ k}) ⟨1, h1⟩).1

/-- Section 3.2: for `1 ≤ n < ∞` further identities appear: the product of `n + 1` odd variables
of degree `1̄` is an identity of `NF^s_n`, but not of `NF^s_∞`. -/
theorem further_identities {n : ℕ} (hn : 1 ≤ n) (d : ℕ) : ∃ f : (Lab d).F ℂ,
    f ∈ T n d ∧ f ∉ T ⊤ d ∧
      f ∉ (Lab d).tIdeal ((Lab d).trivialIds (NFs.Gam ℂ ⊤ d) ∪ (evenOdd (ZMod d) ℂ ∪ oddComm d)) :=
  by
  let y : ℕ → (Lab d).Var := fun i => (((1 : ZMod d), (1 : ZMod 2)), i)
  let l : List (Lab d).Var := (List.range n).map fun i => y (i + 1)
  have hlab : ∀ z ∈ y 0 :: l, lab z = ((1 : ZMod d), (1 : ZMod 2)) := by
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · rfl
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
      rfl
  have hsupp : ∀ N : ℕ∞, 1 ≤ N → ∀ z ∈ y 0 :: l, lab z ∈ Supp (NFs.Gam ℂ N d) :=
    fun N hN z hz => by
      rw [hlab z hz]
      exact (mem_supp_iff N _).2 ⟨1, ⟨le_rfl, Nat.cast_one, Nat.cast_one⟩, by exact_mod_cast hN⟩
  have hsum : ((y 0 :: l).map fun z => kap (lab z)).sum = n + 1 := by
    rw [List.map_congr_left (g := fun _ => 1) fun z hz => by rw [hlab z hz, kap_one]]
    rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
    simp [l]
  have hA : Adm ((y 0 :: l).map (PL d)) := by
    have := Sup.adm_odd_even (o := (y 0 :: l).map (PL d)) (v := []) (fun p hp => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
      exact congrArg Prod.snd (hlab z hz)) (by simp)
    rwa [List.append_nil] at this
  have h1 : FreeZ.basis ℂ (PL d) (y 0, l) ∈ T n d := by
    refine (supercyc_A _ _ (hsupp n (by exact_mod_cast hn))).2 (Or.inr ?_)
    rw [hsum]
    exact_mod_cast Nat.lt_succ_self n
  have h2 : FreeZ.basis ℂ (PL d) (y 0, l) ∉ T ⊤ d := by
    rw [supercyc_A _ _ (hsupp ⊤ le_top)]
    rintro (h | h)
    · exact h hA
    · exact not_top_lt h
  refine ⟨_, h1, h2, fun h => h2 ?_⟩
  refine (Lab d).tIdeal_le ((Lab d).isTIdeal_TG (NFs.isZinbielSuperalgebra ℂ ⊤) _) ?_ h
  rintro f (hf | hf | hf)
  · exact (Lab d).trivialIds_subset_TG _ hf
  · exact evenOdd_mem ⊤ d hf
  · exact oddComm_mem ⊤ d hf

end SCyc

end ZinbielGradedIdentities
