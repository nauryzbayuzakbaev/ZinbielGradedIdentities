/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.OrdinarySmall
import ZinbielGradedIdentities.Standard

/-!
# The identities of `NF_4` (Theorem 33 (`thm:basis`), (C))

* `NF4.thmC_gen`, `NF4.thmC_minimal`: `T(NF_4) = ⟨g, St_3⟩^T`, and the generating set is minimal;
* `NF4.P3_T_iff`, …, `NF4.thmC_conseq_St`: the identities of degree three;
* `NF4.step1_factor`, …, `NF4.W_eq`: the identities of degree four.
-/

open ZinbielGradings (IsZinbiel)

namespace ZinbielGradedIdentities

namespace NF4

open Cyc (Lab PL T P P2 mono poly)
open Codim (canon)
open _root_.ZinbielGradedIdentities.Std (act St)
open _root_.ZinbielGradedIdentities.Small (X)

/-- Theorem 33 (`thm:basis`), (C): the polynomial
`g = x_1(x_2x_3) - x_2(x_1x_3) - x_3(x_1x_2) + x_3(x_2x_1)`. -/
noncomputable def g : (Lab 1).F ℂ :=
  X 0 * (X 1 * X 2) - X 1 * (X 0 * X 2) - X 2 * (X 0 * X 1) + X 2 * (X 1 * X 0)

/-- Theorem 33 (`thm:basis`), (C): the T-ideal `J = ⟨g, St_3⟩^T`. -/
noncomputable def J4 : Submodule ℂ ((Lab 1).F ℂ) := (Lab 1).tIdeal {g, St (canon 3)}

/-- The linear span of the renamings of `g`. -/
noncomputable def Vg : Submodule ℂ ((Lab 1).F ℂ) :=
  Submodule.span ℂ (Set.range fun τ : Equiv.Perm (Fin 3) => act (canon 3) τ g)

/-! ### Degree three -/

/-- The transposition of the last two letters. -/
def s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
/-- The transposition of the first two letters. -/
def s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
/-- The transposition of the first and the last letter. -/
def s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
/-- The permutation `231`. -/
def c231 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
/-- The permutation `312`. -/
def c312 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1

theorem univ_three : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
    {1, s12, s01, c231, c312, s02} := by decide

theorem sum_six {M : Type*} [AddCommMonoid M] (F : Equiv.Perm (Fin 3) → M) :
    ∑ σ, F σ = F 1 + (F s12 + (F s01 + (F c231 + (F c312 + F s02)))) := by
  rw [univ_three, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]

theorem ext_six {α β : Equiv.Perm (Fin 3) → ℂ} (h1 : α 1 = β 1) (h2 : α s12 = β s12)
    (h3 : α s01 = β s01) (h4 : α c231 = β c231) (h5 : α c312 = β c312) (h6 : α s02 = β s02) :
    α = β := by
  funext σ
  have h : ∀ σ : Equiv.Perm (Fin 3), σ = 1 ∨ σ = s12 ∨ σ = s01 ∨ σ = c231 ∨ σ = c312 ∨ σ = s02 := by
    decide
  rcases h σ with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem pos_sum_0 (α : Equiv.Perm (Fin 3) → ℂ) : ∑ σ, α σ * (Der.pos σ 0 : ℂ) =
    α 1 * 1 + α s12 * 1 + α s01 * 2 + α c231 * 3 + α c312 * 2 + α s02 * 3 := by
  rw [sum_six, show Der.pos 1 0 = 1 from by decide,
    show Der.pos s12 0 = 1 from by decide,
    show Der.pos s01 0 = 2 from by decide,
    show Der.pos c231 0 = 3 from by decide,
    show Der.pos c312 0 = 2 from by decide,
    show Der.pos s02 0 = 3 from by decide]
  push_cast
  ring

theorem pos_sum_1 (α : Equiv.Perm (Fin 3) → ℂ) : ∑ σ, α σ * (Der.pos σ 1 : ℂ) =
    α 1 * 2 + α s12 * 3 + α s01 * 1 + α c231 * 1 + α c312 * 3 + α s02 * 2 := by
  rw [sum_six, show Der.pos 1 1 = 2 from by decide,
    show Der.pos s12 1 = 3 from by decide,
    show Der.pos s01 1 = 1 from by decide,
    show Der.pos c231 1 = 1 from by decide,
    show Der.pos c312 1 = 3 from by decide,
    show Der.pos s02 1 = 2 from by decide]
  push_cast
  ring

theorem pos_sum_2 (α : Equiv.Perm (Fin 3) → ℂ) : ∑ σ, α σ * (Der.pos σ 2 : ℂ) =
    α 1 * 3 + α s12 * 2 + α s01 * 3 + α c231 * 2 + α c312 * 1 + α s02 * 1 := by
  rw [sum_six, show Der.pos 1 2 = 3 from by decide,
    show Der.pos s12 2 = 2 from by decide,
    show Der.pos s01 2 = 3 from by decide,
    show Der.pos c231 2 = 2 from by decide,
    show Der.pos c312 2 = 1 from by decide,
    show Der.pos s02 2 = 1 from by decide]
  push_cast
  ring

theorem six_sum (α : Equiv.Perm (Fin 3) → ℂ) : 6 * ∑ σ, α σ =
    ∑ σ, α σ * (Der.pos σ 0 : ℂ) + ∑ σ, α σ * (Der.pos σ 1 : ℂ) +
      ∑ σ, α σ * (Der.pos σ 2 : ℂ) := by
  rw [pos_sum_0, pos_sum_1, pos_sum_2, sum_six]
  ring

/-- Proof of Theorem 33 (`thm:basis`), (C): `P_3 ∩ T(NF_4)` consists of the polynomials
`∑_w α_w w` with `∑_w α_w pos_w(x_i) = 0` for `i = 1, 2, 3`. -/
theorem P3_T_iff (α : Equiv.Perm (Fin 3) → ℂ) : poly (canon 3) α ∈ T ((4 : ℕ) : ℕ∞) 1 ↔
    ∀ i, ∑ σ, α σ * (Der.pos σ i : ℂ) = 0 := by
  rw [Der.thmB_iff (n := 4) (m := 3) (by norm_num) rfl]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have := six_sum α
  rw [h, h, h] at this
  linear_combination this / 6

/-- Proof of Theorem 33 (`thm:basis`), (C): the conditions `∑_w α_w pos_w(x_i) = 0`, `i = 1, 2, 3`,
imply `∑_w α_w = 0`. -/
theorem sum_of_pos (α : Equiv.Perm (Fin 3) → ℂ) (h : ∀ i, ∑ σ, α σ * (Der.pos σ i : ℂ) = 0) :
    ∑ σ, α σ = 0 := by
  have := six_sum α
  rw [h, h, h] at this
  linear_combination this / 6

/-- The coefficients of `g`. -/
def gz (σ : Equiv.Perm (Fin 3)) : ℤ :=
  if σ = 1 then 1 else if σ = s01 then -1 else if σ = c312 then -1 else if σ = s02 then 1 else 0

/-- The coefficients of the renaming of `g` by `τ`. -/
def Rc (τ σ : Equiv.Perm (Fin 3)) : ℂ := (gz (τ⁻¹ * σ) : ℤ)

/-- The renaming of `g` by `τ`. -/
noncomputable def R (τ : Equiv.Perm (Fin 3)) : (Lab 1).F ℂ := poly (canon 3) (Rc τ)

theorem poly_add' (α β : Equiv.Perm (Fin 3) → ℂ) :
    poly (canon 3) (α + β) = poly (canon 3) α + poly (canon 3) β :=
  map_add (Cyc.polyL (canon 3)) α β

theorem poly_smul' (a : ℂ) (α : Equiv.Perm (Fin 3) → ℂ) :
    poly (canon 3) (a • α) = a • poly (canon 3) α := map_smul (Cyc.polyL (canon 3)) a α

theorem Rc_vals : (Rc 1 1 = 1 ∧ Rc 1 s12 = 0 ∧ Rc 1 s01 = -1 ∧ Rc 1 c231 = 0 ∧ Rc 1 c312 = -1 ∧
      Rc 1 s02 = 1) ∧ Rc s12 1 = 0 ∧ Rc s12 s12 = 1 ∧ Rc s12 s01 = -1 ∧ Rc s12 c231 = 1 ∧
      Rc s12 c312 = -1 ∧ Rc s12 s02 = 0 := by
  have h : ∀ (τ σ : Equiv.Perm (Fin 3)) (z : ℤ), gz (τ⁻¹ * σ) = z → Rc τ σ = z :=
    fun τ σ z hz => congrArg (Int.cast : ℤ → ℂ) hz
  have h1 : ((1 : ℤ) : ℂ) = 1 := Int.cast_one
  have h0 : ((0 : ℤ) : ℂ) = 0 := Int.cast_zero
  have hm : ((-1 : ℤ) : ℂ) = -1 := by push_cast; rfl
  exact ⟨⟨(h _ _ 1 (by decide)).trans h1, (h _ _ 0 (by decide)).trans h0,
    (h _ _ (-1) (by decide)).trans hm, (h _ _ 0 (by decide)).trans h0,
    (h _ _ (-1) (by decide)).trans hm, (h _ _ 1 (by decide)).trans h1⟩,
    (h _ _ 0 (by decide)).trans h0, (h _ _ 1 (by decide)).trans h1,
    (h _ _ (-1) (by decide)).trans hm, (h _ _ 1 (by decide)).trans h1,
    (h _ _ (-1) (by decide)).trans hm, (h _ _ 0 (by decide)).trans h0⟩

theorem g_eq : g = mono (canon 3) 1 - mono (canon 3) s01 - mono (canon 3) c312 +
    mono (canon 3) s02 := rfl

theorem R_one : R 1 = g := by
  have h : R 1 = ∑ σ, Rc 1 σ • mono (canon 3) σ := rfl
  obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, -⟩ := Rc_vals
  rw [h, sum_six, b1, b2, b3, b4, b5, b6, g_eq]
  generalize mono (canon 3) 1 = m1
  generalize mono (canon 3) s12 = m2
  generalize mono (canon 3) s01 = m3
  generalize mono (canon 3) c231 = m4
  generalize mono (canon 3) c312 = m5
  generalize mono (canon 3) s02 = m6
  module

theorem act_R (ρ τ : Equiv.Perm (Fin 3)) : act (canon 3) ρ (R τ) = R (ρ * τ) := by
  rw [R, Codim.act_poly, R]
  congr 1

theorem act_g (τ : Equiv.Perm (Fin 3)) : act (canon 3) τ g = R τ := by
  rw [← R_one, act_R, mul_one]

theorem R_eq (τ : Equiv.Perm (Fin 3)) :
    R τ = ((gz τ⁻¹ : ℤ) : ℂ) • R 1 + ((gz (τ⁻¹ * s12) : ℤ) : ℂ) • R s12 := by
  have h : ∀ τ σ : Equiv.Perm (Fin 3), gz (τ⁻¹ * σ) =
      gz τ⁻¹ * gz (1⁻¹ * σ) + gz (τ⁻¹ * s12) * gz (s12⁻¹ * σ) := by decide
  rw [R, R, R, ← poly_smul', ← poly_smul', ← poly_add']
  congr 1
  funext σ
  change Rc τ σ = _ * Rc 1 σ + _ * Rc s12 σ
  rw [Rc, h τ σ, Rc, Rc, Int.cast_add, Int.cast_mul, Int.cast_mul]

theorem R_mem : R 1 ∈ Vg ∧ R s12 ∈ Vg := by
  constructor
  · rw [← act_g]
    exact Submodule.subset_span (Set.mem_range_self _)
  · rw [← act_g]
    exact Submodule.subset_span (Set.mem_range_self _)

theorem Vg_eq : Vg = Submodule.span ℂ {R 1, R s12} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro f ⟨τ, hf⟩
    rw [SetLike.mem_coe, ← hf]
    refine (congrArg (· ∈ Submodule.span ℂ {R 1, R s12}) ((act_g τ).trans (R_eq τ))).mpr ?_
    exact Submodule.mem_span_pair.2 ⟨_, _, rfl⟩
  · rintro f (hf | hf)
    · rw [hf]
      exact R_mem.1
    · rw [Set.mem_singleton_iff.1 hf]
      exact R_mem.2

theorem poly_inj {α β : Equiv.Perm (Fin 3) → ℂ} (h : poly (canon 3) α = poly (canon 3) β) :
    α = β := Cyc.poly_injective (by norm_num) (canon 3) h

theorem R_indep (a b : ℂ) (h : a • R 1 + b • R s12 = 0) : a = 0 ∧ b = 0 := by
  rw [R, R, ← poly_smul', ← poly_smul', ← poly_add'] at h
  have h0 : a • Rc 1 + b • Rc s12 = 0 :=
    poly_inj (h.trans (map_zero (Cyc.polyL (canon 3))).symm)
  have h1 : a * Rc 1 1 + b * Rc s12 1 = 0 := congrFun h0 1
  have h2 : a * Rc 1 s12 + b * Rc s12 s12 = 0 := congrFun h0 s12
  rw [Rc, Rc, show gz (1⁻¹ * 1) = 1 by decide, show gz (s12⁻¹ * 1) = 0 by decide] at h1
  rw [Rc, Rc, show gz (1⁻¹ * s12) = 0 by decide, show gz (s12⁻¹ * s12) = 1 by decide] at h2
  push_cast at h1 h2
  exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- The coefficients of `St_3`. -/
def sg (σ : Equiv.Perm (Fin 3)) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)

theorem St_eq : St (canon 3) = poly (canon 3) sg := rfl

theorem sg_vals :
    sg 1 = 1 ∧ sg s12 = -1 ∧ sg s01 = -1 ∧ sg c231 = 1 ∧ sg c312 = 1 ∧ sg s02 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sg, show (Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) : ℤ) = 1 by decide, Int.cast_one]
  · rw [sg, show (Equiv.Perm.sign s12 : ℤ) = -1 by decide, Int.cast_neg, Int.cast_one]
  · rw [sg, show (Equiv.Perm.sign s01 : ℤ) = -1 by decide, Int.cast_neg, Int.cast_one]
  · rw [sg, show (Equiv.Perm.sign c231 : ℤ) = 1 by decide, Int.cast_one]
  · rw [sg, show (Equiv.Perm.sign c312 : ℤ) = 1 by decide, Int.cast_one]
  · rw [sg, show (Equiv.Perm.sign s02 : ℤ) = -1 by decide, Int.cast_neg, Int.cast_one]

/-- The decomposition of a solution of `∑_w α_w pos_w(x_i) = 0`. -/
theorem decomp_coef (α : Equiv.Perm (Fin 3) → ℂ) (h : ∀ i, ∑ σ, α σ * (Der.pos σ i : ℂ) = 0) :
    ∃ t : ℂ, α = t • sg + ((α 1 - t) • Rc 1 + (α s12 + t) • Rc s12) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [pos_sum_0] at h0
  rw [pos_sum_1] at h1
  rw [pos_sum_2] at h2
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := sg_vals
  obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, d1, d2, d3, d4, d5, d6⟩ := Rc_vals
  refine ⟨(α 1 - α s12 - α s01 + α c231 + α c312 - α s02) / 6, ext_six ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4,
      b5, b6, d1, d2, d3, d4, d5, d6]
  · ring
  · ring
  · linear_combination -h0 / 4 + h1 / 12 + 5 * h2 / 12
  · linear_combination h0 / 3 - h1 / 3
  · linear_combination -h0 / 4 + 5 * h1 / 12 + h2 / 12
  · linear_combination h0 / 3 - h2 / 3

theorem pos_sg (i : Fin 3) : ∑ σ, sg σ * (Der.pos σ i : ℂ) = 0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := sg_vals
  fin_cases i
  · exact (pos_sum_0 sg).trans (by rw [a1, a2, a3, a4, a5, a6]; norm_num)
  · exact (pos_sum_1 sg).trans (by rw [a1, a2, a3, a4, a5, a6]; norm_num)
  · exact (pos_sum_2 sg).trans (by rw [a1, a2, a3, a4, a5, a6]; norm_num)

theorem pos_Rc_one (i : Fin 3) : ∑ σ, Rc 1 σ * (Der.pos σ i : ℂ) = 0 := by
  obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, -⟩ := Rc_vals
  fin_cases i
  · exact (pos_sum_0 _).trans (by rw [b1, b2, b3, b4, b5, b6]; norm_num)
  · exact (pos_sum_1 _).trans (by rw [b1, b2, b3, b4, b5, b6]; norm_num)
  · exact (pos_sum_2 _).trans (by rw [b1, b2, b3, b4, b5, b6]; norm_num)

theorem pos_Rc_two (i : Fin 3) : ∑ σ, Rc s12 σ * (Der.pos σ i : ℂ) = 0 := by
  obtain ⟨-, d1, d2, d3, d4, d5, d6⟩ := Rc_vals
  fin_cases i
  · exact (pos_sum_0 _).trans (by rw [d1, d2, d3, d4, d5, d6]; norm_num)
  · exact (pos_sum_1 _).trans (by rw [d1, d2, d3, d4, d5, d6]; norm_num)
  · exact (pos_sum_2 _).trans (by rw [d1, d2, d3, d4, d5, d6]; norm_num)

theorem poly_mem_T {α : Equiv.Perm (Fin 3) → ℂ} (h : ∀ i, ∑ σ, α σ * (Der.pos σ i : ℂ) = 0) :
    poly (canon 3) α ∈ P (canon 3) ⊓ T ((4 : ℕ) : ℕ∞) 1 :=
  ⟨Cyc.poly_mem (by norm_num) _ _, (P3_T_iff α).2 h⟩

theorem decomp : P (canon 3) ⊓ T ((4 : ℕ) : ℕ∞) 1 = Submodule.span ℂ {St (canon 3)} ⊔ Vg := by
  refine le_antisymm ?_ (sup_le (Submodule.span_le.2 ?_) ?_)
  · rintro f ⟨hf, hT⟩
    obtain ⟨α, rfl, -⟩ := (Cyc.mem_P_iff (by norm_num) _ f).1 hf
    obtain ⟨t, ht⟩ := decomp_coef α ((P3_T_iff α).1 hT)
    rw [ht, poly_add', poly_add', poly_smul', poly_smul', poly_smul', ← St_eq]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) ?_
    rw [Vg_eq]
    exact Submodule.mem_span_pair.2 ⟨_, _, rfl⟩
  · rintro _ rfl
    exact poly_mem_T pos_sg
  · rw [Vg_eq, Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact poly_mem_T pos_Rc_one
    · exact poly_mem_T pos_Rc_two

theorem decomp_disjoint : Disjoint (Submodule.span ℂ {St (canon 3)}) Vg := by
  rw [Submodule.disjoint_def]
  intro f h1 h2
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 h1
  rw [Vg_eq] at h2
  obtain ⟨a, b, h⟩ := Submodule.mem_span_pair.1 h2
  rw [R, R, St_eq, ← poly_smul', ← poly_smul', ← poly_smul', ← poly_add'] at h
  have h0 := poly_inj h
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := sg_vals
  obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, d1, d2, d3, d4, d5, d6⟩ := Rc_vals
  have e1 := congrFun h0 1
  have e2 := congrFun h0 s12
  have e3 := congrFun h0 s01
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a1, a2, a3, b1, b2, b3, d1, d2, d3]
    at e1 e2 e3
  have : t = 0 := by linear_combination e1 + e2 + e3
  rw [this, zero_smul]

theorem St_ne_zero' : St (canon 3) ≠ 0 := by
  rw [St_eq]
  refine Small.poly_ne_zero (by norm_num) _ fun h => ?_
  have h1 := congrFun h 1
  rw [sg_vals.1] at h1
  exact one_ne_zero h1

theorem Vg_finrank' : Module.finrank ℂ Vg = 2 := by
  have h : LinearIndependent ℂ ![R 1, R s12] := LinearIndependent.pair_iff.2 R_indep
  have h1 := finrank_span_eq_card h
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, ← Vg_eq] at h1
  exact h1

instance : Module.Finite ℂ Vg := by
  rw [Vg_eq]
  exact Module.Finite.span_of_finite ℂ (Set.toFinite _)

/-- Proof of Theorem 33 (`thm:basis`), (C): `dim (P_3 ∩ T(NF_4)) = 3`. -/
theorem P3_T_finrank :
    Module.finrank ℂ (P (canon 3) ⊓ T ((4 : ℕ) : ℕ∞) 1 : Submodule ℂ ((Lab 1).F ℂ)) = 3 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ {St (canon 3)}) Vg
  rw [decomp_disjoint.eq_bot, finrank_bot, add_zero, Vg_finrank',
    finrank_span_singleton St_ne_zero'] at h
  rw [decomp]
  exact h

/-- Proof of Theorem 33 (`thm:basis`), (C): `g ∈ P_3 ∩ T(NF_4)`. -/
theorem g_mem : g ∈ P (canon 3) ⊓ T ((4 : ℕ) : ℕ∞) 1 := by
  rw [← R_one]
  exact poly_mem_T pos_Rc_one

/-- Proof of Theorem 33 (`thm:basis`), (C): `St_3 ∈ P_3 ∩ T(NF_4)`. -/
theorem St_mem : St (canon 3) ∈ P (canon 3) ⊓ T ((4 : ℕ) : ℕ∞) 1 := poly_mem_T pos_sg

/-- Proof of Theorem 33 (`thm:basis`), (C): `P_3` is the regular `S_3`-module. -/
theorem P3_regular (τ σ : Equiv.Perm (Fin 3)) :
    act (canon 3) τ (mono (canon 3) σ) = mono (canon 3) (τ * σ) := Std.act_mono _ _ _

theorem pos_mul (τ ρ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    Der.pos (τ * ρ) (τ i) = Der.pos ρ i := by
  revert τ ρ i
  decide

theorem pos_shift (τ : Equiv.Perm (Fin 3)) (α : Equiv.Perm (Fin 3) → ℂ) (i : Fin 3) :
    ∑ σ, α (τ⁻¹ * σ) * (Der.pos σ (τ i) : ℂ) = ∑ σ, α σ * (Der.pos σ i : ℂ) := by
  rw [← Equiv.sum_comp (Equiv.mulLeft τ) fun σ => α (τ⁻¹ * σ) * (Der.pos σ (τ i) : ℂ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change α (τ⁻¹ * (τ * σ)) * (Der.pos (τ * σ) (τ i) : ℂ) = _
  rw [inv_mul_cancel_left, pos_mul]

/-- Proof of Theorem 33 (`thm:basis`), (C): the map `f ↦ (∑_w α_w pos_w(x_i))_i`, `P_3 → ℂ^3`, is a
homomorphism to the permutation module: if `∑_w β_w w` is the renaming of `∑_w α_w w` by `τ`, then
the component of index `τ(i)` of its image is the component of index `i` of the image of
`∑_w α_w w`. -/
theorem pos_equivariant (τ : Equiv.Perm (Fin 3)) (α β : Equiv.Perm (Fin 3) → ℂ)
    (h : poly (canon 3) β = act (canon 3) τ (poly (canon 3) α)) (i : Fin 3) :
    ∑ σ, β σ * (Der.pos σ (τ i) : ℂ) = ∑ σ, α σ * (Der.pos σ i : ℂ) := by
  rw [Codim.act_poly] at h
  rw [poly_inj h]
  exact pos_shift τ α i

/-- Proof of Theorem 33 (`thm:basis`), (C): the map `f ↦ (∑_w α_w pos_w(x_i))_i`, `P_3 → ℂ^3`, is
surjective. -/
theorem pos_surjective (z : Fin 3 → ℂ) :
    ∃ α : Equiv.Perm (Fin 3) → ℂ, ∀ i, ∑ σ, α σ * (Der.pos σ i : ℂ) = z i := by
  let Z := z 0 + z 1 + z 2
  let α : Equiv.Perm (Fin 3) → ℂ := fun σ => if σ = 1 then 5 * Z / 6 - 2 * z 0 - z 1
    else if σ = s12 then z 0 + z 1 - Z / 2 else if σ = s01 then z 0 - Z / 6 else 0
  have h1 : α 1 = 5 * Z / 6 - 2 * z 0 - z 1 := ite_eq_left rfl
  have h2 : α s12 = z 0 + z 1 - Z / 2 := (ite_eq_right (by decide)).trans (ite_eq_left rfl)
  have h3 : α s01 = z 0 - Z / 6 :=
    (ite_eq_right (by decide)).trans ((ite_eq_right (by decide)).trans (ite_eq_left rfl))
  have h0 : ∀ σ, σ ≠ 1 → σ ≠ s12 → σ ≠ s01 → α σ = 0 := fun σ a b c =>
    (ite_eq_right a).trans ((ite_eq_right b).trans (ite_eq_right c))
  have h4 := h0 c231 (by decide) (by decide) (by decide)
  have h5 := h0 c312 (by decide) (by decide) (by decide)
  have h6 := h0 s02 (by decide) (by decide) (by decide)
  refine ⟨α, fun i => ?_⟩
  fin_cases i
  · refine (pos_sum_0 α).trans ?_
    rw [h1, h2, h3, h4, h5, h6]
    change _ = z 0
    ring
  · refine (pos_sum_1 α).trans ?_
    rw [h1, h2, h3, h4, h5, h6]
    change _ = z 1
    ring
  · refine (pos_sum_2 α).trans ?_
    rw [h1, h2, h3, h4, h5, h6]
    change _ = z 2
    ring

/-- Proof of Theorem 33 (`thm:basis`), (C): `St_3` spans the sign module. -/
theorem St_sign (τ : Equiv.Perm (Fin 3)) :
    act (canon 3) τ (St (canon 3)) = ((Equiv.Perm.sign τ : ℤ) : ℂ) • St (canon 3) := by
  rw [St_eq, Codim.act_poly, ← poly_smul']
  congr 1
  funext σ
  change sg (τ⁻¹ * σ) = _ * sg σ
  rw [sg, sg, map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]

/-- Proof of Theorem 33 (`thm:basis`), (C): `g ≠ 0`. -/
theorem g_ne_zero : g ≠ 0 := by
  intro h
  have h1 := (R_indep 1 0 (by rw [R_one, h, smul_zero, zero_smul, add_zero])).1
  exact one_ne_zero h1

/-- Proof of Theorem 33 (`thm:basis`), (C): the sum of the coefficients of `g` multiplied by the
signs of the permutations vanishes, i.e. the projection of `g` to the sign module is zero. -/
theorem g_sign : (∃ α, g = poly (canon 3) α ∧ ∑ σ, ((Equiv.Perm.sign σ : ℤ) : ℂ) * α σ = 0) ∧
    ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) • act (canon 3) τ g = 0 := by
  constructor
  · refine ⟨Rc 1, R_one.symm, ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := sg_vals
    obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, -⟩ := Rc_vals
    refine (sum_six fun σ => sg σ * Rc 1 σ).trans ?_
    rw [a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]
    norm_num
  · have h1 : ∑ τ : Equiv.Perm (Fin 3), (Equiv.Perm.sign τ : ℤ) * gz τ⁻¹ = 0 := by decide
    have h2 : ∑ τ : Equiv.Perm (Fin 3), (Equiv.Perm.sign τ : ℤ) * gz (τ⁻¹ * s12) = 0 := by decide
    have h3 : ∀ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) • act (canon 3) τ g =
        (((Equiv.Perm.sign τ : ℤ) * gz τ⁻¹ : ℤ) : ℂ) • R 1 +
          (((Equiv.Perm.sign τ : ℤ) * gz (τ⁻¹ * s12) : ℤ) : ℂ) • R s12 := fun τ => by
      rw [act_g, R_eq, smul_add, smul_smul, smul_smul, Int.cast_mul, Int.cast_mul]
    rw [Finset.sum_congr rfl fun τ _ => h3 τ, Finset.sum_add_distrib, ← Finset.sum_smul,
      ← Finset.sum_smul, ← Int.cast_sum, ← Int.cast_sum, h1, h2, Int.cast_zero, zero_smul,
      zero_smul, add_zero]

/-- Proof of Theorem 33 (`thm:basis`), (C): the renamings of `g` span a two-dimensional space. -/
theorem Vg_finrank : Module.finrank ℂ Vg = 2 := Vg_finrank'

/-- Proof of Theorem 33 (`thm:basis`), (C): the span of the renamings of `g` is an irreducible
`S_3`-module. -/
theorem Vg_irreducible (U : Submodule ℂ ((Lab 1).F ℂ)) (hU : U ≤ Vg)
    (hinv : ∀ τ : Equiv.Perm (Fin 3), ∀ f ∈ U, act (canon 3) τ f ∈ U) : U = ⊥ ∨ U = Vg := by
  refine or_iff_not_imp_left.2 fun hne => le_antisymm hU ?_
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have huV := hU hu
  rw [Vg_eq] at huV
  obtain ⟨p, q, rfl⟩ := Submodule.mem_span_pair.1 huV
  have h12 : act (canon 3) s12 (R s12) = R 1 := by rw [act_R, show s12 * s12 = 1 by decide]
  have h11 : act (canon 3) s12 (R 1) = R s12 := by rw [act_R, mul_one]
  have h01 : act (canon 3) s01 (R 1) = -R 1 := by
    rw [act_R, mul_one, R_eq, show gz s01⁻¹ = -1 by decide, show gz (s01⁻¹ * s12) = 0 by decide]
    push_cast
    module
  have h02 : act (canon 3) s01 (R s12) = R s12 - R 1 := by
    rw [act_R, R_eq, show gz (s01 * s12)⁻¹ = -1 by decide,
      show gz ((s01 * s12)⁻¹ * s12) = 1 by decide]
    push_cast
    module
  have key : R 1 ∈ U → Vg ≤ U := fun h => by
    rw [Vg_eq, Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact h
    · have := hinv s12 _ h
      rwa [h11] at this
  apply key
  by_cases hq : q = 0
  · have hp : p ≠ 0 := fun hp => hu0 (by rw [hp, hq, zero_smul, zero_smul, add_zero])
    rw [hq, zero_smul, add_zero] at hu
    exact (Submodule.smul_mem_iff _ hp).1 hu
  · have h1 := U.add_mem hu (hinv s01 _ hu)
    have h2 : (p • R 1 + q • R s12) + act (canon 3) s01 (p • R 1 + q • R s12) =
        q • ((2 : ℂ) • R s12 - R 1) := by
      rw [map_add, map_smul, map_smul, h01, h02]
      module
    rw [h2] at h1
    have h3 := (Submodule.smul_mem_iff _ hq).1 h1
    have h4 := hinv s12 _ h3
    rw [map_sub, map_smul, h11, h12] at h4
    have h5 := U.add_mem h3 (U.smul_mem (2 : ℂ) h4)
    have h6 : ((2 : ℂ) • R s12 - R 1) + (2 : ℂ) • ((2 : ℂ) • R 1 - R s12) = (3 : ℂ) • R 1 := by
      module
    rw [h6] at h5
    exact (Submodule.smul_mem_iff _ (by norm_num)).1 h5

/-- Proof of Theorem 33 (`thm:basis`), (C): `P_3 ∩ T(NF_4)` is the direct sum of the sign module,
spanned by `St_3`, and of the two-dimensional module spanned by the renamings of `g`. -/
theorem P3_T_decomposition :
    P (canon 3) ⊓ T ((4 : ℕ) : ℕ∞) 1 = Submodule.span ℂ {St (canon 3)} ⊔ Vg ∧
      Disjoint (Submodule.span ℂ {St (canon 3)}) Vg := ⟨decomp, decomp_disjoint⟩

/-- Proof of Theorem 33 (`thm:basis`), (C): `NF_4` has no non-zero multilinear identities of degree
two. -/
theorem deg_two {x y : (Lab 1).Var} (hxy : x ≠ y) : P2 x y ⊓ T ((4 : ℕ) : ℕ∞) 1 = ⊥ := by
  refine Cyc.deg2_C (n := ((4 : ℕ) : ℕ∞)) (d := 1) (r := 1) (s := 1) hxy (Subsingleton.elim _ _)
    (Subsingleton.elim _ _) le_rfl le_rfl le_rfl ?_
  exact_mod_cast (by norm_num : 1 + 1 + 1 ≤ 4)

theorem conseq_gen (α : Equiv.Perm (Fin 3) → ℂ) :
    P (canon 3) ⊓ (Lab 1).tIdeal {poly (canon 3) α} = Submodule.span ℂ
      (Set.range fun τ : Equiv.Perm (Fin 3) => act (canon 3) τ (poly (canon 3) α)) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro f ⟨hf, hT⟩
    obtain ⟨β, rfl, -⟩ := (Cyc.mem_P_iff (by norm_num) _ f).1 hf
    have h := (Small.deg_three {α} β).1 (by rwa [Set.image_singleton])
    have hle : Submodule.span ℂ {γ | ∃ α' ∈ ({α} : Set (Equiv.Perm (Fin 3) → ℂ)),
        ∃ τ : Equiv.Perm (Fin 3), γ = fun σ => α' (τ * σ)} ≤ (Submodule.span ℂ (Set.range
          fun τ : Equiv.Perm (Fin 3) => act (canon 3) τ (poly (canon 3) α))).comap
            (Cyc.polyL (canon 3)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, rfl, τ, rfl⟩
      refine Submodule.subset_span ⟨τ⁻¹, ?_⟩
      refine (Codim.act_poly (canon 3) τ⁻¹ _).trans ?_
      rw [inv_inv]
      rfl
    exact hle h
  · rintro _ ⟨τ, rfl⟩
    refine ⟨?_, Small.act_mem (Small.isTIdeal_tIdeal _) _ _ ((Lab 1).subset_tIdeal _ rfl)⟩
    change act (canon 3) τ _ ∈ P (canon 3)
    rw [Codim.act_poly]
    exact Cyc.poly_mem (by norm_num) _ _

theorem conseq_g' : P (canon 3) ⊓ (Lab 1).tIdeal {g} = Vg := by
  have h := conseq_gen (Rc 1)
  rw [← R, R_one] at h
  exact h

theorem conseq_St' : P (canon 3) ⊓ (Lab 1).tIdeal {St (canon 3)} =
    Submodule.span ℂ {St (canon 3)} := by
  rw [St_eq, conseq_gen, ← St_eq]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨τ, rfl⟩
    change act (canon 3) τ (St (canon 3)) ∈ _
    rw [St_sign]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rintro _ rfl
    refine Submodule.subset_span ⟨1, ?_⟩
    change act (canon 3) 1 (St (canon 3)) = _
    rw [St_sign, map_one, Units.val_one, Int.cast_one, one_smul]

/-- Proof of Theorem 33 (`thm:basis`), (C): the multilinear consequences of degree three of `g` are
the linear combinations of its renamings; they form a space of dimension two. -/
theorem conseq_g : P (canon 3) ⊓ (Lab 1).tIdeal {g} = Vg ∧
    Module.finrank ℂ (P (canon 3) ⊓ (Lab 1).tIdeal {g} : Submodule ℂ ((Lab 1).F ℂ)) = 2 := by
  rw [conseq_g']
  exact ⟨rfl, Vg_finrank'⟩

/-- Proof of Theorem 33 (`thm:basis`), (C): the multilinear consequences of degree three of `St_3`
are the linear combinations of its renamings; they form a space of dimension one. -/
theorem conseq_St : P (canon 3) ⊓ (Lab 1).tIdeal {St (canon 3)} = Submodule.span ℂ
      (Set.range fun τ : Equiv.Perm (Fin 3) => act (canon 3) τ (St (canon 3))) ∧
    Module.finrank ℂ
      (P (canon 3) ⊓ (Lab 1).tIdeal {St (canon 3)} : Submodule ℂ ((Lab 1).F ℂ)) = 1 := by
  refine ⟨conseq_gen sg, ?_⟩
  rw [conseq_St']
  exact finrank_span_singleton St_ne_zero'

/-- Theorem 33 (`thm:basis`), (C): the generating set `{g, St_3}` is minimal. -/
theorem thmC_minimal : ∀ f ∈ ({g, St (canon 3)} : Set ((Lab 1).F ℂ)),
    f ∉ (Lab 1).tIdeal ({g, St (canon 3)} \ {f}) := by
  have hg : g ∈ Vg := Submodule.subset_span ⟨1, (act_g 1).trans R_one⟩
  rintro f (rfl | h) hf
  · have hf' : g ∈ (Lab 1).tIdeal {St (canon 3)} := Small.tIdeal_mono (by
      rintro h ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1) hf
    have h1 : g ∈ P (canon 3) ⊓ (Lab 1).tIdeal {St (canon 3)} := ⟨g_mem.1, hf'⟩
    rw [conseq_St'] at h1
    exact g_ne_zero (Submodule.disjoint_def.1 decomp_disjoint _ h1 hg)
  · obtain rfl : f = St (canon 3) := h
    have hf' : St (canon 3) ∈ (Lab 1).tIdeal {g} := Small.tIdeal_mono (by
      rintro h ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 h2) hf
    have h1 : St (canon 3) ∈ P (canon 3) ⊓ (Lab 1).tIdeal {g} := ⟨St_mem.1, hf'⟩
    rw [conseq_g'] at h1
    exact St_ne_zero' (Submodule.disjoint_def.1 decomp_disjoint _ (Submodule.subset_span rfl) h1)

/-! ### Degree four -/

/-- Proof of Theorem 33 (`thm:basis`), (C): the multilinear identities of degree four of `NF_4` are
the polynomials `∑_w α_w w` with `∑_w α_w = 0`. -/
theorem top_iff_four (α : Equiv.Perm (Fin 4) → ℂ) :
    poly (canon 4) α ∈ T ((4 : ℕ) : ℕ∞) 1 ↔ ∑ σ, α σ = 0 := Small.top_iff (by norm_num) _ α

/-- The elements `a, b, c, d` are pairwise distinct. -/
def Dist (a b c d : Fin 4) : Prop := a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

instance (a b c d : Fin 4) : Decidable (Dist a b c d) := by unfold Dist; infer_instance

/-- Proof of Theorem 33 (`thm:basis`), (C): the image `W(abcd)` of `[abcd]` modulo `J`. -/
noncomputable def W (a b c d : Fin 4) : (Lab 1).F ℂ ⧸ J4 :=
  J4.mkQ (X a * (X b * (X c * X d)))

/-- Proof of Theorem 33 (`thm:basis`), (C): the space `Q = P_4 / (P_4 ∩ J)`, as the image of `P_4`
modulo `J`. -/
noncomputable def Q : Submodule ℂ ((Lab 1).F ℂ ⧸ J4) := (P (canon 4)).map J4.mkQ

theorem four_sub (α : Equiv.Perm (Fin 3) → ℂ) (i : Fin 3) :
    ∑ σ, α σ * (4 - (Der.pos σ i : ℂ)) = 4 * ∑ σ, α σ - ∑ σ, α σ * (Der.pos σ i : ℂ) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem four_iff (α : Equiv.Perm (Fin 3) → ℂ) :
    (∀ i, ∑ σ, α σ * (4 - (Der.pos σ i : ℂ)) = 0) ↔
      ∀ i, ∑ σ, α σ * (Der.pos σ i : ℂ) = 0 := by
  have h6 := six_sum α
  constructor
  · intro h i
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have hi := h i
    rw [four_sub] at h0 h1 h2 hi
    linear_combination -hi + 2 / 3 * (h0 + h1 + h2 - h6)
  · intro h i
    rw [four_sub, h i, sum_of_pos α h, mul_zero, sub_zero]

theorem isTIdeal_J4 : (Lab 1).IsTIdeal J4 := Small.isTIdeal_tIdeal _

theorem P3_T_le : P (canon 3) ⊓ T ((4 : ℕ) : ℕ∞) 1 ≤ J4 := by
  have hg : g ∈ J4 := (Lab 1).subset_tIdeal _ (Or.inl rfl)
  have hS : St (canon 3) ∈ J4 := (Lab 1).subset_tIdeal _ (Or.inr rfl)
  rw [decomp]
  refine sup_le (Submodule.span_le.2 (by rintro _ rfl; exact hS)) (Submodule.span_le.2 ?_)
  rintro _ ⟨τ, rfl⟩
  exact Small.act_mem isTIdeal_J4 _ _ hg

theorem poly_mem_J4 (y : Fin 3 ↪ (Lab 1).Var) {α : Equiv.Perm (Fin 3) → ℂ}
    (h : ∀ i, ∑ σ, α σ * (Der.pos σ i : ℂ) = 0) : poly y α ∈ J4 := by
  rw [← Small.sub_poly (by norm_num) (canon 3) y α]
  exact Small.sub_mem isTIdeal_J4 _ (P3_T_le (poly_mem_T h))

theorem T_iff_any (y : Fin 3 ↪ (Lab 1).Var) (α : Equiv.Perm (Fin 3) → ℂ) :
    poly y α ∈ T ((4 : ℕ) : ℕ∞) 1 ↔ ∀ i, ∑ σ, α σ * (Der.pos σ i : ℂ) = 0 := by
  rw [Der.thmB_iff (n := 4) (m := 3) (by norm_num) rfl]
  exact ⟨fun h => h.1, fun h => ⟨h, sum_of_pos α h⟩⟩

theorem four_surj (z : Fin 3 → ℂ) :
    ∃ α : Equiv.Perm (Fin 3) → ℂ, ∀ i, ∑ σ, α σ * (4 - (Der.pos σ i : ℂ)) = z i := by
  obtain ⟨α, h⟩ := pos_surjective fun i => 2 / 3 * (z 0 + z 1 + z 2) - z i
  refine ⟨α, fun i => ?_⟩
  have h6 := six_sum α
  rw [h, h, h] at h6
  rw [four_sub, h i]
  linear_combination 2 / 3 * h6

/-- Proof of Theorem 33 (`thm:basis`), (C), Step 1: the map
`P_3(a, b, c) → ℂ^3`, `w ↦ (4 - pos_w(a), 4 - pos_w(b), 4 - pos_w(c))`, is surjective, and its
kernel is `P_3 ∩ T(NF_4) ⊆ J`. -/
theorem step1_map (x : Fin 3 ↪ Fin 4) :
    (∀ z : Fin 3 → ℂ, ∃ α : Equiv.Perm (Fin 3) → ℂ,
      ∀ i, ∑ σ, α σ * (4 - (Der.pos σ i : ℂ)) = z i) ∧
    (∀ α : Equiv.Perm (Fin 3) → ℂ, (∀ i, ∑ σ, α σ * (4 - (Der.pos σ i : ℂ)) = 0) ↔
      poly (x.trans (canon 4)) α ∈ T ((4 : ℕ) : ℕ∞) 1) ∧
    P (x.trans (canon 4)) ⊓ T ((4 : ℕ) : ℕ∞) 1 ≤ J4 := by
  refine ⟨four_surj, fun α => (four_iff α).trans (T_iff_any _ α).symm, ?_⟩
  rintro f ⟨hf, hT⟩
  obtain ⟨α, rfl, -⟩ := (Cyc.mem_P_iff (by norm_num) _ f).1 hf
  exact poly_mem_J4 _ ((T_iff_any _ α).1 hT)

theorem word_mono {a b c d : Fin 4} (h : Dist a b c d) :
    ∃ σ : Equiv.Perm (Fin 4), X a * (X b * (X c * X d)) = mono (canon 4) σ := by
  have hi : Function.Injective ![a, b, c, d] := by
    revert a b c d
    decide
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hi), rfl⟩

theorem mono_word (σ : Equiv.Perm (Fin 4)) : ∃ a b c d, Dist a b c d ∧
    mono (canon 4) σ = X a * (X b * (X c * X d)) := by
  refine ⟨σ 0, σ 1, σ 2, σ 3, ?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact σ.injective.ne (by decide)

theorem W_mem {a b c d : Fin 4} (h : Dist a b c d) : W a b c d ∈ Q := by
  obtain ⟨σ, hσ⟩ := word_mono h
  refine Submodule.mem_map.2 ⟨_, ?_, rfl⟩
  rw [hσ, Small.mono_eq_poly]
  exact Cyc.poly_mem (by norm_num) _ _

/-- The map `h ↦ d h`, `P_3 → F/J`. -/
noncomputable def H (d : Fin 4) (y : Fin 3 ↪ (Lab 1).Var) :
    (Equiv.Perm (Fin 3) → ℂ) →ₗ[ℂ] (Lab 1).F ℂ ⧸ J4 :=
  J4.mkQ ∘ₗ LinearMap.mulLeft ℂ (X d) ∘ₗ Cyc.polyL y

theorem H_apply (d : Fin 4) (y : Fin 3 ↪ (Lab 1).Var) (α : Equiv.Perm (Fin 3) → ℂ) :
    H d y α = J4.mkQ (X d * poly y α) := rfl

theorem H_zero (d : Fin 4) (y : Fin 3 ↪ (Lab 1).Var) (α : Equiv.Perm (Fin 3) → ℂ)
    (h : ∀ i, ∑ σ, α σ * (4 - (Der.pos σ i : ℂ)) = 0) : H d y α = 0 := by
  rw [H_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact isTIdeal_J4.mul_left _ _ (poly_mem_J4 y ((four_iff α).1 h))

/-- The map `w ↦ (4 - pos_w(x_i))_i`. -/
noncomputable def V4 (i : Fin 3) : (Equiv.Perm (Fin 3) → ℂ) →ₗ[ℂ] ℂ :=
  Fintype.linearCombination ℂ fun σ => 4 - (Der.pos σ i : ℂ)

theorem V4_apply (i : Fin 3) (α : Equiv.Perm (Fin 3) → ℂ) :
    V4 i α = ∑ σ, α σ * (4 - (Der.pos σ i : ℂ)) := rfl

theorem V4_shift (τ : Equiv.Perm (Fin 3)) (α : Equiv.Perm (Fin 3) → ℂ) (i : Fin 3) :
    V4 (τ i) (fun σ => α (τ⁻¹ * σ)) = V4 i α := by
  rw [V4_apply, V4_apply, four_sub, four_sub, pos_shift]
  congr 2
  exact Equiv.sum_comp (Equiv.mulLeft τ⁻¹) α

theorem poly_reindex (x y : Fin 3 ↪ (Lab 1).Var) (τ : Equiv.Perm (Fin 3))
    (h : ∀ i, x i = y (τ i)) (α : Equiv.Perm (Fin 3) → ℂ) :
    poly x α = poly y fun σ => α (τ⁻¹ * σ) := by
  rw [poly, poly, ← Equiv.sum_comp (Equiv.mulLeft τ) fun σ => α (τ⁻¹ * σ) • mono y σ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change _ = α (τ⁻¹ * (τ * σ)) • mono y (τ * σ)
  rw [inv_mul_cancel_left, mono, mono]
  congr 2
  exact funext fun j => h (σ j)

theorem H_mem {d : Fin 4} {x : Fin 3 ↪ Fin 4} (hx : ∀ i, x i ≠ d)
    (α : Equiv.Perm (Fin 3) → ℂ) : H d (x.trans (canon 4)) α ∈ Q := by
  rw [H_apply, poly, Finset.mul_sum, map_sum]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [mul_smul_comm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have h : Dist d (x (σ 0)) (x (σ 1)) (x (σ 2)) :=
    ⟨(hx _).symm, (hx _).symm, (hx _).symm, x.injective.ne (σ.injective.ne (by decide)),
      x.injective.ne (σ.injective.ne (by decide)), x.injective.ne (σ.injective.ne (by decide))⟩
  exact W_mem h

/-- An enumeration of the elements different from `d`. -/
def en (d : Fin 4) : Fin 3 ↪ Fin 4 := ⟨d.succAbove, Fin.succAbove_right_injective⟩

theorem en_ne (d : Fin 4) (i : Fin 3) : en d i ≠ d := Fin.succAbove_ne d i

theorem exists_perm {d : Fin 4} {x : Fin 3 ↪ Fin 4} (hx : ∀ i, x i ≠ d) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ i, x i = en d (τ i) := by
  choose t ht using fun i => Fin.exists_succAbove_eq (hx i)
  have hi : Function.Injective t := fun i j h => x.injective (by rw [← ht i, ← ht j, h])
  exact ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.1 hi), fun i => (ht i).symm⟩

theorem exists_factor : ∃ f : Fin 4 → Fin 4 → (Lab 1).F ℂ ⧸ J4,
    (∀ (x : Fin 3 ↪ Fin 4) (d : Fin 4), (∀ i, x i ≠ d) → ∀ α : Equiv.Perm (Fin 3) → ℂ,
      H d (x.trans (canon 4)) α = ∑ i, V4 i α • f d (x i)) ∧
    ∀ a b, a ≠ b → f a b ∈ Q := by
  choose δ hδ using fun i : Fin 3 => four_surj (Pi.single i 1)
  let f : Fin 4 → Fin 4 → (Lab 1).F ℂ ⧸ J4 := fun d a =>
    ∑ i, if en d i = a then H d ((en d).trans (canon 4)) (δ i) else 0
  have hf : ∀ d i, f d (en d i) = H d ((en d).trans (canon 4)) (δ i) := fun d i => by
    refine (Finset.sum_eq_single i (fun j _ hj => ite_eq_right ((en d).injective.ne hj))
      (fun h => absurd (Finset.mem_univ _) h)).trans (ite_eq_left rfl)
  have h0 : ∀ d α, H d ((en d).trans (canon 4)) α = ∑ i, V4 i α • f d (en d i) := fun d α => by
    have h1 := H_zero d ((en d).trans (canon 4)) (α - ∑ i, V4 i α • δ i) fun j => by
      rw [← V4_apply, map_sub, map_sum, sub_eq_zero]
      refine ((Finset.sum_eq_single j (fun i _ hi => ?_)
        (fun h => absurd (Finset.mem_univ _) h)).trans ?_).symm
      · rw [map_smul, V4_apply j, hδ, Pi.single_eq_of_ne hi.symm, smul_zero]
      · rw [map_smul, V4_apply j (δ j), hδ, Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [map_sub, map_sum, sub_eq_zero] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hf]
  refine ⟨f, fun x d hx α => ?_, fun a b hab => ?_⟩
  · obtain ⟨τ, hτ⟩ := exists_perm hx
    have h1 : H d (x.trans (canon 4)) α =
        H d ((en d).trans (canon 4)) fun σ => α (τ⁻¹ * σ) := by
      rw [H_apply, H_apply, poly_reindex _ ((en d).trans (canon 4)) τ
        fun i => congrArg (canon 4) (hτ i)]
    rw [h1, h0, ← Equiv.sum_comp τ]
    exact Finset.sum_congr rfl fun i _ => by rw [V4_shift, ← hτ]
  · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hab.symm
    have h1 : f a b = H a ((en a).trans (canon 4)) (δ i) := by
      rw [← hf, ← hi]
      rfl
    rw [h1]
    exact H_mem (en_ne a) _

theorem V4_one : V4 0 (Pi.single 1 1) = 3 ∧ V4 1 (Pi.single 1 1) = 2 ∧
    V4 2 (Pi.single 1 1) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [V4, Fintype.linearCombination_apply_single, one_smul]
  · rw [show Der.pos (1 : Equiv.Perm (Fin 3)) 0 = 1 by decide]
    norm_num
  · rw [show Der.pos (1 : Equiv.Perm (Fin 3)) 1 = 2 by decide]
    norm_num
  · rw [show Der.pos (1 : Equiv.Perm (Fin 3)) 2 = 3 by decide]
    norm_num

/-- Proof of Theorem 33 (`thm:basis`), (C), Step 1: the maps `P_3(a, b, c) → Q`, `h ↦ d h`, factor
through `ℂ^3`; `f_{da}, f_{db}, f_{dc}` are the images of the standard basis vectors, and
`W(dabc) = 3 f_{da} + 2 f_{db} + f_{dc}` for all pairwise distinct `a, b, c, d`. The space `Q` is
spanned by the elements `f_{ab}`, `a ≠ b`. -/
theorem step1_factor : ∃ f : Fin 4 → Fin 4 → (Lab 1).F ℂ ⧸ J4,
    (∀ (x : Fin 3 ↪ Fin 4) (d : Fin 4), (∀ i, x i ≠ d) → ∀ α : Equiv.Perm (Fin 3) → ℂ,
      J4.mkQ (X d * poly (x.trans (canon 4)) α) =
        ∑ i, (∑ σ, α σ * (4 - (Der.pos σ i : ℂ))) • f d (x i)) ∧
    (∀ d a b c, Dist d a b c → W d a b c = (3 : ℂ) • f d a + (2 : ℂ) • f d b + f d c) ∧
    Submodule.span ℂ {q | ∃ a b, a ≠ b ∧ q = f a b} = Q := by
  obtain ⟨f, h1, h2⟩ := exists_factor
  have h3 : ∀ d a b c, Dist d a b c →
      W d a b c = (3 : ℂ) • f d a + (2 : ℂ) • f d b + f d c := fun d a b c h => by
    have hi : Function.Injective ![a, b, c] ∧ ∀ i, ![a, b, c] i ≠ d := by
      revert d a b c
      decide
    have h4 := h1 ⟨![a, b, c], hi.1⟩ d hi.2 (Pi.single 1 1)
    rw [H_apply, ← Small.mono_eq_poly, Fin.sum_univ_three, V4_one.1, V4_one.2.1, V4_one.2.2,
      one_smul] at h4
    exact h4
  refine ⟨f, h1, h3, le_antisymm (Submodule.span_le.2 ?_) ?_⟩
  · rintro _ ⟨a, b, hab, rfl⟩
    exact h2 a b hab
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨α, rfl, -⟩ := (Cyc.mem_P_iff (by norm_num) _ p).1 hp
    rw [poly, map_sum]
    refine Submodule.sum_mem _ fun σ _ => ?_
    obtain ⟨a, b, c, d, h, hσ⟩ := mono_word σ
    have h4 : J4.mkQ (mono (canon 4) σ) = W a b c d := by rw [hσ, W]
    rw [map_smul, h4, h3 a b c d h]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b, h.1, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, c, h.2.1, rfl⟩)))
      (Submodule.subset_span ⟨a, d, h.2.2.1, rfl⟩))

/-- Proof of Theorem 33 (`thm:basis`), (C), Step 2: the products in a Zinbiel algebra. -/
theorem step2_products {A : Type*} [NonUnitalNonAssocRing A] (hA : IsZinbiel A) (a b c d : A) :
    (a * d) * (b * c) = a * (d * (b * c)) + a * (b * (c * d)) + a * (b * (d * c)) ∧
    b * ((a * d) * c) = b * (a * (d * c)) + b * (a * (c * d)) ∧
    c * ((a * d) * b) = c * (a * (d * b)) + c * (a * (b * d)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hA a d (b * c), hA b c d]
    simp only [mul_add]
    abel
  · rw [hA a d c]
    simp only [mul_add]
  · rw [hA a d b]
    simp only [mul_add]

/-- Proof of Theorem 33 (`thm:basis`), (C), Step 2: `g(u, v, w) ∈ J`; for `u = ad`, `v = b`,
`w = c` this is `(ad)(bc) - b((ad)c) - c((ad)b) + c(b(ad)) ∈ J`. -/
theorem step2_mem (u v w : (Lab 1).F ℂ) :
    u * (v * w) - v * (u * w) - w * (u * v) + w * (v * u) ∈ J4 := by
  let a : (Lab 1).Var → (Lab 1).F ℂ := fun z => if z.2 = 0 then u else if z.2 = 1 then v else w
  have h := Small.sub_mem isTIdeal_J4 a ((Lab 1).subset_tIdeal _ (Or.inl rfl) : g ∈ J4)
  have hg : g = mono (canon 3) 1 - mono (canon 3) s01 - mono (canon 3) c312 +
      mono (canon 3) s02 := rfl
  rw [hg, map_add, map_sub, map_sub, mono, mono, mono, mono, Der.evalLin_word', Der.evalLin_word',
    Der.evalLin_word', Der.evalLin_word'] at h
  exact h

/-- Proof of Theorem 33 (`thm:basis`), (C), Step 2, equation (`eq:nf4`):
`8f_{ab} + 4f_{ac} + 6f_{ad} - 6f_{ba} - 3f_{bc} - 3f_{bd} - 4f_{ca} - 2f_{cd} = 0` for all pairwise
distinct `a, b, c, d`. -/
def Rel {M : Type*} [AddCommGroup M] [Module ℂ M] (f : Fin 4 → Fin 4 → M) : Prop :=
  ∀ a b c d, Dist a b c d → (8 : ℂ) • f a b + (4 : ℂ) • f a c + (6 : ℂ) • f a d - (6 : ℂ) • f b a -
    (3 : ℂ) • f b c - (3 : ℂ) • f b d - (4 : ℂ) • f c a - (2 : ℂ) • f c d = 0

theorem dist_perms : ∀ a b c d, Dist a b c d → Dist a d b c ∧ Dist a b d c ∧ Dist b a d c ∧
    Dist b a c d ∧ Dist c a d b ∧ Dist c a b d ∧ Dist c b a d := by decide

/-- Proof of Theorem 33 (`thm:basis`), (C), Step 2: equation (`eq:nf4`) holds. -/
theorem step2_rel (f : Fin 4 → Fin 4 → (Lab 1).F ℂ ⧸ J4)
    (hf : ∀ d a b c, Dist d a b c → W d a b c = (3 : ℂ) • f d a + (2 : ℂ) • f d b + f d c) :
    Rel f := by
  intro a b c d h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := dist_perms a b c d h
  obtain ⟨p1, p2, p3⟩ := step2_products Small.isZinbiel_F (X a) (X b) (X c) (X d)
  have h0 := step2_mem (X a * X d) (X b) (X c)
  rw [p1, p2, p3, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply] at h0
  simp only [map_add, map_sub] at h0
  change W a d b c + W a b c d + W a b d c - (W b a d c + W b a c d) - (W c a d b + W c a b d) +
    W c b a d = 0 at h0
  rw [hf _ _ _ _ h, hf _ _ _ _ h1, hf _ _ _ _ h2, hf _ _ _ _ h3, hf _ _ _ _ h4, hf _ _ _ _ h5,
    hf _ _ _ _ h6, hf _ _ _ _ h7] at h0
  linear_combination (norm := module) h0

section Step3

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Proof of Theorem 33 (`thm:basis`), (C), Step 3: `r_a = ∑_{b ≠ a} f_{ab}`. -/
def r (f : Fin 4 → Fin 4 → M) (a : Fin 4) : M := ∑ b with b ≠ a, f a b

/-- Proof of Theorem 33 (`thm:basis`), (C), Step 3: `k_a = ∑_{b ≠ a} f_{ba}`. -/
def k (f : Fin 4 → Fin 4 → M) (a : Fin 4) : M := ∑ b with b ≠ a, f b a

/-- Proof of Theorem 33 (`thm:basis`), (C), Step 3: `S = ∑_{a ≠ b} f_{ab}`. -/
def S (f : Fin 4 → Fin 4 → M) : M := ∑ p : Fin 4 × Fin 4 with p.1 ≠ p.2, f p.1 p.2

variable {f : Fin 4 → Fin 4 → M}

theorem univ_four : ∀ a b c d : Fin 4, Dist a b c d →
    (Finset.univ.filter (· ≠ a) = {b, c, d} ∧ b ∉ ({c, d} : Finset (Fin 4)) ∧
      c ∉ ({d} : Finset (Fin 4))) ∧ Finset.univ = ({a, b, c, d} : Finset (Fin 4)) ∧
      a ∉ ({b, c, d} : Finset (Fin 4)) := by decide

theorem dist_more : ∀ a b c d : Fin 4, Dist a b c d → Dist a b d c ∧ Dist b a c d ∧ Dist a c b d ∧
    Dist a d b c ∧ Dist c d a b ∧ Dist c a b d ∧ Dist d a b c := by decide

theorem dist_ex : ∀ a b : Fin 4, a ≠ b → ∃ c d, Dist a b c d := by decide

theorem dist_ex' : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ∃ d, Dist a b c d := by decide

omit [Module ℂ M] in
theorem r_eq (f : Fin 4 → Fin 4 → M) {a b c d : Fin 4} (h : Dist a b c d) :
    r f a = f a b + (f a c + f a d) := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := univ_four a b c d h
  rw [r, h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]

omit [Module ℂ M] in
theorem k_eq (f : Fin 4 → Fin 4 → M) {a b c d : Fin 4} (h : Dist a b c d) :
    k f a = f b a + (f c a + f d a) := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := univ_four a b c d h
  rw [k, h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]

omit [Module ℂ M] in
theorem S_eq (f : Fin 4 → Fin 4 → M) {a b c d : Fin 4} (h : Dist a b c d) :
    S f = r f a + (r f b + (r f c + r f d)) := by
  obtain ⟨⟨-, h2, h3⟩, h4, h5⟩ := univ_four a b c d h
  have h6 : S f = ∑ a, r f a := by
    rw [S, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [r, Finset.sum_filter]
    exact Finset.sum_congr rfl fun b _ => by simp only [ne_comm]
  rw [h6, h4, Finset.sum_insert h5, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton]

omit [Module ℂ M] in
theorem S_eq' (f : Fin 4 → Fin 4 → M) {a b c d : Fin 4} (h : Dist a b c d) :
    S f = f a b + f a c + f a d + f b a + f b c + f b d + f c a + f c b + f c d + f d a + f d b +
      f d c := by
  obtain ⟨-, h2, -, -, -, h3, h4⟩ := dist_more a b c d h
  rw [S_eq f h, r_eq f h, r_eq f h2, r_eq f h3, r_eq f h4]
  abel

/-- Proof of Theorem 33 (`thm:basis`), (C), Step 3, equation (`eq:nf4b`). -/
theorem step3_b (hf : Rel f) {a b c d : Fin 4} (h : Dist a b c d) :
    (6 : ℂ) • f a b - (2 : ℂ) • f b a + (10 : ℂ) • r f a - (6 : ℂ) • r f b - (4 : ℂ) • k f a =
      (2 : ℂ) • (f c d + f d c) := by
  obtain ⟨h1, h2, -⟩ := dist_more a b c d h
  rw [r_eq f h, r_eq f h2, k_eq f h]
  linear_combination (norm := module) hf _ _ _ _ h + hf _ _ _ _ h1

/-- Proof of Theorem 33 (`thm:basis`), (C), Step 3: the sum of (`eq:nf4b`) over `b ≠ a`. -/
theorem step3_sum (hf : Rel f) (a : Fin 4) :
    (42 : ℂ) • r f a - (14 : ℂ) • k f a - (6 : ℂ) • S f = (2 : ℂ) • (S f - r f a - k f a) ∧
      (11 : ℂ) • r f a - (3 : ℂ) • k f a = (2 : ℂ) • S f := by
  obtain ⟨b, hb⟩ : ∃ b, a ≠ b := by revert a; decide
  obtain ⟨c, d, h⟩ := dist_ex a b hb
  obtain ⟨-, -, h1, h2, -⟩ := dist_more a b c d h
  have e1 := step3_b hf h
  have e2 := step3_b hf h1
  have e3 := step3_b hf h2
  have e4 := S_eq f h
  have e5 := S_eq' f h
  have e6 := r_eq f h
  have e7 := k_eq f h
  have key : (42 : ℂ) • r f a - (14 : ℂ) • k f a - (6 : ℂ) • S f =
      (2 : ℂ) • (S f - r f a - k f a) := by
    linear_combination (norm := module) e1 + e2 + e3 - (6 : ℂ) • e4 - (2 : ℂ) • e5 + (8 : ℂ) • e6
  exact ⟨key, by linear_combination (norm := module) (1 / 4 : ℂ) • key⟩

/-- Proof of Theorem 33 (`thm:basis`), (C), Step 3: the difference of (`eq:nf4b`) and the same
relation with `a` and `b` interchanged. -/
theorem step3_diff (hf : Rel f) {a b : Fin 4} (h : a ≠ b) :
    (2 : ℂ) • (f a b - f b a) = (k f a - k f b) - (4 : ℂ) • (r f a - r f b) := by
  obtain ⟨c, d, h1⟩ := dist_ex a b h
  obtain ⟨-, h2, -⟩ := dist_more a b c d h1
  linear_combination (norm := module) (1 / 4 : ℂ) • step3_b hf h1 - (1 / 4 : ℂ) • step3_b hf h2

/-- Proof of Theorem 33 (`thm:basis`), (C), Step 3: `6 r_a - 2 k_a = S`. -/
theorem step3_six (hf : Rel f) (a : Fin 4) : (6 : ℂ) • r f a - (2 : ℂ) • k f a = S f := by
  obtain ⟨b, hb⟩ : ∃ b, a ≠ b := by revert a; decide
  obtain ⟨c, d, h⟩ := dist_ex a b hb
  have e1 := step3_diff hf h.1
  have e2 := step3_diff hf h.2.1
  have e3 := step3_diff hf h.2.2.1
  have e4 := S_eq f h
  have e5 := S_eq' f h
  have e6 := r_eq f h
  have e7 := k_eq f h
  obtain ⟨-, h2, -, -, -, h3, h4⟩ := dist_more a b c d h
  have e8 := k_eq f h2
  have e9 := k_eq f h3
  have e10 := k_eq f h4
  linear_combination (norm := module) (1 / 3 : ℂ) • (e1 + e2 + e3 + (2 : ℂ) • e6 -
    (3 : ℂ) • e7 - (4 : ℂ) • e4 + e5 - e8 - e9 - e10)

/-- Proof of Theorem 33 (`thm:basis`), (C), Step 3: `r_a = k_a = S/4`. -/
theorem step3_quarter (hf : Rel f) (a : Fin 4) :
    r f a = (1 / 4 : ℂ) • S f ∧ k f a = (1 / 4 : ℂ) • S f := by
  have h1 := (step3_sum hf a).2
  have h2 := step3_six hf a
  exact ⟨by linear_combination (norm := module) (1 / 2 : ℂ) • h1 - (3 / 4 : ℂ) • h2,
    by linear_combination (norm := module) (3 / 2 : ℂ) • h1 - (11 / 4 : ℂ) • h2⟩

/-- Proof of Theorem 33 (`thm:basis`), (C), Step 3: `f_{ab} = f_{ba}`. -/
theorem step3_symm (hf : Rel f) {a b : Fin 4} (h : a ≠ b) : f a b = f b a := by
  obtain ⟨a1, a2⟩ := step3_quarter hf a
  obtain ⟨b1, b2⟩ := step3_quarter hf b
  linear_combination (norm := module) (1 / 2 : ℂ) • step3_diff hf h + (1 / 2 : ℂ) • a2 -
    (1 / 2 : ℂ) • b2 - (2 : ℂ) • a1 + (2 : ℂ) • b1

theorem opp (hf : Rel f) {a b c d : Fin 4} (h : Dist a b c d) : f a b = f c d := by
  obtain ⟨-, h1, -⟩ := dist_more a b c d h
  obtain ⟨a1, a2⟩ := step3_quarter hf a
  obtain ⟨b1, b2⟩ := step3_quarter hf b
  have s1 := step3_symm hf h.1
  have s2 := step3_symm hf h.2.2.2.2.2
  linear_combination (norm := module) (1 / 8 : ℂ) • step3_b hf h + (1 / 8 : ℂ) • step3_b hf h1 -
    (1 / 2 : ℂ) • a1 - (1 / 2 : ℂ) • b1 + (1 / 2 : ℂ) • a2 + (1 / 2 : ℂ) • b2 +
    (1 / 2 : ℂ) • s1 - (1 / 2 : ℂ) • s2

/-- Proof of Theorem 33 (`thm:basis`), (C), Step 3: `f_{ab} = f_{cd}`; so
`f_{ab} = f_{ba} = f_{cd} = f_{dc} = p`, `f_{ac} = f_{ca} = f_{bd} = f_{db} = q`,
`f_{ad} = f_{da} = f_{bc} = f_{cb} = s`. -/
theorem step3_opposite (hf : Rel f) {a b c d : Fin 4} (h : Dist a b c d) :
    (f a b = f b a ∧ f a b = f c d ∧ f a b = f d c) ∧
    (f a c = f c a ∧ f a c = f b d ∧ f a c = f d b) ∧
    (f a d = f d a ∧ f a d = f b c ∧ f a d = f c b) := by
  obtain ⟨-, -, h1, h2, -⟩ := dist_more a b c d h
  have h' := h
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h'
  exact ⟨⟨step3_symm hf n1, opp hf h, (opp hf h).trans (step3_symm hf n6)⟩,
    ⟨step3_symm hf n2, opp hf h1, (opp hf h1).trans (step3_symm hf n5)⟩,
    ⟨step3_symm hf n3, opp hf h2, (opp hf h2).trans (step3_symm hf n4)⟩⟩

/-- Proof of Theorem 33 (`thm:basis`), (C), Step 3: `3(s - q) = 0` and `3(s - p) = 0`. -/
theorem step3_three (hf : Rel f) {a b c d : Fin 4} (h : Dist a b c d) :
    (3 : ℂ) • (f a d - f a c) = 0 ∧ (3 : ℂ) • (f a d - f a b) = 0 := by
  obtain ⟨-, -, h1, -⟩ := dist_more a b c d h
  obtain ⟨⟨p1, p2, p3⟩, ⟨q1, q2, q3⟩, s1, s2, s3⟩ := step3_opposite hf h
  constructor
  · linear_combination (norm := module) hf _ _ _ _ h - (6 : ℂ) • p1 - (3 : ℂ) • s2 - (3 : ℂ) • q2 -
      (4 : ℂ) • q1 - (2 : ℂ) • p2
  · linear_combination (norm := module) hf _ _ _ _ h1 - (6 : ℂ) • q1 - (3 : ℂ) • s3 - (3 : ℂ) • p2 -
      (4 : ℂ) • p1 - (2 : ℂ) • q2

theorem star (hf : Rel f) {a b c : Fin 4} (h : a ≠ b) (h' : a ≠ c) : f a b = f a c := by
  rcases eq_or_ne b c with rfl | hbc
  · rfl
  obtain ⟨d, hd⟩ := dist_ex' a b c h h' hbc
  obtain ⟨h1, h2⟩ := step3_three hf hd
  linear_combination (norm := module) (1 / 3 : ℂ) • h1 - (1 / 3 : ℂ) • h2

/-- Proof of Theorem 33 (`thm:basis`), (C), Step 3: all `f_{ab}`, `a ≠ b`, are equal. -/
theorem step3_all (hf : Rel f) {a b c d : Fin 4} (h : a ≠ b) (h' : c ≠ d) : f a b = f c d := by
  rcases eq_or_ne a c with rfl | hac
  · exact star hf h h'
  · exact (star hf h hac).trans ((step3_symm hf hac).trans (star hf hac.symm h'))

end Step3

/-- Proof of Theorem 33 (`thm:basis`), (C): all `W(abcd)` coincide. -/
theorem W_eq {a b c d a' b' c' d' : Fin 4} (h : Dist a b c d) (h' : Dist a' b' c' d') :
    W a b c d = W a' b' c' d' := by
  obtain ⟨f, -, h1, -⟩ := step1_factor
  have hf := step2_rel f h1
  rw [h1 _ _ _ _ h, h1 _ _ _ _ h', step3_all hf h.1 h'.1, step3_all hf h.2.1 h'.2.1,
    step3_all hf h.2.2.1 h'.2.2.1]

/-- Proof of Theorem 33 (`thm:basis`), (C): the multilinear identities of degree four of `NF_4` lie
in `J`. -/
theorem P4_T_le : P (canon 4) ⊓ T ((4 : ℕ) : ℕ∞) 1 ≤ J4 := by
  rintro p ⟨hp, hT⟩
  obtain ⟨α, rfl, -⟩ := (Cyc.mem_P_iff (by norm_num) _ p).1 hp
  have h0 := (top_iff_four α).1 hT
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, poly, map_sum]
  have h1 : ∀ σ, J4.mkQ (α σ • mono (canon 4) σ) = α σ • W 0 1 2 3 := fun σ => by
    obtain ⟨a, b, c, d, h, hσ⟩ := mono_word σ
    rw [map_smul, hσ, ← W, W_eq h (by decide : Dist 0 1 2 3)]
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, ← Finset.sum_smul, h0, zero_smul]

/-- Theorem 33 (`thm:basis`), (C): `T(NF_4) = ⟨g, St_3⟩^T`. -/
theorem thmC_gen : T ((4 : ℕ) : ℕ∞) 1 = (Lab 1).tIdeal {g, St (canon 3)} := by
  change _ = J4
  refine le_antisymm ?_ ((Lab 1).tIdeal_le (Small.isTIdeal_T _) ?_)
  · rw [Small.thmB_gen (by norm_num)]
    refine (Lab 1).tIdeal_le isTIdeal_J4 fun f hf => ?_
    obtain ⟨m, h2, hm, hfm, hT⟩ := (Small.genB_iff (by norm_num) f).1 hf
    obtain rfl | rfl | rfl : m = 2 ∨ m = 3 ∨ m = 4 := by omega
    · have h : f ∈ P2 (canon 2 0) (canon 2 1) ⊓ T ((4 : ℕ) : ℕ∞) 1 := by
        rw [Cyc.P2_eq]
        exact ⟨hfm, hT⟩
      rw [deg_two ((canon 2).injective.ne (by decide)), Submodule.mem_bot] at h
      rw [h]
      exact Submodule.zero_mem _
    · exact P3_T_le ⟨hfm, hT⟩
    · exact P4_T_le ⟨hfm, hT⟩
  · rintro _ (rfl | rfl)
    · exact g_mem.2
    · exact St_mem.2

end NF4

end ZinbielGradedIdentities
