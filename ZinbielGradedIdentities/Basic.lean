/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.Ukt.SuperNull

/-!
# Zinbiel superalgebras and right-normed products (Section 1.1)

The definitions of a superalgebra, of a Zinbiel (super)algebra, of the powers `Z^k` and of a
null-filiform (super)algebra are taken from the formalization of [ukt]
(`ZinbielGradedIdentities.Ukt.Basic`). This file contains the operation `y ⋆ z`, the right-normed
products `[y₁ y₂ ⋯ y_m]` and the general statements of Section 1.1 about them.
-/

open Module
open ZinbielGradings (IsGrading IsGradedSubspace IsZinbiel koszulSign IsSuperalgebra
  IsZinbielSuperalgebra trivialParity leftPow IsNullFiliform)

namespace ZinbielGradedIdentities

/-- The sign in (eq:superid) is `(-1)^{|y||z|}`. -/
theorem koszulSign_eq_pow : ∀ i j : ZMod 2, koszulSign i j = (-1) ^ (i.val * j.val) := by decide

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- `y ⋆ z = yz + (-1)^{|y||z|} zy` for homogeneous `y`, `z` of parities `j`, `k`. -/
def star (j k : ZMod 2) (y z : A) : A := y * z + koszulSign j k • (z * y)

/-- Section 1.1: the identity (eq:superid) reads `(xy)z = x(y ⋆ z)`. -/
theorem isZinbielSuperalgebra_iff_star {P : ZMod 2 → Submodule K A} :
    IsZinbielSuperalgebra P ↔ IsSuperalgebra P ∧ ∀ i j k x y z, x ∈ P i → y ∈ P j → z ∈ P k →
      x * y * z = x * star j k y z := by
  have h : ∀ (j k : ZMod 2) (x y z : A),
      x * star j k y z = x * (y * z) + koszulSign j k • (x * (z * y)) := fun j k x y z => by
    rw [star, mul_add, mul_smul_comm]
  exact ⟨fun hP => ⟨hP.isSuperalgebra, fun i j k x y z hx hy hz => by rw [h, hP.zinbiel hx hy hz]⟩,
    fun hP => ⟨hP.1, fun {i j k x y z} hx hy hz => by rw [hP.2 i j k x y z hx hy hz, h]⟩⟩

/-- A superalgebra with zero odd part is all even. -/
theorem eq_trivialParity_of_odd_eq_bot {P : ZMod 2 → Submodule K A} (hP : IsSuperalgebra P)
    (h : P 1 = ⊥) : P = trivialParity K A := by
  have h01 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have h0 : P 0 = ⊤ := by
    rw [eq_top_iff, ← hP.iSup_eq_top, iSup_le_iff]
    intro i
    rcases h01 i with rfl | rfl
    · exact le_rfl
    · rw [h]; exact bot_le
  funext i
  rcases h01 i with rfl | rfl
  · simp [trivialParity, h0]
  · simp [trivialParity, h]

/-- Section 1.1: a Zinbiel algebra is a Zinbiel superalgebra with zero odd part. -/
theorem isZinbiel_iff_superalgebra_odd_eq_bot :
    IsZinbiel A ↔ ∃ P : ZMod 2 → Submodule K A, IsZinbielSuperalgebra P ∧ P 1 = ⊥ := by
  constructor
  · intro h
    exact ⟨trivialParity K A, ZinbielGradings.isZinbielSuperalgebra_trivialParity_iff.2 h,
      by simp [trivialParity]⟩
  · rintro ⟨P, hP, h⟩
    rw [eq_trivialParity_of_odd_eq_bot hP.isSuperalgebra h] at hP
    exact ZinbielGradings.isZinbielSuperalgebra_trivialParity_iff.1 hP

/-! ### Right-normed products -/

/-- The right-normed product `[a y₁ y₂ ⋯]` with the first factor `a`. -/
def rnorm : A → List A → A
  | a, [] => a
  | a, b :: l => a * rnorm b l

@[simp] theorem rnorm_nil (a : A) : rnorm a [] = a := rfl

theorem rnorm_cons (a b : A) (l : List A) : rnorm a (b :: l) = a * rnorm b l := rfl

/-- The factors of a product, from left to right; a product with an arbitrary arrangement of
brackets is an element `t` of the free magma, its value is `FreeMagma.lift a t`. -/
def leaves {ι : Type*} : FreeMagma ι → List ι
  | .of i => [i]
  | .mul s t => leaves s ++ leaves t

/-- The right-normed products of the elements `a i`, `i ∈ L`, in all orders. -/
def rnormSet {ι : Type*} (a : ι → A) (L : List ι) : Set A :=
  {z | ∃ i l, (i :: l).Perm L ∧ z = rnorm (a i) (l.map a)}

theorem rnorm_homogeneous {P : ZMod 2 → Submodule K A} (hP : IsSuperalgebra P) {ι : Type*}
    {a : ι → A} (ha : ∀ i, ∃ p, a i ∈ P p) (i : ι) (l : List ι) :
    ∃ p, rnorm (a i) (l.map a) ∈ P p := by
  induction l generalizing i with
  | nil => exact ha i
  | cons j l ih =>
    obtain ⟨p, hp⟩ := ha i
    obtain ⟨q, hq⟩ := ih j
    exact ⟨p + q, hP.mul_mem hp hq⟩

section Scalars

variable [IsScalarTower K A A] [SMulCommClass K A A]

omit [IsScalarTower K A A] in
theorem mul_mem_span_rnormSet {ι : Type*} {a : ι → A} (i : ι) {L L' : List ι} (h : L.Perm L')
    {w : A} (hw : w ∈ Submodule.span K (rnormSet a L)) :
    a i * w ∈ Submodule.span K (rnormSet a (i :: L')) := by
  have : Submodule.span K (rnormSet a L) ≤
      (Submodule.span K (rnormSet a (i :: L'))).comap (LinearMap.mulLeft K (a i)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, l, hl, rfl⟩
    exact Submodule.subset_span ⟨i, j :: l, (hl.trans h).cons i, rfl⟩
  exact this hw

omit [IsScalarTower K A A] in
theorem rnorm_mul_rnorm_mem {P : ZMod 2 → Submodule K A} (hP : IsZinbielSuperalgebra P)
    {ι : Type*} {a : ι → A} (ha : ∀ i, ∃ p, a i ∈ P p) (i j : ι) (l l' : List ι) :
    rnorm (a i) (l.map a) * rnorm (a j) (l'.map a) ∈
      Submodule.span K (rnormSet a ((i :: l) ++ (j :: l'))) := by
  induction hn : l.length + l'.length using Nat.strong_induction_on generalizing i j l l' with
  | _ n ih =>
  subst hn
  rcases l with _ | ⟨b, l⟩
  · exact Submodule.subset_span ⟨i, j :: l', List.Perm.refl _, rfl⟩
  · obtain ⟨p, hp⟩ := ha i
    obtain ⟨q, hq⟩ := rnorm_homogeneous hP.isSuperalgebra ha b l
    obtain ⟨r, hr⟩ := rnorm_homogeneous hP.isSuperalgebra ha j l'
    rw [List.map_cons, rnorm_cons, hP.zinbiel hp hq hr]
    refine add_mem (mul_mem_span_rnormSet i (List.Perm.refl _) ?_)
      (zsmul_mem (mul_mem_span_rnormSet i (L := (j :: l') ++ (b :: l)) List.perm_append_comm ?_) _)
    · exact ih _ (by simp only [List.length_cons]; omega) b j l l' rfl
    · exact ih _ (by simp only [List.length_cons]; omega) j b l' l rfl

/-- Section 1.1: every product of homogeneous elements in any arrangement of brackets is a linear
combination of right-normed products of the same elements (each taken as many times as in the
given product, possibly in another order). -/
theorem product_mem_span_rnorm {P : ZMod 2 → Submodule K A} (hP : IsZinbielSuperalgebra P)
    {ι : Type*} {a : ι → A} (ha : ∀ i, ∃ p, a i ∈ P p) (t : FreeMagma ι) :
    FreeMagma.lift a t ∈ Submodule.span K (rnormSet a (leaves t)) := by
  induction t with
  | ih1 i => exact Submodule.subset_span ⟨i, [], List.Perm.refl _, rfl⟩
  | ih2 s t hs ht =>
    have h := Submodule.apply_mem_map₂ (LinearMap.mul K A) hs ht
    rw [Submodule.map₂_span_span] at h
    have hmul : FreeMagma.lift a (s * t) = FreeMagma.lift a s * FreeMagma.lift a t := map_mul _ _ _
    rw [hmul]
    refine (Submodule.span_le.2 ?_) h
    rintro _ ⟨_, ⟨i, l, hl, rfl⟩, _, ⟨j, l', hl', rfl⟩, rfl⟩
    refine Submodule.span_mono ?_ (rnorm_mul_rnorm_mem hP ha i j l l')
    rintro _ ⟨k, m, hm, rfl⟩
    exact ⟨k, m, hm.trans (hl.append hl'), rfl⟩

/-! ### The powers `Z^k` -/

theorem rnorm_mem_leftPow (a : A) (l : List A) : rnorm a l ∈ leftPow K A (l.length + 1) := by
  induction l generalizing a with
  | nil => exact Submodule.mem_top
  | cons b l ih => exact Submodule.apply_mem_map₂ (LinearMap.mul K A) Submodule.mem_top (ih b)

/-- `Z^k` is spanned by the right-normed products of length `≥ k` of the elements of any
spanning set `S`. -/
theorem leftPow_eq_span_of_span {S : Set A} (hS : Submodule.span K S = ⊤) {k : ℕ} (hk : 1 ≤ k) :
    leftPow K A k = Submodule.span K
      {z | ∃ a ∈ S, ∃ l : List A, (∀ b ∈ l, b ∈ S) ∧ k ≤ l.length + 1 ∧ z = rnorm a l} := by
  refine le_antisymm ?_ ?_
  · induction k, hk using Nat.le_induction with
    | base =>
      change ⊤ ≤ _
      rw [← hS]
      exact Submodule.span_mono fun a ha => ⟨a, ha, [], by simp, by simp, rfl⟩
    | succ k hk ih =>
      rw [ZinbielGradings.leftPow_succ hk, ← hS]
      refine (Submodule.map₂_le_map₂_right ih).trans ?_
      rw [Submodule.map₂_span_span, Submodule.span_le]
      rintro _ ⟨a, ha, _, ⟨b, hb, l, hl, hlen, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨a, ha, b :: l, by simpa using ⟨hb, hl⟩,
        by simp only [List.length_cons]; omega, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨a, -, l, -, hl, rfl⟩
    exact ZinbielGradings.leftPow_anti hk hl (rnorm_mem_leftPow a l)

/-- Section 1.1: `Z^k` is spanned by the right-normed products of length `≥ k`. -/
theorem leftPow_eq_span_rnorm {k : ℕ} (hk : 1 ≤ k) :
    leftPow K A k = Submodule.span K {z | ∃ a : A, ∃ l : List A, k ≤ l.length + 1 ∧
      z = rnorm a l} := by
  rw [leftPow_eq_span_of_span (S := Set.univ) Submodule.span_univ hk]
  simp

/-- The same with homogeneous factors only. -/
theorem leftPow_eq_span_rnorm_homogeneous {P : ZMod 2 → Submodule K A} (hP : IsSuperalgebra P)
    {k : ℕ} (hk : 1 ≤ k) :
    leftPow K A k = Submodule.span K {z | ∃ a ∈ {x | ∃ p, x ∈ P p}, ∃ l : List A,
      (∀ b ∈ l, b ∈ {x | ∃ p, x ∈ P p}) ∧ k ≤ l.length + 1 ∧ z = rnorm a l} := by
  refine leftPow_eq_span_of_span ?_ hk
  rw [eq_top_iff, ← hP.iSup_eq_top, iSup_le_iff]
  exact fun p x hx => Submodule.subset_span ⟨p, hx⟩

/-- Section 1.1: `Z^i Z^j ⊆ Z^{i+j}`. -/
theorem leftPow_mul_leftPow_le {P : ZMod 2 → Submodule K A} (hP : IsZinbielSuperalgebra P)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Submodule.map₂ (LinearMap.mul K A) (leftPow K A i) (leftPow K A j) ≤ leftPow K A (i + j) :=
  Submodule.map₂_le.2 fun _ hx _ hy => ZinbielGradings.mul_mem_leftPow hP hi hj hx hy

/-! ### Null-filiform algebras and the nilpotency index -/

theorem leftPow_eq_of_succ_eq {k : ℕ} (hk : 1 ≤ k) (h : leftPow K A (k + 1) = leftPow K A k)
    {m : ℕ} (hm : k ≤ m) : leftPow K A m = leftPow K A k := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [ZinbielGradings.leftPow_succ (hk.trans hm), ih, ← ZinbielGradings.leftPow_succ hk, h]

theorem finrank_leftPow_succ_lt [FiniteDimensional K A] {N : ℕ} (hN : leftPow K A N = ⊥) {k : ℕ}
    (hk : 1 ≤ k) (hne : leftPow K A k ≠ ⊥) :
    finrank K (leftPow K A (k + 1)) < finrank K (leftPow K A k) := by
  refine Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (ZinbielGradings.leftPow_succ_le hk) fun h => hne ?_)
  rcases le_total k N with hkN | hNk
  · rw [← leftPow_eq_of_succ_eq hk h hkN, hN]
  · rcases Nat.eq_zero_or_pos N with rfl | hN1
    · exact eq_bot_iff.2 (le_top.trans_eq hN)
    · exact eq_bot_iff.2 ((ZinbielGradings.leftPow_anti hN1 hNk).trans_eq hN)

/-- Introduction: the nilpotency index of an `n`-dimensional nilpotent algebra is at most `n + 1`,
i.e. `Z^{n+1} = 0`. -/
theorem leftPow_finrank_succ_eq_bot [FiniteDimensional K A] {N : ℕ} (hN : leftPow K A N = ⊥) :
    leftPow K A (finrank K A + 1) = ⊥ := by
  have key : ∀ k, 1 ≤ k → finrank K (leftPow K A k) ≤ finrank K A + 1 - k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simpa using Submodule.finrank_le (leftPow K A 1)
    | succ k hk ih =>
      by_cases h : leftPow K A k = ⊥
      · have : leftPow K A (k + 1) = ⊥ :=
          eq_bot_iff.2 ((ZinbielGradings.leftPow_succ_le hk).trans_eq h)
        rw [this, finrank_bot]
        exact Nat.zero_le _
      · have := finrank_leftPow_succ_lt hN hk h
        omega
  have := key (finrank K A + 1) (by omega)
  exact Submodule.finrank_eq_zero.1 (by omega)

/-- Introduction and Section 1.1: an `n`-dimensional algebra is null-filiform
(`dim Z^k = n + 1 - k` for `1 ≤ k ≤ n + 1`) iff its nilpotency index is the maximal possible one,
`n + 1`, that is, `Z^{n+1} = 0` and `Z^n ≠ 0`. -/
theorem isNullFiliform_iff_nilpotencyIndex {n : ℕ} (hn : 1 ≤ n) :
    IsNullFiliform K A n ↔ FiniteDimensional K A ∧ finrank K A = n ∧
      leftPow K A (n + 1) = ⊥ ∧ leftPow K A n ≠ ⊥ := by
  constructor
  · intro h
    have := h.finite
    refine ⟨h.finite, h.finrank_eq, ?_, fun h0 => ?_⟩
    · rw [← Submodule.finrank_eq_zero, h.finrank_leftPow (n + 1) (by omega) le_rfl]
      omega
    · have := h.finrank_leftPow n hn (by omega)
      rw [h0, finrank_bot] at this
      omega
  · rintro ⟨hf, hdim, h0, hne⟩
    have hne' : ∀ k, 1 ≤ k → k ≤ n → leftPow K A k ≠ ⊥ := fun k hk hkn h =>
      hne (eq_bot_iff.2 ((ZinbielGradings.leftPow_anti hk hkn).trans_eq h))
    have hup : ∀ k, 1 ≤ k → k ≤ n + 1 → finrank K (leftPow K A k) ≤ n + 1 - k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => intro _; have := Submodule.finrank_le (leftPow K A 1); omega
      | succ k hk ih =>
        intro hkn
        have := finrank_leftPow_succ_lt h0 hk (hne' k hk (by omega))
        have := ih (by omega)
        omega
    have hdown : ∀ j k, 1 ≤ k → k + j = n + 1 → j ≤ finrank K (leftPow K A k) := by
      intro j
      induction j with
      | zero => intros; exact Nat.zero_le _
      | succ j ih =>
        intro k hk hkj
        have := finrank_leftPow_succ_lt h0 hk (hne' k hk (by omega))
        have := ih (k + 1) (by omega) (by omega)
        omega
    refine ⟨hf, hdim, fun k hk hkn => le_antisymm (hup k hk hkn) (hdown _ k hk (by omega))⟩

end Scalars

end ZinbielGradedIdentities
