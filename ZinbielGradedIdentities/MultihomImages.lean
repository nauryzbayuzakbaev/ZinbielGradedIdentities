/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.Images

/-!
# Images of multihomogeneous polynomials on `NF_n` (Theorem 39 and Example 40)

* `Im.lin`: the full linearization `f^lin`; `Im.lin_diag`, `Im.lin_polar`: its restitution and the
  polarization formula;
* `Im.mhA`, `Im.mhB`, `Im.mhC`, `Im.mhD`: Theorem 39 (`thm:mhimages`);
* `Im.ex1_formula`, `Im.ex1_S`, `Im.ex1_img`: Example 40 (`ex:mh`), (1);
* `Im.ex2_value`, `Im.ex2_N`: Example 40 (`ex:mh`), (2).
-/

open Module Finset

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

namespace Im

open Chain (e)
open Der (O ord cf mdeg)
open Cyc (Lab PL T P)
open Codim (canon)
open RF (co)
open ZinbielGradings (cNF leftPow)
open _root_.ZinbielGradedIdentities.Small (X)

/-! ### The full linearization -/

/-- Section 4.2: the variables `x_{11}, …, x_{1d_1}, …, x_{m1}, …, x_{md_m}` in one row. -/
def row {m : ℕ} (d : Fin m → ℕ) (y : (Σ i, Fin (d i)) ↪ (Lab 1).Var) :
    Fin (∑ i, d i) ↪ (Lab 1).Var := finSigmaFinEquiv.symm.toEmbedding.trans y

/-- Section 4.2: the polynomial `f(x_{11} + ⋯ + x_{1d_1}, …, x_{m1} + ⋯ + x_{md_m})`. -/
noncomputable def subs {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ)
    (y : (Σ i, Fin (d i)) ↪ (Lab 1).Var) : (Lab 1).F ℂ →ₗ[ℂ] (Lab 1).F ℂ :=
  FreeZ.evalLin (PL 1) (Function.extend x (fun i => ∑ j, FreeZ.var ℂ (PL 1) (y ⟨i, j⟩)) 0)

/-- Section 4.2: the full linearization `f^lin`, the multilinear component of
`f(x_{11} + ⋯ + x_{1d_1}, …, x_{m1} + ⋯ + x_{md_m})` of degree one in every `x_{ij}`. -/
noncomputable def lin {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ)
    (y : (Σ i, Fin (d i)) ↪ (Lab 1).Var) : (Lab 1).F ℂ →ₗ[ℂ] (Lab 1).F ℂ :=
  FreeZ.multiProj ℂ (PL 1) (Finset.univ.val.map (row d y)) ∘ₗ subs x d y

theorem map_row {m : ℕ} (d : Fin m → ℕ) (y : (Σ i, Fin (d i)) ↪ (Lab 1).Var) :
    Finset.univ.val.map (row d y) = Finset.univ.val.map y := by
  have h : Finset.univ.val.map (row d y) =
      (Finset.univ.val.map (finSigmaFinEquiv (n := d)).symm).map y := by
    rw [Multiset.map_map]
    rfl
  rw [h, Multiset.map_univ_val_equiv]

/-- Section 4.2: `f^lin` is multilinear. -/
theorem lin_mem {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ)
    (y : (Σ i, Fin (d i)) ↪ (Lab 1).Var) (f : (Lab 1).F ℂ) : lin x d y f ∈ P (row d y) :=
  FreeZ.multiProj_mem_multi _ _

section Expansion

open IntegralModel (evalWord)

variable {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A]

/-- The product `[a_0 a_1 ⋯ a_m]` as a multilinear map. -/
noncomputable def wMul (A : Type*) [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] :
    (m : ℕ) → MultilinearMap (RingHom.id ℂ) (fun _ : Fin (m + 1) => A) A
  | 0 => MultilinearMap.ofSubsingleton (ι := Fin 1) (RingHom.id ℂ) _ _ 0 LinearMap.id
  | m + 1 => LinearMap.uncurryLeft (M := fun _ : Fin (m + 1 + 1) => A)
      { toFun := fun a => (LinearMap.mulLeft ℂ a).compMultilinearMap (wMul A m)
        map_add' := fun a b => by ext v; simp [add_mul]
        map_smul' := fun c a => by ext v; exact smul_mul_assoc c a _ }

theorem wMul_apply (m : ℕ) (b : Fin (m + 1) → A) : wMul A m b = evalWord (List.ofFn b) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, IntegralModel.evalWord_cons_ofFn, ← ih]
    rfl

theorem expand {m : ℕ} {d : Fin m → ℕ} {D : ℕ} (i : Fin (D + 1) → Fin m)
    (c : (Σ i, Fin (d i)) → ℂ) (B : (Σ i, Fin (d i)) → A) :
    evalWord (List.ofFn fun p => ∑ j, c ⟨i p, j⟩ • B ⟨i p, j⟩) =
      ∑ g : Fin (D + 1) → Σ i, Fin (d i), if ∀ p, (g p).1 = i p then
        (∏ p, c (g p)) • evalWord (List.ofFn fun p => B (g p)) else 0 := by
  have h : ∀ p, ∑ j, c ⟨i p, j⟩ • B ⟨i p, j⟩ =
      ∑ u : Σ i, Fin (d i), if u.1 = i p then c u • B u else 0 := fun p => by
    rw [Fintype.sum_sigma, Finset.sum_eq_single (i p)]
    · exact Finset.sum_congr rfl fun j _ => (ite_eq_left rfl).symm
    · exact fun q _ hq => Finset.sum_eq_zero fun j _ => ite_eq_right hq
    · exact fun h => absurd (Finset.mem_univ _) h
  simp only [h]
  rw [← wMul_apply, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : ∀ p, (g p).1 = i p
  · rw [ite_eq_left hg]
    have h1 : (fun p => if (g p).1 = i p then c (g p) • B (g p) else 0) =
        fun p => c (g p) • B (g p) := funext fun p => ite_eq_left (hg p)
    rw [h1, (wMul A D).map_smul_univ, wMul_apply]
    rfl
  · rw [ite_eq_right hg]
    obtain ⟨p, hp⟩ := not_forall.1 hg
    exact (wMul A D).map_coord_zero p (ite_eq_right hp)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem eval_basis (a : (Lab 1).Var → A) (z : (Lab 1).Var) (l : List (Lab 1).Var) :
    FreeZ.evalLin (PL 1) a (FreeZ.basis ℂ (PL 1) (z, l)) =
      evalWord (List.ofFn fun p : Fin (l.length + 1) => a ((z :: l).get p)) := by
  have h := congrArg (List.map a) (List.ofFn_get (z :: l))
  rw [List.map_ofFn] at h
  rw [FreeZ.evalLin_basis]
  exact (congrArg evalWord h).symm

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem eval_word (a : (Lab 1).Var → A) {D : ℕ} (w : Fin (D + 1) → (Lab 1).Var) :
    FreeZ.evalLin (PL 1) a (Cyc.word w) = evalWord (List.ofFn fun p => a (w p)) := by
  rw [RF.word_basis, FreeZ.evalLin_basis, List.map_ofFn, List.ofFn_succ]
  rfl

theorem exists_equiv {α α' β : Type*} [Fintype α] [Fintype α'] (u : α → β) (v : α' → β)
    (h : Finset.univ.val.map u = Finset.univ.val.map v) : ∃ e : α ≃ α', ∀ p, v (e p) = u p := by
  classical
  have hb : ∀ b, Nonempty ({a // u a = b} ≃ {a // v a = b}) := fun b => by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have h1 := congrArg (Multiset.count b) h
    rw [Multiset.count_map, Multiset.count_map] at h1
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_def, Finset.card_def,
      Finset.filter_val, Finset.filter_val]
    simpa only [eq_comm] using h1
  let E := fun b => (hb b).some
  exact ⟨(Equiv.sigmaFiberEquiv u).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv v)), fun p => (E (u p) ⟨p, rfl⟩).2⟩

theorem mdeg_eq {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ) :
    mdeg x d = Finset.univ.val.map fun u : Σ i, Fin (d i) => x u.1 := by
  have h : Finset.univ.val.map (fun u : Σ i, Fin (d i) => x u.1) =
      ∑ u : Σ i, Fin (d i), ({x u.1} : Multiset (Lab 1).Var) := by
    change _ = (Finset.univ.val.map
      ((fun z => ({z} : Multiset (Lab 1).Var)) ∘ fun u : Σ i, Fin (d i) => x u.1)).sum
    rw [← Multiset.map_map, Multiset.sum_map_singleton]
  rw [h, Fintype.sum_sigma, mdeg]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = ∑ _j : Fin (d i), ({x i} : Multiset (Lab 1).Var)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- The letters of a monomial of multidegree `d` are numbered by the pairs `(i, j)`, `j ≤ d_i`. -/
theorem exists_num {m : ℕ} {x : Fin m ↪ (Lab 1).Var} {d : Fin m → ℕ} {z : (Lab 1).Var}
    {l : List (Lab 1).Var} (h : ((z :: l : List _) : Multiset _) = mdeg x d) :
    ∃ e : Fin (l.length + 1) ≃ Σ i, Fin (d i), ∀ p, x (e p).1 = (z :: l).get p := by
  refine exists_equiv (fun p : Fin (l.length + 1) => (z :: l).get p)
    (fun u : Σ i, Fin (d i) => x u.1) ?_
  rw [← mdeg_eq, ← h, Fin.univ_val_map]
  exact congrArg _ (List.ofFn_get (z :: l))

open Classical in
theorem lin_basis {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ)
    (y : (Σ i, Fin (d i)) ↪ (Lab 1).Var) {z : (Lab 1).Var} {l : List (Lab 1).Var}
    (e : Fin (l.length + 1) ≃ Σ i, Fin (d i)) (he : ∀ p, x (e p).1 = (z :: l).get p) :
    lin x d y (FreeZ.basis ℂ (PL 1) (z, l)) =
      ∑ g : Fin (l.length + 1) → Σ i, Fin (d i),
        if (∀ p, (g p).1 = (e p).1) ∧ Function.Bijective g then
          Cyc.word (fun p => y (g p)) else 0 := by
  have h1 : subs x d y (FreeZ.basis ℂ (PL 1) (z, l)) =
      ∑ g : Fin (l.length + 1) → Σ i, Fin (d i), if ∀ p, (g p).1 = (e p).1 then
        Cyc.word (fun p => y (g p)) else 0 := by
    have h2 := expand (A := (Lab 1).F ℂ) (fun p => (e p).1) (fun _ => 1)
      fun u => FreeZ.var ℂ (PL 1) (y u)
    simp only [one_smul, Finset.prod_const_one] at h2
    rw [subs, eval_basis]
    simp only [← he, x.injective.extend_apply]
    exact h2
  rw [lin, LinearMap.comp_apply, h1, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : ∀ p, (g p).1 = (e p).1
  swap
  · rw [ite_eq_right hg, ite_eq_right fun h => hg h.1, map_zero]
  rw [ite_eq_left hg, RF.word_basis, RF.mp_basis, map_row]
  have h3 : ((y (g 0) :: List.ofFn fun j : Fin l.length => y (g j.succ) : List _) :
      Multiset (Lab 1).Var) = (Finset.univ.val.map g).map y := by
    rw [Multiset.map_map, Fin.univ_val_map, List.ofFn_succ]
    rfl
  have h4 : ((y (g 0) :: List.ofFn fun j : Fin l.length => y (g j.succ) : List _) :
      Multiset (Lab 1).Var) = Finset.univ.val.map y ↔ Function.Bijective g := by
    rw [h3, (Multiset.map_injective y.injective).eq_iff]
    constructor
    · intro h
      refine (Fintype.bijective_iff_surjective_and_card g).2 ⟨fun u => ?_, Fintype.card_congr e⟩
      have h5 : u ∈ Finset.univ.val.map g := by
        rw [h]
        exact Finset.mem_univ u
      obtain ⟨p, -, hp⟩ := Multiset.mem_map.1 h5
      exact ⟨p, hp⟩
    · intro h
      exact Multiset.map_univ_val_equiv (Equiv.ofBijective g h)
  by_cases hb : Function.Bijective g
  · exact (ite_eq_left (h4.2 hb)).trans (ite_eq_left ⟨hg, hb⟩).symm
  · exact (ite_eq_right fun h => hb (h4.1 h)).trans (ite_eq_right fun h => hb h.2).symm

open Classical in
theorem card_num {m : ℕ} {d : Fin m → ℕ} {D : ℕ} (e : Fin (D + 1) ≃ Σ i, Fin (d i)) :
    (Finset.univ.filter fun g : Fin (D + 1) → Σ i, Fin (d i) =>
      (∀ p, (g p).1 = (e p).1) ∧ Function.Bijective g).card = ∏ i, (d i).factorial := by
  have h := DomMulAct.stabilizer_card fun u : Σ i, Fin (d i) => u.1
  have h1 : ∀ i, Fintype.card {u : Σ i, Fin (d i) // u.1 = i} = d i := fun i => by
    rw [Fintype.card_congr (Equiv.sigmaSubtype i), Fintype.card_fin]
  simp only [h1] at h
  rw [← h, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun g => ⟨e.symm.trans (Equiv.ofBijective g.1 g.2.2), funext fun u => ?_⟩
      invFun := fun π => ⟨fun p => π.1 (e p), fun p => congrFun π.2 (e p),
        π.1.bijective.comp e.bijective⟩
      left_inv := fun g => Subtype.ext (funext fun p => ?_)
      right_inv := fun π => Subtype.ext (Equiv.ext fun u => ?_) }
  · change (g.1 (e.symm u)).1 = u.1
    rw [g.2.1, Equiv.apply_symm_apply]
  · change g.1 (e.symm (e p)) = g.1 p
    rw [Equiv.symm_apply_apply]
  · change π.1 (e (e.symm u)) = π.1 u
    rw [Equiv.apply_symm_apply]

open Classical in
theorem sum_eps {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ} (g : Fin D → I)
    (hD : D = Fintype.card I) :
    ∑ ε : I → Fin 2, (-1 : ℂ) ^ (Fintype.card I - ∑ u, (ε u : ℕ)) * ∏ p, ((ε (g p) : ℕ) : ℂ) =
      if Function.Bijective g then 1 else 0 := by
  let c : I → ℕ := fun u => (Finset.univ.filter fun p => g p = u).card
  have h1 : ∀ ε : I → Fin 2, (-1 : ℂ) ^ (Fintype.card I - ∑ u, (ε u : ℕ)) *
      ∏ p, ((ε (g p) : ℕ) : ℂ) = ∏ u, (-1 : ℂ) ^ (1 - (ε u : ℕ)) * ((ε u : ℕ) : ℂ) ^ c u :=
    fun ε => by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      congr 1
      · congr 1
        rw [Finset.sum_tsub_distrib _ fun u _ => Nat.le_of_lt_succ (ε u).isLt, Finset.sum_const,
          smul_eq_mul, mul_one, Finset.card_univ]
      · rw [← Finset.prod_fiberwise Finset.univ g]
        refine Finset.prod_congr rfl fun u _ => ?_
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
  have h2 : ∑ ε : I → Fin 2, ∏ u, (-1 : ℂ) ^ (1 - (ε u : ℕ)) * ((ε u : ℕ) : ℂ) ^ c u =
      ∏ u, ∑ t : Fin 2, (-1 : ℂ) ^ (1 - (t : ℕ)) * ((t : ℕ) : ℂ) ^ c u := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have h3 : ∀ u, ∑ t : Fin 2, (-1 : ℂ) ^ (1 - (t : ℕ)) * ((t : ℕ) : ℂ) ^ c u =
      if c u = 0 then 0 else 1 := fun u => by
    rw [Fin.sum_univ_two]
    split_ifs with h
    · simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl fun ε _ => h1 ε, h2, Finset.prod_congr rfl fun u _ => h3 u]
  split_ifs with hg
  · refine Finset.prod_eq_one fun u _ => ite_eq_right ?_
    obtain ⟨p, hp⟩ := hg.surjective u
    exact (Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩).ne'
  · have h4 : ¬ Function.Surjective g := fun h =>
      hg ((Fintype.bijective_iff_surjective_and_card g).2 ⟨h, by rw [Fintype.card_fin, hD]⟩)
    obtain ⟨u, hu⟩ := not_forall.1 h4
    refine Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_left ?_)
    exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ hp => hu ⟨p, hp⟩)

end Expansion

/-- Section 4.2: `f^lin(a_1, …, a_1, …, a_m, …, a_m) = d_1! ⋯ d_m! f(a_1, …, a_m)` for a
multihomogeneous `f` of multidegree `d`. -/
theorem lin_diag {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ)
    (y : (Σ i, Fin (d i)) ↪ (Lab 1).Var) {f : (Lab 1).F ℂ}
    (hf : f ∈ FreeZ.multi ℂ (PL 1) (mdeg x d)) (a b : (Lab 1).Var → A)
    (hb : ∀ i j, b (y ⟨i, j⟩) = a (x i)) :
    FreeZ.evalLin (PL 1) b (lin x d y f) =
      ((∏ i, (d i).factorial : ℕ) : ℂ) • FreeZ.evalLin (PL 1) a f := by
  classical
  have h : FreeZ.multi ℂ (PL 1) (mdeg x d) ≤ LinearMap.ker
      (FreeZ.evalLin (PL 1) b ∘ₗ lin x d y - ((∏ i, (d i).factorial : ℕ) : ℂ) •
        FreeZ.evalLin (PL 1) a) := FreeZ.wordSpan_le fun w hw => by
    obtain ⟨z, l⟩ := w
    obtain ⟨e, he⟩ := exists_num (x := x) (d := d) (z := z) (l := l) hw
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply,
      LinearMap.smul_apply, lin_basis x d y e he, map_sum, eval_basis, ← card_num e,
      Nat.cast_smul_eq_nsmul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs with hg
    · rw [eval_word]
      congr 2
      funext p
      rw [← he, ← hg.1 p]
      exact hb _ _
    · exact map_zero _
  exact sub_eq_zero.1 (h hf)

/-- Section 4.2, the polarization formula:
`f^lin(b_{11}, …, b_{md_m}) = ∑_ε (-1)^{|d|-|ε|} f(∑_j ε_{1j} b_{1j}, …, ∑_j ε_{mj} b_{mj})`, where
`ε` runs over all families of zeros and ones. -/
theorem lin_polar {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ)
    (y : (Σ i, Fin (d i)) ↪ (Lab 1).Var) {f : (Lab 1).F ℂ}
    (hf : f ∈ FreeZ.multi ℂ (PL 1) (mdeg x d)) (b : (Lab 1).Var → A) :
    FreeZ.evalLin (PL 1) b (lin x d y f) =
      ∑ ε : (Σ i, Fin (d i)) → Fin 2, (-1 : ℂ) ^ (∑ i, d i - ∑ u, (ε u : ℕ)) •
        FreeZ.evalLin (PL 1) (Function.extend x
          (fun i => ∑ j, ((ε ⟨i, j⟩ : ℕ) : ℂ) • b (y ⟨i, j⟩)) 0) f := by
  classical
  let s : ((Σ i, Fin (d i)) → Fin 2) → ℂ := fun ε => (-1 : ℂ) ^ (∑ i, d i - ∑ u, (ε u : ℕ))
  let E : ((Σ i, Fin (d i)) → Fin 2) → (Lab 1).F ℂ →ₗ[ℂ] A := fun ε =>
    FreeZ.evalLin (PL 1) (Function.extend x (fun i => ∑ j, ((ε ⟨i, j⟩ : ℕ) : ℂ) • b (y ⟨i, j⟩)) 0)
  have h : FreeZ.multi ℂ (PL 1) (mdeg x d) ≤ LinearMap.ker (FreeZ.evalLin (PL 1) b ∘ₗ lin x d y -
      ∑ ε, s ε • E ε) := FreeZ.wordSpan_le fun w hw => by
    obtain ⟨z, l⟩ := w
    obtain ⟨e, he⟩ := exists_num (x := x) (d := d) (z := z) (l := l) hw
    have hc : Fintype.card (Σ i, Fin (d i)) = ∑ i, d i := by
      simp only [Fintype.card_sigma, Fintype.card_fin]
    have h1 : ∀ ε, E ε (FreeZ.basis ℂ (PL 1) (z, l)) =
        ∑ g : Fin (l.length + 1) → Σ i, Fin (d i), if ∀ p, (g p).1 = (e p).1 then
          (∏ p, ((ε (g p) : ℕ) : ℂ)) •
            IntegralModel.evalWord (List.ofFn fun p => b (y (g p))) else 0 := fun ε => by
      rw [← expand (fun p => (e p).1) (fun u => ((ε u : ℕ) : ℂ)) fun u => b (y u)]
      change FreeZ.evalLin (PL 1) _ _ = _
      rw [eval_basis]
      simp only [← he, x.injective.extend_apply]
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply,
      LinearMap.sum_apply, lin_basis x d y e he, map_sum]
    simp only [LinearMap.smul_apply, h1, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : ∀ p, (g p).1 = (e p).1
    · simp only [ite_eq_left hg, smul_smul, ← Finset.sum_smul, s, ← hc]
      rw [sum_eps g ((Fintype.card_fin _).symm.trans (Fintype.card_congr e))]
      by_cases hb : Function.Bijective g
      · rw [ite_eq_left ⟨hg, hb⟩, ite_eq_left hb, one_smul, eval_word]
      · rw [ite_eq_right fun h => hb h.2, ite_eq_right hb, zero_smul, map_zero]
    · simp only [ite_eq_right hg, smul_zero, Finset.sum_const_zero]
      rw [ite_eq_right fun h => hg h.1, map_zero]
  have h2 := sub_eq_zero.1 (h hf)
  rw [LinearMap.sum_apply] at h2
  exact h2

/-! ### Theorem 39 (`thm:mhimages`) -/

theorem eval_eq_lin {n m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ)
    (y : (Σ i, Fin (d i)) ↪ (Lab 1).Var) {f : (Lab 1).F ℂ}
    (hf : f ∈ FreeZ.multi ℂ (PL 1) (mdeg x d)) (a : (Lab 1).Var → NF ℂ n) :
    ∃ b, FreeZ.evalLin (PL 1) a f = (((∏ i, (d i).factorial : ℕ) : ℂ))⁻¹ •
      FreeZ.evalLin (PL 1) b (lin x d y f) := by
  refine ⟨Function.extend y (fun u => a (x u.1)) 0, ?_⟩
  rw [lin_diag x d y hf a _ fun i j => y.injective.extend_apply _ _ _, smul_smul, inv_mul_cancel₀,
    one_smul]
  exact Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _)

/-- Proof of Theorem 39 (`thm:mhimages`), (A): `f^lin` is not an identity of `NF_n`, since `f` is
not. -/
theorem lin_notMem {n m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ)
    (y : (Σ i, Fin (d i)) ↪ (Lab 1).Var) {f : (Lab 1).F ℂ}
    (hf : f ∈ FreeZ.multi ℂ (PL 1) (mdeg x d)) (h : f ∉ T n 1) : lin x d y f ∉ T n 1 := by
  intro h1
  refine h ((Cyc.mem_T_one_iff _ _).2 fun a => ?_)
  obtain ⟨b, hb⟩ := eval_eq_lin x d y hf a
  rw [hb, (Cyc.mem_T_one_iff _ _).1 h1 b, smul_zero]

/-- Theorem 39 (`thm:mhimages`), (A): `f(NF_n) ⊆ NF_n^{N_0}`, the linear span of `f(NF_n)` is
`NF_n^{N_0}`, `O_{N_0} ⊆ f(NF_n)`, and `min S(f) = N_0`, where `N_0 = N(f^lin)`. -/
theorem mhA {n m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ)
    (y : (Σ i, Fin (d i)) ↪ (Lab 1).Var) {f : (Lab 1).F ℂ}
    (hf : f ∈ FreeZ.multi ℂ (PL 1) (mdeg x d)) (h : f ∉ T n 1) :
    img n f ⊆ leftPow ℂ (NF ℂ n) (Nf (lin x d y f)) ∧
      Submodule.span ℂ (img n f) = leftPow ℂ (NF ℂ n) (Nf (lin x d y f)) ∧
        O n (Nf (lin x d y f)) ⊆ img n f ∧ IsLeast (S n f) (Nf (lin x d y f)) := by
  have h1 := lin_notMem x d y hf h
  have h2 := thmB_image (row d y) (lin_mem x d y f) h1
  have hB := thmB (row d y) (lin_mem x d y f) h1
  set N₀ := Nf (lin x d y f)
  have hN : 1 ≤ N₀ := hB.2.1.1.1
  have hNn : N₀ ≤ n := hB.2.2.2.1
  have hsub : img n f ⊆ leftPow ℂ (NF ℂ n) N₀ := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := eval_eq_lin x d y hf a
    rw [hb]
    refine Submodule.smul_mem _ _ ?_
    have h3 : FreeZ.evalLin (PL 1) b (lin x d y f) ∈ img n (lin x d y f) := ⟨b, rfl⟩
    rw [h2.1] at h3
    exact h3
  have hspan : Submodule.span ℂ (img n f) = leftPow ℂ (NF ℂ n) N₀ := by
    refine le_antisymm (Submodule.span_le.2 hsub) fun v hv => ?_
    have h3 : v ∈ img n (lin x d y f) := by
      rw [h2.1]
      exact hv
    obtain ⟨b, rfl⟩ := h3
    rw [lin_polar x d y hf b]
    exact Submodule.sum_mem _ fun ε _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hle : ∀ N ∈ S n f, N₀ ≤ N := by
    rintro _ ⟨v, hv, h0, rfl⟩
    obtain ⟨h3, -, h4⟩ := mem_O_ord h0
    by_contra h5
    exact h4.2 (leftPow_anti (by omega) (by omega : ord v + 1 ≤ N₀) (hsub hv))
  have hmem : N₀ ∈ S n f := by
    by_contra h3
    have h4 : img n f ⊆ leftPow ℂ (NF ℂ n) (N₀ + 1) := by
      intro v hv
      rw [(thmA n f).1, mem_union] at hv
      rcases hv with rfl | ⟨N, hN', hv⟩
      · exact Submodule.zero_mem _
      · have h5 := hle N hN'
        have h6 : N₀ ≠ N := fun h6 => h3 (h6 ▸ hN')
        exact leftPow_anti (by omega) (by omega) hv.1
    have h5 := e_mem_O hN hNn
    refine h5.2 (Submodule.span_le.2 h4 ?_)
    rw [hspan]
    exact h5.1
  refine ⟨hsub, hspan, fun v hv => ?_, hmem, hle⟩
  rw [(thmA n f).1, mem_union]
  exact Or.inr ⟨N₀, hmem, hv⟩

theorem mem_S_of_O {n N : ℕ} (hN : 1 ≤ N) {f : (Lab 1).F ℂ} {v : NF ℂ n} (hv : v ∈ img n f)
    (h : v ∈ O n N) : N ∈ S n f := by
  rw [Der.O_eq n hN] at h
  exact ⟨v, hv, h.1, h.2⟩

theorem S_exists {n N : ℕ} {f : (Lab 1).F ℂ} (h : N ∈ S n f) :
    1 ≤ N ∧ N ≤ n ∧ ∃ a : (Lab 1).Var → NF ℂ n, FreeZ.evalLin (PL 1) a f ∈ O n N := by
  obtain ⟨_, ⟨a, rfl⟩, h0, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := mem_O_ord h0
  exact ⟨h1, h2, a, h3⟩

/-- Theorem 39 (`thm:mhimages`), (B): `S(f) ⊇ {⟨d,k⟩ : k_i ≥ 1, c_f(k) ≠ 0, ⟨d,k⟩ ≤ n}`. -/
theorem mhB (n : ℕ) {m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ) {f : (Lab 1).F ℂ}
    (hf : f ∈ FreeZ.multi ℂ (PL 1) (mdeg x d)) :
    {N | ∃ k : Fin m → ℕ, (∀ i, 1 ≤ k i) ∧ cf x d f k ≠ 0 ∧ ∑ i, d i * k i ≤ n ∧
      N = ∑ i, d i * k i} ⊆ S n f := by
  rintro _ ⟨k, hk, hc, hn, rfl⟩
  have h1 := Der.eval_eq_cf n x d hf k hk
  have h2 : 1 ≤ ∑ i, d i * k i := by
    by_contra h2
    refine hc ?_
    rw [cf, show ∑ i, d i * k i = 0 by omega, Der.coeffN, dite_eq_right (by norm_num)]
    rfl
  refine mem_S_of_O h2 ⟨_, h1⟩ (smul_mem_O hc (e_mem_O h2 hn))

theorem dvd_comp {r : ℕ} (hr : 1 ≤ r) (g : Polynomial ℂ) (n : ℕ)
    (h : Polynomial.X ^ (n + 1) ∣ g) : Polynomial.X ^ (n + 1) ∣ g.comp (Polynomial.X ^ r) := by
  obtain ⟨q, rfl⟩ := h
  have h1 : (Polynomial.X : Polynomial ℂ) ∣ Polynomial.X ^ r := dvd_pow_self _ (by omega)
  have h2 : (Polynomial.X ^ (n + 1) * q).comp (Polynomial.X ^ r) =
      (Polynomial.X ^ r) ^ (n + 1) * q.comp (Polynomial.X ^ r : Polynomial ℂ) := by
    rw [Polynomial.mul_comp, Polynomial.X_pow_comp]
  rw [h2]
  exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h1 (n + 1)) _

/-- Proof of Theorem 39 (`thm:mhimages`), (C): in the model `P`, the map `ψ_r(g)(t) = g(t^r)`
satisfies `ψ_r(g·h) = ∫_0^t g'(u^r) h(u^r) r u^{r-1} du = ψ_r(g)·ψ_r(h)`, and it maps `t^{n+1} ℂ[t]`
into itself. -/
theorem psiR_model {r : ℕ} (hr : 1 ≤ r) (g h : Polynomial ℂ) (n : ℕ) :
    (IntegralModel.intMul ℂ g h).comp (Polynomial.X ^ r) =
        IntegralModel.formalInt ℂ ((Polynomial.derivative g).comp (Polynomial.X ^ r) *
          h.comp (Polynomial.X ^ r) * (Polynomial.C (r : ℂ) * Polynomial.X ^ (r - 1))) ∧
      IntegralModel.formalInt ℂ ((Polynomial.derivative g).comp (Polynomial.X ^ r) *
          h.comp (Polynomial.X ^ r) * (Polynomial.C (r : ℂ) * Polynomial.X ^ (r - 1))) =
        IntegralModel.intMul ℂ (g.comp (Polynomial.X ^ r)) (h.comp (Polynomial.X ^ r)) ∧
      (Polynomial.X ^ (n + 1) ∣ g → Polynomial.X ^ (n + 1) ∣ g.comp (Polynomial.X ^ r)) := by
  have hc : ∀ p : Polynomial ℂ, (p.comp (Polynomial.X ^ r)).coeff 0 = p.coeff 0 := fun p => by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_pow,
      Polynomial.eval_X, zero_pow (by omega), ← Polynomial.coeff_zero_eq_eval_zero]
  have h0 : ∀ p : Polynomial ℂ, (IntegralModel.formalInt ℂ p).coeff 0 = 0 := fun p =>
    (IntegralModel.coeff_formalInt ℂ p 0).1
  refine ⟨?_, ?_, ?_⟩
  · refine IntegralModel.eq_of_derivative_eq ℂ ?_ ?_
    · rw [IntegralModel.derivative_formalInt, Polynomial.derivative_comp,
        IntegralModel.intMul_apply, IntegralModel.derivative_formalInt, Polynomial.mul_comp,
        Polynomial.derivative_X_pow]
      ring
    · rw [hc, h0, IntegralModel.intMul_apply, h0]
  · rw [IntegralModel.intMul_apply, Polynomial.derivative_comp, Polynomial.derivative_X_pow]
    refine congrArg (IntegralModel.formalInt ℂ) ?_
    ring
  · exact dvd_comp hr g n

theorem cc_subst_eq {φ : PowerSeries ℂ} (hφ : PowerSeries.constantCoeff φ = 0)
    (u : PowerSeries ℂ) : PowerSeries.constantCoeff (u.subst φ : PowerSeries ℂ) =
      PowerSeries.constantCoeff u := by
  have h := cc_subst (g := u - PowerSeries.C (PowerSeries.constantCoeff u)) hφ
    (by rw [map_sub, PowerSeries.constantCoeff_C, sub_self])
  rw [PowerSeries.subst_sub (hs hφ), map_sub, PowerSeries.subst_C] at h
  exact (sub_eq_zero.1 h).trans (PowerSeries.constantCoeff_C _)

/-- Proof of Theorem 39 (`thm:mhimages`), (C): `ψ_r` induces an endomorphism of `NF_n`, which maps
`O_N` into `O_{rN}` for `rN ≤ n` and commutes with the evaluation of polynomials. -/
theorem psiR (n : ℕ) {r : ℕ} (hr : 1 ≤ r) : ∃ ψ : NF ℂ n →ₗ[ℂ] NF ℂ n,
    (∀ g : PowerSeries ℂ, PowerSeries.constantCoeff g = 0 →
      ψ (rd n g) = rd n (g.subst (PowerSeries.X ^ r : PowerSeries ℂ))) ∧
      (∀ a b, ψ (a * b) = ψ a * ψ b) ∧
        (∀ N, 1 ≤ N → r * N ≤ n → ∀ a ∈ O n N, ψ a ∈ O n (r * N)) ∧
          ∀ (a : (Lab 1).Var → NF ℂ n) (f : (Lab 1).F ℂ),
            FreeZ.evalLin (PL 1) (fun z => ψ (a z)) f = ψ (FreeZ.evalLin (PL 1) a f) := by
  have hφ : PowerSeries.constantCoeff (PowerSeries.X ^ r : PowerSeries ℂ) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
  have hm : ∀ a b, psiL n hφ (a * b) = psiL n hφ a * psiL n hφ b := psi_mult n hφ
  refine ⟨psiL n hφ, fun g hg => psi_rd n hφ hg, hm, fun N hN hrN a ha => ?_,
    fun a f => (FreeZ.map_evalLin _ hm a f).symm⟩
  obtain ⟨u, hu, rfl⟩ := O_form hN ((Nat.le_mul_of_pos_left N hr).trans hrN) ha
  have h1 : PowerSeries.constantCoeff (PowerSeries.X ^ N * u) = 0 := by
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul]
  change psi n _ _ ∈ _
  rw [psi_rd n hφ h1, PowerSeries.subst_mul (hs hφ), PowerSeries.subst_pow (hs hφ),
    PowerSeries.subst_X (hs hφ), ← pow_mul]
  exact rd_mem_O (Nat.mul_pos hr hN) hrN (by rwa [cc_subst_eq hφ])

/-- Theorem 39 (`thm:mhimages`), (C): if `N ∈ S(f)`, `r ≥ 1` and `rN ≤ n`, then `rN ∈ S(f)`. -/
theorem mhC {n : ℕ} (f : (Lab 1).F ℂ) {N r : ℕ} (hN : N ∈ S n f) (hr : 1 ≤ r) (h : r * N ≤ n) :
    r * N ∈ S n f := by
  obtain ⟨h1, -, a, ha⟩ := S_exists hN
  obtain ⟨ψ, -, -, h2, h3⟩ := psiR n hr
  exact mem_S_of_O (Nat.mul_pos hr h1) ⟨_, h3 a f⟩ (h2 N h1 h _ ha)

/-- Theorem 39 (`thm:mhimages`), (D): `f(NF_n)` is a vector space iff `{N_0, …, n} ⊆ S(f)`, and then
`f(NF_n) = NF_n^{N_0}`. -/
theorem mhD {n m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ)
    (y : (Σ i, Fin (d i)) ↪ (Lab 1).Var) {f : (Lab 1).F ℂ}
    (hf : f ∈ FreeZ.multi ℂ (PL 1) (mdeg x d)) (h : f ∉ T n 1) :
    ((∃ U : Submodule ℂ (NF ℂ n), (U : Set (NF ℂ n)) = img n f) ↔
      Set.Icc (Nf (lin x d y f)) n ⊆ S n f) ∧
      (Set.Icc (Nf (lin x d y f)) n ⊆ S n f →
        img n f = leftPow ℂ (NF ℂ n) (Nf (lin x d y f))) := by
  obtain ⟨-, -, -, hmin⟩ := mhA x d y hf h
  have hN := S_subset n f hmin.1
  have h2 : Set.Icc (Nf (lin x d y f)) n ⊆ S n f → S n f = Set.Icc (Nf (lin x d y f)) n :=
    fun h1 => Set.Subset.antisymm (fun N hN' => ⟨hmin.2 hN', (S_subset n f hN').2⟩) h1
  refine ⟨⟨fun h1 => ?_, fun h1 => (thmA_space n f).2 (Or.inr ⟨_, hN.1, hN.2, h2 h1⟩)⟩,
    fun h1 => ((thmA_ideal n f).1 _ hN.1 hN.2 (h2 h1)).1⟩
  rcases (thmA_space n f).1 h1 with h3 | ⟨M, -, -, h3⟩
  · exact absurd hmin.1 (by rw [h3]; exact Set.notMem_empty _)
  · have h4 := hmin.1
    rw [h3] at h4 ⊢
    exact Set.Icc_subset_Icc_left h4.1

/-- Theorem 39 (`thm:mhimages`), (D): `f(NF_n)` is a vector space if for every `N` with
`N_0 ≤ N ≤ n` there is `k` with `⟨d,k⟩ = N` and `c_f(k) ≠ 0`. -/
theorem mhD_suff {n m : ℕ} (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ)
    (y : (Σ i, Fin (d i)) ↪ (Lab 1).Var) {f : (Lab 1).F ℂ}
    (hf : f ∈ FreeZ.multi ℂ (PL 1) (mdeg x d)) (h : f ∉ T n 1)
    (hk : ∀ N, Nf (lin x d y f) ≤ N → N ≤ n →
      ∃ k : Fin m → ℕ, (∀ i, 1 ≤ k i) ∧ ∑ i, d i * k i = N ∧ cf x d f k ≠ 0) :
    ∃ U : Submodule ℂ (NF ℂ n), (U : Set (NF ℂ n)) = img n f := by
  refine (mhD x d y hf h).1.2 fun N hN => mhB n x d hf ?_
  obtain ⟨k, h1, h2, h3⟩ := hk N hN.1 hN.2
  exact ⟨k, h1, h3, h2.le.trans hN.2, h2.symm⟩

/-! ### Example 40 (`ex:mh`), (1) -/

/-- Example 40 (`ex:mh`), (1): the polynomial `f(x, y) = 4 x(yy) - 9 y(xy) + 3 y(yx)`. -/
noncomputable def fA : (Lab 1).F ℂ :=
  (4 : ℂ) • (X 0 * (X 1 * X 1)) - (9 : ℂ) • (X 1 * (X 0 * X 1)) + (3 : ℂ) • (X 1 * (X 1 * X 0))

/-- Example 40 (`ex:mh`), (1): the number
`(2j-k)(j-3k)/((j+k)(j+2k)) · (j+2k)!/(j! k!²)`. -/
noncomputable def cA (j k : ℕ) : ℂ :=
  (2 * j - k) * (j - 3 * k) / ((j + k) * (j + 2 * k)) *
    ((j + 2 * k).factorial / (j.factorial * k.factorial ^ 2))

theorem X_mul (i j : ℕ) : X i * X j = FreeZ.basis ℂ (PL 1) (vr i, [vr j]) := by
  rw [FreeZ.basis_eq_rnorm]
  rfl

theorem X_mul₃ (i j k : ℕ) :
    X i * (X j * X k) = FreeZ.basis ℂ (PL 1) (vr i, [vr j, vr k]) := by
  rw [FreeZ.basis_eq_rnorm]
  rfl

theorem X_mul₄ (i j k l : ℕ) :
    X i * (X j * (X k * X l)) = FreeZ.basis ℂ (PL 1) (vr i, [vr j, vr k, vr l]) := by
  rw [FreeZ.basis_eq_rnorm]
  rfl

theorem eval_X {n : ℕ∞} (a : (Lab 1).Var → NF ℂ n) (i : ℕ) :
    FreeZ.evalLin (PL 1) a (X i) = a (vr i) := FreeZ.evalLin_basis a (vr i) []

/-- Example 40 (`ex:mh`), (1): `f` is multihomogeneous of multidegree `(1, 2)`. -/
theorem ex1_multi : fA ∈ FreeZ.multi ℂ (PL 1) (mdeg (canon 2) ![1, 2]) := by
  have h : ∀ i j k : ℕ, ((vr i :: [vr j, vr k] : List _) : Multiset _) = mdeg (canon 2) ![1, 2] →
      X i * (X j * X k) ∈ FreeZ.multi ℂ (PL 1) (mdeg (canon 2) ![1, 2]) := fun i j k h => by
    rw [X_mul₃]
    exact FreeZ.basis_mem_wordSpan _ h
  refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (h 0 1 1 ?_))
    (Submodule.smul_mem _ _ (h 1 0 1 ?_))) (Submodule.smul_mem _ _ (h 1 1 0 ?_)) <;>
  · rw [mdeg, Fin.sum_univ_two]
    decide

theorem evA {n : ℕ∞} (a : (Lab 1).Var → NF ℂ n) : FreeZ.evalLin (PL 1) a fA =
    (4 : ℂ) • (a (canon 2 0) * (a (canon 2 1) * a (canon 2 1))) -
      (9 : ℂ) • (a (canon 2 1) * (a (canon 2 0) * a (canon 2 1))) +
        (3 : ℂ) • (a (canon 2 1) * (a (canon 2 1) * a (canon 2 0))) := by
  rw [fA, map_add, map_sub, map_smul, map_smul, map_smul]
  simp only [Cyc.evalLin_mul', eval_X]
  rfl

theorem choose_fact {i : ℕ} (hi : 1 ≤ i) (j : ℕ) : ((i + j - 1).choose j : ℂ) =
    (i + j).factorial / (i.factorial * j.factorial) * (i / (i + j)) := by
  have h1 := fact_choose (j := j) hi
  have h2 : ((i + j).factorial : ℂ) = (i + j) * (i + j - 1).factorial := by
    rw [← Nat.mul_factorial_pred (by omega : i + j ≠ 0)]
    push_cast
    ring
  have h3 : ((i : ℂ) + j) ≠ 0 := by exact_mod_cast (by omega : i + j ≠ 0)
  have h4 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h5 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [h2]
  field_simp
  linear_combination h1

theorem ex1_aux (n : ℕ∞) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (a : (Lab 1).Var → NF ℂ n)
    (h0 : a (canon 2 0) = e j) (h1 : a (canon 2 1) = e k) :
    FreeZ.evalLin (PL 1) a fA = cA j k • e (j + 2 * k) := by
  rw [evA, h0, h1, NF.e_mul_e ℂ n hk hk, NF.e_mul_e ℂ n hj hk, NF.e_mul_e ℂ n hk hj,
    mul_smul_comm, mul_smul_comm, mul_smul_comm, NF.e_mul_e ℂ n hj (by omega),
    NF.e_mul_e ℂ n hk (by omega), NF.e_mul_e ℂ n hk (by omega),
    show k + (j + k) = j + 2 * k by omega, show k + (k + j) = j + 2 * k by omega,
    show j + (k + k) = j + 2 * k by omega, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
    smul_smul, ← sub_smul, ← add_smul]
  congr 1
  have c1 := choose_fact hk k
  have c2 := choose_fact hj k
  have c3 := choose_fact hk j
  have c4 := choose_fact hj (k + k)
  have c5 := choose_fact hk (j + k)
  have c6 := choose_fact hk (k + j)
  rw [show j + (k + k) = j + 2 * k by omega] at c4
  rw [show k + (j + k) = j + 2 * k by omega] at c5
  rw [show k + (k + j) = j + 2 * k by omega] at c6
  rw [c1, c2, c3, c4, c5, c6, show k + j = j + k by omega, cA]
  have f1 : ((j + 2 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have f2 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have f3 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have f4 : ((j + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have f5 : ((k + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have g1 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have g2 : ((j : ℂ) + k) ≠ 0 := by exact_mod_cast (by omega : j + k ≠ 0)
  have g3 : ((j : ℂ) + 2 * k) ≠ 0 := by exact_mod_cast (by omega : j + 2 * k ≠ 0)
  have g4 : ((k : ℂ) + j) ≠ 0 := by exact_mod_cast (by omega : k + j ≠ 0)
  have g5 : ((k : ℂ) + (j + k)) ≠ 0 := by exact_mod_cast (by omega : k + (j + k) ≠ 0)
  have g6 : ((j : ℂ) + (k + k)) ≠ 0 := by exact_mod_cast (by omega : j + (k + k) ≠ 0)
  push_cast
  rw [show (k : ℂ) + (j + k) = j + 2 * k by ring, show (j : ℂ) + (k + k) = j + 2 * k by ring,
    show (k : ℂ) + j = j + k by ring, show (k : ℂ) + k = 2 * k by ring]
  field_simp
  ring

/-- Example 40 (`ex:mh`), (1): the values `f(e_j, e_k)` and the numbers `c_f(j, k)`. -/
theorem ex1_formula (n : ℕ) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (∀ a : (Lab 1).Var → NF ℂ n, a (canon 2 0) = e j → a (canon 2 1) = e k →
      FreeZ.evalLin (PL 1) a fA = cA j k • e (j + 2 * k)) ∧
      cf (canon 2) ![1, 2] fA ![j, k] = cA j k := by
  refine ⟨fun a h0 h1 => ex1_aux n hj hk a h0 h1, ?_⟩
  have h := Der.eval_eq_cf ⊤ (canon 2) ![1, 2] ex1_multi ![j, k] (by
    intro i
    fin_cases i
    · exact hj
    · exact hk)
  rw [ex1_aux ⊤ hj hk _ (Der.ev_x ⊤ (canon 2) ![j, k] 0) (Der.ev_x ⊤ (canon 2) ![j, k] 1),
    Fin.sum_univ_two] at h
  change cA j k • e (j + 2 * k) = _ • e (1 * j + 2 * k) at h
  rw [one_mul] at h
  exact (smul_left_injective ℂ (Chain.e_ne_zero (by omega) le_top) h).symm

/-- Example 40 (`ex:mh`), (1): `c_f(1,1), c_f(2,1) ≠ 0`, `c_f(j,1) ≠ 0` for `j ≥ 4`, and
`c_f(3,1) = c_f(1,2) = 0`. -/
theorem ex1_coef : cA 1 1 ≠ 0 ∧ cA 2 1 ≠ 0 ∧ (∀ j, 4 ≤ j → cA j 1 ≠ 0) ∧ cA 3 1 = 0 ∧
    cA 1 2 = 0 := by
  refine ⟨?_, ?_, fun j hj => ?_, ?_, ?_⟩
  · norm_num [cA, Nat.factorial]
  · norm_num [cA, Nat.factorial]
  · have h1 : (2 * j - (1 : ℕ) : ℂ) ≠ 0 := fun h => by
      have h2 : ((2 * j : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
        push_cast at h ⊢
        linear_combination h
      have := Nat.cast_injective h2
      omega
    have h3 : (j - 3 * (1 : ℕ) : ℂ) ≠ 0 := fun h => by
      have h2 : ((j : ℕ) : ℂ) = ((3 : ℕ) : ℂ) := by
        push_cast at h ⊢
        linear_combination h
      have := Nat.cast_injective h2
      omega
    have h4 : (j + (1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : j + 1 ≠ 0)
    have h5 : (j + 2 * (1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : j + 2 * 1 ≠ 0)
    refine mul_ne_zero (div_ne_zero (mul_ne_zero h1 h3) (mul_ne_zero h4 h5)) (div_ne_zero ?_
      (mul_ne_zero ?_ (pow_ne_zero _ ?_))) <;>
    exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  · norm_num [cA]
  · norm_num [cA]

theorem co_zero (n : ℕ∞) : co n 0 = 0 := dite_eq_right fun h => absurd h.1 (by norm_num)

theorem co_mul {n N : ℕ} (hN : N ≤ n) (u v : NF ℂ n) : co n N (u * v) =
    ∑ p ∈ antidiagonal N, ((N - 1).choose p.2 : ℂ) * (co n p.1 u * co n p.2 v) := by
  have h : (LinearMap.mul ℂ (NF ℂ n)).compr₂ (co n N) =
      ∑ p ∈ antidiagonal N, ((N - 1).choose p.2 : ℂ) •
        (LinearMap.mul ℂ ℂ).compl₁₂ (co n p.1) (co n p.2) := by
    refine Chain.bilin_ext fun i j hi hj => ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
      LinearMap.compr₂_apply, LinearMap.mul_apply', smul_eq_mul]
    rw [NF.e_mul_e ℂ n hi hj, map_smul, smul_eq_mul]
    by_cases hij : i + j = N
    · subst hij
      rw [Finset.sum_eq_single (i, j)]
      · rw [RF.co_same n ⟨by omega, by exact_mod_cast hN⟩,
          RF.co_same n ⟨hi, by exact_mod_cast (by omega : i ≤ n)⟩,
          RF.co_same n ⟨hj, by exact_mod_cast (by omega : j ≤ n)⟩, mul_one, mul_one, mul_one]
      · rintro ⟨p, q⟩ hp hne
        have hp := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        have h1 : i ≠ p := fun h1 => hne (by
          subst h1
          exact Prod.ext rfl (by change q = j; change i + q = i + j at hp; omega))
        rw [RF.co_ne _ h1, zero_mul, mul_zero]
      · exact fun h => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2
          (rfl : (i, j).1 + (i, j).2 = i + j)) h
    · rw [RF.co_ne _ hij, mul_zero]
      symm
      refine Finset.sum_eq_zero ?_
      rintro ⟨p, q⟩ hp
      have hp : p + q = N := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      by_cases h1 : i = p
      · have h2 : j ≠ q := by omega
        rw [RF.co_ne _ h2, mul_zero, mul_zero]
      · rw [RF.co_ne _ h1, zero_mul, mul_zero]
  have h1 := LinearMap.congr_fun₂ h u v
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
      LinearMap.compr₂_apply, LinearMap.mul_apply', smul_eq_mul] at h1
  exact h1

theorem co_mul_one {n : ℕ} (hn : 1 ≤ n) (u v : NF ℂ n) : co n 1 (u * v) = 0 := by
  rw [co_mul hn, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, co_zero]

theorem co_mul_two {n : ℕ} (hn : 2 ≤ n) (u v : NF ℂ n) :
    co n 2 (u * v) = co n 1 u * co n 1 v := by
  rw [co_mul hn, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, co_zero]

theorem co_mul_three {n : ℕ} (hn : 3 ≤ n) (u v : NF ℂ n) :
    co n 3 (u * v) = co n 1 u * co n 2 v + 2 * (co n 2 u * co n 1 v) := by
  rw [co_mul hn, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, co_zero]

theorem co_mul_four {n : ℕ} (hn : 4 ≤ n) (u v : NF ℂ n) : co n 4 (u * v) =
    co n 1 u * co n 3 v + 3 * (co n 2 u * co n 2 v) + 3 * (co n 3 u * co n 1 v) := by
  rw [co_mul hn, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, co_zero]

theorem co_mul_five {n : ℕ} (hn : 5 ≤ n) (u v : NF ℂ n) : co n 5 (u * v) =
    co n 1 u * co n 4 v + 4 * (co n 2 u * co n 3 v) + 6 * (co n 3 u * co n 2 v) +
      4 * (co n 4 u * co n 1 v) := by
  rw [co_mul hn, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, co_zero, Nat.choose]

theorem mem_O_co {n N : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n) (v : NF ℂ n) :
    v ∈ O n N ↔ (∀ k < N, co n k v = 0) ∧ co n N v ≠ 0 := by
  have hf : ∀ k : ℕ, (k.factorial : ℂ) ≠ 0 := fun k => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have h1 : ∀ k, 1 ≤ k → k ≤ n →
      co n k v = (k.factorial : ℂ) * PowerSeries.coeff k (md n v) := fun k hk hkn => by
    have h2 := repr_rd n (md n v) ⟨k, hk, by exact_mod_cast hkn⟩
    rw [rd_md] at h2
    rw [co, dite_eq_left ⟨hk, by exact_mod_cast hkn⟩]
    exact h2
  conv_lhs => rw [← rd_md n v]
  rw [rd_mem_O_iff hN hNn, h1 N hN hNn, mul_ne_zero_iff]
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨fun k hk => ?_, hf N, h3⟩
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [co_zero, LinearMap.zero_apply]
    · rw [h1 k h0 (by omega), h2 k h0 hk, mul_zero]
  · rintro ⟨h2, -, h3⟩
    refine ⟨fun k hk hkN => ?_, h3⟩
    have h4 := h2 k hkN
    rw [h1 k hk (by omega)] at h4
    exact (mul_eq_zero.1 h4).resolve_left (hf k)

/-- Example 40 (`ex:mh`), (1): the coefficients of `e_3`, `e_4`, `e_5` in `f(a, b)`. -/
theorem ex1_levels {n : ℕ} (hn : 5 ≤ n) (a : (Lab 1).Var → NF ℂ n) {α β : ℕ → ℂ}
    (hα : ∀ j, α j = co n j (a (canon 2 0))) (hβ : ∀ j, β j = co n j (a (canon 2 1))) :
    co n 3 (FreeZ.evalLin (PL 1) a fA) = cA 1 1 * α 1 * β 1 ^ 2 ∧
      (β 1 = 0 → co n 5 (FreeZ.evalLin (PL 1) a fA) = cA 1 2 * α 1 * β 2 ^ 2) ∧
      (α 1 = 0 → co n 4 (FreeZ.evalLin (PL 1) a fA) = cA 2 1 * α 2 * β 1 ^ 2) ∧
      (α 1 = 0 → α 2 = 0 → co n 5 (FreeZ.evalLin (PL 1) a fA) = cA 3 1 * α 3 * β 1 ^ 2) := by
  have c1 : cA 1 1 = -2 := by norm_num [cA, Nat.factorial]
  have c2 : cA 2 1 = -3 := by norm_num [cA, Nat.factorial]
  rw [evA, ex1_coef.2.2.2.1, ex1_coef.2.2.2.2, c1, c2]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, co_mul_one (by omega : 1 ≤ n),
    co_mul_two (by omega : 2 ≤ n), co_mul_three (by omega : 3 ≤ n),
    co_mul_four (by omega : 4 ≤ n), co_mul_five hn, ← hα, ← hβ]
  refine ⟨by ring, fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · rw [h]
    ring
  · rw [h]
    ring
  · rw [h, h']
    ring

/-- Example 40 (`ex:mh`), (1): `S(f) ⊇ {3, 4, 6, 7, …, n}` and `5 ∉ S(f)`; more precisely,
`S(f) = {3, 4, 6, 7, …, n}`. -/
theorem ex1_S (n : ℕ) : S n fA = {N | 3 ≤ N ∧ N ≤ n ∧ N ≠ 5} := by
  ext N
  constructor
  · intro h
    obtain ⟨h1, h2, a, ha⟩ := S_exists h
    obtain ⟨h3, h4⟩ := (mem_O_co h1 h2 _).1 ha
    refine ⟨?_, h2, ?_⟩
    · by_contra h5
      refine h4 ?_
      rw [evA]
      obtain rfl | rfl : N = 1 ∨ N = 2 := by omega
      · simp only [map_add, map_sub, map_smul, co_mul_one h2, smul_zero, sub_zero, add_zero]
      · simp only [map_add, map_sub, map_smul, co_mul_two h2, co_mul_one (by omega : 1 ≤ n),
          mul_zero, smul_zero, sub_zero, add_zero]
    · rintro rfl
      obtain ⟨l1, l2, l3, l4⟩ := ex1_levels h2 a (fun _ => rfl) fun _ => rfl
      rw [h3 3 (by norm_num)] at l1
      rw [h3 4 (by norm_num)] at l3
      rw [ex1_coef.2.2.2.2, zero_mul, zero_mul] at l2
      rw [ex1_coef.2.2.2.1, zero_mul, zero_mul] at l4
      by_cases hb : co n 1 (a (canon 2 1)) = 0
      · exact h4 (l2 hb)
      · have hb2 := pow_ne_zero 2 hb
        have ha1 := (mul_eq_zero.1 ((mul_eq_zero.1 l1.symm).resolve_right hb2)).resolve_left
          ex1_coef.1
        have ha2 := (mul_eq_zero.1 ((mul_eq_zero.1 (l3 ha1).symm).resolve_right hb2)).resolve_left
          ex1_coef.2.1
        exact h4 (l4 ha1 ha2)
  · rintro ⟨h1, h2, h3⟩
    have h4 : cA (N - 2) 1 ≠ 0 := by
      by_cases h5 : 4 ≤ N - 2
      · exact ex1_coef.2.2.1 _ h5
      · obtain h6 | h6 : N - 2 = 1 ∨ N - 2 = 2 := by omega
        · rw [h6]
          exact ex1_coef.1
        · rw [h6]
          exact ex1_coef.2.1
    have hs : ∑ i, ![1, 2] i * ![N - 2, 1] i = N := by
      rw [Fin.sum_univ_two]
      change 1 * (N - 2) + 2 * 1 = N
      omega
    refine mhB n (canon 2) ![1, 2] ex1_multi ⟨![N - 2, 1], fun i => ?_, ?_, ?_, hs.symm⟩
    · fin_cases i
      · change 1 ≤ N - 2
        omega
      · exact le_rfl
    · rw [(ex1_formula n (by omega : 1 ≤ N - 2) le_rfl).2]
      exact h4
    · rw [hs]
      exact h2

theorem ex1_not_space {n : ℕ} (hn : 5 ≤ n) :
    ¬ ∃ U : Submodule ℂ (NF ℂ n), (U : Set (NF ℂ n)) = img n fA := by
  rw [thmA_space, ex1_S]
  have h3 : 3 ∈ {N | 3 ≤ N ∧ N ≤ n ∧ N ≠ 5} := ⟨le_rfl, by omega, by norm_num⟩
  rintro (h | ⟨N₀, -, -, h⟩)
  · rw [h] at h3
    exact h3
  · rw [h] at h3
    have h5 : 5 ∈ Set.Icc N₀ n := ⟨h3.1.trans (by norm_num), hn⟩
    rw [← h] at h5
    exact h5.2.2 rfl

/-- Example 40 (`ex:mh`), (1): for `n ≥ 6` the image
`f(NF_n) = {0} ∪ O_3 ∪ O_4 ∪ O_6 ∪ O_7 ∪ ⋯ ∪ O_n` is not a vector space. -/
theorem ex1_img (n : ℕ) :
    img n fA = {0} ∪ (⋃ N ∈ {N | 3 ≤ N ∧ N ≤ n ∧ N ≠ 5}, O n N) ∧
      (6 ≤ n → ¬ ∃ U : Submodule ℂ (NF ℂ n), (U : Set (NF ℂ n)) = img n fA) :=
  ⟨by rw [(thmA n fA).1, ex1_S], fun h => ex1_not_space (by omega)⟩

/-! ### Example 40 (`ex:mh`), (2) -/

/-- Example 40 (`ex:mh`), (2): the polynomial `f(x, y) = x(x(yy)) - y(y(xx))`. -/
noncomputable def fB : (Lab 1).F ℂ := X 0 * (X 0 * (X 1 * X 1)) - X 1 * (X 1 * (X 0 * X 0))

/-- Example 40 (`ex:mh`), (2): `f` is multihomogeneous of multidegree `(2, 2)`, and
`⟨d,k⟩ = 2(k_1 + k_2)` is even. -/
theorem ex2_multi : fB ∈ FreeZ.multi ℂ (PL 1) (mdeg (canon 2) ![2, 2]) ∧
    ∀ k : Fin 2 → ℕ, ∑ i, ![2, 2] i * k i = 2 * (k 0 + k 1) := by
  refine ⟨?_, fun k => by rw [Fin.sum_univ_two]; change 2 * k 0 + 2 * k 1 = _; ring⟩
  rw [fB, X_mul₄, X_mul₄]
  refine Submodule.sub_mem _ (FreeZ.basis_mem_wordSpan _ ?_) (FreeZ.basis_mem_wordSpan _ ?_) <;>
  · rw [mdeg, Fin.sum_univ_two]
    decide

theorem evB {n : ℕ∞} (a : (Lab 1).Var → NF ℂ n) : FreeZ.evalLin (PL 1) a fB =
    a (canon 2 0) * (a (canon 2 0) * (a (canon 2 1) * a (canon 2 1))) -
      a (canon 2 1) * (a (canon 2 1) * (a (canon 2 0) * a (canon 2 0))) := by
  rw [fB, map_sub]
  simp only [Cyc.evalLin_mul', eval_X]
  rfl

/-- Example 40 (`ex:mh`), (2): `f(e_1, e_1) = 0` and `f(e_1 + e_2, e_1) = 4 e_5 + 12 e_6`. -/
theorem ex2_value (n : ℕ) (a : (Lab 1).Var → NF ℂ n) (h1 : a (canon 2 1) = e 1) :
    (a (canon 2 0) = e 1 → FreeZ.evalLin (PL 1) a fB = 0) ∧
      (a (canon 2 0) = e 1 + e 2 →
        FreeZ.evalLin (PL 1) a fB = (4 : ℂ) • e 5 + (12 : ℂ) • e 6) := by
  rw [evB, h1]
  refine ⟨fun h0 => by rw [h0, sub_self], fun h0 => ?_⟩
  rw [h0]
  have h : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (e i : NF ℂ n) * e j =
      ((i + j - 1).choose j : ℂ) • e (i + j) :=
    fun i j hi hj => NF.e_mul_e ℂ n hi hj
  simp only [add_mul, mul_add, smul_add, mul_smul_comm, h 1 1 (by norm_num) (by norm_num),
    h 1 2 (by norm_num) (by norm_num), h 2 1 (by norm_num) (by norm_num),
    h 2 2 (by norm_num) (by norm_num), h 1 3 (by norm_num) (by norm_num),
    h 2 3 (by norm_num) (by norm_num), h 1 4 (by norm_num) (by norm_num),
    h 2 4 (by norm_num) (by norm_num), h 1 5 (by norm_num) (by norm_num), Nat.reduceAdd,
    Nat.reduceSub, Nat.choose_self, Nat.cast_one, one_smul]
  norm_num [Nat.choose]
  module

theorem e_mul₄ {n : ℕ∞} {i j k l : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ c : ℂ, (e i * (e j * (e k * e l)) : NF ℂ n) = c • e (i + (j + (k + l))) := by
  rw [NF.e_mul_e ℂ n hk hl, mul_smul_comm, NF.e_mul_e ℂ n hj (by omega), mul_smul_comm,
    mul_smul_comm, NF.e_mul_e ℂ n hi (by omega), smul_smul, smul_smul]
  exact ⟨_, rfl⟩

/-- Example 40 (`ex:mh`), (2): `N_0 = 5 ∈ S(f)` and `4 ∉ S(f)`, although no value of `f` on basis
vectors lies in `O_5`. -/
theorem ex2_N {n : ℕ} (hn : 5 ≤ n) (y : (Σ i, Fin (![2, 2] i)) ↪ (Lab 1).Var) :
    Nf (lin (canon 2) ![2, 2] y fB) = 5 ∧ 5 ∈ S n fB ∧ 4 ∉ S n fB ∧
      ∀ (a : (Lab 1).Var → NF ℂ n) (j k : ℕ), 1 ≤ j → 1 ≤ k → a (canon 2 0) = e j →
        a (canon 2 1) = e k → FreeZ.evalLin (PL 1) a fB ∉ O n 5 := by
  have hv : FreeZ.evalLin (PL 1) (fun z => if z = vr 1 then (e 1 : NF ℂ n) else e 1 + e 2) fB =
      (4 : ℂ) • e 5 + (12 : ℂ) • e 6 :=
    (ex2_value n _ (ite_eq_left rfl)).2 (ite_eq_right (by decide : vr 0 ≠ vr 1))
  have h5 : 5 ∈ S n fB := by
    refine mem_S_of_O (by norm_num) ⟨_, hv⟩ ((mem_O_co (by norm_num) hn _).2 ?_)
    constructor
    · intro k hk
      rw [map_add, map_smul, map_smul, RF.co_ne _ (by omega), RF.co_ne _ (by omega), smul_zero,
        smul_zero, add_zero]
    · rw [map_add, map_smul, map_smul, RF.co_same n ⟨by norm_num, by exact_mod_cast hn⟩,
        RF.co_ne _ (by norm_num), smul_zero, add_zero, smul_eq_mul, mul_one]
      norm_num
  have hlow : ∀ N ∈ S n fB, 5 ≤ N := by
    intro N hN
    obtain ⟨h1, h2, a, ha⟩ := S_exists hN
    by_contra h3
    refine ((mem_O_co h1 h2 _).1 ha).2 ?_
    rw [evB]
    have h4 : N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;>
    · simp only [map_sub, co_mul_one (by omega : 1 ≤ n), co_mul_two (by omega : 2 ≤ n),
        co_mul_three (by omega : 3 ≤ n), co_mul_four (by omega : 4 ≤ n)]
      ring
  have hT : fB ∉ T n 1 := fun h => by
    obtain ⟨_, ⟨a, rfl⟩, h0, -⟩ := h5
    exact h0 ((Cyc.mem_T_one_iff _ _).1 h a)
  refine ⟨((mhA (canon 2) ![2, 2] y ex2_multi.1 hT).2.2.2).unique ⟨h5, hlow⟩, h5,
    fun h => absurd (hlow 4 h) (by norm_num), fun a j k hj hk h0 h1 h => ?_⟩
  refine ((mem_O_co (by norm_num) hn _).1 h).2 ?_
  obtain ⟨c1, h2⟩ := e_mul₄ (n := n) hj hj hk hk
  obtain ⟨c2, h3⟩ := e_mul₄ (n := n) hk hk hj hj
  rw [evB, h0, h1, h2, h3, map_sub, map_smul, map_smul, RF.co_ne _ (by omega),
    RF.co_ne _ (by omega), smul_zero, smul_zero, sub_zero]

/-! ### The remarks before Example 40 -/

/-- Section 4.2: the image of a multihomogeneous polynomial which is linear in one of the variables
need not be a vector space. -/
theorem linear_not_space : ∃ (m : ℕ) (x : Fin m ↪ (Lab 1).Var) (d : Fin m → ℕ) (i : Fin m)
    (f : (Lab 1).F ℂ), (∀ i, 1 ≤ d i) ∧ d i = 1 ∧ f ∈ FreeZ.multi ℂ (PL 1) (mdeg x d) ∧
      ∀ n : ℕ, 6 ≤ n → ¬ ∃ U : Submodule ℂ (NF ℂ n), (U : Set (NF ℂ n)) = img n f :=
  ⟨2, canon 2, ![1, 2], 0, fA, fun i => by fin_cases i <;> norm_num, rfl, ex1_multi,
    fun _ hn => ex1_not_space (by omega)⟩

/-- Section 4.2: the inclusion in Theorem 39 (`thm:mhimages`), (B), may be strict. -/
theorem mhB_strict {n : ℕ} (hn : 5 ≤ n) :
    {N | ∃ k : Fin 2 → ℕ, (∀ i, 1 ≤ k i) ∧ cf (canon 2) ![2, 2] fB k ≠ 0 ∧
      ∑ i, ![2, 2] i * k i ≤ n ∧ N = ∑ i, ![2, 2] i * k i} ⊂ S n fB := by
  refine ⟨mhB n (canon 2) ![2, 2] ex2_multi.1, fun h => ?_⟩
  have y : (Σ i, Fin (![2, 2] i)) ↪ (Lab 1).Var :=
    (finSigmaFinEquiv.toEmbedding.trans (canon _))
  obtain ⟨k, -, -, -, h1⟩ := h (ex2_N hn y).2.1
  rw [ex2_multi.2 k] at h1
  omega

end Im

end ZinbielGradedIdentities
