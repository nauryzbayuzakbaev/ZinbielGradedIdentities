/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.SuperModel
import ZinbielGradedIdentities.NFInf

/-!
# The measures of the block structures (Section 3.3, proof of Theorem 29 (`thm:NFsinf`))

* `SInf.mu`: the measure `μ_β`, the image of the Lebesgue measure on `{1 > s_1 > ⋯ > s_B > 0}`;
* `SInf.value_monomial`: the values of an admissible monomial as integrals with respect to `μ_β`;
* `SInf.nu_zero`: `∫ z^c Q(z_1^D, …, z_m^D) dν = 0` for all `Q` implies `z^c ν = 0` and `ν = 0`;
* `SInf.U_disjoint`, `SInf.alpha_zero`: the images `U_β` are disjoint, and `α_β = 0`.
-/

open Polynomial Module MeasureTheory Set

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

namespace SInf

open IntegralModel (PModel formalInt simplex)
open SMod

/-- The type of the block structures: a leading letter (or nothing) and a sequence of blocks, each
block being a letter or an unordered pair of letters. -/
abbrev BStr (Y : Type*) : Type _ := Option Y × List (Y ⊕ Sym2 Y)

variable {Y : Type*}

/-- The letter `i` belongs to the block. -/
def UMem (i : Y) : Y ⊕ Sym2 Y → Prop
  | .inl y => i = y
  | .inr p => i ∈ p

open Classical in
/-- Proof of Theorem 29 (`thm:NFsinf`), Step 2: the map that sets `z_i = s_b` if `x_i` belongs to
the block `β_b`, and `z_i = 1` if `x_i` is the leading letter. -/
noncomputable def zmap : (us : List (Y ⊕ Sym2 Y)) → (Fin us.length → ℝ) → Y → ℝ
  | [], _, _ => 1
  | u :: us, s, i => if UMem i u then s (0 : Fin (us.length + 1)) else
      zmap us (fun b => s (Fin.succ b)) i

/-- Proof of Theorem 29 (`thm:NFsinf`), Step 2: the measure `μ_β`, the image of the Lebesgue
measure on `{1 > s_1 > ⋯ > s_B > 0}`. -/
noncomputable def mu (q : BStr Y) : Measure (Y → ℝ) :=
  (volume.restrict (simplex 1 q.2.length)).map (zmap q.2)

/-- The image `U_β` of the open simplex. -/
noncomputable def U (q : BStr Y) : Set (Y → ℝ) := zmap q.2 '' simplex 1 q.2.length

/-- The block structures of the admissible multilinear monomials in the variables indexed by `Y`,
the parities of the variables being given by `par`. -/
def IsBS (par : Y → ZMod 2) (q : BStr Y) : Prop :=
  ∃ o bs, IsStr par o bs ∧ (word o bs).Nodup ∧ (∀ i, i ∈ word o bs) ∧ q = (o, unord bs)

/-- Proof of Theorem 29 (`thm:NFsinf`), Step 2: `z_i = s_b` if `x_i` belongs to `β_b`. -/
theorem zmap_block {us : List (Y ⊕ Sym2 Y)}
    (hd : us.Pairwise fun u v => ∀ i, UMem i u → ¬ UMem i v) (s : Fin us.length → ℝ)
    (b : Fin us.length) {i : Y} (h : UMem i (us.get b)) : zmap us s i = s b := by
  induction us with
  | nil => exact b.elim0
  | cons u us ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hd
    revert h
    refine Fin.cases (motive := fun b : Fin (us.length + 1) =>
      UMem i ((u :: us).get b) → zmap (u :: us) s i = s b) ?_ ?_ b
    · intro h
      exact ite_eq_left h
    · intro b h
      have h' : UMem i (us.get b) := h
      have h3 : ¬ UMem i u := fun hu => h1 _ (List.get_mem us b) i hu h'
      exact (ite_eq_right h3).trans (ih h2 (fun b => s (Fin.succ b)) b h')

/-- Proof of Theorem 29 (`thm:NFsinf`), Step 2: `z_i = 1` if `x_i` belongs to no block. -/
theorem zmap_lead {us : List (Y ⊕ Sym2 Y)} (s : Fin us.length → ℝ) {i : Y}
    (h : ∀ u ∈ us, ¬ UMem i u) : zmap us s i = 1 := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    exact (ite_eq_right (h u (List.mem_cons_self ..))).trans
      (ih _ fun v hv => h v (List.mem_cons_of_mem _ hv))

/-- Proof of Theorem 29 (`thm:NFsinf`), Step 2: the functions `ψ_i`: `ψ_i = f_i'` if the variable is
even, and `ψ_i = g_i` if it is odd. -/
noncomputable def psi (par : Y → ZMod 2) (f : Y → PModel ℂ) (g : Y → ℂ[X]) (i : Y) : ℂ[X] :=
  if par i = 0 then derivative (PModel.toPoly ℂ (f i)) else g i

/-- The block structure of blocks: the letters. -/
theorem umem_unord (i : Y) (b : Blk Y) :
    UMem i (Sum.map id (fun q : Y × Y => s(q.1, q.2)) b) ↔ i ∈ b.letters := by
  rcases b with y | ⟨y, z⟩
  · simp [UMem, Blk.letters]
  · simp [UMem, Blk.letters]

theorem zmap_cons_mem {b : Blk Y} {bs : List (Blk Y)} {i : Y} (h : i ∈ b.letters)
    (s : Fin ((unord bs).length + 1) → ℝ) : zmap (unord (b :: bs)) s i = s 0 :=
  ite_eq_left ((umem_unord i b).2 h)

theorem zmap_cons_notMem {b : Blk Y} {bs : List (Blk Y)} {i : Y} (h : i ∉ b.letters)
    (s : Fin ((unord bs).length + 1) → ℝ) :
    zmap (unord (b :: bs)) s i = zmap (unord bs) (fun b => s b.succ) i :=
  ite_eq_right (fun h' => h ((umem_unord i b).1 h'))

theorem zmap_unord_lead {bs : List (Blk Y)} {i : Y} (h : i ∉ bs.flatMap Blk.letters)
    (s : Fin (unord bs).length → ℝ) : zmap (unord bs) s i = 1 := by
  refine zmap_lead s fun u hu hi => h ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hu
  exact List.mem_flatMap.2 ⟨b, hb, (umem_unord i b).1 hi⟩

theorem continuous_zmap (us : List (Y ⊕ Sym2 Y)) : Continuous (zmap us) := by
  refine continuous_pi fun i => ?_
  induction us with
  | nil => exact continuous_const
  | cons u us ih =>
    by_cases h : UMem i u
    · have : (fun s => zmap (u :: us) s i) = fun s => s (0 : Fin (us.length + 1)) :=
        funext fun s => ite_eq_left h
      rw [this]
      exact continuous_apply (0 : Fin (us.length + 1))
    · have : (fun s => zmap (u :: us) s i) =
          fun s => zmap us (fun b => s (Fin.succ b)) i := funext fun s => ite_eq_right h
      rw [this]
      exact ih.comp (continuous_pi fun b => continuous_apply (Fin.succ b))

theorem zmap_mem {us : List (Y ⊕ Sym2 Y)} {s : Fin us.length → ℝ} (h : ∀ b, s b ∈ Ioo (0 : ℝ) 1)
    (i : Y) : 0 < zmap us s i ∧ zmap us s i ≤ 1 := by
  induction us with
  | nil => exact ⟨one_pos, le_rfl⟩
  | cons u us ih =>
    by_cases hu : UMem i u
    · rw [show zmap (u :: us) s i = s (0 : Fin (us.length + 1)) from ite_eq_left hu]
      exact ⟨(h _).1, (h _).2.le⟩
    · rw [show zmap (u :: us) s i = zmap us (fun b => s (Fin.succ b)) i from ite_eq_right hu]
      exact ih fun b => h (Fin.succ b)

/-- The product of the values over the letters of a block. -/
noncomputable def bval (ψ : Y → ℝ → ℂ) : Blk Y → ℝ → ℂ
  | .inl y, t => ψ y t
  | .inr q, t => ψ q.1 t * ψ q.2 t

theorem prod_flat (ψ : Y → ℝ → ℂ) {bs : List (Blk Y)} (hn : (bs.flatMap Blk.letters).Nodup)
    (s : Fin (unord bs).length → ℝ) :
    ((bs.flatMap Blk.letters).map fun i => ψ i (zmap (unord bs) s i)).prod =
      ∏ b, bval ψ (bs.get (Fin.cast (List.length_map _) b)) (s b) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons] at hn
    obtain ⟨-, h2, h3⟩ := List.nodup_append.1 hn
    have key : (∏ c : Fin (unord (b :: bs)).length,
        bval ψ ((b :: bs).get (Fin.cast (List.length_map _) c)) (s c)) =
        bval ψ b (s (0 : Fin ((unord bs).length + 1))) *
          ∏ c, bval ψ (bs.get (Fin.cast (List.length_map _) c)) (s (Fin.succ c)) :=
      Fin.prod_univ_succ (n := (unord bs).length)
        fun c => bval ψ ((b :: bs).get (Fin.cast (List.length_map _) c)) (s c)
    refine Eq.trans ?_ key.symm
    rw [List.flatMap_cons, List.map_append, List.prod_append, ← ih h2 fun c => s (Fin.succ c)]
    congr 1
    · have hb : ∀ i ∈ b.letters, zmap (unord (b :: bs)) s i =
          s (0 : Fin ((unord bs).length + 1)) := fun i hi => zmap_cons_mem hi s
      rcases b with y | ⟨y, z⟩
      · change ψ y (zmap _ s y) * 1 = ψ y _
        rw [mul_one, hb y (List.mem_cons_self ..)]
      · change ψ y (zmap _ s y) * (ψ z (zmap _ s z) * 1) = ψ y _ * ψ z _
        rw [mul_one, hb y (List.mem_cons_self ..), hb z (List.mem_cons_of_mem _ (by simp))]
    · refine congrArg _ (List.map_congr_left fun i hi => ?_)
      rw [zmap_cons_notMem (fun h => h3 i h i hi rfl) s]
      rfl

theorem bval_eq {par : Y → ZMod 2} (f : Y → PModel ℂ) (g : Y → ℂ[X]) {b : Blk Y}
    (h : Blk.Ok par b) (t : ℝ) :
    bval (fun i t => (psi par f g i).eval (t : ℂ)) b t = (phi ℂ f g b).eval (t : ℂ) := by
  rcases b with y | ⟨y, z⟩
  · have h : par y = 0 := h
    simp [bval, psi, phi, h]
  · obtain ⟨h1, h2⟩ : par y = 1 ∧ par z = 1 := h
    simp [bval, psi, phi, h1, h2]

theorem ofFn_cast {α : Type*} (l : List α) {k : ℕ} (h : k = l.length) :
    List.ofFn (fun b : Fin k => l.get (Fin.cast h b)) = l := by
  subst h
  exact List.ofFn_get l

theorem prod_univ_word [Fintype Y] {w : List Y} (hn : w.Nodup) (hall : ∀ i, i ∈ w) (h : Y → ℂ) :
    ∏ i, h i = (w.map h).prod := by
  classical
  rw [← List.prod_toFinset h hn]
  exact Finset.prod_congr (Finset.ext fun i => by simp [hall i]) fun _ _ => rfl

theorem measurable_zmap (us : List (Y ⊕ Sym2 Y)) : Measurable (zmap us) :=
  measurable_pi_iff.2 fun i => ((continuous_apply i).comp (continuous_zmap us)).measurable

/-- Proof of Theorem 29 (`thm:NFsinf`), Step 2: the value of an admissible monomial at `u = 1` is
`∫ ∏_i ψ_i(z_i) dμ_β(z)`. -/
theorem value_one [Fintype Y] {par : Y → ZMod 2} (f : Y → PModel ℂ) (g : Y → ℂ[X])
    {o : Option Y} {bs : List (Blk Y)} (h : IsStr par o bs) (hn : (word o bs).Nodup)
    (hall : ∀ i, i ∈ word o bs) :
    (o.elim 1 g).eval 1 * (Ib ℂ (bs.map (phi ℂ f g))).eval 1 =
      ∫ z, ∏ i, (psi par f g i).eval (z i : ℂ) ∂mu (o, unord bs) := by
  have hI : (Ib ℂ (bs.map (phi ℂ f g))).eval 1 = ∫ s in simplex 1 (unord bs).length,
      ∏ b, bval (fun i t => (psi par f g i).eval (t : ℂ))
        (bs.get (Fin.cast (List.length_map _) b)) (s b) := by
    have h1 := Ib_ofFn_eval (fun b : Fin (unord bs).length =>
      phi ℂ f g (bs.get (Fin.cast (List.length_map _) b))) (u := 1) zero_le_one
    rw [Complex.ofReal_one] at h1
    have h2 : List.ofFn (fun b : Fin (unord bs).length =>
        phi ℂ f g (bs.get (Fin.cast (List.length_map _) b))) = bs.map (phi ℂ f g) := by
      conv_rhs => rw [← ofFn_cast bs (List.length_map _ : (unord bs).length = _), List.map_ofFn]
      rfl
    rw [h2] at h1
    rw [h1]
    congr 1
    funext s
    exact Finset.prod_congr rfl fun b _ => (bval_eq f g (h.2 _ (List.get_mem _ _)) _).symm
  have hc : Continuous fun z : Y → ℝ => ∏ i, (psi par f g i).eval (z i : ℂ) :=
    continuous_finsetProd _ fun i _ =>
      (IntegralModel.continuous_eval_ofReal _).comp (continuous_apply i)
  rw [mu, integral_map (measurable_zmap _).aemeasurable
    hc.aestronglyMeasurable, hI,
    ← integral_const_mul]
  congr 1
  funext s
  rw [prod_univ_word hn hall, ← prod_flat _ (List.nodup_append.1 hn).2.1]
  cases o with
  | none =>
    rw [show (Option.elim none 1 g : ℂ[X]) = 1 from rfl, eval_one, one_mul]
    rfl
  | some y =>
    have hy : y ∉ bs.flatMap Blk.letters := fun hy =>
      (List.nodup_append.1 hn).2.2 y (List.mem_singleton_self y) y hy rfl
    have hy1 : par y = 1 := h.1 y rfl
    change (g y).eval 1 * _ = (psi par f g y).eval ((zmap (unord bs) s y : ℝ) : ℂ) *
      ((bs.flatMap Blk.letters).map fun i =>
        (psi par f g i).eval ((zmap (unord bs) s i : ℝ) : ℂ)).prod
    rw [zmap_unord_lead hy, psi, ite_eq_right (by rw [hy1]; exact one_ne_zero), Complex.ofReal_one]

/-- The element `u^{a+1}/(a+1)` of `𝓔`; its derivative is `u^a`. -/
noncomputable def fm (a : ℕ) : PModel ℂ := (a.factorial : ℂ) • PModel.mon ℂ (a + 1)

theorem fm_spec (a : ℕ) : PModel.toPoly ℂ (fm a) = C (((a + 1 : ℕ) : ℂ)⁻¹) * X ^ (a + 1) ∧
    derivative (PModel.toPoly ℂ (fm a)) = X ^ a := by
  have h : PModel.toPoly ℂ (fm a) = C (((a + 1 : ℕ) : ℂ)⁻¹) * X ^ (a + 1) := by
    rw [fm, PModel.toPoly_smul, PModel.toPoly_mon ℂ (by omega), smul_eq_C_mul, ← mul_assoc, ← C_mul,
      Nat.factorial_succ]
    congr 2
    have h1 : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a)
    push_cast
    rw [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ h1, mul_one]
  refine ⟨h, ?_⟩
  rw [h, derivative_C_mul_X_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), C_1, one_mul]
  rfl

/-- The degree of `φ_b`. -/
def bdeg (a : Y → ℕ) : Blk Y → ℕ
  | .inl y => a y
  | .inr q => a q.1 + a q.2

theorem Ib_monomial (a : Y → ℕ) (bs : List (Blk Y)) :
    ∃ c : ℂ, Ib ℂ (bs.map (phi ℂ (fun i => fm (a i)) fun i => X ^ a i)) =
      C c * X ^ ((bs.map (bdeg a)).sum + bs.length) := by
  induction bs with
  | nil => exact ⟨1, by simp [Ib]⟩
  | cons b bs ih =>
    obtain ⟨c, hc⟩ := ih
    have hp : phi ℂ (fun i => fm (a i)) (fun i => X ^ a i) b = X ^ bdeg a b := by
      rcases b with y | ⟨y, z⟩
      · exact (fm_spec (a y)).2
      · exact (pow_add _ _ _).symm
    refine ⟨c * (((bdeg a b + ((bs.map (bdeg a)).sum + bs.length) : ℕ) : ℂ) + 1)⁻¹, ?_⟩
    rw [List.map_cons, Ib, hc, hp, mul_left_comm, ← pow_add, IntegralModel.formalInt_C_mul_X_pow]
    congr 2
    rw [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem sum_bdeg (a : Y → ℕ) (bs : List (Blk Y)) :
    (bs.map (bdeg a)).sum = ((bs.flatMap Blk.letters).map a).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih]
    rcases b with y | ⟨y, z⟩ <;> simp [bdeg, Blk.letters]

theorem length_blocks {par : Y → ZMod 2} {bs : List (Blk Y)} (h : ∀ b ∈ bs, Blk.Ok par b) :
    2 * bs.length = 2 * ((bs.flatMap Blk.letters).map par).count 0 +
      ((bs.flatMap Blk.letters).map par).count 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have h1 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hb := h b (List.mem_cons_self ..)
    rw [List.flatMap_cons, List.map_append, List.count_append, List.count_append, List.length_cons]
    rcases b with y | ⟨y, z⟩
    · have : par y = 0 := hb
      have h2 : (([y] : List Y).map par).count 0 = 1 ∧ (([y] : List Y).map par).count 1 = 0 := by
        simp [this]
      change 2 * (bs.length + 1) = 2 * ((([y] : List Y).map par).count 0 + _) +
        ((([y] : List Y).map par).count 1 + _)
      rw [h2.1, h2.2]
      omega
    · obtain ⟨h3, h4⟩ : par y = 1 ∧ par z = 1 := hb
      have h2 : (([y, z] : List Y).map par).count 0 = 0 ∧
          (([y, z] : List Y).map par).count 1 = 2 := by
        simp [h3, h4]
      change 2 * (bs.length + 1) = 2 * ((([y, z] : List Y).map par).count 0 + _) +
        ((([y, z] : List Y).map par).count 1 + _)
      rw [h2.1, h2.2]
      omega

theorem card_filter_eq [Fintype Y] {par : Y → ZMod 2} {w : List Y} (hn : w.Nodup)
    (hall : ∀ i, i ∈ w) (p : ZMod 2) :
    (Finset.univ.filter fun i => par i = p).card = (w.map par).count p := by
  classical
  have h1 : (Finset.univ : Finset Y) = w.toFinset := Finset.ext fun i => by simp [hall i]
  have h2 : (Finset.univ.filter fun i => par i = p).card = ∑ i : Y, if par i = p then 1 else 0 :=
    Finset.card_filter _ _
  rw [h2, h1, List.sum_toFinset _ hn]
  clear h1 h2 hn hall
  induction w with
  | nil => rfl
  | cons y w ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.count_cons, add_comm]
    simp only [beq_iff_eq]

/-- Proof of Theorem 29 (`thm:NFsinf`), Step 2: if monomials are substituted for the variables, so
that `ψ_i = z^{a_i}`, then the value of `w` is `∫ ∏_i ψ_i(z_i) dμ_{β(w)}` times a common power of
`u`, and times `θ` if the number of the odd letters is odd. -/
theorem value_monomial [Fintype Y] {par : Y → ZMod 2} (a : Y → ℕ)
    {o : Option Y} {bs : List (Blk Y)} (h : IsStr par o bs) (hn : (word o bs).Nodup)
    (hall : ∀ i, i ∈ word o bs) (hne : word o bs ≠ []) :
    (∀ i, psi par (fun i => fm (a i)) (fun i => X ^ a i) i = X ^ a i) ∧
    ∃ (F : PModel ℂ) (G : ℂ[X]),
      rnormList ((word o bs).map (sub ℂ par (fun i => fm (a i)) fun i => X ^ a i)) =
        ofE ℂ F + ofO ℂ G ∧
      (Even (Finset.univ.filter fun i => par i = 1).card → G = 0 ∧ PModel.toPoly ℂ F =
        C (∫ z, ∏ i, (z i : ℂ) ^ a i ∂mu (o, unord bs)) * X ^ (∑ i, a i +
          ((Finset.univ.filter fun i => par i = 0).card +
            (Finset.univ.filter fun i => par i = 1).card / 2))) ∧
      (Odd (Finset.univ.filter fun i => par i = 1).card → F = 0 ∧ G =
        C (∫ z, ∏ i, (z i : ℂ) ^ a i ∂mu (o, unord bs)) * X ^ (∑ i, a i +
          ((Finset.univ.filter fun i => par i = 0).card +
            (Finset.univ.filter fun i => par i = 1).card / 2))) := by
  have hpsi : ∀ i, psi par (fun i => fm (a i)) (fun i => X ^ a i) i = X ^ a i := fun i => by
    rw [psi]
    split_ifs
    · exact (fm_spec (a i)).2
    · rfl
  refine ⟨hpsi, ?_⟩
  have hv := value_one (fun i => fm (a i)) (fun i => X ^ a i) h hn hall
  simp only [hpsi, eval_pow, eval_X] at hv
  rw [← hv, card_filter_eq hn hall 0, card_filter_eq hn hall 1]
  have hsum : ∑ i, a i = ((word o bs).map a).sum := by
    classical
    rw [← List.sum_toFinset a hn]
    exact Finset.sum_congr (Finset.ext fun i => by simp [hall i]) fun _ _ => rfl
  obtain ⟨c, hc⟩ := Ib_monomial a bs
  have hl := length_blocks h.2
  have heven := count_blocks h.2
  rw [hsum]
  cases o with
  | none =>
    have hbs : bs ≠ [] := by rintro rfl; exact hne rfl
    obtain ⟨F, hF, hF'⟩ := suffix_value ℂ (fun i => fm (a i)) (fun i => X ^ a i) hbs h.2
    refine ⟨F, 0, ?_, fun _ => ⟨rfl, ?_⟩, fun ho => absurd heven (Nat.not_even_iff_odd.2 ho)⟩
    · rw [hF, show ofO ℂ (0 : ℂ[X]) = 0 from rfl, add_zero]
    · rw [hF', hc, sum_bdeg]
      have : bs.length = (((word none bs).map par).count 0 +
          ((word none bs).map par).count 1 / 2) := by
        change bs.length = ((bs.flatMap Blk.letters).map par).count 0 +
          ((bs.flatMap Blk.letters).map par).count 1 / 2
        omega
      rw [← this]
      simp [word]
  | some y =>
    have hy : par y = 1 := h.1 y rfl
    have hc0 : ((word (some y) bs).map par).count 0 =
        ((bs.flatMap Blk.letters).map par).count 0 := by
      change (par y :: (bs.flatMap Blk.letters).map par).count 0 = _
      rw [hy]
      exact List.count_cons_of_ne (by decide)
    have hc1 : ((word (some y) bs).map par).count 1 =
        ((bs.flatMap Blk.letters).map par).count 1 + 1 := by
      change (par y :: (bs.flatMap Blk.letters).map par).count 1 = _
      rw [hy]
      exact List.count_cons_self
    refine ⟨0, X ^ a y * Ib ℂ (bs.map (phi ℂ (fun i => fm (a i)) fun i => X ^ a i)), ?_,
      fun he => ?_, fun _ => ⟨rfl, ?_⟩⟩
    · rw [blockvalue_lead ℂ (fun i => fm (a i)) (fun i => X ^ a i) h,
        show ofE ℂ (0 : PModel ℂ) = 0 from rfl, zero_add]
    · rw [hc1] at he
      exact absurd heven.add_one (Nat.not_odd_iff_even.2 he)
    · rw [hc0, hc1, hc, sum_bdeg]
      have : ((bs.flatMap Blk.letters).map par).count 0 +
          (((bs.flatMap Blk.letters).map par).count 1 + 1) / 2 = bs.length := by
        obtain ⟨k, hk⟩ := heven
        omega
      rw [this]
      simp only [Option.elim_some, eval_mul, eval_pow, eval_X, one_pow, one_mul, eval_C, mul_one]
      rw [mul_left_comm, ← pow_add]
      congr 2
      change _ = (a y :: (bs.flatMap Blk.letters).map a).sum + bs.length
      rw [List.sum_cons]
      omega

variable {m : ℕ}

theorem volume_simplex_lt_top (k : ℕ) : volume (simplex 1 k) < ⊤ :=
  (measure_mono (show simplex 1 k ⊆ Set.pi univ fun _ => Icc (0 : ℝ) 1 from
    fun _ hu i _ => Ioo_subset_Icc_self (hu.1 i))).trans_lt
    (isCompact_univ_pi fun _ : Fin k => isCompact_Icc (a := (0 : ℝ)) (b := 1)).measure_lt_top

instance (q : BStr (Fin m)) : IsFiniteMeasure (mu q) := ⟨by
  rw [mu, Measure.map_apply (measurable_zmap _) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]
  exact volume_simplex_lt_top _⟩

theorem mu_null (q : BStr (Fin m)) {E : Set (Fin m → ℝ)} (hE : MeasurableSet E)
    (h : ∀ s ∈ simplex 1 q.2.length, zmap q.2 s ∉ E) : mu q E = 0 := by
  rw [mu, Measure.map_apply (measurable_zmap _) hE,
    Measure.restrict_apply (measurable_zmap _ hE),
    show zmap q.2 ⁻¹' E ∩ simplex 1 q.2.length = ∅ from
      Set.eq_empty_of_forall_notMem fun s hs => h s hs.2 hs.1, measure_empty]

/-- Proof of Theorem 29 (`thm:NFsinf`), Step 2: `μ_β` is a finite measure on `[0,1]^m`, and it gives
no mass to the set `{z : ∏ z_i = 0}`. -/
theorem mu_support (q : BStr (Fin m)) : IsFiniteMeasure (mu q) ∧
    mu q (Icc (0 : Fin m → ℝ) 1)ᶜ = 0 ∧ mu q {z | ∏ i, z i = 0} = 0 := by
  refine ⟨inferInstance, mu_null q measurableSet_Icc.compl fun s hs h => h ?_, mu_null q ?_ ?_⟩
  · exact ⟨fun i => (zmap_mem hs.1 i).1.le, fun i => (zmap_mem hs.1 i).2⟩
  · exact measurableSet_eq_fun (by fun_prop) measurable_const
  · intro s hs h
    exact (Finset.prod_pos fun i _ => (zmap_mem hs.1 i).1).ne' h

theorem mu_ae_mem (q : BStr (Fin m)) : ∀ᵐ z ∂mu q, z ∈ Icc (0 : Fin m → ℝ) 1 :=
  (mu_support q).2.1

theorem integrable_mu (q : BStr (Fin m)) {F : (Fin m → ℝ) → ℝ} (hF : Continuous F) :
    Integrable F (mu q) := by
  have h : IntegrableOn F (Icc (0 : Fin m → ℝ) 1) (mu q) :=
    hF.continuousOn.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (mu_ae_mem q)] at h

/-- The weight `z^c`. -/
def wt (c : Fin m → ℕ) (z : Fin m → ℝ) : ℝ := ∏ i, z i ^ c i

theorem continuous_wt (c : Fin m → ℕ) : Continuous (wt c) := by
  unfold wt; fun_prop

theorem wt_mem {c : Fin m → ℕ} {z : Fin m → ℝ} (hz : z ∈ Icc (0 : Fin m → ℝ) 1) :
    0 ≤ wt c z ∧ wt c z ≤ 1 :=
  ⟨Finset.prod_nonneg fun i _ => pow_nonneg (hz.1 i) _,
    Finset.prod_le_one₀ (fun i _ => pow_nonneg (hz.1 i) _)
      fun i _ => pow_le_one₀ (hz.1 i) (hz.2 i)⟩

theorem wt_ne_zero (c : Fin m → ℕ) (q : BStr (Fin m)) : ∀ᵐ z ∂mu q, wt c z ≠ 0 := by
  have h : ∀ᵐ z ∂mu q, ¬ ∏ i, z i = 0 := (measure_eq_zero_iff_ae_notMem.1 (mu_support q).2.2)
  filter_upwards [h] with z hz
  exact Finset.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (Finset.prod_ne_zero_iff.1 hz i hi)

/-- The Stone–Weierstrass step: `∫ z^c G dν = 0` for every continuous function `G`. -/
theorem nu_continuous (Q : Finset (BStr (Fin m))) (α : BStr (Fin m) → ℝ) (c : Fin m → ℕ) {D : ℕ}
    (hD : 1 ≤ D) (h : ∀ P : MvPolynomial (Fin m) ℝ, ∑ q ∈ Q, α q *
      ∫ z, wt c z * MvPolynomial.eval (fun i => z i ^ D) P ∂mu q = 0)
    {G : (Fin m → ℝ) → ℝ} (hG : Continuous G) : ∑ q ∈ Q, α q * ∫ z, wt c z * G z ∂mu q = 0 := by
  set C := ∑ q ∈ Q, |α q| * (mu q).real univ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun q _ => mul_nonneg (abs_nonneg _) measureReal_nonneg
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
  have hε' : 0 < ε / (C + 1) := by positivity
  obtain ⟨_, ⟨P, rfl⟩, hd'⟩ := (NFInf.dense_pow (m := m) hD).exists_dist_lt
    ⟨fun s : Icc (0 : Fin m → ℝ) 1 => G s.1, hG.comp continuous_subtypeVal⟩ hε'
  have hb : ∀ z ∈ Icc (0 : Fin m → ℝ) 1,
      ‖G z - MvPolynomial.eval (fun i => z i ^ D) P‖ ≤ ε / (C + 1) := fun z hz =>
    ((ContinuousMap.dist_apply_le_dist (f := ⟨fun s : Icc (0 : Fin m → ℝ) 1 => G s.1,
      hG.comp continuous_subtypeVal⟩) (g := NFInf.powPoly D m P) ⟨z, hz⟩).trans hd'.le)
  have hcP : Continuous fun z : Fin m → ℝ => MvPolynomial.eval (fun i => z i ^ D) P :=
    (MvPolynomial.continuous_eval P).comp (by fun_prop)
  have hq : ∀ q, |∫ z, wt c z * G z ∂mu q -
      ∫ z, wt c z * MvPolynomial.eval (fun i => z i ^ D) P ∂mu q| ≤
        ε / (C + 1) * (mu q).real univ := fun q => by
    have h1 := integral_sub (μ := mu q) (f := fun z => wt c z * G z)
      (g := fun z => wt c z * MvPolynomial.eval (fun i => z i ^ D) P)
      (integrable_mu q ((continuous_wt c).mul hG)) (integrable_mu q ((continuous_wt c).mul hcP))
    rw [← h1, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (μ := mu q) ?_
    filter_upwards [mu_ae_mem q] with z hz
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (wt_mem hz).1]
    exact (mul_le_mul (wt_mem hz).2 (hb z hz) (norm_nonneg _) zero_le_one).trans (one_mul _).le
  calc |∑ q ∈ Q, α q * ∫ z, wt c z * G z ∂mu q|
      = |∑ q ∈ Q, α q * (∫ z, wt c z * G z ∂mu q -
          ∫ z, wt c z * MvPolynomial.eval (fun i => z i ^ D) P ∂mu q)| := by
        simp only [mul_sub]
        rw [Finset.sum_sub_distrib, h P, sub_zero]
    _ ≤ ∑ q ∈ Q, |α q| * (ε / (C + 1) * (mu q).real univ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hq q) (abs_nonneg _)
    _ = ε / (C + 1) * C := by
        rw [hC, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
    _ ≤ 0 + ε := by
        rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

/-- The weight can be removed: `∫ G dν = 0` for every bounded continuous function `G`. -/
theorem nu_bounded (Q : Finset (BStr (Fin m))) (α : BStr (Fin m) → ℝ) (c : Fin m → ℕ)
    (h : ∀ G : (Fin m → ℝ) → ℝ, Continuous G → ∑ q ∈ Q, α q * ∫ z, wt c z * G z ∂mu q = 0)
    {G : (Fin m → ℝ) → ℝ} (hG : Continuous G) {M : ℝ} (hM : ∀ z, |G z| ≤ M) :
    ∑ q ∈ Q, α q * ∫ z, G z ∂mu q = 0 := by
  have hpos : ∀ (n : ℕ) z, 0 < wt c z ^ 2 + 1 / ((n : ℝ) + 1) := fun n z => by positivity
  let g : ℕ → (Fin m → ℝ) → ℝ := fun n z => G z * wt c z / (wt c z ^ 2 + 1 / ((n : ℝ) + 1))
  have hg : ∀ n, Continuous (g n) := fun n =>
    (hG.mul (continuous_wt c)).div (((continuous_wt c).pow 2).add continuous_const)
      fun z => (hpos n z).ne'
  have hlim : ∀ q, Filter.Tendsto (fun n => ∫ z, wt c z * g n z ∂mu q) Filter.atTop
      (nhds (∫ z, G z ∂mu q)) := fun q => by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => ((continuous_wt c).mul (hg n)).aestronglyMeasurable) (integrable_const _)
      (fun n => Filter.Eventually.of_forall fun z => ?_) ?_
    · have h1 : wt c z * g n z = G z * (wt c z ^ 2 / (wt c z ^ 2 + 1 / ((n : ℝ) + 1))) := by
        simp only [g]; ring
      rw [h1, Real.norm_eq_abs, abs_mul]
      have h2 : |wt c z ^ 2 / (wt c z ^ 2 + 1 / ((n : ℝ) + 1))| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (hpos n z).le), div_le_one (hpos n z)]
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith
      calc |G z| * |wt c z ^ 2 / (wt c z ^ 2 + 1 / ((n : ℝ) + 1))| ≤ |G z| * 1 :=
            mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ ≤ M := by rw [mul_one]; exact hM z
    · filter_upwards [wt_ne_zero c q] with z hz
      have h1 : (fun n => wt c z * g n z) =
          fun n : ℕ => G z * (wt c z ^ 2 / (wt c z ^ 2 + 1 / ((n : ℝ) + 1))) := by
        funext n
        simp only [g]; ring
      have h2 : wt c z ^ 2 ≠ 0 := pow_ne_zero 2 hz
      have h3 := (tendsto_const_nhds (x := G z)).mul ((tendsto_const_nhds (x := wt c z ^ 2)).div
        ((tendsto_const_nhds (x := wt c z ^ 2)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) (by rwa [add_zero]))
      rw [add_zero, div_self h2, mul_one] at h3
      rw [h1]
      exact h3
  have h1 : Filter.Tendsto (fun n => ∑ q ∈ Q, α q * ∫ z, wt c z * g n z ∂mu q) Filter.atTop
      (nhds (∑ q ∈ Q, α q * ∫ z, G z ∂mu q)) :=
    tendsto_finsetSum _ fun q _ => (hlim q).const_mul _
  have h2 : (fun n => ∑ q ∈ Q, α q * ∫ z, wt c z * g n z ∂mu q) = fun _ => 0 :=
    funext fun n => h _ (hg n)
  rw [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- A real combination of the measures `μ_β` that vanishes on the bounded continuous functions
vanishes on all integrable functions. -/
theorem nu_integrable (Q : Finset (BStr (Fin m))) (α : BStr (Fin m) → ℝ)
    (h : ∀ G : (Fin m → ℝ) → ℝ, Continuous G → ∀ M : ℝ, (∀ z, |G z| ≤ M) →
      ∑ q ∈ Q, α q * ∫ z, G z ∂mu q = 0)
    {F : (Fin m → ℝ) → ℝ} (hF : ∀ q, Integrable F (mu q)) :
    ∑ q ∈ Q, α q * ∫ z, F z ∂mu q = 0 := by
  let N : (BStr (Fin m) → ℝ) → Measure (Fin m → ℝ) := fun α => ∑ q ∈ Q, (α q).toNNReal • mu q
  have hN : ∀ α (F : (Fin m → ℝ) → ℝ), (∀ q, Integrable F (mu q)) →
      ∫ z, F z ∂N α = ∑ q ∈ Q, ((α q).toNNReal : ℝ) * ∫ z, F z ∂mu q := fun α F hF => by
    rw [integral_finsetSum_measure fun q _ => (hF q).smul_measure_nnreal]
    exact Finset.sum_congr rfl fun q _ => integral_smul_nnreal_measure _ _
  have hfin : ∀ α, IsFiniteMeasure (N α) := fun α => ⟨by
    simp only [N, FunLike.coe_sum, Finset.sum_apply]
    exact ENNReal.sum_lt_top.2 fun q _ => measure_lt_top _ _⟩
  have hsub : ∀ F : (Fin m → ℝ) → ℝ, (∀ q, Integrable F (mu q)) →
      ∑ q ∈ Q, α q * ∫ z, F z ∂mu q = ∫ z, F z ∂N α - ∫ z, F z ∂N (-α) := fun F hF => by
    rw [hN α F hF, hN (-α) F hF, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← sub_mul, Pi.neg_apply, Real.coe_toNNReal', Real.coe_toNNReal',
      max_zero_sub_max_neg_zero_eq_self]
  have := hfin α
  have := hfin (-α)
  have heq : N α = N (-α) := ext_of_forall_integral_eq_of_IsFiniteMeasure fun G => by
    refine sub_eq_zero.1 ?_
    rw [← hsub _ fun q => integrable_mu q G.continuous]
    exact h G G.continuous ‖G‖ fun z => G.norm_coe_le_norm z
  rw [hsub F hF, heq, sub_self]

/-- Proof of Theorem 29 (`thm:NFsinf`), Step 2: let `ν = ∑_β α_β μ_β`. If
`∫ z^c Q(z_1^D, …, z_m^D) dν = 0` for all polynomials `Q`, then `z^c ν = 0` by the
Stone–Weierstrass theorem, and `ν = 0`. -/
theorem nu_zero (Q : Finset (BStr (Fin m))) (α : BStr (Fin m) → ℂ) (c : Fin m → ℕ) {D : ℕ}
    (hD : 1 ≤ D) (h : ∀ P : MvPolynomial (Fin m) ℂ, ∑ q ∈ Q, α q *
      ∫ z, (∏ i, (z i : ℂ) ^ c i) * MvPolynomial.eval (fun i => (z i : ℂ) ^ D) P ∂mu q = 0) :
    (∀ E, MeasurableSet E →
      ∑ q ∈ Q, α q * ((∫ z in E, ∏ i, z i ^ c i ∂mu q : ℝ) : ℂ) = 0) ∧
    ∀ E, MeasurableSet E → ∑ q ∈ Q, α q * ((mu q).real E : ℂ) = 0 := by
  have hreal : ∀ (P : MvPolynomial (Fin m) ℝ) q, ∫ z, (∏ i, (z i : ℂ) ^ c i) *
      MvPolynomial.eval (fun i => (z i : ℂ) ^ D) (P.map Complex.ofRealHom) ∂mu q =
      ((∫ z, wt c z * MvPolynomial.eval (fun i => z i ^ D) P ∂mu q : ℝ) : ℂ) := fun P q => by
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := mu q)
      (f := fun z => wt c z * MvPolynomial.eval (fun i => z i ^ D) P))
    congr 1
    funext z
    rw [MvPolynomial.eval_map]
    have := MvPolynomial.eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) (fun i => z i ^ D) P
    rw [RingHom.comp_id] at this
    have h2 : MvPolynomial.eval₂ Complex.ofRealHom (fun i => (z i : ℂ) ^ D) P =
        ((MvPolynomial.eval (fun i => z i ^ D) P : ℝ) : ℂ) := by
      change _ = Complex.ofRealHom (MvPolynomial.eval₂ (RingHom.id ℝ) _ P)
      rw [this]
      congr 1
      funext i
      simp
    rw [h2, wt]
    push_cast
    rfl
  have key : ∀ F : (Fin m → ℝ) → ℝ, (∀ q, Integrable F (mu q)) →
      ∑ q ∈ Q, α q * ((∫ z, F z ∂mu q : ℝ) : ℂ) = 0 := fun F hF => by
    have hp : ∀ β : BStr (Fin m) → ℝ, (∀ P : MvPolynomial (Fin m) ℝ, ∑ q ∈ Q, β q *
        ∫ z, wt c z * MvPolynomial.eval (fun i => z i ^ D) P ∂mu q = 0) →
        ∑ q ∈ Q, β q * ∫ z, F z ∂mu q = 0 := fun β hβ =>
      nu_integrable Q β (fun G hG M hM => nu_bounded Q β c
        (fun G hG => nu_continuous Q β c hD hβ hG) hG hM) hF
    have hP : ∀ P : MvPolynomial (Fin m) ℝ, ∑ q ∈ Q, α q *
        ((∫ z, wt c z * MvPolynomial.eval (fun i => z i ^ D) P ∂mu q : ℝ) : ℂ) = 0 := fun P => by
      rw [← h (P.map Complex.ofRealHom)]
      exact Finset.sum_congr rfl fun q _ => by rw [hreal]
    refine Complex.ext ?_ ?_
    · rw [Complex.re_sum, Complex.zero_re]
      simp only [Complex.re_mul_ofReal]
      refine hp _ fun P => ?_
      have := congrArg Complex.re (hP P)
      rw [Complex.re_sum, Complex.zero_re] at this
      simpa only [Complex.re_mul_ofReal] using this
    · rw [Complex.im_sum, Complex.zero_im]
      simp only [Complex.im_mul_ofReal]
      refine hp _ fun P => ?_
      have := congrArg Complex.im (hP P)
      rw [Complex.im_sum, Complex.zero_im] at this
      simpa only [Complex.im_mul_ofReal] using this
  refine ⟨fun E hE => ?_, fun E hE => ?_⟩
  · have := key (E.indicator (wt c)) fun q => (integrable_mu q (continuous_wt c)).indicator hE
    simp only [integral_indicator hE] at this
    exact this
  · have := key (E.indicator fun _ => 1) fun q => (integrable_const 1).indicator hE
    simp only [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one] at this
    exact this

theorem letters_ne_nil (b : Blk Y) : ∃ i, i ∈ b.letters := by
  rcases b with y | ⟨y, z⟩
  · exact ⟨y, List.mem_cons_self ..⟩
  · exact ⟨y, List.mem_cons_self ..⟩

theorem zmap_exists {bs : List (Blk Y)} {i : Y} (h : i ∈ bs.flatMap Blk.letters)
    (s : Fin (unord bs).length → ℝ) : ∃ k, zmap (unord bs) s i = s k := by
  induction bs with
  | nil => exact absurd h (by simp)
  | cons b bs ih =>
    by_cases hb : i ∈ b.letters
    · exact ⟨(0 : Fin ((unord bs).length + 1)), zmap_cons_mem hb s⟩
    · rw [List.flatMap_cons] at h
      obtain ⟨k, hk⟩ := ih ((List.mem_append.1 h).resolve_left hb) fun c => s (Fin.succ c)
      exact ⟨Fin.succ k, (zmap_cons_notMem hb s).trans hk⟩

theorem zmap_cons_lt {b : Blk Y} {bs : List (Blk Y)} {i : Y}
    (h : i ∈ (b :: bs).flatMap Blk.letters) (hb : i ∉ b.letters)
    {s : Fin ((unord bs).length + 1) → ℝ} (hs : StrictAnti s) :
    zmap (unord (b :: bs)) s i < s 0 := by
  rw [List.flatMap_cons] at h
  obtain ⟨k, hk⟩ := zmap_exists ((List.mem_append.1 h).resolve_left hb) fun c => s (Fin.succ c)
  rw [zmap_cons_notMem hb s, hk]
  exact hs (Fin.succ_pos k)

theorem zmap_cons_le {b : Blk Y} {bs : List (Blk Y)} {i : Y}
    (h : i ∈ (b :: bs).flatMap Blk.letters) {s : Fin ((unord bs).length + 1) → ℝ}
    (hs : StrictAnti s) : zmap (unord (b :: bs)) s i ≤ s 0 := by
  by_cases hb : i ∈ b.letters
  · exact (zmap_cons_mem hb s).le
  · exact (zmap_cons_lt h hb hs).le

theorem block_eq {par : Y → ZMod 2} {b b' : Blk Y} (h : Blk.Ok par b) (h' : Blk.Ok par b')
    (he : ∀ i, i ∈ b.letters ↔ i ∈ b'.letters) :
    (Sum.map id (fun q : Y × Y => s(q.1, q.2)) b : Y ⊕ Sym2 Y) =
      Sum.map id (fun q : Y × Y => s(q.1, q.2)) b' := by
  rcases b with y | ⟨y, z⟩ <;> rcases b' with y' | ⟨y', z'⟩
  · have : y = y' := by simpa [Blk.letters] using (he y).1 (List.mem_cons_self ..)
    rw [this]
  · have h1 : y' = y := by simpa [Blk.letters] using (he y').2 (List.mem_cons_self ..)
    have h2 : par y = 0 := h
    have h3 : par y' = 1 := h'.1
    rw [h1, h2] at h3
    exact absurd h3 zero_ne_one
  · have h1 : y = y' := by simpa [Blk.letters] using (he y).1 (List.mem_cons_self ..)
    have h2 : par y' = 0 := h'
    have h3 : par y = 1 := h.1
    rw [h1, h2] at h3
    exact absurd h3 zero_ne_one
  · refine congrArg Sum.inr (Sym2.ext fun i => ?_)
    have := he i
    simpa [Blk.letters, Sym2.mem_iff] using this

/-- The blocks are determined by the values `z_i`. -/
theorem str_unique {par : Y → ZMod 2} {bs bs' : List (Blk Y)} (h : ∀ b ∈ bs, Blk.Ok par b)
    (h' : ∀ b ∈ bs', Blk.Ok par b) (hn : (bs.flatMap Blk.letters).Nodup)
    (hn' : (bs'.flatMap Blk.letters).Nodup)
    (hl : ∀ i, i ∈ bs.flatMap Blk.letters ↔ i ∈ bs'.flatMap Blk.letters)
    {s : Fin (unord bs).length → ℝ} {s' : Fin (unord bs').length → ℝ} (hs : StrictAnti s)
    (hs' : StrictAnti s')
    (hz : ∀ i ∈ bs.flatMap Blk.letters, zmap (unord bs) s i = zmap (unord bs') s' i) :
    unord bs = unord bs' := by
  induction bs generalizing bs' with
  | nil =>
    cases bs' with
    | nil => rfl
    | cons b' bs' =>
      obtain ⟨i, hi⟩ := letters_ne_nil b'
      exact absurd ((hl i).2 (List.mem_append_left _ hi)) (by simp)
  | cons b bs ih =>
    cases bs' with
    | nil =>
      obtain ⟨i, hi⟩ := letters_ne_nil b
      exact absurd ((hl i).1 (List.mem_append_left _ hi)) (by simp)
    | cons b' bs' =>
      have hs1 : StrictAnti (show Fin ((unord bs).length + 1) → ℝ from s) := hs
      have hs1' : StrictAnti (show Fin ((unord bs').length + 1) → ℝ from s') := hs'
      have h0 : s (0 : Fin ((unord bs).length + 1)) = s' (0 : Fin ((unord bs').length + 1)) := by
        refine le_antisymm ?_ ?_
        · obtain ⟨i, hi⟩ := letters_ne_nil b
          have hi' : i ∈ (b :: bs).flatMap Blk.letters := List.mem_append_left _ hi
          rw [← zmap_cons_mem hi s]
          exact (hz i hi').le.trans (zmap_cons_le ((hl i).1 hi') hs1')
        · obtain ⟨i, hi⟩ := letters_ne_nil b'
          have hi' : i ∈ (b' :: bs').flatMap Blk.letters := List.mem_append_left _ hi
          rw [← zmap_cons_mem hi s']
          exact (hz i ((hl i).2 hi')).ge.trans (zmap_cons_le ((hl i).2 hi') hs1)
      have hb : ∀ i, i ∈ b.letters ↔ i ∈ b'.letters := by
        intro i
        constructor
        · intro hi
          have hi' : i ∈ (b :: bs).flatMap Blk.letters := List.mem_append_left _ hi
          by_contra hc
          have h1 := zmap_cons_lt ((hl i).1 hi') hc hs1'
          have h2 := hz i hi'
          rw [zmap_cons_mem hi s] at h2
          exact absurd (h2.symm.trans h0) h1.ne
        · intro hi
          have hi' : i ∈ (b' :: bs').flatMap Blk.letters := List.mem_append_left _ hi
          by_contra hc
          have h1 := zmap_cons_lt ((hl i).2 hi') hc hs1
          have h2 := hz i ((hl i).2 hi')
          rw [zmap_cons_mem hi s'] at h2
          exact absurd (h2.trans h0.symm) h1.ne
      rw [List.flatMap_cons] at hn hn'
      obtain ⟨-, hn2, hn3⟩ := List.nodup_append.1 hn
      obtain ⟨-, hn2', hn3'⟩ := List.nodup_append.1 hn'
      have hl2 : ∀ i, i ∈ bs.flatMap Blk.letters ↔ i ∈ bs'.flatMap Blk.letters := by
        intro i
        constructor
        · intro hi
          exact (List.mem_append.1 ((hl i).1 (List.mem_append_right _ hi))).resolve_left
            fun hc => hn3 i ((hb i).2 hc) i hi rfl
        · intro hi
          exact (List.mem_append.1 ((hl i).2 (List.mem_append_right _ hi))).resolve_left
            fun hc => hn3' i ((hb i).1 hc) i hi rfl
      have hrec := ih (bs' := bs') (fun b hb => h b (List.mem_cons_of_mem _ hb))
        (fun b hb => h' b (List.mem_cons_of_mem _ hb)) hn2 hn2' hl2
        (s := fun c => s (Fin.succ c)) (s' := fun c => s' (Fin.succ c))
        (fun a c hac => hs1 (Fin.succ_lt_succ_iff.2 hac))
        (fun a c hac => hs1' (Fin.succ_lt_succ_iff.2 hac)) fun i hi => by
          have h1 := hz i (List.mem_append_right _ hi)
          rwa [zmap_cons_notMem (fun hc => hn3 i hc i hi rfl) s,
            zmap_cons_notMem (fun hc => hn3' i hc i ((hl2 i).1 hi) rfl) s'] at h1
      exact congrArg₂ List.cons (block_eq (h b (List.mem_cons_self ..))
        (h' b' (List.mem_cons_self ..)) hb) hrec

/-- `z_i = 1` exactly for the leading letter. -/
theorem mem_flat_iff {o : Option Y} {bs : List (Blk Y)} (hn : (word o bs).Nodup) {i : Y}
    (hi : i ∈ word o bs) {s : Fin (unord bs).length → ℝ} (hs : s ∈ simplex 1 (unord bs).length) :
    (i ∈ bs.flatMap Blk.letters ↔ zmap (unord bs) s i ≠ 1) ∧
      (o = some i ↔ zmap (unord bs) s i = 1) := by
  have h1 : i ∈ bs.flatMap Blk.letters → zmap (unord bs) s i ≠ 1 := fun h => by
    obtain ⟨k, hk⟩ := zmap_exists h s
    rw [hk]
    exact (hs.1 k).2.ne
  have h2 : o = some i → i ∉ bs.flatMap Blk.letters := by
    rintro rfl h
    exact (List.nodup_append.1 hn).2.2 i (List.mem_singleton_self i) i h rfl
  have h3 : i ∈ bs.flatMap Blk.letters ∨ o = some i := by
    rcases List.mem_append.1 hi with h | h
    · right
      cases o with
      | none => exact absurd h (by simp)
      | some y => rw [List.mem_singleton.1 (show i ∈ [y] from h)]
    · exact Or.inl h
  refine ⟨⟨h1, fun h => h3.resolve_right fun ho => h (zmap_unord_lead (h2 ho) s)⟩,
    ⟨fun ho => zmap_unord_lead (h2 ho) s, fun h => h3.resolve_left fun hf => h1 hf h⟩⟩

/-- Proof of Theorem 29 (`thm:NFsinf`), Step 2: a point of `U_β` determines `β`. -/
theorem U_disjoint {par : Fin m → ZMod 2} {q q' : BStr (Fin m)} (hq : IsBS par q)
    (hq' : IsBS par q') (hne : q ≠ q') : Disjoint (U q) (U q') := by
  refine Set.disjoint_left.2 ?_
  rintro z ⟨s, hs, rfl⟩ ⟨s', hs', he⟩
  obtain ⟨o, bs, h1, h2, h3, rfl⟩ := hq
  obtain ⟨o', bs', h1', h2', h3', rfl⟩ := hq'
  have hz : ∀ i, zmap (unord bs) s i = zmap (unord bs') s' i := fun i => (congrFun he i).symm
  have ho : ∀ i, o = some i ↔ o' = some i := fun i => by
    rw [(mem_flat_iff h2 (h3 i) hs).2, (mem_flat_iff h2' (h3' i) hs').2, hz i]
  have ho' : o = o' := Option.ext fun i => ho i
  have hu : unord bs = unord bs' := str_unique h1.2 h1'.2 (List.nodup_append.1 h2).2.1
    (List.nodup_append.1 h2').2.1 (fun i => by
      rw [(mem_flat_iff h2 (h3 i) hs).1, (mem_flat_iff h2' (h3' i) hs').1, hz i])
    hs.2 hs'.2 fun i _ => hz i
  exact hne (Prod.ext ho' hu)

theorem zmap_injective {bs : List (Blk Y)} (hn : (bs.flatMap Blk.letters).Nodup) :
    Function.Injective (zmap (unord bs)) := by
  induction bs with
  | nil => exact fun s s' _ => funext fun b => b.elim0
  | cons b bs ih =>
    intro s s' h
    rw [List.flatMap_cons] at hn
    obtain ⟨-, hn2, hn3⟩ := List.nodup_append.1 hn
    have h0 : s (0 : Fin ((unord bs).length + 1)) = s' (0 : Fin ((unord bs).length + 1)) := by
      obtain ⟨i, hi⟩ := letters_ne_nil b
      rw [← zmap_cons_mem hi s, h, zmap_cons_mem hi s']
    have h1 : (fun c => s (Fin.succ c)) = fun c : Fin (unord bs).length => s' (Fin.succ c) := by
      refine ih hn2 (funext fun i => ?_)
      by_cases hi : i ∈ bs.flatMap Blk.letters
      · have hb : i ∉ b.letters := fun hc => hn3 i hc i hi rfl
        exact (zmap_cons_notMem hb s).symm.trans
          ((congrFun h i).trans (zmap_cons_notMem hb s'))
      · exact (zmap_unord_lead hi _).trans (zmap_unord_lead hi _).symm
    exact funext fun c => Fin.cases (n := (unord bs).length)
      (motive := fun c => s c = s' c) h0 (fun c => congrFun h1 c) c

/-- Proof of Theorem 29 (`thm:NFsinf`), Step 2: the set `U_β` is measurable, `μ_β(U_β) > 0`, and
`μ_{β'}(U_β) = 0` for `β' ≠ β`. -/
theorem mu_U {par : Fin m → ZMod 2} {q : BStr (Fin m)} (hq : IsBS par q) :
    MeasurableSet (U q) ∧ 0 < (mu q).real (U q) ∧
      ∀ q', IsBS par q' → q' ≠ q → (mu q').real (U q) = 0 := by
  have hdisj := fun q' hq' hne => U_disjoint (q := q') (q' := q) (par := par) hq' hq hne
  have hm : MeasurableSet (U q) := by
    obtain ⟨o, bs, h1, h2, h3, rfl⟩ := hq
    exact (IntegralModel.measurableSet_simplex 1 _).image_of_measurable_injOn (measurable_zmap _)
      (zmap_injective (List.nodup_append.1 h2).2.1).injOn
  refine ⟨hm, ?_, fun q' hq' hne => ?_⟩
  · refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
    rw [mu, Measure.map_apply (measurable_zmap _) hm,
      Measure.restrict_apply (measurable_zmap _ hm)]
    have h1 := NFInf.volume_deltaW_pos (1 : Equiv.Perm (Fin q.2.length))
    refine h1.trans_le (measure_mono fun s hs => ⟨⟨s, hs, rfl⟩, hs⟩)
  · rw [measureReal_def, mu_null q' hm fun s hs hc =>
      Set.disjoint_left.1 (hdisj q' hq' hne) ⟨s, hs, rfl⟩ hc, ENNReal.toReal_zero]

/-- Proof of Theorem 29 (`thm:NFsinf`), Step 2: `0 = ν(U_β) = α_β μ_β(U_β)`, so `α_β = 0`. -/
theorem alpha_zero {par : Fin m → ZMod 2} (Q : Finset (BStr (Fin m))) (hQ : ∀ q ∈ Q, IsBS par q)
    (α : BStr (Fin m) → ℂ)
    (h : ∀ E, MeasurableSet E → ∑ q ∈ Q, α q * ((mu q).real E : ℂ) = 0) {q : BStr (Fin m)}
    (hq : q ∈ Q) : α q * ((mu q).real (U q) : ℂ) = 0 ∧ α q = 0 := by
  obtain ⟨h1, h2, h3⟩ := mu_U (hQ q hq)
  have h4 := h _ h1
  rw [Finset.sum_eq_single q (fun q' hq' hne => by
    rw [h3 q' (hQ q' hq') hne, Complex.ofReal_zero, mul_zero]) (fun hc => absurd hq hc)] at h4
  exact ⟨h4, (mul_eq_zero.1 h4).resolve_right (Complex.ofReal_ne_zero.2 h2.ne')⟩

end SInf

end ZinbielGradedIdentities
