/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.Gradings
import ZinbielGradedIdentities.Shuffle

/-!
# The free Zinbiel superalgebra (Section 1.3)

`FreeZ K par` is the free Zinbiel superalgebra on a set `X` of variables with the parities
`par : X → ℤ₂`. Its basis is the set of the non-empty words in `X`, its product is the half-shuffle
product with Koszul signs. This file contains

* the universal property (`FreeZ.exists_unique_hom`, `FreeZ.exists_unique_hom_algebra`);
* the basis of right-normed monomials (`FreeZ.basis_eq_rnorm`);
* the multilinear components and their dimension `m!` (`FreeZ.multilinBasis`,
  `FreeZ.finrank_multilin`);
* the identification of the free Zinbiel algebra with the reduced tensor algebra with the
  half-shuffle product (`FreeZ.exists_reducedTensor_equiv`);
* the rule of signs is `shuffle_koszul_sign` in `ZinbielGradedIdentities.Shuffle`;
* the free superalgebra `F = F^G` on the labelled variables and its `G`-grading (`Labels.F`,
  `Labels.grading`).

All statements hold over an arbitrary field.
-/

open Module
open ZinbielGradings (IsGrading IsGradedSubspace IsZinbiel koszulSign IsSuperalgebra
  IsZinbielSuperalgebra trivialParity Grading)

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

/-! ### Definitions -/

/-- The right-normed product `[y₁ y₂ ⋯ y_m]` of a list (the value `0` for the empty list). -/
def rnormList {A : Type*} [NonUnitalNonAssocRing A] : List A → A
  | [] => 0
  | a :: l => rnorm a l

/-- The free Zinbiel superalgebra on `X` with the parities `par`: the space with the basis of the
non-empty words; a non-empty word is the pair (first letter, word of the remaining letters). -/
def FreeZ (K : Type*) [Field K] {X : Type*} (_par : X → ZMod 2) : Type _ := (X × List X) →₀ K

namespace FreeZ

variable {K : Type*} [Field K] {X : Type*} {par : X → ZMod 2}

noncomputable instance : AddCommGroup (FreeZ K par) :=
  inferInstanceAs (AddCommGroup ((X × List X) →₀ K))
noncomputable instance : Module K (FreeZ K par) := inferInstanceAs (Module K ((X × List X) →₀ K))

/-- The basis of the non-empty words. By `basis_eq_rnorm` it consists of the right-normed
monomials. -/
noncomputable def basis (K : Type*) [Field K] (par : X → ZMod 2) :
    Basis (X × List X) K (FreeZ K par) := ⟨LinearEquiv.refl K ((X × List X) →₀ K)⟩

/-- The variable `x`. -/
noncomputable def var (K : Type*) [Field K] (par : X → ZMod 2) (x : X) : FreeZ K par :=
  basis K par (x, [])

/-- The map `l ↦ a l` from words to non-empty words. -/
noncomputable def consF (K : Type*) [Field K] (par : X → ZMod 2) (a : X) :
    (List X →₀ K) →ₗ[K] FreeZ K par := Finsupp.lmapDomain K K (Prod.mk a)

/-- The half-shuffle product `(a u) ≺ (b v) = a (u ⋆ b v)` as a bilinear map. -/
noncomputable def mulLin (K : Type*) [Field K] (par : X → ZMod 2) :
    FreeZ K par →ₗ[K] FreeZ K par →ₗ[K] FreeZ K par :=
  (basis K par).constr K fun u => (basis K par).constr K fun v =>
    consF K par u.1 (shuffle K par u.2 (v.1 :: v.2))

noncomputable instance : NonUnitalNonAssocRing (FreeZ K par) where
  __ := (inferInstance : AddCommGroup (FreeZ K par))
  mul x y := mulLin K par x y
  left_distrib x y z := map_add (mulLin K par x) y z
  right_distrib x y z := LinearMap.map_add₂ (mulLin K par) x y z
  zero_mul x := LinearMap.map_zero₂ (mulLin K par) x
  mul_zero x := map_zero (mulLin K par x)

instance : IsScalarTower K (FreeZ K par) (FreeZ K par) :=
  ⟨fun a x y => LinearMap.map_smul₂ (mulLin K par) a x y⟩
instance : SMulCommClass K (FreeZ K par) (FreeZ K par) :=
  ⟨fun a x y => (map_smul (mulLin K par x) a y).symm⟩

theorem mul_def (x y : FreeZ K par) : x * y = mulLin K par x y := rfl

/-- The span of the words with the property `p`. -/
noncomputable def wordSpan (K : Type*) [Field K] (par : X → ZMod 2) (p : List X → Prop) :
    Submodule K (FreeZ K par) := Submodule.span K (basis K par '' {w | p (w.1 :: w.2)})

/-- The parity of the free superalgebra. -/
noncomputable def parity (K : Type*) [Field K] (par : X → ZMod 2) (p : ZMod 2) :
    Submodule K (FreeZ K par) := wordSpan K par fun l => parSum par l = p

/-- The multihomogeneous component of the multidegree `M`, where `M` is a multiset of variables:
the span of the words in which every variable `x` occurs `M.count x` times. -/
noncomputable def multi (K : Type*) [Field K] (par : X → ZMod 2) (M : Multiset X) :
    Submodule K (FreeZ K par) := wordSpan K par fun l => (l : Multiset X) = M

open Classical in
/-- The projection onto the multihomogeneous component of the multidegree `M`. -/
noncomputable def multiProj (K : Type*) [Field K] (par : X → ZMod 2) (M : Multiset X) :
    FreeZ K par →ₗ[K] FreeZ K par :=
  (basis K par).constr K fun w =>
    if ((w.1 :: w.2 : List X) : Multiset X) = M then basis K par w else 0

/-- Section 1.3: the multilinear component `P_m(x₁, …, x_m)` of degree `m` in the distinct variables
`x₁, …, x_m`. -/
noncomputable def multilin (K : Type*) [Field K] (par : X → ZMod 2) {m : ℕ} (x : Fin m ↪ X) :
    Submodule K (FreeZ K par) := multi K par (Finset.univ.val.map x)

/-! ### The product and the words -/

/-- A non-empty word as a word. -/
noncomputable def toW (K : Type*) [Field K] (par : X → ZMod 2) :
    FreeZ K par →ₗ[K] (List X →₀ K) := (basis K par).constr K fun w => wd K (w.1 :: w.2)

@[simp] theorem toW_basis (w : X × List X) : toW K par (basis K par w) = wd K (w.1 :: w.2) := by
  rw [toW, Basis.constr_basis]

@[simp] theorem consF_wd (a : X) (l : List X) : consF K par a (wd K l) = basis K par (a, l) := by
  exact Finsupp.mapDomain_single

theorem toW_consF (a : X) (f : List X →₀ K) : toW K par (consF K par a f) = consL K a f := by
  have : toW K par ∘ₗ consF K par a = consL K a := Finsupp.lhom_ext' fun l =>
    LinearMap.ext_ring (by
      change toW K par (consF K par a (wd K l)) = consL K a (wd K l)
      rw [consF_wd, toW_basis, consL_wd])
  exact LinearMap.congr_fun this f

theorem basis_mul_basis (a b : X) (u v : List X) : basis K par (a, u) * basis K par (b, v) =
    consF K par a (shuffle K par u (b :: v)) := by
  rw [mul_def, mulLin, Basis.constr_basis, Basis.constr_basis]

theorem consF_mul (a : X) (f : List X →₀ K) (y : FreeZ K par) :
    consF K par a f * y = consF K par a (shL K par f (toW K par y)) := by
  have : (LinearMap.mul K (FreeZ K par)) ∘ₗ consF K par a =
      ((shL K par).compl₂ (toW K par)).compr₂ (consF K par a) := by
    refine Finsupp.lhom_ext' fun l => LinearMap.ext_ring ((basis K par).ext fun w => ?_)
    change consF K par a (wd K l) * basis K par w =
      consF K par a (shL K par (wd K l) (toW K par (basis K par w)))
    rw [consF_wd, toW_basis, shL_wd, basis_mul_basis]
  exact LinearMap.congr_fun₂ this f y

theorem basis_mul (a : X) (u : List X) (y : FreeZ K par) :
    basis K par (a, u) * y = consF K par a (shL K par (wd K u) (toW K par y)) := by
  rw [← consF_wd, consF_mul]

/-- `uv + (-1)^{|u||v|} vu` is the shuffle product of the words `u` and `v`. -/
theorem toW_star (a b : X) (u v : List X) :
    toW K par (basis K par (a, u) * basis K par (b, v) +
      koszulSign (parSum par (a :: u)) (parSum par (b :: v)) •
        (basis K par (b, v) * basis K par (a, u))) = shuffle K par (a :: u) (b :: v) := by
  rw [map_add, map_zsmul, basis_mul_basis, basis_mul_basis, toW_consF, toW_consF,
    shuffle_cons_cons]

theorem basis_mem_wordSpan {p : List X → Prop} (w : X × List X) (h : p (w.1 :: w.2)) :
    basis K par w ∈ wordSpan K par p := Submodule.subset_span ⟨w, h, rfl⟩

/-- The product of two words is a combination of the rearrangements of their concatenation. -/
theorem basis_mul_basis_mem (w w' : X × List X) : basis K par w * basis K par w' ∈
    wordSpan K par fun l => l.Perm ((w.1 :: w.2) ++ (w'.1 :: w'.2)) := by
  obtain ⟨a, u⟩ := w
  obtain ⟨b, v⟩ := w'
  rw [basis_mul_basis]
  have h := shuffle_mem (K := K) (par := par) u (b :: v)
  generalize shuffle K par u (b :: v) = f at h
  induction h using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul c f _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
  | mem f hf =>
    obtain ⟨l, hl, rfl⟩ := hf
    rw [consF_wd]
    exact basis_mem_wordSpan _ (hl.cons a)

/-- The decomposition by the degrees of the words is a grading, for arbitrary degrees of the
letters. -/
theorem isGrading_wordSpan (K : Type*) [Field K] (par : X → ZMod 2) {G : Type*} [AddCommGroup G]
    (deg : X → G) : IsGrading fun g => wordSpan K par fun l => (l.map deg).sum = g := by
  refine (Grading.ofBasis (P := trivialParity K (FreeZ K par)) (basis K par) (fun _ => 0)
    (fun _ => by simp [trivialParity]) (fun w => ((w.1 :: w.2).map deg).sum)
    fun w w' => ?_).isGrading
  refine Submodule.span_mono (Set.image_mono ?_) (basis_mul_basis_mem w w')
  intro l hl
  have hl : (l.1 :: l.2).Perm ((w.1 :: w.2) ++ (w'.1 :: w'.2)) := hl
  change ((l.1 :: l.2).map deg).sum = _
  rw [(hl.map deg).sum_eq, List.map_append, List.sum_append]

/-! ### It is a Zinbiel superalgebra with the universal property -/

/-- Section 1.3: `FreeZ K par` is a Zinbiel superalgebra. -/
theorem isZinbielSuperalgebra (K : Type*) [Field K] (par : X → ZMod 2) :
    IsZinbielSuperalgebra (parity K par) := by
  refine ZinbielGradings.isZinbielSuperalgebra_of_basis (isGrading_wordSpan K par par) (basis K par)
    (fun w => parSum par (w.1 :: w.2)) (fun w => basis_mem_wordSpan w rfl) ?_
  rintro ⟨a, u⟩ ⟨b, v⟩ ⟨c, w⟩
  rw [basis_mul_basis, consF_mul, toW_basis, shuffle_assoc, ← mul_smul_comm, ← mul_add, basis_mul,
    toW_star]

/-- Section 1.3: if all variables are even, `FreeZ K par` is a Zinbiel algebra. -/
theorem isZinbiel (K X : Type*) [Field K] : IsZinbiel (FreeZ K fun _ : X => 0) := by
  intro a b c
  have h := isZinbielSuperalgebra K (fun _ : X => 0)
  have hmem : ∀ f : FreeZ K (fun _ : X => 0), f ∈ parity K (fun _ : X => 0) 0 := fun f => by
    have : parity K (fun _ : X => 0) 0 = ⊤ := by
      rw [eq_top_iff, ← (basis K fun _ : X => 0).span_eq, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      exact basis_mem_wordSpan w (by simp [parSum])
    rw [this]; exact Submodule.mem_top
  simpa [koszulSign] using h.zinbiel (hmem a) (hmem b) (hmem c)

theorem var_mem_parity (x : X) : var K par x ∈ parity K par (par x) := by
  exact basis_mem_wordSpan _ (by simp [parSum])

/-- Section 1.3: the right-normed monomials `[x₁ x₂ ⋯ x_m]`, `m ≥ 1`, form a basis of the free
Zinbiel superalgebra; for `par = 0` this is the basis of the free Zinbiel algebra. -/
theorem basis_eq_rnorm (x : X) (l : List X) :
    basis K par (x, l) = rnorm (var K par x) (l.map (var K par)) := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons, rnorm_cons, ← ih, var, basis_mul_basis, shuffle_nil_left, consF_wd]

section Universal

variable {A : Type*} [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
  [SMulCommClass K A A]

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- A right-normed product of homogeneous elements is homogeneous. -/
theorem rnorm_mem {ι : Type*} [AddCommGroup ι] {𝒜 : ι → Submodule K A} (h𝒜 : IsGrading 𝒜)
    {a : X → A} {d : X → ι} (ha : ∀ x, a x ∈ 𝒜 (d x)) (x : X) (l : List X) :
    rnorm (a x) (l.map a) ∈ 𝒜 ((x :: l).map d).sum := by
  induction l generalizing x with
  | nil => simpa using ha x
  | cons y l ih =>
    rw [List.map_cons (f := d), List.sum_cons]
    exact h𝒜.mul_mem (ha x) (ih y)

/-- The linear map `[x₁ ⋯ x_m] ↦ [a(x₁) ⋯ a(x_m)]`. -/
noncomputable def evalLin (par : X → ZMod 2) (a : X → A) : FreeZ K par →ₗ[K] A :=
  (basis K par).constr K fun w => rnorm (a w.1) (w.2.map a)

omit [IsScalarTower K A A] [SMulCommClass K A A] in
theorem evalLin_basis (a : X → A) (x : X) (l : List X) :
    evalLin par a (basis K par (x, l)) = rnorm (a x) (l.map a) := by
  rw [evalLin, Basis.constr_basis]

omit [IsScalarTower K A A] in
theorem evalLin_consF (a : X → A) (x : X) (f : FreeZ K par) :
    evalLin par a (consF K par x (toW K par f)) = a x * evalLin par a f := by
  have : evalLin par a ∘ₗ consF K par x ∘ₗ toW K par =
      LinearMap.mulLeft K (a x) ∘ₗ evalLin par a := (basis K par).ext fun w => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, toW_basis, consF_wd]
    rw [evalLin_basis, evalLin_basis, List.map_cons, rnorm_cons]
  exact LinearMap.congr_fun this f

theorem evalLin_mul {P : ZMod 2 → Submodule K A} (hP : IsZinbielSuperalgebra P) {a : X → A}
    (ha : ∀ x, a x ∈ P (par x)) (f g : FreeZ K par) :
    evalLin par a (f * g) = evalLin par a f * evalLin par a g := by
  have key : ∀ (x y : X) (u v : List X),
      evalLin par a (basis K par (x, u) * basis K par (y, v)) =
        rnorm (a x) (u.map a) * rnorm (a y) (v.map a) := by
    intro x y u v
    induction hn : u.length + v.length using Nat.strong_induction_on generalizing x y u v with
    | _ n ih =>
    subst hn
    rcases u with _ | ⟨z, u⟩
    · rw [basis_mul_basis, shuffle_nil_left, consF_wd, evalLin_basis]; rfl
    · have e : basis K par (x, z :: u) * basis K par (y, v) = consF K par x (toW K par
          (basis K par (z, u) * basis K par (y, v) +
            koszulSign (parSum par (z :: u)) (parSum par (y :: v)) •
              (basis K par (y, v) * basis K par (z, u)))) := by
        rw [toW_star, basis_mul_basis]
      rw [e, evalLin_consF, map_add, map_zsmul,
        ih _ (by simp only [List.length_cons]; omega) z y u v rfl,
        ih _ (by simp only [List.length_cons]; omega) y z v u rfl, List.map_cons, rnorm_cons,
        hP.zinbiel (ha x) (rnorm_mem hP.isSuperalgebra ha z u)
          (rnorm_mem hP.isSuperalgebra ha y v), mul_add, mul_smul_comm]
      rfl
  have : (LinearMap.mul K (FreeZ K par)).compr₂ (evalLin par a) =
      (LinearMap.mul K A).compl₁₂ (evalLin par a) (evalLin par a) :=
    (basis K par).ext fun w => (basis K par).ext fun w' => by
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
      rw [key, evalLin_basis, evalLin_basis]
  exact LinearMap.congr_fun₂ this f g

omit [IsScalarTower K A A] [SMulCommClass K A A] in
theorem map_rnorm {B : Type*} [NonUnitalNonAssocRing B] [Module K B] (φ : B →ₙₐ[K] A) (b : B)
    (l : List B) : φ (rnorm b l) = rnorm (φ b) (l.map φ) := by
  induction l generalizing b with
  | nil => rfl
  | cons c l ih => rw [rnorm_cons, map_mul, ih, List.map_cons, rnorm_cons]

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- The value of a homomorphism on a monomial. -/
theorem hom_basis (φ : FreeZ K par →ₙₐ[K] A) (x : X) (l : List X) :
    φ (basis K par (x, l)) = rnorm (φ (var K par x)) (l.map fun y => φ (var K par y)) := by
  rw [basis_eq_rnorm, map_rnorm, List.map_map]; rfl

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- A homomorphism is determined by the images of the variables. -/
theorem hom_ext {φ ψ : FreeZ K par →ₙₐ[K] A} (h : ∀ x, φ (var K par x) = ψ (var K par x)) :
    φ = ψ := by
  have : (φ : FreeZ K par →ₗ[K] A) = ψ := (basis K par).ext fun w => by
    change φ (basis K par (w.1, w.2)) = ψ (basis K par (w.1, w.2))
    rw [hom_basis, hom_basis, h]
    simp only [h]
  exact NonUnitalAlgHom.ext fun f => LinearMap.congr_fun this f

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- If the images of the variables are homogeneous, the homomorphism preserves the degrees. -/
theorem hom_mem {ι : Type*} [AddCommGroup ι] {𝒜 : ι → Submodule K A} (h𝒜 : IsGrading 𝒜)
    (φ : FreeZ K par →ₙₐ[K] A) {d : X → ι} (h : ∀ x, φ (var K par x) ∈ 𝒜 (d x)) (g : ι)
    {f : FreeZ K par} (hf : f ∈ wordSpan K par fun l => (l.map d).sum = g) : φ f ∈ 𝒜 g := by
  have : (wordSpan K par fun l => (l.map d).sum = g) ≤
      (𝒜 g).comap (φ : FreeZ K par →ₗ[K] A) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    change φ (basis K par (w.1, w.2)) ∈ 𝒜 g
    rw [hom_basis, ← show ((w.1 :: w.2).map d).sum = g from hw]
    exact rnorm_mem h𝒜 h w.1 w.2
  exact this hf

/-- Section 1.3: the universal property of the free Zinbiel superalgebra. For a Zinbiel
superalgebra `(A, P)` and elements `a x ∈ A` of the parities `par x` there is a homomorphism of
superalgebras with `x ↦ a x`; it is the only homomorphism of algebras with this property. -/
theorem exists_unique_hom {P : ZMod 2 → Submodule K A} (hP : IsZinbielSuperalgebra P) (a : X → A)
    (ha : ∀ x, a x ∈ P (par x)) :
    ∃ φ : FreeZ K par →ₙₐ[K] A, (∀ p, ∀ f ∈ parity K par p, φ f ∈ P p) ∧
      (∀ x, φ (var K par x) = a x) ∧
      ∀ ψ : FreeZ K par →ₙₐ[K] A, (∀ x, ψ (var K par x) = a x) → ψ = φ := by
  let φ : FreeZ K par →ₙₐ[K] A :=
    { toFun := evalLin par a
      map_smul' := map_smul (evalLin par a)
      map_zero' := map_zero _
      map_add' := map_add _
      map_mul' := evalLin_mul hP ha }
  have hφ : ∀ x, φ (var K par x) = a x := fun x => evalLin_basis a x []
  refine ⟨φ, fun p f hf => ?_, hφ, fun ψ hψ => hom_ext fun x => by rw [hψ, hφ]⟩
  exact hom_mem hP.isSuperalgebra φ (d := par) (fun x => by rw [hφ]; exact ha x) p hf

/-- Section 1.3: the universal property of the free Zinbiel algebra on `X`. -/
theorem exists_unique_hom_algebra (hA : IsZinbiel A) (a : X → A) :
    ∃! φ : FreeZ K (fun _ : X => 0) →ₙₐ[K] A, ∀ x, φ (var K _ x) = a x := by
  obtain ⟨φ, -, h1, h2⟩ := exists_unique_hom (par := fun _ : X => 0)
    (ZinbielGradings.isZinbielSuperalgebra_trivialParity_iff (K := K).2 hA) a
    fun x => by simp [trivialParity]
  exact ⟨φ, h1, h2⟩

end Universal

/-! ### The multilinear components -/

/-- The arrangement of brackets of a right-normed product. -/
def rtree : X → List X → FreeMagma X
  | x, [] => .of x
  | x, y :: l => .mul (.of x) (rtree y l)

theorem leaves_rtree (x : X) (l : List X) : leaves (rtree x l) = x :: l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp [rtree, leaves, ih]

theorem lift_rtree (x : X) (l : List X) :
    FreeMagma.lift (var K par) (rtree x l) = basis K par (x, l) := by
  rw [basis_eq_rnorm]
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons, rnorm_cons, ← ih]
    rfl

/-- The multihomogeneous component is the span of all products, in any arrangement of brackets, in
which every variable `x` occurs `M.count x` times. -/
theorem multi_eq_span_products (M : Multiset X) : multi K par M =
    Submodule.span K {f | ∃ t : FreeMagma X, (leaves t : Multiset X) = M ∧
      f = FreeMagma.lift (var K par) t} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨w, hw, rfl⟩
    exact Submodule.subset_span ⟨rtree w.1 w.2, by rw [leaves_rtree]; exact hw,
      (lift_rtree w.1 w.2).symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h := product_mem_span_rnorm (isZinbielSuperalgebra K par)
      (fun x => ⟨_, var_mem_parity (K := K) (par := par) x⟩) t
    refine (Submodule.span_le.2 ?_) h
    rintro _ ⟨x, l, hl, rfl⟩
    rw [← basis_eq_rnorm]
    exact basis_mem_wordSpan (x, l) ((Multiset.coe_eq_coe.2 hl).trans ht)

/-- Section 1.3: the multilinear right-normed monomials `[x_{σ(1)} ⋯ x_{σ(m)}]` in `m ≥ 1` distinct
variables form a basis of the multilinear component. -/
theorem exists_multilin_basis {m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ X) :
    ∃ b : Basis (Equiv.Perm (Fin m)) K (multilin K par x),
      ∀ σ, (b σ : FreeZ K par) = rnormList (List.ofFn fun i => var K par (x (σ i))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  let w : Equiv.Perm (Fin (k + 1)) → X × List X := fun σ =>
    (x (σ 0), List.ofFn fun i : Fin k => x (σ i.succ))
  have hw : ∀ σ, (w σ).1 :: (w σ).2 = List.ofFn fun i => x (σ i) := fun σ => by
    rw [List.ofFn_succ]
  have hinj : Function.Injective w := fun σ τ h => by
    have h1 : (List.ofFn fun i => x (σ i)) = List.ofFn fun i => x (τ i) := by
      rw [← hw, ← hw, h]
    exact Equiv.ext fun i => x.injective (congrFun (List.ofFn_injective h1) i)
  have hli : LinearIndependent K fun σ => basis K par (w σ) :=
    (basis K par).linearIndependent.comp w hinj
  have hspan : Submodule.span K (Set.range fun σ => basis K par (w σ)) = multilin K par x := by
    unfold multilin multi wordSpan
    congr 1
    ext f
    constructor
    · rintro ⟨σ, rfl⟩
      refine ⟨w σ, ?_, rfl⟩
      change (((w σ).1 :: (w σ).2 : List X) : Multiset X) = _
      rw [hw, ← Multiset.map_univ_val_equiv σ, Multiset.map_map, List.ofFn_eq_map]
      rfl
    · rintro ⟨⟨y, l⟩, hl, rfl⟩
      have hl : ((y :: l : List X) : Multiset X) = Finset.univ.val.map x := hl
      have hlen : (y :: l).length = k + 1 := by
        have := congrArg Multiset.card hl
        simpa using this
      have hnd : (y :: l).Nodup := by
        rw [← Multiset.coe_nodup, hl]
        exact (Multiset.nodup_map_iff_of_injective x.injective).2 Finset.univ.nodup
      have hmem : ∀ i : Fin (k + 1), ∃ j, x j = (y :: l).get (i.cast hlen.symm) := fun i => by
        have : (y :: l).get (i.cast hlen.symm) ∈ ((y :: l : List X) : Multiset X) :=
          List.get_mem _ _
        rw [hl] at this
        obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 this
        exact ⟨j, hj⟩
      choose σ hσ using hmem
      have hσi : Function.Injective σ := fun i j h => by
        have h1 := (hσ i).symm.trans ((congrArg x h).trans (hσ j))
        have h2 := hnd.injective_get h1
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      let τ : Equiv.Perm (Fin (k + 1)) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi)
      refine ⟨τ, ?_⟩
      have : (w τ).1 :: (w τ).2 = y :: l := by
        rw [hw]
        refine List.ext_get (by simpa using hlen.symm) fun i h1 h2 => ?_
        rw [List.get_ofFn]
        exact hσ _
      have h' := List.cons.inj this
      exact congrArg _ (Prod.ext h'.1 h'.2)
  refine ⟨(Basis.span hli).map (LinearEquiv.ofEq _ _ hspan), fun σ => ?_⟩
  have h1 : (((Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)) σ : FreeZ K par) =
      basis K par (w σ) := by
    rw [Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.span_apply]
  rw [h1, List.ofFn_succ, rnormList]
  change basis K par (x (σ 0), List.ofFn fun i : Fin k => x (σ i.succ)) = _
  rw [basis_eq_rnorm, List.map_ofFn]
  rfl

/-- Section 1.3: `dim P_m(x₁, …, x_m) = m!` for `m ≥ 1`. -/
theorem finrank_multilin {m : ℕ} (hm : 1 ≤ m) (x : Fin m ↪ X) :
    finrank K (multilin K par x) = m.factorial := by
  obtain ⟨b, -⟩ := exists_multilin_basis (K := K) (par := par) hm x
  rw [finrank_eq_card_basis b, Fintype.card_perm, Fintype.card_fin]

/-- There is no component of degree `0`: the free Zinbiel algebra has no unit. -/
theorem multilin_zero (x : Fin 0 ↪ X) : multilin K par x = ⊥ := by
  rw [multilin, multi, wordSpan, Submodule.span_eq_bot]
  rintro _ ⟨w, hw, -⟩
  have : ((w.1 :: w.2 : List X) : Multiset X) = Finset.univ.val.map x := hw
  simp at this

/-! ### The reduced tensor algebra -/

/-- The reduced tensor algebra `⨁_{m ≥ 1} V^{⊗ m}` of the space `V` with the basis `X`: the kernel
of the augmentation of the tensor algebra. -/
noncomputable def reducedTensor (K X : Type*) [Field K] :
    Submodule K (TensorAlgebra K (X →₀ K)) :=
  LinearMap.ker (TensorAlgebra.algebraMapInv (R := K) (M := X →₀ K)).toLinearMap

/-- The generator `x` of the tensor algebra. -/
noncomputable def ten (K : Type*) [Field K] {X : Type*} (x : X) : TensorAlgebra K (X →₀ K) :=
  TensorAlgebra.ι K (Finsupp.single x 1)

/-- The map `x₁ ⋯ x_m ↦ x₁ ⊗ ⋯ ⊗ x_m`. -/
noncomputable def wordTen (K X : Type*) [Field K] : (List X →₀ K) →ₗ[K] TensorAlgebra K (X →₀ K) :=
  Finsupp.linearCombination K fun l => (l.map (ten K)).prod

theorem wordTen_wd (l : List X) : wordTen K X (wd K l) = (l.map (ten K)).prod := by
  simp [wordTen, wd]

theorem wordTen_consL (x : X) (f : List X →₀ K) :
    wordTen K X (consL K x f) = ten K x * wordTen K X f := by
  have : wordTen K X ∘ₗ consL K x = LinearMap.mulLeft K (ten K x) ∘ₗ wordTen K X :=
    Finsupp.lhom_ext' fun l => LinearMap.ext_ring (by
      change wordTen K X (consL K x (wd K l)) = ten K x * wordTen K X (wd K l)
      rw [consL_wd, wordTen_wd, wordTen_wd, List.map_cons, List.prod_cons])
  exact LinearMap.congr_fun this f

theorem tensorBasis_apply (l : List X) :
    (Finsupp.basisSingleOne (R := K) (ι := X)).tensorAlgebra (FreeMonoid.ofList l) =
      (l.map (ten K)).prod := by
  have h : ∀ l : List X, (FreeAlgebra.basisFreeMonoid K X) (FreeMonoid.ofList l) =
      (l.map (FreeAlgebra.ι K)).prod := fun l => by
    have h1 : (FreeAlgebra.basisFreeMonoid K X) (FreeMonoid.ofList l) =
        FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
          (MonoidAlgebra.single (FreeMonoid.ofList l) (1 : K)) := by
      rw [FreeAlgebra.basisFreeMonoid, Basis.map_apply, Finsupp.coe_basisSingleOne]
      rfl
    have h2 : FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
        (MonoidAlgebra.single (FreeMonoid.ofList l) (1 : K)) =
        MonoidAlgebra.lift K (FreeAlgebra K X) (FreeMonoid X) (FreeMonoid.lift (FreeAlgebra.ι K))
          (MonoidAlgebra.single (FreeMonoid.ofList l) (1 : K)) := rfl
    rw [h1, h2, MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_apply]
  rw [Basis.tensorAlgebra, Basis.map_apply, h]
  change (TensorAlgebra.equivFreeAlgebra _).symm _ = _
  rw [map_list_prod, List.map_map]
  congr 1

theorem wordTen_bijective (K X : Type*) [Field K] : Function.Bijective (wordTen K X) := by
  let b := (Finsupp.basisSingleOne (R := K) (ι := X)).tensorAlgebra.reindex
    FreeMonoid.toListEquiv
  have hb : ∀ l, b l = (l.map (ten K)).prod := fun l => by
    rw [Basis.reindex_apply]; exact tensorBasis_apply l
  have : wordTen K X = b.repr.symm.toLinearMap := Finsupp.lhom_ext' fun l =>
    LinearMap.ext_ring (by
      change wordTen K X (wd K l) = b.repr.symm (wd K l)
      rw [wordTen_wd, wd, Basis.repr_symm_single_one, hb])
  rw [this]
  exact b.repr.symm.bijective

/-- The map `[x₁ ⋯ x_m] ↦ x₁ ⊗ ⋯ ⊗ x_m`. -/
noncomputable def toTen (K X : Type*) [Field K] :
    FreeZ K (fun _ : X => 0) →ₗ[K] TensorAlgebra K (X →₀ K) := wordTen K X ∘ₗ toW K _

theorem toTen_basis (x : X) (l : List X) :
    toTen K X (basis K _ (x, l)) = ten K x * (l.map (ten K)).prod := by
  rw [toTen, LinearMap.comp_apply, toW_basis, wordTen_wd, List.map_cons, List.prod_cons]

theorem toTen_injective (K X : Type*) [Field K] : Function.Injective (toTen K X) := by
  refine (wordTen_bijective K X).1.comp ?_
  have : toW K (fun _ : X => 0) = Finsupp.lmapDomain K K fun w : X × List X => w.1 :: w.2 :=
    (basis K _).ext fun w => by
      rw [toW_basis]
      exact (Finsupp.mapDomain_single (f := fun w : X × List X => w.1 :: w.2)).symm
  change Function.Injective (toW K _)
  rw [this]
  exact Finsupp.mapDomain_injective fun w w' h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

theorem range_toTen (K X : Type*) [Field K] :
    LinearMap.range (toTen K X) = reducedTensor K X := by
  have hle : LinearMap.range (toTen K X) ≤ reducedTensor K X := by
    rw [LinearMap.range_eq_map, ← (basis K _).span_eq, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    change TensorAlgebra.algebraMapInv (toTen K X (basis K _ (w.1, w.2))) = 0
    rw [toTen_basis, map_mul, ten]
    simp [TensorAlgebra.algebraMapInv]
  refine le_antisymm hle fun y hy => ?_
  have key : ∀ f : List X →₀ K, ∃ (c : K) (z : FreeZ K (fun _ : X => 0)),
      wordTen K X f = algebraMap K _ c + toTen K X z := fun f => by
    induction f using Finsupp.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add f g hf hg =>
      obtain ⟨c, z, h⟩ := hf
      obtain ⟨c', z', h'⟩ := hg
      exact ⟨c + c', z + z', by rw [map_add, h, h', map_add, map_add]; abel⟩
    | single l c =>
      have e : Finsupp.single l c = c • wd K l := by simp [wd]
      rcases l with _ | ⟨x, l⟩
      · exact ⟨c, 0, by rw [e, map_smul, wordTen_wd]; simp [Algebra.smul_def]⟩
      · exact ⟨0, c • basis K _ (x, l), by
          rw [e, map_smul, map_smul, wordTen_wd, toTen_basis, map_zero, zero_add, List.map_cons,
            List.prod_cons]⟩
  obtain ⟨f, rfl⟩ := (wordTen_bijective K X).2 y
  obtain ⟨c, z, h⟩ := key f
  have h1 : TensorAlgebra.algebraMapInv (wordTen K X f) = 0 := hy
  have h2 : TensorAlgebra.algebraMapInv (toTen K X z) = 0 := hle ⟨z, rfl⟩
  rw [h, map_add, h2, add_zero, TensorAlgebra.algebraMap_leftInverse] at h1
  exact ⟨z, by rw [h, h1, map_zero, zero_add]⟩

/-- Section 1.3: the free Zinbiel algebra on `X` is the reduced tensor algebra with the half-shuffle
product: the monomial `[x₁ ⋯ x_m]` corresponds to `x₁ ⊗ ⋯ ⊗ x_m`, and the product of two
monomials is `x₁ ⋯ x_p ≺ y₁ ⋯ y_q = ∑ x₁ ⊗ s`, where `s` runs over the shuffles of `x₂ ⋯ x_p` and
`y₁ ⋯ y_q`. -/
theorem exists_reducedTensor_equiv (K X : Type*) [Field K] :
    ∃ Φ : FreeZ K (fun _ : X => 0) ≃ₗ[K] reducedTensor K X,
      (∀ (x : X) (l : List X), (Φ (rnorm (var K _ x) (l.map (var K _))) :
        TensorAlgebra K (X →₀ K)) = ten K x * (l.map (ten K)).prod) ∧
      ∀ (x y : X) (l l' : List X),
        (Φ (rnorm (var K _ x) (l.map (var K _)) * rnorm (var K _ y) (l'.map (var K _))) :
          TensorAlgebra K (X →₀ K)) =
        ten K x * ((shuffles l (y :: l')).map fun s => (s.map (ten K)).prod).sum := by
  refine ⟨(LinearEquiv.ofInjective (toTen K X) (toTen_injective K X)).trans
    (LinearEquiv.ofEq _ _ (range_toTen K X)), fun x l => ?_, fun x y l l' => ?_⟩
  · rw [← basis_eq_rnorm]
    exact toTen_basis x l
  · rw [← basis_eq_rnorm, ← basis_eq_rnorm]
    change toTen K X _ = _
    rw [basis_mul_basis, toTen, LinearMap.comp_apply, toW_consF, wordTen_consL,
      shuffle_zero_eq_sum, map_list_sum, List.map_map]
    congr 3
    exact funext fun s => wordTen_wd (K := K) s

/-! ### Gradings of the free superalgebra -/

section Grading

variable {G : Type*} [AddCommGroup G]

/-- The grading of the free superalgebra by the degrees `deg x` of the variables: the degree of a
monomial is the sum of the degrees of its variables. -/
noncomputable def degGrading (K : Type*) [Field K] (par : X → ZMod 2) (deg : X → G) :
    Grading (parity K par) G where
  comp g := wordSpan K par fun l => (l.map deg).sum = g
  isGrading := isGrading_wordSpan K par deg
  parity g := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    exact Submodule.mem_iSup_of_mem (parSum par (w.1 :: w.2))
      ⟨basis_mem_wordSpan w hw, basis_mem_wordSpan w rfl⟩

/-- Every variable `x` is homogeneous of degree `deg x`. -/
theorem var_mem_degGrading (deg : X → G) (x : X) :
    var K par x ∈ (degGrading K par deg).comp (deg x) := by
  exact basis_mem_wordSpan _ (by simp)

/-- The grading is determined by the degrees of the variables. -/
theorem degGrading_unique (deg : X → G) (Γ : Grading (parity K par) G)
    (h : ∀ x, var K par x ∈ Γ.comp (deg x)) : Γ.comp = (degGrading K par deg).comp := by
  funext g
  refine Γ.isGrading.eq_span (basis K par) (fun w => ((w.1 :: w.2).map deg).sum) (fun w => ?_) g
  change basis K par (w.1, w.2) ∈ _
  rw [basis_eq_rnorm]
  exact rnorm_mem Γ.isGrading h w.1 w.2

end Grading

end FreeZ

/-! ### The labelled variables and the free superalgebra `F = F^G` -/

/-- A system of labels of variables over the group `G`: every label has a degree and a parity. It
covers both conventions of the paper: the labels `(g, p) ∈ G × ℤ₂` for superalgebras and the labels
`g ∈ G` of even variables for algebras. -/
structure Labels (G : Type*) where
  /-- the set of labels -/
  L : Type*
  /-- the degree of the variables with the given label -/
  deg : L → G
  /-- the parity of the variables with the given label -/
  par : L → ZMod 2

/-- Section 1.3: the labels `(g, p) ∈ G × ℤ₂`. -/
def superLabels (G : Type*) : Labels G := ⟨G × ZMod 2, Prod.fst, Prod.snd⟩

/-- Section 1.3: "when we deal with algebras only even variables are used": the labels `g ∈ G`. -/
def evenLabels (G : Type*) : Labels G := ⟨G, id, fun _ => 0⟩

namespace Labels

variable {G : Type*} [AddCommGroup G] (Λ : Labels G)

/-- The variables `x_i^{(ℓ)}`; for every label the set of variables is countable. -/
abbrev Var : Type _ := Λ.L × ℕ

/-- Section 1.3: the free Zinbiel superalgebra `F = F^G` on the set of all variables. -/
abbrev F (K : Type*) [Field K] : Type _ := FreeZ K fun x : Λ.Var => Λ.par x.1

/-- The parity of `F`. -/
noncomputable abbrev parity (K : Type*) [Field K] : ZMod 2 → Submodule K (Λ.F K) :=
  FreeZ.parity K fun x : Λ.Var => Λ.par x.1

/-- Section 1.3: the `G`-grading of `F` by the degrees of the variables. -/
noncomputable def grading (K : Type*) [Field K] : Grading (Λ.parity K) G :=
  FreeZ.degGrading K _ fun x : Λ.Var => Λ.deg x.1

/-- Section 1.3: the variable `x_i^{(g,p)}` has the degree `g` and the parity `p`. -/
theorem var_mem (K : Type*) [Field K] (x : Λ.Var) : FreeZ.var K (fun x : Λ.Var => Λ.par x.1) x ∈
    (Λ.grading K).comp (Λ.deg x.1) ⊓ Λ.parity K (Λ.par x.1) := by
  exact ⟨FreeZ.var_mem_degGrading _ x, FreeZ.var_mem_parity x⟩

/-- Section 1.3: the universal property of `F^G` in the class of `G`-graded Zinbiel superalgebras:
every choice of homogeneous elements `a x ∈ A_g ∩ A_p`, where `(g, p)` is the label of `x`, extends
to a unique homomorphism `F → A`, and it is a homomorphism of graded superalgebras. -/
theorem exists_unique_graded_hom {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] {P : ZMod 2 → Submodule K A}
    (hP : IsZinbielSuperalgebra P) (Γ : Grading P G) (a : Λ.Var → A)
    (ha : ∀ x, a x ∈ Γ.comp (Λ.deg x.1) ⊓ P (Λ.par x.1)) :
    ∃ φ : Λ.F K →ₙₐ[K] A,
      (∀ g p, ∀ f ∈ (Λ.grading K).comp g ⊓ Λ.parity K p, φ f ∈ Γ.comp g ⊓ P p) ∧
      (∀ x, φ (FreeZ.var K _ x) = a x) ∧
      ∀ ψ : Λ.F K →ₙₐ[K] A, (∀ x, ψ (FreeZ.var K _ x) = a x) → ψ = φ := by
  obtain ⟨φ, h1, h2, h3⟩ := FreeZ.exists_unique_hom (K := K) hP a fun x => (ha x).2
  refine ⟨φ, fun g p f hf => ⟨?_, h1 p f hf.2⟩, h2, h3⟩
  exact FreeZ.hom_mem Γ.isGrading φ (d := fun x : Λ.Var => Λ.deg x.1)
    (fun x => by rw [h2]; exact (ha x).1) g hf.1

end Labels

end ZinbielGradedIdentities
