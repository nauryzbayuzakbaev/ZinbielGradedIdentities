/-
Copyright (c) 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: L. Centrone, I. Kaygorodov, N. Uzakbaev
-/
import ZinbielGradedIdentities.Basic

/-!
# The signed shuffle product of words

The shuffle product of words in a set `X` of letters with parities, with Koszul signs. It is
associative and supercommutative. It is used in the construction of the free Zinbiel superalgebra
(Section 1.3).
-/

open ZinbielGradings (koszulSign)

set_option linter.style.numericProjections false

namespace ZinbielGradedIdentities

section Words

variable {X : Type*}

/-- The parity of a word: the sum of the parities of its letters. -/
def parSum (par : X → ZMod 2) (l : List X) : ZMod 2 := (l.map par).sum

/-- The signed shuffle product of two words; the empty word is neutral, and
`au ⋆ bv = a(u ⋆ bv) + (-1)^{|au||bv|} b(v ⋆ au)`. -/
noncomputable def shuffle (K : Type*) [Field K] (par : X → ZMod 2) :
    List X → List X → (List X →₀ K)
  | [], v => Finsupp.single v 1
  | a :: u, [] => Finsupp.single (a :: u) 1
  | a :: u, b :: v =>
      (shuffle K par u (b :: v)).mapDomain (List.cons a) +
        koszulSign (parSum par (a :: u)) (parSum par (b :: v)) •
          (shuffle K par v (a :: u)).mapDomain (List.cons b)
  termination_by u v => u.length + v.length

/-- The list of all shuffles of two words: the words obtained by merging `u` and `v` and keeping
the order of the letters of `u` and the order of the letters of `v`. -/
def shuffles : List X → List X → List (List X)
  | [], v => [v]
  | a :: u, [] => [a :: u]
  | a :: u, b :: v =>
      (shuffles u (b :: v)).map (List.cons a) ++ (shuffles (a :: u) v).map (List.cons b)
  termination_by u v => u.length + v.length

/-- The Koszul sign of the passage from the word `l` to its rearrangement `w` (the letters of `l`
are distinct): the product of `(-1)^{|a||b|}` over the pairs of letters `a`, `b` such that `a` is
before `b` in `l` and `b` is before `a` in `w`. -/
def ksign [DecidableEq X] (par : X → ZMod 2) : List X → List X → ℤ
  | [], _ => 1
  | a :: l, w => (l.map fun b =>
      if w.idxOf b < w.idxOf a then koszulSign (par a) (par b) else 1).prod * ksign par l w


/-! ### Signs -/

theorem koszulSign_add_left : ∀ i j k : ZMod 2,
    koszulSign (i + j) k = koszulSign i k * koszulSign j k := by decide

theorem koszulSign_add_right : ∀ i j k : ZMod 2,
    koszulSign i (j + k) = koszulSign i j * koszulSign i k := by decide

theorem koszulSign_comm : ∀ i j : ZMod 2, koszulSign i j = koszulSign j i := by decide

theorem koszulSign_mul_self : ∀ i j : ZMod 2, koszulSign i j * koszulSign i j = 1 := by decide

theorem koszulSign_zero_left : ∀ i : ZMod 2, koszulSign 0 i = 1 := by decide

theorem koszulSign_zero_right : ∀ i : ZMod 2, koszulSign i 0 = 1 := by decide

theorem koszulSign_eq_or : ∀ i j : ZMod 2, koszulSign i j = 1 ∨ koszulSign i j = -1 := by decide

variable {par : X → ZMod 2}

@[simp] theorem parSum_nil : parSum par [] = 0 := rfl

theorem parSum_cons (a : X) (l : List X) : parSum par (a :: l) = par a + parSum par l := by
  simp [parSum]

theorem parSum_append (l l' : List X) : parSum par (l ++ l') = parSum par l + parSum par l' := by
  simp [parSum]

theorem parSum_perm {l l' : List X} (h : l.Perm l') : parSum par l = parSum par l' :=
  (h.map par).sum_eq

/-! ### The bilinear extension -/

section Bilinear

variable (K : Type*) [Field K]

/-- A word as an element of the space spanned by the words. -/
noncomputable abbrev wd (l : List X) : List X →₀ K := Finsupp.single l 1

/-- The map `l ↦ a l`. -/
noncomputable def consL (a : X) : (List X →₀ K) →ₗ[K] (List X →₀ K) :=
  Finsupp.lmapDomain K K (List.cons a)

/-- The signed shuffle product as a bilinear map. -/
noncomputable def shL (par : X → ZMod 2) : (List X →₀ K) →ₗ[K] (List X →₀ K) →ₗ[K] (List X →₀ K) :=
  Finsupp.linearCombination K fun u => Finsupp.linearCombination K fun v => shuffle K par u v

/-- The span of the rearrangements of the word `L`. -/
noncomputable def permSpan (L : List X) : Submodule K (List X →₀ K) :=
  Submodule.span K {f | ∃ l : List X, l.Perm L ∧ f = wd K l}

variable {K}

@[simp] theorem consL_wd (a : X) (l : List X) : consL K a (wd K l) = wd K (a :: l) := by
  simp [consL, wd]

@[simp] theorem shL_wd (u v : List X) : shL K par (wd K u) (wd K v) = shuffle K par u v := by
  simp [shL, wd]

theorem shuffle_nil_left (v : List X) : shuffle K par [] v = wd K v := by
  rw [shuffle]

theorem shuffle_nil_right (u : List X) : shuffle K par u [] = wd K u := by
  cases u <;> rw [shuffle]

theorem shuffle_cons_cons (a b : X) (u v : List X) : shuffle K par (a :: u) (b :: v) =
    consL K a (shuffle K par u (b :: v)) +
      koszulSign (parSum par (a :: u)) (parSum par (b :: v)) •
        consL K b (shuffle K par v (a :: u)) := by
  rw [shuffle]; rfl

theorem wd_mem_permSpan (l : List X) : wd K l ∈ permSpan K l :=
  Submodule.subset_span ⟨l, List.Perm.refl _, rfl⟩

theorem permSpan_congr {L L' : List X} (h : L.Perm L') : permSpan K L = permSpan K L' := by
  unfold permSpan
  congr 1
  ext f
  exact ⟨fun ⟨l, hl, e⟩ => ⟨l, hl.trans h, e⟩, fun ⟨l, hl, e⟩ => ⟨l, hl.trans h.symm, e⟩⟩

theorem consL_mem {L : List X} {f : List X →₀ K} (hf : f ∈ permSpan K L) (a : X) :
    consL K a f ∈ permSpan K (a :: L) := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add f g _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul c f _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
  | mem f h =>
    obtain ⟨l, hl, rfl⟩ := h
    rw [consL_wd]
    exact Submodule.subset_span ⟨_, hl.cons a, rfl⟩

theorem shuffle_mem (u v : List X) : shuffle K par u v ∈ permSpan K (u ++ v) := by
  induction hn : u.length + v.length using Nat.strong_induction_on generalizing u v with
  | _ n ih =>
  subst hn
  rcases u with _ | ⟨a, u⟩
  · rw [shuffle_nil_left]; exact wd_mem_permSpan _
  rcases v with _ | ⟨b, v⟩
  · rw [shuffle_nil_right, List.append_nil]; exact wd_mem_permSpan _
  rw [shuffle_cons_cons]
  refine add_mem (consL_mem (ih _ ?_ u (b :: v) rfl) a) (zsmul_mem ?_ _)
  · simp only [List.length_cons]; omega
  · have h := consL_mem (ih _ (by simp only [List.length_cons]; omega) v (a :: u) rfl) b
    rwa [permSpan_congr (L' := (a :: u) ++ (b :: v))] at h
    exact List.perm_append_comm (l₁ := b :: v)

/-- The shuffle product is supercommutative. -/
theorem shuffle_comm (u v : List X) :
    shuffle K par u v = koszulSign (parSum par u) (parSum par v) • shuffle K par v u := by
  rcases u with _ | ⟨a, u⟩
  · rw [shuffle_nil_left, shuffle_nil_right, parSum_nil, koszulSign_zero_left, one_smul]
  rcases v with _ | ⟨b, v⟩
  · rw [shuffle_nil_left, shuffle_nil_right, parSum_nil, koszulSign_zero_right, one_smul]
  rw [shuffle_cons_cons, shuffle_cons_cons, smul_add, smul_smul,
    koszulSign_comm (parSum par (b :: v)), koszulSign_mul_self, one_smul, add_comm]

theorem shL_consL_left (a c : X) (w : List X) {L : List X} {f : List X →₀ K}
    (hf : f ∈ permSpan K L) : shL K par (consL K a f) (wd K (c :: w)) =
      consL K a (shL K par f (wd K (c :: w))) +
        koszulSign (parSum par (a :: L)) (parSum par (c :: w)) •
          consL K c (shL K par (wd K w) (consL K a f)) := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add f g _ _ h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2, smul_add]; abel
  | smul r f _ h1 => simp only [map_smul, LinearMap.smul_apply, h1, smul_add, smul_comm r]
  | mem f h =>
    obtain ⟨l, hl, rfl⟩ := h
    rw [consL_wd, shL_wd, shL_wd, shL_wd, shuffle_cons_cons, parSum_perm (hl.cons a)]

theorem shL_consL_right (a b : X) (u : List X) {L : List X} {f : List X →₀ K}
    (hf : f ∈ permSpan K L) : shL K par (wd K (a :: u)) (consL K b f) =
      consL K a (shL K par (wd K u) (consL K b f)) +
        koszulSign (parSum par (a :: u)) (parSum par (b :: L)) •
          consL K b (shL K par f (wd K (a :: u))) := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add f g _ _ h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2, smul_add]; abel
  | smul r f _ h1 => simp only [map_smul, LinearMap.smul_apply, h1, smul_add, smul_comm r]
  | mem f h =>
    obtain ⟨l, hl, rfl⟩ := h
    rw [consL_wd, shL_wd, shL_wd, shL_wd, shuffle_cons_cons, parSum_perm (hl.cons b)]

/-- The shuffle product is associative. -/
theorem shuffle_assoc (u v w : List X) : shL K par (shuffle K par u v) (wd K w) =
    shL K par (wd K u) (shuffle K par v w) := by
  induction hn : u.length + v.length + w.length using Nat.strong_induction_on
    generalizing u v w with
  | _ n ih =>
  subst hn
  rcases u with _ | ⟨a, u⟩
  · have h1 : ∀ f : List X →₀ K, shL K par (wd K []) f = f := fun f => by
      have : shL K par (wd K []) = LinearMap.id := Finsupp.lhom_ext' fun l =>
        LinearMap.ext_ring (by simpa using (shL_wd [] l).trans (shuffle_nil_left l))
      rw [this, LinearMap.id_apply]
    rw [shuffle_nil_left, shL_wd, h1]
  rcases v with _ | ⟨b, v⟩
  · rw [shuffle_nil_left, shuffle_nil_right, shL_wd]
  rcases w with _ | ⟨c, w⟩
  · have h1 : ∀ f : List X →₀ K, shL K par f (wd K []) = f := fun f => by
      have : (shL K par).flip (wd K []) = LinearMap.id := Finsupp.lhom_ext' fun l =>
        LinearMap.ext_ring (by simpa using (shL_wd l []).trans (shuffle_nil_right l))
      exact LinearMap.congr_fun this f
    rw [shuffle_nil_right, shL_wd, h1]
  have i1 := ih _ (by simp only [List.length_cons]; omega) u (b :: v) (c :: w) rfl
  have i2 := ih _ (by simp only [List.length_cons]; omega) v (a :: u) (c :: w) rfl
  have i3 := ih _ (by simp only [List.length_cons]; omega) v (c :: w) (a :: u) rfl
  have i4 := ih _ (by simp only [List.length_cons]; omega) w (b :: v) (a :: u) rfl
  -- the left-hand side
  have hL : shL K par (shuffle K par (a :: u) (b :: v)) (wd K (c :: w)) =
      consL K a (shL K par (shuffle K par u (b :: v)) (wd K (c :: w))) +
      koszulSign (parSum par (a :: u)) (parSum par (b :: v)) •
        consL K b (shL K par (shuffle K par v (a :: u)) (wd K (c :: w))) +
      koszulSign (parSum par ((a :: u) ++ (b :: v))) (parSum par (c :: w)) •
        consL K c (shL K par (wd K w) (shuffle K par (a :: u) (b :: v))) := by
    have e : parSum par (b :: (v ++ (a :: u))) = parSum par ((a :: u) ++ (b :: v)) :=
      parSum_perm (List.perm_append_comm (l₁ := b :: v))
    conv_lhs => rw [shuffle_cons_cons]
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply,
      shL_consL_left a c w (shuffle_mem u (b :: v)), shL_consL_left b c w (shuffle_mem v (a :: u)),
      e, shuffle_cons_cons a b u v]
    simp only [map_add, map_zsmul, smul_add, List.cons_append]
    rw [smul_comm (koszulSign (parSum par (a :: u)) (parSum par (b :: v)))]
    abel
  have hR : shL K par (wd K (a :: u)) (shuffle K par (b :: v) (c :: w)) =
      consL K a (shL K par (wd K u) (shuffle K par (b :: v) (c :: w))) +
      koszulSign (parSum par (a :: u)) (parSum par ((b :: v) ++ (c :: w))) •
        consL K b (shL K par (shuffle K par v (c :: w)) (wd K (a :: u))) +
      (koszulSign (parSum par (b :: v)) (parSum par (c :: w)) *
        koszulSign (parSum par (a :: u)) (parSum par ((b :: v) ++ (c :: w)))) •
        consL K c (shL K par (shuffle K par w (b :: v)) (wd K (a :: u))) := by
    have e : parSum par (c :: (w ++ (b :: v))) = parSum par ((b :: v) ++ (c :: w)) :=
      parSum_perm (List.perm_append_comm (l₁ := c :: w))
    conv_lhs => rw [shuffle_cons_cons]
    rw [map_add, map_zsmul, shL_consL_right a b u (shuffle_mem v (c :: w)),
      shL_consL_right a c u (shuffle_mem w (b :: v)), e, shuffle_cons_cons b c v w]
    simp only [map_add, map_zsmul, smul_add, List.cons_append, mul_smul]
    abel
  rw [hL, hR, i1, i2, i3, i4, shuffle_comm (c :: w) (a :: u), shuffle_comm (b :: v) (a :: u)]
  simp only [map_zsmul, smul_smul, parSum_append, koszulSign_add_left, koszulSign_add_right]
  rw [koszulSign_comm (parSum par (c :: w)) (parSum par (a :: u)),
    koszulSign_comm (parSum par (b :: v)) (parSum par (a :: u))]
  congr 2
  · congr 1
    rw [mul_assoc, koszulSign_mul_self, mul_one]
  · have h := koszulSign_mul_self (parSum par (a :: u)) (parSum par (b :: v))
    linear_combination (-(koszulSign (parSum par (b :: v)) (parSum par (c :: w)) *
      koszulSign (parSum par (a :: u)) (parSum par (c :: w)))) * h

end Bilinear

/-! ### The sum of all shuffles and the rule of signs -/

section Rule

variable {K : Type*} [Field K]

theorem sum_map_consL (a : X) (L : List (List X)) :
    ((L.map (List.cons a)).map fun s => wd K s).sum = consL K a ((L.map fun s => wd K s).sum) := by
  induction L with
  | nil => simp
  | cons l L ih => simp only [List.map_cons, List.sum_cons, ih, map_add, consL_wd]

/-- The usual shuffle product is the sum of all shuffles. -/
theorem shuffle_zero_eq_sum (u v : List X) : shuffle K (fun _ => 0) u v =
    ((shuffles u v).map fun s => Finsupp.single s (1 : K)).sum := by
  have h0 : ∀ l : List X, parSum (fun _ => 0) l = 0 := fun l => by simp [parSum]
  induction hn : u.length + v.length using Nat.strong_induction_on generalizing u v with
  | _ n ih =>
  subst hn
  rcases u with _ | ⟨a, u⟩
  · rw [shuffle_nil_left, shuffles]; simp
  rcases v with _ | ⟨b, v⟩
  · rw [shuffle_nil_right, shuffles]; simp
  rw [shuffle_cons_cons, shuffles, List.map_append, List.sum_append, sum_map_consL, sum_map_consL,
    ← ih _ (by simp only [List.length_cons]; omega) u (b :: v) rfl,
    ← ih _ (by simp only [List.length_cons]; omega) (a :: u) v rfl, shuffle_comm (a :: u) v,
    h0, h0, h0, koszulSign_zero_left, one_smul, one_smul]

variable [DecidableEq X]

/-- The sign of the pair `a`, `b` in the rearrangement `w`. -/
def pairSign (par : X → ZMod 2) (w : List X) (a b : X) : ℤ :=
  if w.idxOf b < w.idxOf a then koszulSign (par a) (par b) else 1

theorem ksign_cons (a : X) (l w : List X) :
    ksign par (a :: l) w = (l.map (pairSign par w a)).prod * ksign par l w := rfl

theorem pairSign_cons {c a b : X} (w : List X) (ha : a ≠ c) (hb : b ≠ c) :
    pairSign par (c :: w) a b = pairSign par w a b := by
  simp [pairSign, List.idxOf_cons_ne _ ha.symm, List.idxOf_cons_ne _ hb.symm]

theorem ksign_cons_of_notMem {c : X} (l w : List X) (h : c ∉ l) :
    ksign par l (c :: w) = ksign par l w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mem_cons, not_or] at h
    rw [ksign_cons, ksign_cons, ih h.2]
    congr 2
    exact List.map_congr_left fun b hb => pairSign_cons w (Ne.symm h.1) fun e => h.2 (e ▸ hb)

theorem ksign_cons_cons {a : X} (l w : List X) (h : a ∉ l) :
    ksign par (a :: l) (a :: w) = ksign par l w := by
  have : l.map (pairSign par (a :: w) a) = l.map fun _ => 1 :=
    List.map_congr_left fun b _ => by simp [pairSign]
  rw [ksign_cons, ksign_cons_of_notMem _ _ h, this]
  simp

/-- Moving the letter `b` to the front. -/
theorem ksign_middle {b : X} (l l' w : List X) (h : b ∉ l) (h' : b ∉ l') :
    ksign par (l ++ b :: l') (b :: w) =
      koszulSign (parSum par l) (par b) * ksign par (l ++ l') w := by
  induction l with
  | nil => rw [List.nil_append, ksign_cons_cons _ _ h', parSum_nil, koszulSign_zero_left, one_mul,
      List.nil_append]
  | cons a l ih =>
    rw [List.mem_cons, not_or] at h
    have hab : a ≠ b := Ne.symm h.1
    have h1 : ∀ m : List X, b ∉ m →
        m.map (pairSign par (b :: w) a) = m.map (pairSign par w a) := fun m hm =>
      List.map_congr_left fun c hc => pairSign_cons w hab fun e => hm (e ▸ hc)
    have h2 : pairSign par (b :: w) a b = koszulSign (par a) (par b) := by
      simp [pairSign, List.idxOf_cons_ne _ h.1]
    rw [List.cons_append, List.cons_append, ksign_cons, ksign_cons, ih h.2, List.map_append,
      List.map_cons, h1 l h.2, h1 l' h', h2, parSum_cons, koszulSign_add_left, List.map_append]
    simp only [List.prod_append, List.prod_cons]
    ring

theorem pairSign_swap {w : List X} {a b : X} (hab : a ≠ b) (ha : a ∈ w) :
    pairSign par w a b = koszulSign (par a) (par b) * pairSign par w b a := by
  have hne : w.idxOf a ≠ w.idxOf b := fun e => hab ((List.idxOf_inj ha).1 e)
  unfold pairSign
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, koszulSign_comm (par b),
      koszulSign_mul_self]
  · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le), mul_one]

theorem ksign_append_cons (a : X) (l l' w : List X) : ksign par (l ++ a :: l') w =
    (l.map fun b => pairSign par w b a).prod * (l'.map (pairSign par w a)).prod *
      ksign par (l ++ l') w := by
  induction l with
  | nil => simp [ksign_cons]
  | cons b l ih =>
    simp only [List.cons_append, ksign_cons, ih, List.map_append, List.map_cons, List.prod_append,
      List.prod_cons]
    ring

theorem ksign_append_comm (l l' w : List X) (h : (l ++ l').Nodup) (hw : ∀ a ∈ l, a ∈ w) :
    ksign par (l ++ l') w =
      koszulSign (parSum par l) (parSum par l') * ksign par (l' ++ l) w := by
  induction l with
  | nil => simp [koszulSign_zero_left]
  | cons a l ih =>
    rw [List.cons_append, List.nodup_cons] at h
    have hprod : ∀ m : List X, a ∉ m → (m.map (pairSign par w a)).prod =
        koszulSign (par a) (parSum par m) * (m.map fun b => pairSign par w b a).prod := by
      intro m hm
      induction m with
      | nil => simp [koszulSign_zero_right]
      | cons b m ihm =>
        rw [List.mem_cons, not_or] at hm
        rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ihm hm.2,
          pairSign_swap hm.1 (hw a (List.mem_cons_self)), parSum_cons, koszulSign_add_right]
        ring
    rw [List.cons_append, ksign_cons, ih h.2 fun b hb => hw b (List.mem_cons_of_mem _ hb),
      ksign_append_cons, List.map_append, List.prod_append,
      hprod l' fun h' => h.1 (List.mem_append_right _ h'), parSum_cons, koszulSign_add_left]
    ring

theorem consL_apply_cons (a b : X) (f : List X →₀ K) (w : List X) :
    consL K a f (b :: w) = if a = b then f w else 0 := by
  unfold consL
  rw [Finsupp.lmapDomain_apply]
  split_ifs with h
  · subst h
    exact Finsupp.mapDomain_apply_of_injective List.cons_injective _ _
  · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨l, hl⟩
    exact h (List.cons.inj hl).1

omit [DecidableEq X] in
theorem consL_apply_nil (a : X) (f : List X →₀ K) : consL K a f [] = 0 := by
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨l, hl⟩
  exact List.cons_ne_nil _ _ hl

omit [DecidableEq X] in
theorem perm_of_shuffle_ne_zero {u v w : List X} (h : shuffle K par u v w ≠ 0) :
    w.Perm (u ++ v) := by
  by_contra hw
  refine h ?_
  have hmem := shuffle_mem (K := K) (par := par) u v
  generalize shuffle K par u v = f at hmem
  induction hmem using Submodule.span_induction with
  | zero => rfl
  | add f g _ _ h1 h2 => rw [Finsupp.add_apply, h1, h2, add_zero]
  | smul c f _ h1 => rw [Finsupp.smul_apply, h1, smul_zero]
  | mem f hf =>
    obtain ⟨l, hl, rfl⟩ := hf
    exact Finsupp.single_eq_of_ne fun e => hw (e ▸ hl)

/-- Section 1.3: the product of two monomials in the free superalgebra is obtained from the product
in the free algebra by the Koszul sign rule: for distinct letters the word `w` enters the signed
shuffle product of `u` and `v` with the coefficient of the usual shuffle product multiplied by the
Koszul sign of the rearrangement of `uv` into `w`. -/
theorem shuffle_koszul_sign (u v w : List X) (h : (u ++ v).Nodup) :
    shuffle K par u v w = ((ksign par (u ++ v) w : ℤ) : K) * shuffle K (fun _ => 0) u v w := by
  have h0 : ∀ l : List X, parSum (fun _ => 0) l = 0 := fun l => by simp [parSum]
  have hself : ∀ l : List X, l.Nodup → ksign par l l = 1 := fun l hl => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [ksign_cons_cons _ _ hl.1, ih hl.2]
  have hone : ∀ l w : List X, l.Nodup →
      wd K l w = ((ksign par l w : ℤ) : K) * wd K l w := fun l w hl => by
    by_cases e : l = w
    · rw [← e, hself l hl, Int.cast_one, one_mul]
    · rw [wd, Finsupp.single_eq_of_ne (Ne.symm e), mul_zero]
  induction hn : u.length + v.length using Nat.strong_induction_on generalizing u v w with
  | _ n ih =>
  subst hn
  rcases u with _ | ⟨a, u⟩
  · rw [shuffle_nil_left, shuffle_nil_left]; exact hone _ _ h
  rcases v with _ | ⟨b, v⟩
  · rw [shuffle_nil_right, shuffle_nil_right, List.append_nil]
    exact hone _ _ (by simpa using h)
  rw [shuffle_cons_cons, shuffle_cons_cons, h0, h0, koszulSign_zero_left, one_smul,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply]
  rcases w with _ | ⟨c, w⟩
  · simp only [consL_apply_nil]; simp
  have hp : (b :: (v ++ a :: u)).Perm (a :: u ++ b :: v) :=
    List.perm_append_comm (l₁ := b :: v) (l₂ := a :: u)
  have h1 : a ∉ u ++ b :: v := (List.nodup_cons.1 h).1
  have h2 := List.nodup_cons.1 (hp.nodup_iff.2 h)
  have hab : a ≠ b := fun e => h1 (by simp [e])
  simp only [consL_apply_cons]
  by_cases hac : a = c
  · subst hac
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hab.symm, ite_eq_right hab.symm, smul_zero,
      add_zero, add_zero, ih _ (by simp only [List.length_cons]; omega) u (b :: v) w
        (List.nodup_cons.1 h).2 rfl, List.cons_append, ksign_cons_cons _ _ h1]
  · rw [ite_eq_right hac, ite_eq_right hac, zero_add, zero_add]
    by_cases hbc : b = c
    · subst hbc
      rw [ite_eq_left rfl, ite_eq_left rfl,
        ih _ (by simp only [List.length_cons]; omega) v (a :: u) w h2.2 rfl]
      by_cases hz : shuffle K (fun _ => 0) v (a :: u) w = 0
      · rw [hz, mul_zero, mul_zero, smul_zero]
      · have hw := perm_of_shuffle_ne_zero hz
        have hb1 : b ∉ a :: u := fun hb => h2.1 (List.mem_append_right _ hb)
        have hb2 : b ∉ v := fun hb => h2.1 (List.mem_append_left _ hb)
        rw [ksign_middle _ _ _ hb1 hb2, ksign_append_comm (a :: u) v w
          ((List.perm_append_comm).nodup_iff.1 h2.2)
          fun x hx => hw.mem_iff.2 (List.mem_append_right _ hx), parSum_cons b v,
          koszulSign_add_right, zsmul_eq_mul]
        push_cast
        ring
    · rw [ite_eq_right hbc, ite_eq_right hbc, smul_zero, mul_zero]

end Rule

end Words

end ZinbielGradedIdentities
