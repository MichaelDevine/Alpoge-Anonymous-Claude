module
public import Proofs.WittVector.WittMvpolyPoly42
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open MvPolynomial aux_sym_5167.V.aux_sym_7037

section Taylor

variable {R : Type*} [CommRing R]

private def polyEvalDef_20 (f : Polynomial R) (a e : R) : R :=
  f.eval (a + e) - f.eval a - f.derivative.eval a * e

private theorem eval_exists_of_poly_lem (f : Polynomial R) (a e e' : R) :
    ∃ t : R, polyEvalDef_20 f a e - polyEvalDef_20 f a e' =
      (e - e') * (f.derivative.eval (a + e') - f.derivative.eval a + t * (e - e')) := by
  obtain ⟨t, ht⟩ := f.binomExpansion (a + e') (e - e')
  refine ⟨t, ?_⟩
  rw [show a + e' + (e - e') = a + e by ring] at ht
  unfold polyEvalDef_20
  linear_combination ht

private theorem mem_of_poly_ideal_lem (f : Polynomial R) (a : R) {I J : Ideal R} {e e' : R}
    (aux_sym_7719 : e' ∈ I) (aux_sym_5952 : e - e' ∈ J) (hI : e - e' ∈ I) :
    polyEvalDef_20 f a e - polyEvalDef_20 f a e' ∈ J * I := by
  obtain ⟨t, ht⟩ := eval_exists_of_poly_lem f a e e'
  rw [ht]
  refine Ideal.mul_mem_mul aux_sym_5952 (I.add_mem ?_ (I.mul_mem_left _ hI))
  obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (a + e') a f.derivative
  rw [hc, add_sub_cancel_left]
  exact I.mul_mem_right _ aux_sym_7719

private theorem mem_of_poly_ideal_lem_3 (f : Polynomial R) (a : R) {I : Ideal R} {e : R} (he : e ∈ I) :
    polyEvalDef_20 f a e ∈ I := by
  have h := mem_of_poly_ideal_lem f a (J := I) (zero_mem I) (by rwa [sub_zero]) (by rwa [sub_zero])
  have h0 : polyEvalDef_20 f a 0 = 0 := by simp [polyEvalDef_20]
  rw [h0, sub_zero] at h
  exact Ideal.mul_le_left h

private theorem poly_finset_mem_lem (f : Polynomial R) (a e : R) :
    polyEvalDef_20 f a e =
      ∑ n ∈ Finset.range f.natDegree, (Polynomial.taylor a f).coeff (n + 2) * e ^ (n + 2) := by
  have h := Polynomial.eval_eq_sum_range' (p := Polynomial.taylor a f) (n := f.natDegree + 2)
    (by rw [Polynomial.natDegree_taylor]; omega) e
  rw [Polynomial.taylor_eval, Finset.sum_range_succ', Finset.sum_range_succ',
    Polynomial.taylor_coeff_zero, Polynomial.taylor_coeff_one, add_comm e a] at h
  rw [polyEvalDef_20, h]
  simp only [pow_zero, pow_one, mul_one, zero_add]
  ring

private def polyDef_36 (f : Polynomial R) (a w y : R) : ℕ → R
  | 0 => 0
  | k + 1 => -(w * (y + polyEvalDef_20 f a (polyDef_36 f a w y k)))

variable (f : Polynomial R) (a w y : R) {I : Ideal R}

private theorem aux_mem_lem_2492 (hy : y ∈ I) (k : ℕ) : polyDef_36 f a w y k ∈ I := by
  induction k with
  | zero => exact zero_mem I
  | succ k ih => exact neg_mem (I.mul_mem_left _ (add_mem hy (mem_of_poly_ideal_lem_3 f a ih)))

private theorem aux_mem_lem_1372 (hy : y ∈ I) (k : ℕ) :
    polyDef_36 f a w y (k + 1) - polyDef_36 f a w y k ∈ I ^ (k + 1) := by
  induction k with
  | zero =>
    rw [zero_add, pow_one]
    exact sub_mem (aux_mem_lem_2492 f a w y hy 1) (aux_mem_lem_2492 f a w y hy 0)
  | succ k ih =>
    have hQ := mem_of_poly_ideal_lem f a (aux_mem_lem_2492 f a w y hy k) ih
      (sub_mem (aux_mem_lem_2492 f a w y hy (k + 1)) (aux_mem_lem_2492 f a w y hy k))
    have h2 : polyDef_36 f a w y (k + 2) =
        -(w * (y + polyEvalDef_20 f a (polyDef_36 f a w y (k + 1)))) := rfl
    have h1 : polyDef_36 f a w y (k + 1) = -(w * (y + polyEvalDef_20 f a (polyDef_36 f a w y k))) :=
      rfl
    have key : polyDef_36 f a w y (k + 2) - polyDef_36 f a w y (k + 1) =
        -w * (polyEvalDef_20 f a (polyDef_36 f a w y (k + 1)) -
          polyEvalDef_20 f a (polyDef_36 f a w y k)) := by
      linear_combination h2 - h1
    rw [key, pow_succ]
    exact Ideal.mul_mem_left _ _ hQ

private theorem ideal_eval_mem_lem (hy : y ∈ I) (m : ℕ) :
    f.eval (a + polyDef_36 f a w y (m + 1)) - f.eval a + y ∈
      I ^ (m + 1) ⊔ Ideal.span {f.derivative.eval a * w - 1} := by
  have hQ := mem_of_poly_ideal_lem f a (aux_mem_lem_2492 f a w y hy m)
    (aux_mem_lem_1372 f a w y hy m)
    (sub_mem (aux_mem_lem_2492 f a w y hy (m + 1)) (aux_mem_lem_2492 f a w y hy m))
  have key : ∀ e e' : R, e' = -(w * (y + polyEvalDef_20 f a e)) →
      f.eval (a + e') - f.eval a + y = (polyEvalDef_20 f a e' - polyEvalDef_20 f a e) +
        (f.derivative.eval a * w - 1) * -(y + polyEvalDef_20 f a e) := by
    intro e e' aux_sym_7719
    unfold polyEvalDef_20 at aux_sym_7719 ⊢
    linear_combination f.derivative.eval a * aux_sym_7719
  rw [key (polyDef_36 f a w y m) (polyDef_36 f a w y (m + 1)) rfl]
  refine add_mem (Ideal.mem_sup_left ((Ideal.mul_le_left : I ^ (m + 1) * I ≤ I ^ (m + 1)) hQ))
    (Ideal.mem_sup_right ?_)
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self (f.derivative.eval a * w - 1))

end Taylor

section Weight

open scoped Pointwise

variable {ι κ : Type} [Fintype κ]

private def optionSumDef_2 (c : ℕ) (a b : ℤ) : Set (ι ⊕ Option κ →₀ ℕ) :=
  {m | (m (.inr none) : ℤ) + a ≤ 2 * ∑ i, (m (.inr (some i)) : ℤ) ∧
    (m.degree : ℤ) + b ≤ 2 * c * ∑ i, (m (.inr (some i)) : ℤ)}

private theorem aux_subset_lem_164 (c : ℕ) (a b a' b' : ℤ) :
    optionSumDef_2 (ι := ι) (κ := κ) c a b + optionSumDef_2 (ι := ι) (κ := κ) c a' b' ⊆
      optionSumDef_2 c (a + a') (b + b') := by
  rintro _ ⟨m, hm, m', hm', rfl⟩
  simp only [optionSumDef_2, Set.mem_ofPred_eq, Finsupp.coe_add, Pi.add_apply, map_add, Nat.cast_add,
    Finset.sum_add_distrib] at hm hm' ⊢
  constructor <;> linarith [hm.1, hm.2, hm'.1, hm'.2]

private theorem aux_subset_lem_192 {c : ℕ} {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b' ≤ b) :
    optionSumDef_2 (ι := ι) (κ := κ) c a b ⊆ optionSumDef_2 (ι := ι) (κ := κ) c a' b' :=
  fun _ hm => ⟨by linarith [hm.1], by linarith [hm.2]⟩

variable {c : ℕ}

private theorem mem_of_mvpoly_option_lem_2 {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b' ≤ b)
    {P : MvPolynomial (ι ⊕ Option κ) ℤ} (hP : P ∈ restrictSupport ℤ (optionSumDef_2 c a b)) :
    P ∈ restrictSupport ℤ (optionSumDef_2 c a' b') :=
  restrictSupport_mono ℤ (aux_subset_lem_192 ha hb) hP

private theorem mem_of_mvpoly_option_lem_3 {a b a' b' : ℤ} {P Q : MvPolynomial (ι ⊕ Option κ) ℤ}
    (hP : P ∈ restrictSupport ℤ (optionSumDef_2 c a b))
    (hQ : Q ∈ restrictSupport ℤ (optionSumDef_2 c a' b')) :
    P * Q ∈ restrictSupport ℤ (optionSumDef_2 c (a + a') (b + b')) := by
  refine restrictSupport_mono ℤ (aux_subset_lem_164 c a b a' b') ?_
  rw [restrictSupport_add]
  exact Submodule.mul_mem_mul hP hQ

private theorem mem_of_option_lem_5 {a b : ℤ} {m : ι ⊕ Option κ →₀ ℕ} (hm : m ∈ optionSumDef_2 c a b) :
    monomial m (1 : ℤ) ∈ restrictSupport ℤ (optionSumDef_2 c a b) :=
  (monomial_mem_restrictSupport ℤ).2 (Or.inl hm)

private theorem mvpoly_option_mem_lem : (1 : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (optionSumDef_2 c 0 0) :=
  mem_of_option_lem_5 (by simp [optionSumDef_2])

private theorem mem_of_mvpoly_option_lem_4 {a b : ℤ} {P : MvPolynomial (ι ⊕ Option κ) ℤ}
    (hP : P ∈ restrictSupport ℤ (optionSumDef_2 c a b)) (n : ℕ) :
    P ^ n ∈ restrictSupport ℤ (optionSumDef_2 c (n * a) (n * b)) := by
  induction n with
  | zero => simpa using mvpoly_option_mem_lem
  | succ n ih =>
    rw [pow_succ]
    convert mem_of_mvpoly_option_lem_3 ih hP using 3 <;> push_cast <;> ring

private theorem card_prod_mem_of_mvpoly_lem_2 {β : Type} {d : ℕ} (s : Finset β)
    (f : β → MvPolynomial (ι ⊕ Option κ) ℤ)
    (hf : ∀ i ∈ s, f i ∈ restrictSupport ℤ (optionSumDef_2 c 0 (-d))) :
    ∏ i ∈ s, f i ∈ restrictSupport ℤ (optionSumDef_2 c 0 (-(s.card * d : ℕ))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_option_mem_lem
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    convert mem_of_mvpoly_option_lem_3 (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) using 3 <;> push_cast
    ring

private theorem mvpoly_option_mem_lem_6 (i : κ) : (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (optionSumDef_2 c 2 (2 * c - 1)) := by
  classical
  refine mem_of_option_lem_5 ?_
  simp [optionSumDef_2, Finsupp.single_apply]

private theorem mvpoly_option_mem_lem_2 : (X (.inr none) : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (optionSumDef_2 c (-1) (-1)) := by
  classical
  refine mem_of_option_lem_5 ?_
  simp [optionSumDef_2]

private theorem mvpoly_option_mem_lem_3 (l : ι) : (X (.inl l) : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (optionSumDef_2 c 0 (-1)) := by
  classical
  refine mem_of_option_lem_5 ?_
  simp [optionSumDef_2]

private theorem mvpoly_option_mem_lem_5 {α : Type} (f : α → ι) (P : MvPolynomial α ℤ) :
    rename (fun x => (Sum.inl (f x) : ι ⊕ Option κ)) P ∈
      restrictSupport ℤ (optionSumDef_2 c 0 (-(P.totalDegree : ℤ))) := by
  classical
  rw [mem_restrictSupport_iff]
  intro m hm
  have aux_sym_6589 : m (.inr none) = 0 := by
    by_contra h
    have := vars_rename _ P ((mem_vars_iff_mem_support _).2 ⟨m, hm, Finsupp.mem_support_iff.2 h⟩)
    simp at this
  have hd : m.degree ≤ P.totalDegree :=
    (le_totalDegree hm).trans (totalDegree_rename_le _ P)
  have hs : 0 ≤ ∑ i, (m (.inr (some i)) : ℤ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hc : 0 ≤ (c : ℤ) * ∑ i, (m (.inr (some i)) : ℤ) := mul_nonneg (Nat.cast_nonneg _) hs
  refine ⟨by simp [aux_sym_6589]; linarith, ?_⟩
  have : (m.degree : ℤ) ≤ P.totalDegree := by exact_mod_cast hd
  linarith

end Weight

section AuxNs6858

variable {ι : Type}

private theorem mvpoly_option_of_poly_lem_3 {T : Finset ι} (q : Polynomial (MvPolynomial T ℤ)) (x : ι) :
    mvpolyPolyAlgHomDef_9 (fun t : T => (X t.1 : MvPolynomial ι ℤ)) (X x) q =
      aeval (fun o : Option T => o.elim (X x) fun t => X t.1) ((optionEquivLeft ℤ T).symm q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [mvpolyPolyAlgHomDef_9, map_add, Polynomial.eval₂_add] at *; rw [hp, hq]
  | monomial n r =>
    simp [mvpolyPolyAlgHomDef_9, optionEquivLeft_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, bind₁_rename,
      Function.comp_def]
    rfl

private theorem of_mvpoly_poly_lem_112 {T : Finset ι} {b : ℕ} {q : Polynomial (MvPolynomial T ℤ)}
    (hq : AuxNs4315 b q) (x : ι) :
    aux_sym_388 (4 * b + 2) (mvpolyPolyAlgHomDef_9 (fun t : T => (X t.1 : MvPolynomial ι ℤ)) (X x) q) := by
  obtain ⟨-, -, hX, -⟩ := aux_lem_31905 ι ι 1 1 0 0
  have h0 : aux_sym_388 (2 * b + 1) ((optionEquivLeft ℤ T).symm q) :=
    (aux_lem_31905 T ι b b 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      ((optionEquivLeft ℤ T).symm q) (by rwa [AlgEquiv.apply_symm_apply])
  have h1 := (aux_lem_31905 (Option T) ι (2 * b + 1) 1 ((optionEquivLeft ℤ T).symm q) 0
    ).2.2.2.2.2.2.2.2.2.2.2.1 h0
    (fun o : Option T => o.elim (X x) fun t => X t.1) (fun o => by cases o <;> exact hX _)
  rw [mvpoly_option_of_poly_lem_3]
  convert h1 using 1
  ring

private theorem poly_of_mvpoly_lem {σ : Type} {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : AuxNs4315 g q) : AuxNs4315 (2 * g) (Polynomial.derivative q) := by
  obtain ⟨-, aux_sym_6647, -, hC, -, -, hmul, -⟩ := aux_lem_31905 σ σ g g (q.coeff 0) (q.coeff 0)
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ g
  · have hC' : aux_sym_388 g ((k : MvPolynomial σ ℤ) + 1) := by
      have := hC ((k + 1 : ℕ) : ℤ) (by
        rw [Int.natAbs_natCast]
        exact hk.trans (Nat.lt_two_pow_self).le)
      simpa using this
    have := (aux_lem_31905 σ σ g g (q.coeff (k + 1)) ((k : MvPolynomial σ ℤ) + 1)).2.2.2.2.2.2.1
      (hq.2 _) hC'
    rwa [two_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hq.1; omega), zero_mul]
    exact (aux_lem_31905 σ σ (2 * g) 0 0 0).2.1

end AuxNs6858

namespace AuxNs385

variable {ι : Type} [Fintype ι] [DecidableEq ι] (𝒟 : AuxNs385 ι)

private def mvpolyPolyOptionDef_8 (l : {l // l ∉ 𝒟.T}) :
    Polynomial (MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ) :=
  (𝒟.ν l).map (rename fun t : 𝒟.T => (Sum.inl t.1 : ι ⊕ Option {l // l ∉ 𝒟.T})).toRingHom

omit [Fintype ι] [DecidableEq ι] in
private theorem option_eval_of_mvpoly_lem (φ : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ)
    (hφ : ∀ t : 𝒟.T, φ (X t.1) = X (.inl t.1)) (q : Polynomial (MvPolynomial 𝒟.T ℤ))
    (x : MvPolynomial ι ℤ) :
    φ (mvpolyPolyAlgHomDef_9 (fun t : 𝒟.T => X t.1) x q) =
      (q.map (rename fun t : 𝒟.T =>
        (Sum.inl t.1 : ι ⊕ Option {l // l ∉ 𝒟.T})).toRingHom).eval (φ x) := by
  have h : φ.comp (aeval fun t : 𝒟.T => (X t.1 : MvPolynomial ι ℤ)) =
      rename fun t : 𝒟.T => (Sum.inl t.1 : ι ⊕ Option {l // l ∉ 𝒟.T}) := by
    rw [comp_aeval]
    ext t
    simp [hφ]
  rw [mvpolyPolyAlgHomDef_9, Polynomial.eval_map, ← h]
  exact Polynomial.hom_eval₂ q _ φ.toRingHom x

omit [Fintype ι] [DecidableEq ι] in
private theorem eval_eq_lem_99 (l : {l // l ∉ 𝒟.T}) :
    rename Sum.inl (𝒟.rel l) = (𝒟.mvpolyPolyOptionDef_8 l).eval (X (.inl l.1)) := by
  rw [rel, option_eval_of_mvpoly_lem 𝒟 (rename Sum.inl) (fun t => rename_X _ _), rename_X, mvpolyPolyOptionDef_8]

private def aux_sym_9082 (l : {l // l ∉ 𝒟.T}) : MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ :=
  ∏ l' ∈ Finset.univ.erase l, (𝒟.mvpolyPolyOptionDef_8 l').derivative.eval (X (.inl l'.1))

private theorem eval_eq_lem_81 (l : {l // l ∉ 𝒟.T}) :
    (𝒟.mvpolyPolyOptionDef_8 l).derivative.eval (X (.inl l.1)) * 𝒟.aux_sym_9082 l = rename Sum.inl 𝒟.aux_sym_211 := by
  rw [aux_sym_9082, Finset.mul_prod_erase _
    (fun l' => (𝒟.mvpolyPolyOptionDef_8 l').derivative.eval (X (.inl l'.1))) (Finset.mem_univ l), aux_sym_211,
    map_prod]
  refine Finset.prod_congr rfl fun l' _ => ?_
  rw [option_eval_of_mvpoly_lem 𝒟 (rename Sum.inl) (fun t => rename_X _ _), rename_X, mvpolyPolyOptionDef_8,
    Polynomial.derivative_map]

private def mvpolyOptionDef_20 (N : ℕ) (l : {l // l ∉ 𝒟.T}) :
    MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ :=
  polyDef_36 (𝒟.mvpolyPolyOptionDef_8 l) (X (.inl l.1)) (X (.inr none) * 𝒟.aux_sym_9082 l)
    (X (.inr (some l))) N

private def auxDef_224 (N : ℕ) (i : ι) : MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ :=
  if h : i ∈ 𝒟.T then 0 else 𝒟.mvpolyOptionDef_20 N ⟨i, h⟩

private theorem aeval_lem_14 (N : ℕ) (l : {l // l ∉ 𝒟.T}) :
    aeval (fun i => X (.inl i) + 𝒟.auxDef_224 N i) (𝒟.rel l) =
      (𝒟.mvpolyPolyOptionDef_8 l).eval (X (.inl l.1) + 𝒟.mvpolyOptionDef_20 N l) := by
  have hc : 𝒟.auxDef_224 N l.1 = 𝒟.mvpolyOptionDef_20 N l := by simp [auxDef_224, l.2]
  rw [rel, option_eval_of_mvpoly_lem 𝒟 (aeval _) (fun t => by simp [auxDef_224, t.2]), aeval_X, hc,
    mvpolyPolyOptionDef_8]

end AuxNs385

namespace AuxNs385

variable {ι : Type} [Fintype ι] [DecidableEq ι] (𝒟 : AuxNs385 ι)

private theorem poly_coeff_mem_lem_5 (c : ℕ) {g : ℕ} (l : {l // l ∉ 𝒟.T})
    (hν : AuxNs4315 g (𝒟.ν l)) (n : ℕ) :
    (Polynomial.taylor (X (.inl l.1)) (𝒟.mvpolyPolyOptionDef_8 l)).coeff n ∈
      restrictSupport ℤ (optionSumDef_2 c 0 (-(2 * g + 1 : ℕ))) := by
  rw [Polynomial.taylor_coeff, Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine Submodule.sum_mem _ fun e he => ?_
  have aux_sym_7719 : e ≤ g := (Polynomial.le_natDegree_of_mem_supp e he).trans
    ((Polynomial.natDegree_hasseDeriv_le _ n).trans
      ((Nat.sub_le _ _).trans ((Polynomial.natDegree_map_le ..).trans hν.1)))
  have hc : ((𝒟.ν l).coeff (e + n)).totalDegree ≤ g := (hν.2 (e + n)).1
  rw [Polynomial.hasseDeriv_coeff, mvpolyPolyOptionDef_8, Polynomial.coeff_map, ← nsmul_eq_mul]
  have h1 := mem_of_mvpoly_option_lem_2 (c := c) (b' := -(g : ℤ)) le_rfl (by omega)
    (mvpoly_option_mem_lem_5 (κ := {l // l ∉ 𝒟.T}) (c := c) Subtype.val ((𝒟.ν l).coeff (e + n)))
  have h2 := mem_of_mvpoly_option_lem_4 (mvpoly_option_mem_lem_3 (κ := {l // l ∉ 𝒟.T}) (c := c) l.1) e
  exact mem_of_mvpoly_option_lem_2 (by simp) (by push_cast; omega) (mem_of_mvpoly_option_lem_3 (nsmul_mem h1 _) h2)

private theorem aux_mem_lem_1387 (c : ℕ) {g : ℕ} (hg : 𝒟.AuxNs302 g)
    (l : {l // l ∉ 𝒟.T}) : X (.inr none) * 𝒟.aux_sym_9082 l ∈
      restrictSupport ℤ (optionSumDef_2 c (-1) (-1 - (g * (2 * g + 1) : ℕ))) := by
  have hcard : (Finset.univ.erase l).card ≤ g :=
    (Finset.card_erase_le.trans (Finset.card_univ.trans_le (Fintype.card_subtype_le _))).trans
      hg.card_le
  have hp := card_prod_mem_of_mvpoly_lem_2 (c := c) (d := 2 * g + 1) (Finset.univ.erase l)
      (fun l' => (𝒟.mvpolyPolyOptionDef_8 l').derivative.eval (X (.inl l'.1))) fun l' _ => by
    rw [← Polynomial.taylor_coeff_one]
    exact 𝒟.poly_coeff_mem_lem_5 c l' (hg.bounded l') 1
  have hle : ((Finset.univ.erase l).card * (2 * g + 1) : ℕ) ≤ g * (2 * g + 1) :=
    Nat.mul_le_mul_right _ hcard
  refine mem_of_mvpoly_option_lem_2 (by simp) ?_ (mem_of_mvpoly_option_lem_3 mvpoly_option_mem_lem_2 hp)
  have : (((Finset.univ.erase l).card * (2 * g + 1) : ℕ) : ℤ) ≤ (g * (2 * g + 1) : ℕ) := by
    exact_mod_cast hle
  linarith

private theorem aux_mem_lem_1379 {g : ℕ} (hg : 𝒟.AuxNs302 g) (l : {l // l ∉ 𝒟.T})
    (k : ℕ) : 𝒟.mvpolyOptionDef_20 k l ∈ restrictSupport ℤ
      (optionSumDef_2 (2 * g + 2 + g * (2 * g + 1)) 1 (2 * g + 2 + g * (2 * g + 1) : ℕ)) := by
  set c := 2 * g + 2 + g * (2 * g + 1) with hc
  induction k with
  | zero => exact zero_mem _
  | succ k ih =>
    have hy := mem_of_mvpoly_option_lem_2 (c := c) (b' := 2 * c - (2 * g + 1 : ℕ)) le_rfl (by push_cast; omega)
      (mvpoly_option_mem_lem_6 (ι := ι) (c := c) l)
    have htail : polyEvalDef_20 (𝒟.mvpolyPolyOptionDef_8 l) (X (.inl l.1)) (𝒟.mvpolyOptionDef_20 k l) ∈
        restrictSupport ℤ (optionSumDef_2 c 2 (2 * c - (2 * g + 1 : ℕ))) := by
      rw [poly_finset_mem_lem]
      refine Submodule.sum_mem _ fun n _ => ?_
      have hp := mem_of_mvpoly_option_lem_2 (a' := 2) (b' := 2 * c) (by push_cast; omega)
        (by push_cast; nlinarith) (mem_of_mvpoly_option_lem_4 ih (n + 2))
      exact mem_of_mvpoly_option_lem_2 (by simp) (by push_cast; omega)
        (mem_of_mvpoly_option_lem_3 (𝒟.poly_coeff_mem_lem_5 c l (hg.bounded l) (n + 2)) hp)
    refine neg_mem (mem_of_mvpoly_option_lem_2 (by simp) ?_
      (mem_of_mvpoly_option_lem_3 (𝒟.aux_mem_lem_1387 c hg l) (add_mem hy htail)))
    push_cast
    linarith

private theorem aux_lem_24305 {g : ℕ} (hg : 𝒟.AuxNs302 g) {c : ℕ}
    (hc : 2 * (2 * g + 2 + g * (2 * g + 1)) ≤ c) : AuxNs6321 𝒟.rel 𝒟.aux_sym_211 c := by
  intro N
  refine ⟨𝒟.auxDef_224 N, fun l m hm => ?_, fun i => ?_⟩
  · unfold auxDef_224 at hm
    split_ifs at hm with h
    · simp at hm
    obtain ⟨h1, h2⟩ := ((mem_restrictSupport_iff ℤ).1 (𝒟.aux_mem_lem_1379 hg ⟨l, h⟩ N)) hm
    have hx : ∑ l', m (.inl l') ≤ m.degree := by
      rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
      exact Nat.le_add_right _ _
    rw [← Nat.cast_sum] at h1 h2
    set j := ∑ i, m (.inr (some i))
    refine ⟨by omega, by omega, ?_⟩
    have hcj : 2 * (2 * g + 2 + g * (2 * g + 1)) * j ≤ c * j := Nat.mul_le_mul_right _ hc
    have h3 : (m.degree : ℤ) ≤ (2 * (2 * g + 2 + g * (2 * g + 1)) * j : ℕ) := by
      push_cast at h2 ⊢
      nlinarith
    have h4 : m.degree ≤ 2 * (2 * g + 2 + g * (2 * g + 1)) * j := by exact_mod_cast h3
    omega
  · rw [aeval_lem_14, eval_eq_lem_99]
    rcases N with _ | m
    · simp
    have h := ideal_eval_mem_lem (𝒟.mvpolyPolyOptionDef_8 i) (X (.inl i.1)) (X (.inr none) * 𝒟.aux_sym_9082 i)
      (X (.inr (some i))) (I := Ideal.span (Set.range fun i => X (.inr (some i))))
      (Ideal.subset_span ⟨i, rfl⟩) m
    rw [mul_left_comm, 𝒟.eval_eq_lem_81 i] at h
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact h

private theorem aux_lem_29804 {g : ℕ} (hg : 𝒟.AuxNs302 g) (l : {l // l ∉ 𝒟.T}) :
    aux_sym_388 (4 * g + 2) (𝒟.rel l) :=
  of_mvpoly_poly_lem_112 (hg.bounded l) l.1

private theorem aux_lem_18658 {g : ℕ} (hg : 𝒟.AuxNs302 g) : aux_sym_388 (g * (8 * g + 2)) 𝒟.aux_sym_211 := by
  have h := ((aux_lem_31905 ι {l // l ∉ 𝒟.T} (4 * (2 * g) + 2) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
    Finset.univ _ fun l _ => of_mvpoly_poly_lem_112 (poly_of_mvpoly_lem (hg.bounded l)) l.1).2
  refine (aux_lem_31905 ι ι _ _ 𝒟.aux_sym_211 0).1 ?_ h
  rw [Finset.card_univ]
  exact Nat.mul_le_mul ((Fintype.card_subtype_le _).trans hg.card_le) (by omega)

private theorem aux_lem_9088 {g : ℕ} (hg : 𝒟.AuxNs302 g) : aux_sym_388 (g * g) 𝒟.lead := by
  have h := ((aux_lem_31905 ι {l // l ∉ 𝒟.T} g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _
    fun l _ => (aux_lem_31905 𝒟.T ι g 0 (𝒟.ν l).leadingCoeff 0).2.2.2.2.2.2.2.2.2.1
      ((hg.bounded l).2 _) Subtype.val).2
  refine (aux_lem_31905 ι ι _ _ 𝒟.lead 0).1 ?_ h
  rw [Finset.card_univ]
  exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans hg.card_le)

end AuxNs385

private theorem aux_le_lem_5447 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    8 * g * g + 8 * g + 4 ≤ G' g := by
  obtain ⟨⟨-, hG⟩, hG'⟩ := hL
  have aux_sym_8526 : ∀ b, b ≤ G b := fun b =>
    (Nat.le_succ_of_le (Nat.le_succ b)).trans ((Nat.le_self_pow (by omega) _).trans (hG b))
  have h_step_46925 : G g ≤ G' g := by
    refine le_trans ?_ (hG' g)
    rw [show 99 = 98 + 1 from rfl, Function.iterate_add_apply]
    exact Function.id_le_iterate_of_id_le aux_sym_8526 98 (G g)
  refine le_trans ?_ ((hG g).trans h_step_46925)
  rcases g with _ | g
  · norm_num
  have h3 : (g + 1 + 2) ^ 3 ≤ (g + 1 + 2) ^ (g + 1 + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 8 * (g + 1) * (g + 1) + 8 * (g + 1) + 4 ≤ (g + 1 + 2) ^ 3 := by
    ring_nf
    nlinarith [sq_nonneg g]
  exact h4.trans h3

theorem aux_lem_23947 : auxDef_10828 := by
  intro G G' hL ι _ _ 𝒟 g hg
  have hB := aux_le_lem_5447 hL g
  refine ⟨𝒟.aux_lem_24305 hg (by nlinarith), fun l => ?_, ?_, ?_⟩
  · exact (aux_lem_31905 ι ι _ _ (𝒟.rel l) 0).1 (by nlinarith) (𝒟.aux_lem_29804 hg l)
  · exact (aux_lem_31905 ι ι _ _ 𝒟.aux_sym_211 0).1 (by nlinarith) (𝒟.aux_lem_18658 hg)
  · exact (aux_lem_31905 ι ι _ _ 𝒟.lead 0).1 (by nlinarith) (𝒟.aux_lem_9088 hg)

end aux_sym_5167.aux_sym_3096.aux_sym_7037
