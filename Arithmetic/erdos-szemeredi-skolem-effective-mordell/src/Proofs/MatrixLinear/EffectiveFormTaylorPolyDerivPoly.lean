module
public import Proofs.WittSubspace.EffectiveFormDefsWittMvpolyPoly
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm
open MvPolynomial Arithmetic2.V.EffectiveForm

section Taylor

variable {R : Type*} [CommRing R]

private def IsPolyDerivPolyExistsPred (f : Polynomial R) (a e : R) : R :=
  f.eval (a + e) - f.eval a - f.derivative.eval a * e

private theorem deriv_eq_of_poly_lem_2 (f : Polynomial R) (a e e' : R) :
    ∃ t : R, IsPolyDerivPolyExistsPred f a e - IsPolyDerivPolyExistsPred f a e' =
      (e - e') * (f.derivative.eval (a + e') - f.derivative.eval a + t * (e - e')) := by
  obtain ⟨t, ht⟩ := f.binomExpansion (a + e') (e - e')
  refine ⟨t, ?_⟩
  rw [show a + e' + (e - e') = a + e by ring] at ht
  unfold IsPolyDerivPolyExistsPred
  linear_combination ht

private theorem matrix_linear_mem_of_poly_ideal_lem (f : Polynomial R) (a : R) {I J : Ideal R} {e e' : R}
    (matrix_linear_eq_zero_lem_1192 : e' ∈ I) (matrix_eq_zero_lem_168 : e - e' ∈ J) (hI : e - e' ∈ I) :
    IsPolyDerivPolyExistsPred f a e - IsPolyDerivPolyExistsPred f a e' ∈ J * I := by
  obtain ⟨t, ht⟩ := deriv_eq_of_poly_lem_2 f a e e'
  rw [ht]
  refine Ideal.mul_mem_mul matrix_eq_zero_lem_168 (I.add_mem ?_ (I.mul_mem_left _ hI))
  obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (a + e') a f.derivative
  rw [hc, add_sub_cancel_left]
  exact I.mul_mem_right _ matrix_linear_eq_zero_lem_1192

private theorem matrix_linear_mem_of_poly_ideal_lem_2 (f : Polynomial R) (a : R) {I : Ideal R} {e : R} (he : e ∈ I) :
    IsPolyDerivPolyExistsPred f a e ∈ I := by
  have h := matrix_linear_mem_of_poly_ideal_lem f a (J := I) (zero_mem I) (by rwa [sub_zero]) (by rwa [sub_zero])
  have h0 : IsPolyDerivPolyExistsPred f a 0 = 0 := by simp [IsPolyDerivPolyExistsPred]
  rw [h0, sub_zero] at h
  exact Ideal.mul_le_left h

private theorem poly_coeff_nat_deg_mem_lem (f : Polynomial R) (a e : R) :
    IsPolyDerivPolyExistsPred f a e =
      ∑ n ∈ Finset.range f.natDegree, (Polynomial.taylor a f).coeff (n + 2) * e ^ (n + 2) := by
  have h := Polynomial.eval_eq_sum_range' (p := Polynomial.taylor a f) (n := f.natDegree + 2)
    (by rw [Polynomial.natDegree_taylor]; omega) e
  rw [Polynomial.taylor_eval, Finset.sum_range_succ', Finset.sum_range_succ',
    Polynomial.taylor_coeff_zero, Polynomial.taylor_coeff_one, add_comm e a] at h
  rw [IsPolyDerivPolyExistsPred, h]
  simp only [pow_zero, pow_one, mul_one, zero_add]
  ring

private def polyIdealDef_2 (f : Polynomial R) (a w y : R) : ℕ → R
  | 0 => 0
  | k + 1 => -(w * (y + IsPolyDerivPolyExistsPred f a (polyIdealDef_2 f a w y k)))

variable (f : Polynomial R) (a w y : R) {I : Ideal R}

private theorem abs_mem_lem_386 (hy : y ∈ I) (k : ℕ) : polyIdealDef_2 f a w y k ∈ I := by
  induction k with
  | zero => exact zero_mem I
  | succ k ih => exact neg_mem (I.mul_mem_left _ (add_mem hy (matrix_linear_mem_of_poly_ideal_lem_2 f a ih)))

private theorem matrix_linear_mem_lem_1376 (hy : y ∈ I) (k : ℕ) :
    polyIdealDef_2 f a w y (k + 1) - polyIdealDef_2 f a w y k ∈ I ^ (k + 1) := by
  induction k with
  | zero =>
    rw [zero_add, pow_one]
    exact sub_mem (abs_mem_lem_386 f a w y hy 1) (abs_mem_lem_386 f a w y hy 0)
  | succ k ih =>
    have hQ := matrix_linear_mem_of_poly_ideal_lem f a (abs_mem_lem_386 f a w y hy k) ih
      (sub_mem (abs_mem_lem_386 f a w y hy (k + 1)) (abs_mem_lem_386 f a w y hy k))
    have h2 : polyIdealDef_2 f a w y (k + 2) =
        -(w * (y + IsPolyDerivPolyExistsPred f a (polyIdealDef_2 f a w y (k + 1)))) := rfl
    have h1 : polyIdealDef_2 f a w y (k + 1) = -(w * (y + IsPolyDerivPolyExistsPred f a (polyIdealDef_2 f a w y k))) :=
      rfl
    have key : polyIdealDef_2 f a w y (k + 2) - polyIdealDef_2 f a w y (k + 1) =
        -w * (IsPolyDerivPolyExistsPred f a (polyIdealDef_2 f a w y (k + 1)) -
          IsPolyDerivPolyExistsPred f a (polyIdealDef_2 f a w y k)) := by
      linear_combination h2 - h1
    rw [key, pow_succ]
    exact Ideal.mul_mem_left _ _ hQ

private theorem ideal_deriv_mem_lem_6 (hy : y ∈ I) (m : ℕ) :
    f.eval (a + polyIdealDef_2 f a w y (m + 1)) - f.eval a + y ∈
      I ^ (m + 1) ⊔ Ideal.span {f.derivative.eval a * w - 1} := by
  have hQ := matrix_linear_mem_of_poly_ideal_lem f a (abs_mem_lem_386 f a w y hy m)
    (matrix_linear_mem_lem_1376 f a w y hy m)
    (sub_mem (abs_mem_lem_386 f a w y hy (m + 1)) (abs_mem_lem_386 f a w y hy m))
  have key : ∀ e e' : R, e' = -(w * (y + IsPolyDerivPolyExistsPred f a e)) →
      f.eval (a + e') - f.eval a + y = (IsPolyDerivPolyExistsPred f a e' - IsPolyDerivPolyExistsPred f a e) +
        (f.derivative.eval a * w - 1) * -(y + IsPolyDerivPolyExistsPred f a e) := by
    intro e e' matrix_linear_eq_zero_lem_1192
    unfold IsPolyDerivPolyExistsPred at matrix_linear_eq_zero_lem_1192 ⊢
    linear_combination f.derivative.eval a * matrix_linear_eq_zero_lem_1192
  rw [key (polyIdealDef_2 f a w y m) (polyIdealDef_2 f a w y (m + 1)) rfl]
  refine add_mem (Ideal.mem_sup_left ((Ideal.mul_le_left : I ^ (m + 1) * I ≤ I ^ (m + 1)) hQ))
    (Ideal.mem_sup_right ?_)
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self (f.derivative.eval a * w - 1))

end Taylor

section Weight

open scoped Pointwise

variable {ι κ : Type} [Fintype κ]

private def IsDegAbsSumLePred (c : ℕ) (a b : ℤ) : Set (ι ⊕ Option κ →₀ ℕ) :=
  {m | (m (.inr none) : ℤ) + a ≤ 2 * ∑ i, (m (.inr (some i)) : ℤ) ∧
    (m.degree : ℤ) + b ≤ 2 * c * ∑ i, (m (.inr (some i)) : ℤ)}

private theorem matrix_linear_prop_lem_1642 (c : ℕ) (a b a' b' : ℤ) :
    IsDegAbsSumLePred (ι := ι) (κ := κ) c a b + IsDegAbsSumLePred (ι := ι) (κ := κ) c a' b' ⊆
      IsDegAbsSumLePred c (a + a') (b + b') := by
  rintro _ ⟨m, hm, m', hm', rfl⟩
  simp only [IsDegAbsSumLePred, Set.mem_ofPred_eq, Finsupp.coe_add, Pi.add_apply, map_add, Nat.cast_add,
    Finset.sum_add_distrib] at hm hm' ⊢
  constructor <;> linarith [hm.1, hm.2, hm'.1, hm'.2]

private theorem matrix_linear_prop_lem_2078 {c : ℕ} {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b' ≤ b) :
    IsDegAbsSumLePred (ι := ι) (κ := κ) c a b ⊆ IsDegAbsSumLePred (ι := ι) (κ := κ) c a' b' :=
  fun _ hm => ⟨by linarith [hm.1], by linarith [hm.2]⟩

variable {c : ℕ}

private theorem matrix_linear_mem_of_mvpoly_poly_lem_56 {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b' ≤ b)
    {P : MvPolynomial (ι ⊕ Option κ) ℤ} (hP : P ∈ restrictSupport ℤ (IsDegAbsSumLePred c a b)) :
    P ∈ restrictSupport ℤ (IsDegAbsSumLePred c a' b') :=
  restrictSupport_mono ℤ (matrix_linear_prop_lem_2078 ha hb) hP

private theorem matrix_linear_mem_of_mvpoly_poly_lem_98 {a b a' b' : ℤ} {P Q : MvPolynomial (ι ⊕ Option κ) ℤ}
    (hP : P ∈ restrictSupport ℤ (IsDegAbsSumLePred c a b))
    (hQ : Q ∈ restrictSupport ℤ (IsDegAbsSumLePred c a' b')) :
    P * Q ∈ restrictSupport ℤ (IsDegAbsSumLePred c (a + a') (b + b')) := by
  refine restrictSupport_mono ℤ (matrix_linear_prop_lem_1642 c a b a' b') ?_
  rw [restrictSupport_add]
  exact Submodule.mul_mem_mul hP hQ

private theorem matrix_linear_mem_lem_1834 {a b : ℤ} {m : ι ⊕ Option κ →₀ ℕ} (hm : m ∈ IsDegAbsSumLePred c a b) :
    monomial m (1 : ℤ) ∈ restrictSupport ℤ (IsDegAbsSumLePred c a b) :=
  (monomial_mem_restrictSupport ℤ).2 (Or.inl hm)

private theorem mvpoly_poly_mem_lem_4 : (1 : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (IsDegAbsSumLePred c 0 0) :=
  matrix_linear_mem_lem_1834 (by simp [IsDegAbsSumLePred])

private theorem matrix_linear_mem_of_mvpoly_poly_lem_202 {a b : ℤ} {P : MvPolynomial (ι ⊕ Option κ) ℤ}
    (hP : P ∈ restrictSupport ℤ (IsDegAbsSumLePred c a b)) (n : ℕ) :
    P ^ n ∈ restrictSupport ℤ (IsDegAbsSumLePred c (n * a) (n * b)) := by
  induction n with
  | zero => simpa using mvpoly_poly_mem_lem_4
  | succ n ih =>
    rw [pow_succ]
    convert matrix_linear_mem_of_mvpoly_poly_lem_98 ih hP using 3 <;> push_cast <;> ring

private theorem card_prod_mem_of_mvpoly_poly_lem_2 {β : Type} {d : ℕ} (s : Finset β)
    (f : β → MvPolynomial (ι ⊕ Option κ) ℤ)
    (hf : ∀ i ∈ s, f i ∈ restrictSupport ℤ (IsDegAbsSumLePred c 0 (-d))) :
    ∏ i ∈ s, f i ∈ restrictSupport ℤ (IsDegAbsSumLePred c 0 (-(s.card * d : ℕ))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_mem_lem_4
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    convert matrix_linear_mem_of_mvpoly_poly_lem_98 (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) using 3 <;> push_cast
    ring

private theorem mvpoly_poly_mem_lem_238 (i : κ) : (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (IsDegAbsSumLePred c 2 (2 * c - 1)) := by
  classical
  refine matrix_linear_mem_lem_1834 ?_
  simp [IsDegAbsSumLePred, Finsupp.single_apply]

private theorem mvpoly_poly_mem_lem_48 : (X (.inr none) : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (IsDegAbsSumLePred c (-1) (-1)) := by
  classical
  refine matrix_linear_mem_lem_1834 ?_
  simp [IsDegAbsSumLePred]

private theorem mvpoly_poly_mem_lem_100 (l : ι) : (X (.inl l) : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (IsDegAbsSumLePred c 0 (-1)) := by
  classical
  refine matrix_linear_mem_lem_1834 ?_
  simp [IsDegAbsSumLePred]

private theorem tot_deg_mem_of_mvpoly_poly_lem_20 {α : Type} (f : α → ι) (P : MvPolynomial α ℤ) :
    rename (fun x => (Sum.inl (f x) : ι ⊕ Option κ)) P ∈
      restrictSupport ℤ (IsDegAbsSumLePred c 0 (-(P.totalDegree : ℤ))) := by
  classical
  rw [mem_restrictSupport_iff]
  intro m hm
  have core_arithmetic_eq_lem_15176 : m (.inr none) = 0 := by
    by_contra h
    have := vars_rename _ P ((mem_vars_iff_mem_support _).2 ⟨m, hm, Finsupp.mem_support_iff.2 h⟩)
    simp at this
  have hd : m.degree ≤ P.totalDegree :=
    (le_totalDegree hm).trans (totalDegree_rename_le _ P)
  have hs : 0 ≤ ∑ i, (m (.inr (some i)) : ℤ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hc : 0 ≤ (c : ℤ) * ∑ i, (m (.inr (some i)) : ℤ) := mul_nonneg (Nat.cast_nonneg _) hs
  refine ⟨by simp [core_arithmetic_eq_lem_15176]; linarith, ?_⟩
  have : (m.degree : ℤ) ≤ P.totalDegree := by exact_mod_cast hd
  linarith

end Weight

section ConvexMeasureNs2232

variable {ι : Type}

private theorem mvpoly_poly_eq_lem_270 {T : Finset ι} (q : Polynomial (MvPolynomial T ℤ)) (x : ι) :
    mvpolyPolyMvpolyDef_76 (fun t : T => (X t.1 : MvPolynomial ι ℤ)) (X x) q =
      aeval (fun o : Option T => o.elim (X x) fun t => X t.1) ((optionEquivLeft ℤ T).symm q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [mvpolyPolyMvpolyDef_76, map_add, Polynomial.eval₂_add] at *; rw [hp, hq]
  | monomial n r =>
    simp [mvpolyPolyMvpolyDef_76, optionEquivLeft_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, bind₁_rename,
      Function.comp_def]
    rfl

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1072 {T : Finset ι} {b : ℕ} {q : Polynomial (MvPolynomial T ℤ)}
    (hq : PolynomialRingsNs1488 b q) (x : ι) :
    Bounded2 (4 * b + 2) (mvpolyPolyMvpolyDef_76 (fun t : T => (X t.1 : MvPolynomial ι ℤ)) (X x) q) := by
  obtain ⟨-, -, hX, -⟩ := combinatorics_graph_eq_lem_6106 ι ι 1 1 0 0
  have h0 : Bounded2 (2 * b + 1) ((optionEquivLeft ℤ T).symm q) :=
    (combinatorics_graph_eq_lem_6106 T ι b b 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      ((optionEquivLeft ℤ T).symm q) (by rwa [AlgEquiv.apply_symm_apply])
  have h1 := (combinatorics_graph_eq_lem_6106 (Option T) ι (2 * b + 1) 1 ((optionEquivLeft ℤ T).symm q) 0
    ).2.2.2.2.2.2.2.2.2.2.2.1 h0
    (fun o : Option T => o.elim (X x) fun t => X t.1) (fun o => by cases o <;> exact hX _)
  rw [mvpoly_poly_eq_lem_270]
  convert h1 using 1
  ring

private theorem poly_deriv_prop_of_mvpoly_lem {σ : Type} {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : PolynomialRingsNs1488 g q) : PolynomialRingsNs1488 (2 * g) (Polynomial.derivative q) := by
  obtain ⟨-, witt_subspace_eq_zero_lem_174, -, hC, -, -, hmul, -⟩ := combinatorics_graph_eq_lem_6106 σ σ g g (q.coeff 0) (q.coeff 0)
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ g
  · have hC' : Bounded2 g ((k : MvPolynomial σ ℤ) + 1) := by
      have := hC ((k + 1 : ℕ) : ℤ) (by
        rw [Int.natAbs_natCast]
        exact hk.trans (Nat.lt_two_pow_self).le)
      simpa using this
    have := (combinatorics_graph_eq_lem_6106 σ σ g g (q.coeff (k + 1)) ((k : MvPolynomial σ ℤ) + 1)).2.2.2.2.2.2.1
      (hq.2 _) hC'
    rwa [two_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hq.1; omega), zero_mul]
    exact (combinatorics_graph_eq_lem_6106 σ σ (2 * g) 0 0 0).2.1

end ConvexMeasureNs2232

namespace PlaquetteModels

variable {ι : Type} [Fintype ι] [DecidableEq ι] (𝒟 : PlaquetteModels ι)

private def mvpolyPolyMvpolyDef_444 (l : {l // l ∉ 𝒟.T}) :
    Polynomial (MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ) :=
  (𝒟.ν l).map (rename fun t : 𝒟.T => (Sum.inl t.1 : ι ⊕ Option {l // l ∉ 𝒟.T})).toRingHom

omit [Fintype ι] [DecidableEq ι] in
private theorem matrix_linear_eq_of_mvpoly_poly_lem_494 (φ : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ)
    (hφ : ∀ t : 𝒟.T, φ (X t.1) = X (.inl t.1)) (q : Polynomial (MvPolynomial 𝒟.T ℤ))
    (x : MvPolynomial ι ℤ) :
    φ (mvpolyPolyMvpolyDef_76 (fun t : 𝒟.T => X t.1) x q) =
      (q.map (rename fun t : 𝒟.T =>
        (Sum.inl t.1 : ι ⊕ Option {l // l ∉ 𝒟.T})).toRingHom).eval (φ x) := by
  have h : φ.comp (aeval fun t : 𝒟.T => (X t.1 : MvPolynomial ι ℤ)) =
      rename fun t : 𝒟.T => (Sum.inl t.1 : ι ⊕ Option {l // l ∉ 𝒟.T}) := by
    rw [comp_aeval]
    ext t
    simp [hφ]
  rw [mvpolyPolyMvpolyDef_76, Polynomial.eval_map, ← h]
  exact Polynomial.hom_eval₂ q _ φ.toRingHom x

omit [Fintype ι] [DecidableEq ι] in
private theorem matrix_linear_eq_lem_10002 (l : {l // l ∉ 𝒟.T}) :
    rename Sum.inl (𝒟.rel l) = (𝒟.mvpolyPolyMvpolyDef_444 l).eval (X (.inl l.1)) := by
  rw [rel, matrix_linear_eq_of_mvpoly_poly_lem_494 𝒟 (rename Sum.inl) (fun t => rename_X _ _), rename_X, mvpolyPolyMvpolyDef_444]

private def mvpolyPolyMvpolyDef_354 (l : {l // l ∉ 𝒟.T}) : MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ :=
  ∏ l' ∈ Finset.univ.erase l, (𝒟.mvpolyPolyMvpolyDef_444 l').derivative.eval (X (.inl l'.1))

private theorem deriv_eq_lem_534 (l : {l // l ∉ 𝒟.T}) :
    (𝒟.mvpolyPolyMvpolyDef_444 l).derivative.eval (X (.inl l.1)) * 𝒟.mvpolyPolyMvpolyDef_354 l = rename Sum.inl 𝒟.matrix_linear_eq_lem_128 := by
  rw [mvpolyPolyMvpolyDef_354, Finset.mul_prod_erase _
    (fun l' => (𝒟.mvpolyPolyMvpolyDef_444 l').derivative.eval (X (.inl l'.1))) (Finset.mem_univ l), matrix_linear_eq_lem_128,
    map_prod]
  refine Finset.prod_congr rfl fun l' _ => ?_
  rw [matrix_linear_eq_of_mvpoly_poly_lem_494 𝒟 (rename Sum.inl) (fun t => rename_X _ _), rename_X, mvpolyPolyMvpolyDef_444,
    Polynomial.derivative_map]

private def mvpolyPolyDef_1094 (N : ℕ) (l : {l // l ∉ 𝒟.T}) :
    MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ :=
  polyIdealDef_2 (𝒟.mvpolyPolyMvpolyDef_444 l) (X (.inl l.1)) (X (.inr none) * 𝒟.mvpolyPolyMvpolyDef_354 l)
    (X (.inr (some l))) N

private def sumDef_26 (N : ℕ) (i : ι) : MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ :=
  if h : i ∈ 𝒟.T then 0 else 𝒟.mvpolyPolyDef_1094 N ⟨i, h⟩

private theorem matrix_linear_eq_zero_lem_372 (N : ℕ) (l : {l // l ∉ 𝒟.T}) :
    aeval (fun i => X (.inl i) + 𝒟.sumDef_26 N i) (𝒟.rel l) =
      (𝒟.mvpolyPolyMvpolyDef_444 l).eval (X (.inl l.1) + 𝒟.mvpolyPolyDef_1094 N l) := by
  have hc : 𝒟.sumDef_26 N l.1 = 𝒟.mvpolyPolyDef_1094 N l := by simp [sumDef_26, l.2]
  rw [rel, matrix_linear_eq_of_mvpoly_poly_lem_494 𝒟 (aeval _) (fun t => by simp [sumDef_26, t.2]), aeval_X, hc,
    mvpolyPolyMvpolyDef_444]

end PlaquetteModels

namespace PlaquetteModels

variable {ι : Type} [Fintype ι] [DecidableEq ι] (𝒟 : PlaquetteModels ι)

private theorem poly_coeff_mem_lem_18 (c : ℕ) {g : ℕ} (l : {l // l ∉ 𝒟.T})
    (hν : PolynomialRingsNs1488 g (𝒟.ν l)) (n : ℕ) :
    (Polynomial.taylor (X (.inl l.1)) (𝒟.mvpolyPolyMvpolyDef_444 l)).coeff n ∈
      restrictSupport ℤ (IsDegAbsSumLePred c 0 (-(2 * g + 1 : ℕ))) := by
  rw [Polynomial.taylor_coeff, Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine Submodule.sum_mem _ fun e he => ?_
  have matrix_linear_eq_zero_lem_1192 : e ≤ g := (Polynomial.le_natDegree_of_mem_supp e he).trans
    ((Polynomial.natDegree_hasseDeriv_le _ n).trans
      ((Nat.sub_le _ _).trans ((Polynomial.natDegree_map_le ..).trans hν.1)))
  have hc : ((𝒟.ν l).coeff (e + n)).totalDegree ≤ g := (hν.2 (e + n)).1
  rw [Polynomial.hasseDeriv_coeff, mvpolyPolyMvpolyDef_444, Polynomial.coeff_map, ← nsmul_eq_mul]
  have h1 := matrix_linear_mem_of_mvpoly_poly_lem_56 (c := c) (b' := -(g : ℤ)) le_rfl (by omega)
    (tot_deg_mem_of_mvpoly_poly_lem_20 (κ := {l // l ∉ 𝒟.T}) (c := c) Subtype.val ((𝒟.ν l).coeff (e + n)))
  have h2 := matrix_linear_mem_of_mvpoly_poly_lem_202 (mvpoly_poly_mem_lem_100 (κ := {l // l ∉ 𝒟.T}) (c := c) l.1) e
  exact matrix_linear_mem_of_mvpoly_poly_lem_56 (by simp) (by push_cast; omega) (matrix_linear_mem_of_mvpoly_poly_lem_98 (nsmul_mem h1 _) h2)

private theorem matrix_linear_mem_lem_1400 (c : ℕ) {g : ℕ} (hg : 𝒟.Sized2 g)
    (l : {l // l ∉ 𝒟.T}) : X (.inr none) * 𝒟.mvpolyPolyMvpolyDef_354 l ∈
      restrictSupport ℤ (IsDegAbsSumLePred c (-1) (-1 - (g * (2 * g + 1) : ℕ))) := by
  have hcard : (Finset.univ.erase l).card ≤ g :=
    (Finset.card_erase_le.trans (Finset.card_univ.trans_le (Fintype.card_subtype_le _))).trans
      hg.card_le
  have hp := card_prod_mem_of_mvpoly_poly_lem_2 (c := c) (d := 2 * g + 1) (Finset.univ.erase l)
      (fun l' => (𝒟.mvpolyPolyMvpolyDef_444 l').derivative.eval (X (.inl l'.1))) fun l' _ => by
    rw [← Polynomial.taylor_coeff_one]
    exact 𝒟.poly_coeff_mem_lem_18 c l' (hg.bounded l') 1
  have hle : ((Finset.univ.erase l).card * (2 * g + 1) : ℕ) ≤ g * (2 * g + 1) :=
    Nat.mul_le_mul_right _ hcard
  refine matrix_linear_mem_of_mvpoly_poly_lem_56 (by simp) ?_ (matrix_linear_mem_of_mvpoly_poly_lem_98 mvpoly_poly_mem_lem_48 hp)
  have : (((Finset.univ.erase l).card * (2 * g + 1) : ℕ) : ℤ) ≤ (g * (2 * g + 1) : ℕ) := by
    exact_mod_cast hle
  linarith

private theorem matrix_linear_mem_lem_1386 {g : ℕ} (hg : 𝒟.Sized2 g) (l : {l // l ∉ 𝒟.T})
    (k : ℕ) : 𝒟.mvpolyPolyDef_1094 k l ∈ restrictSupport ℤ
      (IsDegAbsSumLePred (2 * g + 2 + g * (2 * g + 1)) 1 (2 * g + 2 + g * (2 * g + 1) : ℕ)) := by
  set c := 2 * g + 2 + g * (2 * g + 1) with hc
  induction k with
  | zero => exact zero_mem _
  | succ k ih =>
    have hy := matrix_linear_mem_of_mvpoly_poly_lem_56 (c := c) (b' := 2 * c - (2 * g + 1 : ℕ)) le_rfl (by push_cast; omega)
      (mvpoly_poly_mem_lem_238 (ι := ι) (c := c) l)
    have htail : IsPolyDerivPolyExistsPred (𝒟.mvpolyPolyMvpolyDef_444 l) (X (.inl l.1)) (𝒟.mvpolyPolyDef_1094 k l) ∈
        restrictSupport ℤ (IsDegAbsSumLePred c 2 (2 * c - (2 * g + 1 : ℕ))) := by
      rw [poly_coeff_nat_deg_mem_lem]
      refine Submodule.sum_mem _ fun n _ => ?_
      have hp := matrix_linear_mem_of_mvpoly_poly_lem_56 (a' := 2) (b' := 2 * c) (by push_cast; omega)
        (by push_cast; nlinarith) (matrix_linear_mem_of_mvpoly_poly_lem_202 ih (n + 2))
      exact matrix_linear_mem_of_mvpoly_poly_lem_56 (by simp) (by push_cast; omega)
        (matrix_linear_mem_of_mvpoly_poly_lem_98 (𝒟.poly_coeff_mem_lem_18 c l (hg.bounded l) (n + 2)) hp)
    refine neg_mem (matrix_linear_mem_of_mvpoly_poly_lem_56 (by simp) ?_
      (matrix_linear_mem_of_mvpoly_poly_lem_98 (𝒟.matrix_linear_mem_lem_1400 c hg l) (add_mem hy htail)))
    push_cast
    linarith

private theorem matrix_linear_prop_lem_1832 {g : ℕ} (hg : 𝒟.Sized2 g) {c : ℕ}
    (hc : 2 * (2 * g + 2 + g * (2 * g + 1)) ≤ c) : ArtinGaloisLeibnizNs4 𝒟.rel 𝒟.matrix_linear_eq_lem_128 c := by
  intro N
  refine ⟨𝒟.sumDef_26 N, fun l m hm => ?_, fun i => ?_⟩
  · unfold sumDef_26 at hm
    split_ifs at hm with h
    · simp at hm
    obtain ⟨h1, h2⟩ := ((mem_restrictSupport_iff ℤ).1 (𝒟.matrix_linear_mem_lem_1386 hg ⟨l, h⟩ N)) hm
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
  · rw [matrix_linear_eq_zero_lem_372, matrix_linear_eq_lem_10002]
    rcases N with _ | m
    · simp
    have h := ideal_deriv_mem_lem_6 (𝒟.mvpolyPolyMvpolyDef_444 i) (X (.inl i.1)) (X (.inr none) * 𝒟.mvpolyPolyMvpolyDef_354 i)
      (X (.inr (some i))) (I := Ideal.span (Set.range fun i => X (.inr (some i))))
      (Ideal.subset_span ⟨i, rfl⟩) m
    rw [mul_left_comm, 𝒟.deriv_eq_lem_534 i] at h
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact h

private theorem matrix_linear_prop_lem_2286 {g : ℕ} (hg : 𝒟.Sized2 g) (l : {l // l ∉ 𝒟.T}) :
    Bounded2 (4 * g + 2) (𝒟.rel l) :=
  polynomial_rings_prop_of_mvpoly_poly_lem_1072 (hg.bounded l) l.1

private theorem matrix_linear_eq_lem_7936 {g : ℕ} (hg : 𝒟.Sized2 g) : Bounded2 (g * (8 * g + 2)) 𝒟.matrix_linear_eq_lem_128 := by
  have h := ((combinatorics_graph_eq_lem_6106 ι {l // l ∉ 𝒟.T} (4 * (2 * g) + 2) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
    Finset.univ _ fun l _ => polynomial_rings_prop_of_mvpoly_poly_lem_1072 (poly_deriv_prop_of_mvpoly_lem (hg.bounded l)) l.1).2
  refine (combinatorics_graph_eq_lem_6106 ι ι _ _ 𝒟.matrix_linear_eq_lem_128 0).1 ?_ h
  rw [Finset.card_univ]
  exact Nat.mul_le_mul ((Fintype.card_subtype_le _).trans hg.card_le) (by omega)

private theorem matrix_linear_eq_lem_3846 {g : ℕ} (hg : 𝒟.Sized2 g) : Bounded2 (g * g) 𝒟.lead := by
  have h := ((combinatorics_graph_eq_lem_6106 ι {l // l ∉ 𝒟.T} g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _
    fun l _ => (combinatorics_graph_eq_lem_6106 𝒟.T ι g 0 (𝒟.ν l).leadingCoeff 0).2.2.2.2.2.2.2.2.2.1
      ((hg.bounded l).2 _) Subtype.val).2
  refine (combinatorics_graph_eq_lem_6106 ι ι _ _ 𝒟.lead 0).1 ?_ h
  rw [Finset.card_univ]
  exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans hg.card_le)

end PlaquetteModels

private theorem polynomial_rings_le_lem_1000 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    8 * g * g + 8 * g + 4 ≤ G' g := by
  obtain ⟨⟨-, hG⟩, hG'⟩ := hL
  have coreArithmeticDef_2274 : ∀ b, b ≤ G b := fun b =>
    (Nat.le_succ_of_le (Nat.le_succ b)).trans ((Nat.le_self_pow (by omega) _).trans (hG b))
  have h_step_hyp_53004 : G g ≤ G' g := by
    refine le_trans ?_ (hG' g)
    rw [show 99 = 98 + 1 from rfl, Function.iterate_add_apply]
    exact Function.id_le_iterate_of_id_le coreArithmeticDef_2274 98 (G g)
  refine le_trans ?_ ((hG g).trans h_step_hyp_53004)
  rcases g with _ | g
  · norm_num
  have h3 : (g + 1 + 2) ^ 3 ≤ (g + 1 + 2) ^ (g + 1 + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 8 * (g + 1) * (g + 1) + 8 * (g + 1) + 4 ≤ (g + 1 + 2) ^ 3 := by
    ring_nf
    nlinarith [sq_nonneg g]
  exact h4.trans h3

theorem matrix_linear_eq_lem_10118 : IsWittSubspaceEqPred1216 := by
  intro G G' hL ι _ _ 𝒟 g hg
  have hB := polynomial_rings_le_lem_1000 hL g
  refine ⟨𝒟.matrix_linear_prop_lem_1832 hg (by nlinarith), fun l => ?_, ?_, ?_⟩
  · exact (combinatorics_graph_eq_lem_6106 ι ι _ _ (𝒟.rel l) 0).1 (by nlinarith) (𝒟.matrix_linear_prop_lem_2286 hg l)
  · exact (combinatorics_graph_eq_lem_6106 ι ι _ _ 𝒟.matrix_linear_eq_lem_128 0).1 (by nlinarith) (𝒟.matrix_linear_eq_lem_7936 hg)
  · exact (combinatorics_graph_eq_lem_6106 ι ι _ _ 𝒟.lead 0).1 (by nlinarith) (𝒟.matrix_linear_eq_lem_3846 hg)

end Arithmetic2.CurveReduction.EffectiveForm
