import Proofs.PolynomialRings.RothPolynomialRings1134Part2

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth MvPolynomial

def mvpolyPolyMatrixDef_76 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) F



private def mvpolyPolyDef_864 (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℤ :=
  ![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1]

private def mvpolyPolyDef_338 (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![C (a : ℚ) * X 0 + C (b : ℚ) * X 1, C (c : ℚ) * X 0 + C (e : ℚ) * X 1]

private def mvpolyPolyDef_592 (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![(C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (e : ℚ) * X 0 - C (b : ℚ) * X 1),
    (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (a : ℚ) * X 1 - C (c : ℚ) * X 0)]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_268 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    mvpolyPolyMatrixDef_76 a b c e F = aeval (mvpolyPolyDef_864 a b c e) F := rfl

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1018 (g : Fin 2 → ℤ) (h : Fin 2 → MvPolynomial (Fin 2) ℤ)
    (P : MvPolynomial (Fin 2) ℤ) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem polynomial_rings_eq_of_mvpoly_poly_lem_450 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) :
    polynomial_rings_eq_of_mvpoly_poly_lem_288 (mvpolyPolyMatrixDef_76 a b c e F) x y = polynomial_rings_eq_of_mvpoly_poly_lem_288 F (a * x + b * y) (c * x + e * y) := by
  unfold polynomial_rings_eq_of_mvpoly_poly_lem_288
  have core_arithmetic_eq_lem_15176 : (fun l => eval ![x, y] (mvpolyPolyDef_864 a b c e l)) = ![a * x + b * y, c * x + e * y] := by
    funext i
    fin_cases i <;> simp [mvpolyPolyDef_864]
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_268, polynomial_rings_eq_of_mvpoly_poly_lem_1018, core_arithmetic_eq_lem_15176]

private theorem polynomial_rings_prop_lem_2014 {R G : Type*} [CommRing R] [FunLike G R R] [RingHomClass G
    R R]
    (f g : G) (hfg : ∀ p, f (g p) = p) (hgf : ∀ p, g (f p) = p) {P : R} (hP : Squarefree P) :
    Squarefree (f P) := by
  unfold Squarefree at hP ⊢
  intro y hy
  have h1 : g y * g y ∣ P := by
    obtain ⟨z, hz⟩ := hy
    exact ⟨g z, by rw [← map_mul, ← map_mul, ← hz, hgf]⟩
  have h2 := (hP _ h1).map f
  rwa [hfg] at h2

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_850 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    map (Int.castRingHom ℚ) (mvpolyPolyMatrixDef_76 a b c e F) = aeval (mvpolyPolyDef_338 a b c e) (map (Int.castRingHom ℚ)
        F) := by
  have hvw : ∀ i, map (Int.castRingHom ℚ) (mvpolyPolyDef_864 a b c e i) = mvpolyPolyDef_338 a b c e i := by
    intro i
    fin_cases i <;> simp [mvpolyPolyDef_864, mvpolyPolyDef_338]
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_268]
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, map_X, hp, hvw]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_478 {d : ℕ} {a b c e : ℤ} {F : MvPolynomial (Fin 2) ℤ}
    (diff_det_eq_of_matrix_lem_6 : a * e - b * c = 1 ∨ a * e - b * c = -1) (hF : WittSubspaceNs82 d F) : WittSubspaceNs82 d (mvpolyPolyMatrixDef_76 a
        b c e F) := by
  refine ⟨?_, ?_⟩
  · have core_arithmetic_eq_lem_15176 : ∀ i, (mvpolyPolyDef_864 a b c e i).IsHomogeneous 1 := by
      intro i
      fin_cases i
      · exact (isHomogeneous_C_mul_X a 0).add (isHomogeneous_C_mul_X b 1)
      · exact (isHomogeneous_C_mul_X c 0).add (isHomogeneous_C_mul_X e 1)
    have h := hF.1.eval₂ (algebraMap ℤ (MvPolynomial (Fin 2) ℤ)) (mvpolyPolyDef_864 a b c e)
      (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C _ _) core_arithmetic_eq_lem_15176
    rw [one_mul] at h
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_268, aeval_def]
    exact h
  · have hz : (a * e - b * c) ^ 2 = 1 := by
      rcases diff_det_eq_of_matrix_lem_6 with h | h <;> rw [h] <;> norm_num
    have hq : ((a : ℚ) * e - b * c) ^ 2 = 1 := by exact_mod_cast hz
    have hD : (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ) : MvPolynomial (Fin 2) ℚ) ^ 2 = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, ← map_pow, hq, map_one]
    have e1 : ∀ p, aeval (mvpolyPolyDef_338 a b c e) (aeval (mvpolyPolyDef_592 a b c e) p) = p := by
      have h : (aeval (mvpolyPolyDef_338 a b c e)).comp (aeval (mvpolyPolyDef_592 a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0 : aeval (mvpolyPolyDef_338 a b c e) (aeval (mvpolyPolyDef_592 a b c e) (X 0 : MvPolynomial (Fin 2) ℚ))
            = X 0 := by
          simp only [mvpolyPolyDef_338, mvpolyPolyDef_592, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
        have h1 : aeval (mvpolyPolyDef_338 a b c e) (aeval (mvpolyPolyDef_592 a b c e) (X 1 : MvPolynomial (Fin 2) ℚ))
            = X 1 := by
          simp only [mvpolyPolyDef_338, mvpolyPolyDef_592, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    have e2 : ∀ p, aeval (mvpolyPolyDef_592 a b c e) (aeval (mvpolyPolyDef_338 a b c e) p) = p := by
      have h : (aeval (mvpolyPolyDef_592 a b c e)).comp (aeval (mvpolyPolyDef_338 a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0 : aeval (mvpolyPolyDef_592 a b c e) (aeval (mvpolyPolyDef_338 a b c e) (X 0 : MvPolynomial (Fin 2) ℚ))
            = X 0 := by
          simp only [mvpolyPolyDef_338, mvpolyPolyDef_592, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
        have h1 : aeval (mvpolyPolyDef_592 a b c e) (aeval (mvpolyPolyDef_338 a b c e) (X 1 : MvPolynomial (Fin 2) ℚ))
            = X 1 := by
          simp only [mvpolyPolyDef_338, mvpolyPolyDef_592, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_850]
    exact polynomial_rings_prop_lem_2014 (aeval (mvpolyPolyDef_338 a b c e)) (aeval (mvpolyPolyDef_592 a b c e))
      e1 e2 hF.2

private theorem mvpoly_poly_ne_zero_lem_76 (p : MvPolynomial (Fin 2) ℤ) : 0 ≤ PolynomialRingsNs2010 p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem coeff_abs_mem_of_mvpoly_poly_lem {p : MvPolynomial (Fin 2) ℤ} {S : Finset (Fin 2 →₀ ℕ)}
    (h : p.support ⊆ S) : PolynomialRingsNs2010 p = ∑ m ∈ S, |(p.coeff m : ℝ)| := by
  unfold PolynomialRingsNs2010
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff] at hm
  simp [hm]

private theorem mvpoly_poly_supp_le_lem_100 (p q : MvPolynomial (Fin 2) ℤ) : PolynomialRingsNs2010 (p + q) ≤ PolynomialRingsNs2010 p + PolynomialRingsNs2010 q := by
  rw [coeff_abs_mem_of_mvpoly_poly_lem (MvPolynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    coeff_abs_mem_of_mvpoly_poly_lem (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    coeff_abs_mem_of_mvpoly_poly_lem (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add, Int.cast_add]
  exact abs_add_le _ _

private theorem sum_le_of_mvpoly_poly_lem_14 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    PolynomialRingsNs2010 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, PolynomialRingsNs2010 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PolynomialRingsNs2010]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mvpoly_poly_supp_le_lem_100 _ _).trans (add_le_add le_rfl ih)

private theorem mvpoly_poly_supp_le_lem_132 (s : Fin 2 →₀ ℕ) (c : ℤ) : PolynomialRingsNs2010 (monomial s c) ≤ |(c : ℝ)| := by
  rw [coeff_abs_mem_of_mvpoly_poly_lem MvPolynomial.support_monomial_subset]
  simp

private theorem supp_coeff_le_of_mvpoly_poly_lem_64 (p q : MvPolynomial (Fin 2) ℤ) : PolynomialRingsNs2010 (p * q) ≤ PolynomialRingsNs2010 p * PolynomialRingsNs2010 q := by
  have hpq : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) :=
      by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hpq]
  calc PolynomialRingsNs2010 (∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j))
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, PolynomialRingsNs2010 (monomial (i + j) (p.coeff i * q.coeff j)) :=
        (sum_le_of_mvpoly_poly_lem_14 _ _).trans (Finset.sum_le_sum fun i _ => sum_le_of_mvpoly_poly_lem_14 _ _)
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, |(p.coeff i : ℝ)| * |(q.coeff j : ℝ)| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine (mvpoly_poly_supp_le_lem_132 _ _).trans (le_of_eq ?_)
        rw [Int.cast_mul, abs_mul]
    _ = PolynomialRingsNs2010 p * PolynomialRingsNs2010 q := by simp only [PolynomialRingsNs2010, Finset.sum_mul_sum]

private theorem mvpoly_poly_le_lem_92 : PolynomialRingsNs2010 (1 : MvPolynomial (Fin 2) ℤ) ≤ 1 := by
  have h : (1 : MvPolynomial (Fin 2) ℤ) = monomial 0 1 := by rw [← C_1, C_apply]
  rw [h]
  exact (mvpoly_poly_supp_le_lem_132 _ _).trans (by simp)

private theorem mvpoly_poly_abs_le_lem_38 (p : MvPolynomial (Fin 2) ℤ) (k : ℕ) : PolynomialRingsNs2010 (p ^ k) ≤ PolynomialRingsNs2010 p ^ k := by
  induction k with
  | zero => simpa using mvpoly_poly_le_lem_92
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (supp_coeff_le_of_mvpoly_poly_lem_64 _ _).trans (mul_le_mul_of_nonneg_right ih (mvpoly_poly_ne_zero_lem_76 _))

private theorem prod_le_of_mvpoly_poly_lem_26 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    PolynomialRingsNs2010 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, PolynomialRingsNs2010 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_le_lem_92
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (supp_coeff_le_of_mvpoly_poly_lem_64 _ _).trans (mul_le_mul_of_nonneg_left ih (mvpoly_poly_ne_zero_lem_76 _))

private theorem mvpoly_poly_abs_le_lem_16 (c : ℤ) (p : MvPolynomial (Fin 2) ℤ) : PolynomialRingsNs2010 (C c * p) ≤ |(c : ℝ)| * PolynomialRingsNs2010 p
    :=
  (supp_coeff_le_of_mvpoly_poly_lem_64 _ _).trans (mul_le_mul_of_nonneg_right (by rw [C_apply]; exact mvpoly_poly_supp_le_lem_132 _ _)
      (mvpoly_poly_ne_zero_lem_76 _))

private theorem mvpoly_poly_abs_le_lem_2 (a b : ℤ) :
    PolynomialRingsNs2010 (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) ℤ) ≤ |(a : ℝ)| + |(b : ℝ)| := by
  refine (mvpoly_poly_supp_le_lem_100 _ _).trans (add_le_add ?_ ?_) <;>
  · rw [C_mul_X_eq_monomial]
    exact mvpoly_poly_supp_le_lem_132 _ _

theorem abs_le_of_mvpoly_poly_lem_2 {d : ℕ} (a b c e : ℤ) {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    PolynomialRingsNs2010 (mvpolyPolyMatrixDef_76 a b c e F) ≤ ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) ^ d * PolynomialRingsNs2010 F := by
  set M : ℝ := ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) with hM
  have core_arithmetic_eq_lem_15176 : ∀ i, PolynomialRingsNs2010 (mvpolyPolyDef_864 a b c e i) ≤ M := by
    intro i
    fin_cases i
    · refine (mvpoly_poly_abs_le_lem_2 a b).trans ?_
      rw [hM]
      push_cast
      exact le_max_left _ _
    · refine (mvpoly_poly_abs_le_lem_2 c e).trans ?_
      rw [hM]
      push_cast
      exact le_max_right _ _
  have hsum : mvpolyPolyMatrixDef_76 a b c e F =
      ∑ m ∈ F.support, aeval (mvpolyPolyDef_864 a b c e) (monomial m (F.coeff m)) := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_268]
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine (sum_le_of_mvpoly_poly_lem_14 _ _).trans ?_
  rw [PolynomialRingsNs2010, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ m.support, m i = d := by
    have h := hF (MvPolynomial.mem_support_iff.mp hm)
    have h2 : Finsupp.degree m = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact h
    exact h2
  have mvpoly_poly_tot_deg_le_lem_206 : PolynomialRingsNs2010 (m.prod fun i k => mvpolyPolyDef_864 a b c e i ^ k) ≤ M ^ d := by
    rw [Finsupp.prod]
    refine (prod_le_of_mvpoly_poly_lem_26 _ _).trans ?_
    refine (Finset.prod_le_prod₀ (fun i _ => mvpoly_poly_ne_zero_lem_76 _)
      (fun i _ => (mvpoly_poly_abs_le_lem_38 _ _).trans (pow_le_pow_left₀ (mvpoly_poly_ne_zero_lem_76 _) (core_arithmetic_eq_lem_15176 i) _))).trans (le_of_eq
          ?_)
    rw [Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (mvpoly_poly_abs_le_lem_16 _ _).trans ?_
  rw [mul_comm (M ^ d)]
  exact mul_le_mul_of_nonneg_left mvpoly_poly_tot_deg_le_lem_206 (abs_nonneg _)

end ExplicitBounds.RothTheorem
