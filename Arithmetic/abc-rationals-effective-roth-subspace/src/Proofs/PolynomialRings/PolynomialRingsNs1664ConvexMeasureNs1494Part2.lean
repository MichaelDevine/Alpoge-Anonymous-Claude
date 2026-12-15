import Proofs.PolynomialRings.PolynomialRingsNs1664ArtinGaloisEqPart2

noncomputable section
namespace ExplicitBounds.CurveHeights.PolynomialRingsNs1664
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

private def ConvexMeasureNs1494 (n : ℕ) (P : (ArtinGaloisNs1316 F)[X]) : Prop :=
  P.natDegree ≤ n ∧ ∀ i ≤ n, (P.coeff i).IsHomogeneous (n - i)

private theorem mvpoly_poly_eq_zero_lem_176 (n : ℕ) : ConvexMeasureNs1494 n (0 : (ArtinGaloisNs1316 F)[X]) :=
  ⟨by simp, fun i _ => by rw [coeff_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _⟩

private theorem polynomial_rings_eq_lem_3104 {n : ℕ} {P Q : (ArtinGaloisNs1316 F)[X]} (hP : ConvexMeasureNs1494 n P) (hQ : ConvexMeasureNs1494 n Q) : ConvexMeasureNs1494 n (P + Q) :=
  ⟨natDegree_add_le_of_degree_le hP.1 hQ.1, fun i hi => by
    rw [coeff_add]; exact (hP.2 i hi).add (hQ.2 i hi)⟩

private theorem coeff_nat_deg_eq_lem_18 {n : ℕ} {P : (ArtinGaloisNs1316 F)[X]} (c : ArtinGaloisNs1316 F) (hc : c.IsHomogeneous 0) (hP : ConvexMeasureNs1494 n P) :
    ConvexMeasureNs1494 n (Polynomial.C c * P) :=
  ⟨(natDegree_C_mul_le _ _).trans hP.1, fun i hi => by
    rw [coeff_C_mul]
    have h := hc.mul (hP.2 i hi)
    rwa [zero_add] at h⟩

private theorem linear_recurrence_prop_lem_98 {m n : ℕ} {P Q : (ArtinGaloisNs1316 F)[X]} (hP : ConvexMeasureNs1494 m P) (hQ : ConvexMeasureNs1494 n Q) :
    ConvexMeasureNs1494 (m + n) (P * Q) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hP.1 hQ.1), fun i _ => ?_⟩
  rw [coeff_mul]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : x.1 ≤ m
  · by_cases h2 : x.2 ≤ n
    · have h := (hP.2 _ h1).mul (hQ.2 _ h2)
      rwa [show m - x.1 + (n - x.2) = m + n - i by omega] at h
    · rw [coeff_eq_zero_of_natDegree_lt (hQ.1.trans_lt (not_le.mp h2)), mul_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_eq_zero_of_natDegree_lt (hP.1.trans_lt (not_le.mp h1)), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem core_arithmetic_prop_lem_2660 : ConvexMeasureNs1494 0 (1 : (ArtinGaloisNs1316 F)[X]) :=
  ⟨by simp, fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [coeff_one_zero]
    exact MvPolynomial.isHomogeneous_one _ _⟩

private theorem abs_eq_lem_1294 {n : ℕ} {P : (ArtinGaloisNs1316 F)[X]} (hP : ConvexMeasureNs1494 n P) (k : ℕ) : ConvexMeasureNs1494 (k * n) (P ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact core_arithmetic_prop_lem_2660
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact linear_recurrence_prop_lem_98 ih hP

private theorem mvpoly_poly_coeff_eq_lem_26 : ConvexMeasureNs1494 1 (Polynomial.X : (ArtinGaloisNs1316 F)[X]) := by
  refine ⟨natDegree_X_le, fun i hi => ?_⟩
  interval_cases i
  · rw [coeff_X_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_X_one]; exact MvPolynomial.isHomogeneous_one _ _

private theorem poly_prop_lem_8 (A c : ArtinGaloisNs1316 F) (hA : A.IsHomogeneous 1) (hc : c.IsHomogeneous 0) :
    ConvexMeasureNs1494 1 (Polynomial.C A + Polynomial.C c * Polynomial.X) := by
  refine ⟨by rw [add_comm]; exact natDegree_linear_le, fun i hi => ?_⟩
  interval_cases i
  · simpa using hA
  · simpa using hc

private theorem mvpoly_poly_eq_lem_32 (u : F) : ConvexMeasureNs1494 1
    (Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X) :=
  poly_prop_lem_8 _ _ (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_C _ _)

private theorem mvpoly_poly_eq_lem_2214 (v : F) : ConvexMeasureNs1494 1 (Polynomial.C (MvPolynomial.X 1) + Polynomial.C
    (MvPolynomial.C v) * Polynomial.X) :=
  poly_prop_lem_8 _ _ (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_C _ _)

private theorem mvpoly_poly_eq_lem_2574 (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    artin_galois_eq_lem_7100 u v (MvPolynomial.monomial s c) = Polynomial.C (MvPolynomial.C c) *
      (((Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X) ^ s
          0 * Polynomial.X ^ s 1) *
        (Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X) ^ s
            2) := by
  rw [artin_galois_eq_lem_7100, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
  simp only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem mvpoly_poly_prop_lem_120 (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    ConvexMeasureNs1494 (s 0 + s 1 + s 2) (artin_galois_eq_lem_7100 u v (MvPolynomial.monomial s c)) := by
  rw [mvpoly_poly_eq_lem_2574]
  refine coeff_nat_deg_eq_lem_18 _ (MvPolynomial.isHomogeneous_C _ _) ?_
  have h := linear_recurrence_prop_lem_98 (linear_recurrence_prop_lem_98 (abs_eq_lem_1294 (mvpoly_poly_eq_lem_32 u) (s 0)) (abs_eq_lem_1294 mvpoly_poly_coeff_eq_lem_26 (s 1)))
    (abs_eq_lem_1294 (mvpoly_poly_eq_lem_2214 v) (s 2))
  simpa only [mul_one] using h

private theorem mvpoly_poly_coeff_eq_lem_68 (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    (artin_galois_eq_lem_7100 u v (MvPolynomial.monomial s c)).coeff (s 0 + s 1 + s 2) =
      MvPolynomial.C (MvPolynomial.eval ![u, 1, v] (MvPolynomial.monomial s c)) := by
  have h0 := (abs_eq_lem_1294 (mvpoly_poly_eq_lem_32 u) (s 0)).1
  have h1 := (abs_eq_lem_1294 (mvpoly_poly_coeff_eq_lem_26 (F := F)) (s 1)).1
  have h2 := (abs_eq_lem_1294 (mvpoly_poly_eq_lem_2214 v) (s 2)).1
  have p0 := coeff_pow_of_natDegree_le (m := s 0) (mvpoly_poly_eq_lem_32 u).1
  have p2 := coeff_pow_of_natDegree_le (m := s 2) (mvpoly_poly_eq_lem_2214 v).1
  rw [mul_one] at h0 h1 h2 p0 p2
  rw [mvpoly_poly_eq_lem_2574, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le
      (natDegree_mul_le.trans (add_le_add h0 h1)) h2,
    coeff_mul_add_eq_of_natDegree_le h0 h1, p0, p2, coeff_X_pow_self, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, one_ne_zero, ite_false, zero_add,
      mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow,
    map_mul, map_pow]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_720 {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) : PolynomialRingsNs232 1 N (IsSumEqZeroPred6 G u v) := by
  classical
  have hsum : artin_galois_eq_lem_7100 u v G = ∑ s ∈ G.support, artin_galois_eq_lem_7100 u v (MvPolynomial.monomial s (G.coeff s)) := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  have IsPolyCoeffNatDegLePred6 : ∀ s ∈ G.support, s 0 + s 1 + s 2 = N := fun s hs => by
    have h := hH (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
  have hW : ConvexMeasureNs1494 N (artin_galois_eq_lem_7100 u v G) := by
    rw [hsum]
    refine Finset.sum_induction _ (ConvexMeasureNs1494 N) (fun _ _ => polynomial_rings_eq_lem_3104) (mvpoly_poly_eq_zero_lem_176 N) fun s hs => ?_
    rw [← IsPolyCoeffNatDegLePred6 s hs]
    exact mvpoly_poly_prop_lem_120 u v s _
  have hlead : (artin_galois_eq_lem_7100 u v G).coeff N = MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G) := by
    rw [hsum, finsetSum_coeff]
    conv_rhs => rw [G.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← IsPolyCoeffNatDegLePred6 s hs, mvpoly_poly_coeff_eq_lem_68]
  have hM : ConvexMeasureNs1494 N (IsSumEqZeroPred6 G u v) := coeff_nat_deg_eq_lem_18 _ (MvPolynomial.isHomogeneous_C _ _) hW
  have matrix_linear_le_lem_796 : (IsSumEqZeroPred6 G u v).coeff N = 1 := by
    rw [IsSumEqZeroPred6, coeff_C_mul, hlead, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have log_height_abs_le_lem : (IsSumEqZeroPred6 G u v).natDegree = N :=
    natDegree_eq_of_le_of_coeff_ne_zero hM.1 (by rw [matrix_linear_le_lem_796]; exact one_ne_zero)
  refine ⟨?_, log_height_abs_le_lem, fun i hi => ?_⟩
  · show (IsSumEqZeroPred6 G u v).leadingCoeff = 1
    rw [leadingCoeff, log_height_abs_le_lem, matrix_linear_le_lem_796]
  · rw [one_mul]
    exact hM.2 i hi

end ExplicitBounds.CurveHeights.PolynomialRingsNs1664
