module
public import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisLe
public import Proofs.MatrixLinear.AnalyticZeroFreeMatrixLinearIff
public import Proofs.MatrixLinear.MatrixLinearOneNsOneSurjMatrixCardPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDetNeZeroPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666

namespace MatrixLinearNs1884

open ConvexMeasureNs2026
open scoped Matrix

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem coeff_sum_eq_of_nat_deg_lem (l l' f : K[X]) {d e j : ℕ} (hf : f.natDegree ≤ d) (hj : j < e) :
    ∑ m : Fin (e + d), C ((f * X ^ j).coeff (m : ℕ)) * (l ^ (m : ℕ) * l' ^ (e + d - 1 - m)) =
      (∑ i : Fin (d + 1), C (f.coeff i) * (l ^ (i : ℕ) * l' ^ (d + 1 - 1 - i))) *
        (l ^ j * l' ^ (e - 1 - j)) := by
  have e1 : ∑ m : Fin (e + d), C ((f * X ^ j).coeff (m : ℕ)) * (l ^ (m : ℕ) * l' ^ (e + d - 1 - m)) =
      ∑ m ∈ Finset.range (e + d), C ((f * X ^ j).coeff m) * (l ^ m * l' ^ (e + d - 1 - m)) :=
    Fin.sum_univ_eq_sum_range (fun m => C ((f * X ^ j).coeff m) * (l ^ m * l' ^ (e + d - 1 - m))) (e + d)
  have e2 : ∑ i : Fin (d + 1), C (f.coeff i) * (l ^ (i : ℕ) * l' ^ (d + 1 - 1 - i)) =
      ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * (l ^ i * l' ^ (d + 1 - 1 - i)) :=
    Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * (l ^ i * l' ^ (d + 1 - 1 - i))) (d + 1)
  rw [e1, e2, Finset.sum_mul, ← Finset.sum_range_add_sum_Ico _ (show j ≤ e + d by omega),
    Finset.sum_eq_zero (s := Finset.range j), zero_add, Finset.sum_Ico_eq_sum_range]
  · beta_reduce
    refine (Finset.sum_subset (Finset.range_mono (show d + 1 ≤ e + d - j by omega)) ?_).symm.trans
      (Finset.sum_congr rfl fun i hi => ?_)
    · intro i _ hi
      rw [Finset.mem_range, not_lt] at hi
      rw [coeff_mul_X_pow', if_pos (by omega), show j + i - j = i by omega,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), C_0, zero_mul]
    · rw [Finset.mem_range] at hi
      rw [coeff_mul_X_pow', if_pos (by omega), show j + i - j = i by omega,
        show e + d - 1 - (j + i) = (d + 1 - 1 - i) + (e - 1 - j) by omega]
      ring
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [coeff_mul_X_pow', if_neg (by omega), C_0, zero_mul]

theorem core_arithmetic_eq_of_matrix_nat_deg_lem_2 (g : Matrix (Fin 2) (Fin 2) K) {q : K[X]} {d : ℕ} (hq : q.natDegree ≤ d) (e : ℕ) :
    matrixDef_736 g (e + d) * matrixCoeffDef_6 q e (e + d) =
      matrixCoeffDef_6 (∑ i : Fin (d + 1), C (q.coeff i) * (matrixMatrixDef_274 g 0 ^ (i : ℕ) * matrixMatrixDef_274 g 1 ^ (d + 1 - 1 - i)))
        e (e + d) * matrixDef_736 g e := by
  have hcols : matrixDef_736 g e =
      MatrixLinearNs254.det_ne_zero_of_lin_indep_lem (fun j : Fin e => matrixMatrixDef_274 g 0 ^ (j : ℕ) * matrixMatrixDef_274 g 1 ^ (e - 1 - j)) e := by
    have h1 := MatrixLinearNs254.matrix_linear_eq_lem_4592 g e e
    rwa [MatrixLinearNs254.coeff_eq_lem_106, MatrixLinearNs254.matrix_coeff_nat_deg_lt_lem, Matrix.one_mul] at h1
  rw [hcols, MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_24 _ (fun j => MatrixLinearNs254.nat_deg_lt_of_matrix_lem g j)]
  ext r j
  have hcol : (matrixDef_736 g (e + d) * matrixCoeffDef_6 q e (e + d)) r j =
      (matrixDef_736 g (e + d) *ᵥ MatrixLinearOneNs.coeff_eq_lem_6 (e + d) (q * X ^ (j : ℕ))) r := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, matrixCoeffDef_6, MatrixLinearOneNs.coeff_eq_lem_6]
  rw [hcol, MatrixLinearOneNs.sum_eq_of_matrix_lem_114]
  simp only [MatrixLinearOneNs.coeff_eq_lem_6, MatrixLinearNs254.det_ne_zero_of_lin_indep_lem]
  rw [coeff_sum_eq_of_nat_deg_lem _ _ _ hq j.2]

theorem matrix_linear_eq_of_mono_coeff_lem {U : ℕ → M.Sub Unit} (hU : Monotone U) {q : K[X]} (hq : q.coeff 0 ≠ 0)
    (e d : ℕ) :
    (MatrixLinearNs1020.complex_analytic_mem_lem U (e + d)).tensorLiouvilleDef_10 (matrixCoeffDef_6 q e (e + d)) = MatrixLinearNs1020.complex_analytic_mem_lem U e := by
  apply le_antisymm
  · rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro x hx
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem] at hx
    have hx' := AnalyticZeroFree.matrix_linear_iff_lem_478.1 hx
    refine AnalyticZeroFree.matrix_linear_iff_lem_478.2 ?_
    have key : ∀ n : ℕ, ∀ m : Fin e, (m : ℕ) = n → (fun _ : Unit => x m) ∈ (U m).1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro m hm
        have hlt : (m : ℕ) < e + d := by omega
        have hout := hx' ⟨m, hlt⟩
        have hsum : (fun _ : Unit => arithmeticAction M.W (matrixCoeffDef_6 q e (e + d)) x ⟨m, hlt⟩) =
            ∑ i : Fin e, (q * X ^ (i : ℕ)).coeff m • (fun _ : Unit => x i) := by
          funext u
          rw [Finset.sum_apply]
          rfl
        rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hout
        have h_prod_mem_hyp_4 : ∑ i ∈ Finset.univ.erase m, (q * X ^ (i : ℕ)).coeff m • (fun _ : Unit => x i) ∈
            (U m).1 := by
          refine Submodule.sum_mem _ fun i hi => ?_
          by_cases hi' : (i : ℕ) < m
          · exact Submodule.smul_mem _ _
              (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (hU (le_of_lt hi')) (ih i (by omega) i rfl))
          · have coeff_ne_zero_of_val_lem : (i : ℕ) ≠ m := fun h' => (Finset.ne_of_mem_erase hi) (Fin.ext h')
            rw [coeff_mul_X_pow', if_neg (by omega), zero_smul]
            exact Submodule.zero_mem _
        have hm0 : (q * X ^ (m : ℕ)).coeff m = q.coeff 0 := by
          rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self]
        have hdiff := Submodule.sub_mem _ hout h_prod_mem_hyp_4
        rw [add_sub_cancel_right, hm0] at hdiff
        exact (Submodule.smul_mem_iff _ hq).1 hdiff
    exact fun m => key m m rfl
  · rw [← CoreArithmeticNs170.Sub.matrix_iff_lem_18]
    refine MatrixLinearNs1020.matrix_linear_le_of_matrix_mono_lem hU fun i j hij => ?_
    show (q * X ^ (j : ℕ)).coeff i = 0
    rw [coeff_mul_X_pow', if_neg (by omega)]

theorem matrix_linear_eq_of_matrix_det_lem_12 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) {f : K[X]} {d : ℕ} (hf : f.natDegree ≤ d)
    (h0 : ∑ i ∈ Finset.range (d + 1), f.coeff i * (matrixMatrixDef_62 g).1 ^ i * (matrixMatrixDef_62 g).2 ^ (d - i) ≠ 0) (e : ℕ) :
    (MatrixLinearNs1020.coreArithmeticDef_22 g U (e + d)).tensorLiouvilleDef_10 (matrixCoeffDef_6 f e (e + d)) = MatrixLinearNs1020.coreArithmeticDef_22 g U e := by
  classical
  obtain ⟨y, hy⟩ := MatrixLinearOneNs.matrix_deg_exists_of_det_lem hg (MatrixLinearOneNs.coeff_eq_lem_6 (d + 1) f)
  obtain ⟨q, h_nat_deg_hyp_38, rfl⟩ := MatrixLinearOneNs.deg_sum_lt_lem_4 y
  have h_step_hyp_9328 : q.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN =>
    (Polynomial.degree_lt_iff_coeff_zero q (d + 1)).1 h_nat_deg_hyp_38 N (by omega)
  have hfd : f.degree < ((d + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_le_of_natDegree_le hf).trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_self d))
  have polynomial_rings_eq_lem_1442 : q.coeff 0 ≠ 0 := by
    intro polynomial_rings_eq_lem_1442
    apply h0
    have hL : (matrixDef_770 (matrixMatrixDef_62 g) (d + 1) *ᵥ MatrixLinearOneNs.coeff_eq_lem_6 (d + 1) f) () =
        ∑ i ∈ Finset.range (d + 1), f.coeff i * (matrixMatrixDef_62 g).1 ^ i * (matrixMatrixDef_62 g).2 ^ (d - i) := by
      rw [Finset.sum_range]
      simp only [Matrix.mulVec, dotProduct, matrixDef_770, MatrixLinearOneNs.coeff_eq_lem_6, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hp : (g 0 0 * (matrixMatrixDef_62 g).1 + g 0 1 * (matrixMatrixDef_62 g).2, g 1 0 * (matrixMatrixDef_62 g).1 + g 1 1 * (matrixMatrixDef_62 g).2) =
        ((0 : K), g.det) := by
      simp only [matrixMatrixDef_62, Matrix.det_fin_two, Prod.mk.injEq]
      constructor <;> ring
    rw [← hL, hy, Matrix.mulVec_mulVec, ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_176, hp]
    simp only [Matrix.mulVec, dotProduct, matrixDef_770, MatrixLinearOneNs.coeff_eq_lem_6]
    rw [Fin.sum_univ_succ]
    simp [polynomial_rings_eq_lem_1442]
  have artin_galois_exists_lem_314 : f = ∑ i : Fin (d + 1), C (q.coeff i) * (matrixMatrixDef_274 g 0 ^ (i : ℕ) * matrixMatrixDef_274 g 1 ^ (d + 1 - 1 - i)) := by
    have hy' := hy
    rw [MatrixLinearOneNs.sum_eq_of_matrix_lem_114] at hy'
    exact MatrixLinearOneNs.polynomial_rings_eq_of_deg_lem_2 hfd (MatrixLinearOneNs.deg_sum_lt_of_matrix_lem g _) hy'
  have hF : ∀ n, IsUnit (matrixDef_736 g n).det := fun n => (det_ne_zero_of_matrix_lem_50 hg n).isUnit
  have key : matrixDef_736 g (e + d) * matrixCoeffDef_6 q e (e + d) = matrixCoeffDef_6 f e (e + d) * matrixDef_736 g e := by
    rw [core_arithmetic_eq_of_matrix_nat_deg_lem_2 g h_step_hyp_9328 e, ← artin_galois_exists_lem_314]
  have artin_galois_eq_lem_4406 : (matrixDef_736 g (e + d))⁻¹ * matrixCoeffDef_6 f e (e + d) = matrixCoeffDef_6 q e (e + d) * (matrixDef_736 g e)⁻¹ := by
    calc (matrixDef_736 g (e + d))⁻¹ * matrixCoeffDef_6 f e (e + d)
        = (matrixDef_736 g (e + d))⁻¹ * (matrixCoeffDef_6 f e (e + d) * matrixDef_736 g e) * (matrixDef_736 g e)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hF e), Matrix.mul_one]
      _ = matrixCoeffDef_6 q e (e + d) * (matrixDef_736 g e)⁻¹ := by
          rw [← key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hF (e + d)), Matrix.one_mul]
  simp only [MatrixLinearNs1020.coreArithmeticDef_22]
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (Matrix.mul_nonsing_inv _ (hF (e + d))) (Matrix.nonsing_inv_mul _ (hF (e + d))),
    CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (Matrix.mul_nonsing_inv _ (hF e)) (Matrix.nonsing_inv_mul _ (hF e)),
    CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, artin_galois_eq_lem_4406, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, matrix_linear_eq_of_mono_coeff_lem hU polynomial_rings_eq_lem_1442]

end MatrixLinearNs1884

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)
variable {k : ℕ}

theorem matrix_linear_eq_of_nat_deg_lem_12 (E : h.ArtinGaloisNs1830 k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e d : ℕ)
    (F : (𝓞 L)[X]) (hF : F.natDegree ≤ d) (h0 : coeffSumDef_4 F d (ConvexMeasureNs2026.matrixMatrixDef_62 (E.g v)) ≠ 0) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (toF (ConvexMeasureNs2026.matrixCoeffDef_6 F e (e + d))) (artinGaloisDef_408 E z v a (e + d)) = artinGaloisDef_408 E z v a e := by
  have hU : Monotone fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ)) := by
    intro i j hij
    apply (z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have mvpoly_poly_coeff_eq_lem_106 : (toF (ConvexMeasureNs2026.matrixCoeffDef_6 F e (e + d)) : Matrix (Fin (e + d)) (Fin e) L) =
      ConvexMeasureNs2026.matrixCoeffDef_6 (F.map (algebraMap (𝓞 L) L)) e (e + d) := by
    rw [toF, ConvexMeasureNs2026.poly_matrix_coeff_eq_lem]
  have IsPolyCoeffNatDegLePred6 : (F.map (algebraMap (𝓞 L) L)).natDegree ≤ d := Polynomial.natDegree_map_le.trans hF
  have h_deriv_hyp_28 : ∑ i ∈ Finset.range (d + 1), (F.map (algebraMap (𝓞 L) L)).coeff i *
      (ConvexMeasureNs2026.matrixMatrixDef_62 (E.g v)).1 ^ i * (ConvexMeasureNs2026.matrixMatrixDef_62 (E.g v)).2 ^ (d - i) ≠ 0 := by
    convert h0 using 1
    unfold coeffSumDef_4
    simp only [Polynomial.coeff_map]
  rw [mvpoly_poly_coeff_eq_lem_106]
  exact MatrixLinearNs1884.matrix_linear_eq_of_matrix_det_lem_12 (E.det v) hU IsPolyCoeffNatDegLePred6 h_deriv_hyp_28 e

theorem matrix_linear_eq_lem_10354 (E : h.ArtinGaloisNs1830 k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (toF (ConvexMeasureNs2026.matrixCoeffDef_6 (coeffAbsSumDef E v) e (e + 1))) (artinGaloisDef_408 E z v (a + 1) (e + 1)) = artinGaloisDef_408 E z v a e := by
  have mvpoly_poly_coeff_eq_lem_106 : (toF (ConvexMeasureNs2026.matrixCoeffDef_6 (coeffAbsSumDef E v) e (e + 1)) : Matrix (Fin (e + 1)) (Fin e) L) =
      ConvexMeasureNs2026.matrixCoeffDef_6 (ConvexMeasureNs2026.matrixMatrixDef_274 (E.g v) 0 ^ 1) e (e + 1) := by
    rw [toF, ConvexMeasureNs2026.poly_matrix_coeff_eq_lem, pow_one, coeffAbsSumDef, ConvexMeasureNs2026.MatrixLinearOneNs.polynomial_rings_eq_of_matrix_lem_134, E.cast v]
  rw [mvpoly_poly_coeff_eq_lem_106]
  have hs := AnalyticZeroFree.matrix_linear_eq_of_matrix_det_lem_112 (M := h.W.M) (E.det v) 1
    (fun j : ℕ => (z v).step ((((a + 1 : ℤ)) : ℝ) - (j : ℝ))) e (e + 1) rfl
  have h_eq_hyp_3798 : (fun j : ℕ => (z v).step ((((a + 1 : ℤ)) : ℝ) - ((j + 1 : ℕ) : ℝ))) =
      fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ)) := by
    funext j
    congr 1
    push_cast
    ring
  beta_reduce at hs
  rw [h_eq_hyp_3798] at hs
  exact hs

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048
