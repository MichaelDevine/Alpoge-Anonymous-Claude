import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs1478NormLe182
import Proofs.ConvexMeasure.ConvexMeasureNs202ContEq56
import Proofs.ConvexMeasure.ConvexMeasureNs1598LogSumLe
import Proofs.ConvexMeasure.ConvexMeasureNs1372NormEq374

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic

variable {N n : ℕ}

open ConvexMeasureNs1478 ConvexMeasureNs202 ConvexMeasureNs1598 ConvexMeasureNs1372

theorem complex_analytic_eq_lem_906 : IsCoreArithmeticEqPred1988 := by
  intro _ h_step_hyp_45564 h_eq_hyp_4872 _ formHeight h_step_hyp_58122 h_step_hyp_55074 matrix_linear_le_lem_2438 h_step_hyp_44224 h_step_hyp_47620 h_step_hyp_53590 N n C δ φ hδ hsup
  have hφ : IsMatrixLinearNeZeroPred2 φ := hsup.1
  obtain ⟨A₀, hA₀⟩ := h_step_hyp_55074 N n C δ φ hsup
  have hA₁ : 0 ≤ max A₀ 0 := le_max_right _ _
  refine ⟨(2 * n + 1) * max A₀ 0, ?_⟩
  intro T ε hε η hη
  obtain ⟨MatrixLinearNs1736, h_eq_hyp_5220⟩ := h_step_hyp_58122 N n C.toCone T
  obtain ⟨coreArithmeticDef_830, h_step_hyp_8726⟩ := hA₀ MatrixLinearNs1736
  obtain ⟨ρ, hρ, h_le_hyp_8124, hT₄⟩ := matrix_linear_le_lem_2438 N n C.toCone (max MatrixLinearNs1736 (3 * |coreArithmeticDef_830| + 2 * coreArithmeticDef_830 ^ 2 * (volume (ball (0 : ℂ) 1)).toReal))
  obtain ⟨h_le_hyp_3978, h_mem_hyp_544⟩ := h_step_hyp_53590 N (max (max MatrixLinearNs1736 (3 * |coreArithmeticDef_830| + 2 * coreArithmeticDef_830 ^ 2 * (volume (ball (0 : ℂ) 1)).toReal)) (N * MatrixLinearNs1736))
  set zmodDef_386 := 3 * |coreArithmeticDef_830| + 2 * coreArithmeticDef_830 ^ 2 * (volume (ball (0 : ℂ) 1)).toReal with h_val_lt_hyp_40
  set MatrixLinearTypeclass := max (max MatrixLinearNs1736 zmodDef_386) (N * MatrixLinearNs1736) with h_step_hyp_45116
  set sum_eq_lem_416 := max (max MatrixLinearTypeclass h_le_hyp_8124) h_le_hyp_3978 with h_step_hyp_20156
  have h_le_hyp_9112 : MatrixLinearNs1736 ≤ sum_eq_lem_416 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_le_hyp_9650 : zmodDef_386 ≤ sum_eq_lem_416 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_le_hyp_9294 : h_le_hyp_8124 ≤ sum_eq_lem_416 := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_le_hyp_10454 : h_le_hyp_3978 ≤ sum_eq_lem_416 := le_max_right _ _
  set η' := η / ((n + 1) * (2 + ε)) with h_step_hyp_34510
  have val_fld_128 : 0 < η' := by positivity
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := ((h_step_hyp_44224 N n C δ φ ρ sum_eq_lem_416 hφ hρ η' val_fld_128).and (h_step_hyp_47620 N n C.toCone ρ sum_eq_lem_416 hρ η' val_fld_128)).and
    (Ioo_mem_nhdsGT hρ)
  obtain ⟨s, ⟨hsC, h_le_hyp_566⟩, hs⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.exists
  have hs0 : 0 < s := hs.1
  refine ⟨s ^ 2 * η', by positivity, ?_⟩
  intro x X B L h_eq_hyp_9686 hadm hmax
  obtain ⟨h_eq_hyp_66, L', val_fld_4128, val_fld_1424, h_step_hyp_52550, abs_exists_lem_488⟩ := h_eq_hyp_5220 X B L h_eq_hyp_9686
  set X₁ : ℂ → Space2 N := fun z => exp (h_eq_hyp_66 z) • X z with hX₁
  have h_step_hyp_5936 : AnalyticOnNhd ℂ X (closedBall 0 1) := h_eq_hyp_9686.2.1.1
  have hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.matrix_linear_nonempty_lem_12 := fun z hz => (h_eq_hyp_9686.1 z hz).1.1
  have h_analytic_hyp_4 : AnalyticOnNhd ℂ X₁ (closedBall 0 1) := val_fld_1424.2.1.1
  have h_mem_hyp_242 : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.matrix_linear_nonempty_lem_12 := fun z hz => (val_fld_1424.1 z hz).1.1
  obtain ⟨h_step_hyp_59182, h_step_hyp_50142, h_step_hyp_24524⟩ := deriv_exists_of_analytic_lem formHeight h_eq_hyp_4872 C (δ := δ) hφ h_step_hyp_5936 (e := fun z => exp (h_eq_hyp_66 z))
    (fun z hz => (val_fld_4128 z hz).cexp) (fun z _ => Complex.exp_ne_zero _) hXC
  obtain ⟨c₀, hc₀⟩ := hadm.2.1
  have h_step_hyp_54964 : C.MatrixLinearNs106 x X₁ := h_step_hyp_59182 x ⟨c₀, hc₀⟩
  have h_le_hyp_5336 : C.wittSubspaceDef_534 δ φ ε X ≤ C.wittSubspaceDef_534 δ φ ε X₁ := by
    simp only [MatrixLinearClassesNs.wittSubspaceDef_534]
    have h3 : matrixNormDef (X₁ 0) (deriv X₁ 0) = matrixNormDef (X 0) (deriv X 0) := h_step_hyp_24524
    have h2 : C.derivLogNormDef δ φ X₁ = C.derivLogNormDef δ φ X := h_step_hyp_50142
    rw [h3, h2]
    nlinarith [abs_exists_lem_488, hε]
  have h_le_hyp_6090 : ∀ Y, C.MatrixLinearNs106 x Y → C.wittSubspaceDef_534 δ φ ε Y ≤ C.wittSubspaceDef_534 δ φ ε X₁ + s ^ 2 * η' :=
    fun Y hY => (hmax Y hY).trans (by linarith)
  obtain ⟨b, h_le_hyp_3448, hbF, h_le_hyp_6578, h_eq_hyp_5670⟩ := h_step_hyp_8726 X₁ B L' val_fld_1424 h_step_hyp_52550
  have hba : AnalyticOnNhd ℂ b (closedBall 0 1) := h_le_hyp_3448.1
  have h_step_hyp_49658 : ∀ y : Space2 N, y ≠ 0 → ∀ V, 0 ≤ matrixNormDef y V := fun y hy V => ((h_eq_hyp_4872 N 0).2 y hy).2 V |>.2.1
  have h_mem_hyp_3168 : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ≠ 0 := fun z hz => (h_mem_hyp_242 z hz).1
  have h_le_hyp_2976 : A₀ ≤ max A₀ 0 := le_max_left _ _
  have h_step_hyp_14024 : ∀ j, IsAnalyticDerivNormLePred sum_eq_lem_416 (fun z => z • b z j) ∧ deriv (fun z => z • b z j) 0 = b 0 j := fun j =>
    ⟨convex_measure_exists_lem_132 (deriv_abs_eq_lem_4 h_le_hyp_3448 j).1 h_le_hyp_9650, (deriv_abs_eq_lem_4 h_le_hyp_3448 j).2⟩
  have h_mem_hyp_3372 : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, C.ConvexMeasureConeNs6 (X₁ z) (z • b z j) := by
    intro j z hz i
    have := (hbF z hz).2.1 j.succ i
    simp only [Fin.cons_succ] at this
    rw [dotProduct_smul, this, smul_zero]
  have h_step_hyp_39920 : C.IsMatrixLinearEqPred736 sum_eq_lem_416 X₁ B L' := convex_measure_prop_lem_82 val_fld_1424 h_le_hyp_9112
  have h_exists_hyp_202 : ∀ j, ∃ Y, C.ComplexAnalyticStruct8 ρ h_le_hyp_8124 X₁ (fun z => z • b z j) Y := fun j =>
    hT₄ X₁ B L' _ (convex_measure_prop_lem_82 val_fld_1424 (le_max_left _ _)) (convex_measure_exists_lem_132 (deriv_abs_eq_lem_4 h_le_hyp_3448 j).1 (le_max_right _ _))
      (by simp) (h_mem_hyp_3372 j)
  choose Y hY using h_exists_hyp_202
  have h_step_hyp_6890 : ∀ j, C.ComplexAnalyticStruct8 ρ sum_eq_lem_416 X₁ (fun z => z • b z j) (Y j) := fun j => convex_measure_prop_lem_422 (hY j) h_le_hyp_9294
  have h_mem_hyp_1666 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ MatrixLinearTypeclass * ‖X₁ z‖ := fun z hz =>
    (norm_le_lem_248 val_fld_1424 z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have h_exists_hyp_228 : ∀ j, ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ h_le_hyp_3978 ∧
      derivIntegralDef_2 X₁ (fun z => z • b z j) a ≤
        (∫ z in ball (0 : ℂ) 1, derivDef_60 (fun t => matrixNormDef (X₁ t) (t • b t j)) z 1) + 2 * max A₀ 0 * derivIntegralDef X₁ := by
    intro j
    refine h_mem_hyp_544 X₁ (fun z => z • b z j) (max A₀ 0) (convex_measure_exists_lem_132 val_fld_1424.2.1 ((le_max_left _ _).trans (le_max_left _ _)))
      (convex_measure_exists_lem_132 (deriv_abs_eq_lem_4 h_le_hyp_3448 j).1 ((le_max_right _ _).trans (le_max_left _ _))) h_mem_hyp_1666 ?_
    intro z hz
    refine ⟨h_step_hyp_52550 z hz, ?_⟩
    have matrix_linear_eq_lem_13028 : ‖z‖ = 1 := by simpa using hz
    have deriv_card_coeff_prop_lem := sphere_subset_closedBall hz
    rw [polynomial_rings_eq_lem_1604, matrix_linear_eq_lem_13028, one_pow, one_mul]
    refine le_trans ?_ ((h_le_hyp_6578 z hz).2.1.trans h_le_hyp_2976)
    exact Finset.single_le_sum (f := fun j => matrixNormDef (X₁ z) (b z j)) (fun i _ => h_step_hyp_49658 _ (h_mem_hyp_3168 z deriv_card_coeff_prop_lem) _)
      (Finset.mem_univ j)
  choose a ha₁ ha₂ ha₃ using h_exists_hyp_228
  have core_arithmetic_exists_lem_630 : ∀ j, matrixNormDef (X₁ 0) (b 0 j) ≤ Real.circleAverage (fun z => C.sum_eq_lem_32 δ φ (X₁ z) (z • b z j)) 0 1 +
      2 * η' + ε * (derivIntegralDef_2 X₁ (fun z => z • b z j) (a j) + η') := by
    intro j
    obtain ⟨h_mem_hyp_3966, h_step_hyp_61688⟩ := hsC X₁ B L' _ (Y j) h_step_hyp_39920 (h_step_hyp_14024 j).1 (h_step_hyp_6890 j)
    obtain ⟨heI, h_step_hyp_44916⟩ := h_le_hyp_566 X₁ B L' _ (Y j) (a j) h_step_hyp_39920 (h_step_hyp_14024 j).1 (h_step_hyp_6890 j) (ha₁ j) ((ha₂ j).trans h_le_hyp_10454)
    have key := convex_measure_le_of_integrable_abs_lem (y := X₁ 0) (W := deriv X₁ 0) (U := b 0 j) (G := C.wittSubspaceDef_534 δ φ ε X₁)
      (θ := s ^ 2 * η') hε.le h_mem_hyp_3966 heI ?_ h_step_hyp_61688 h_step_hyp_44916
    · simp only [MatrixLinearClassesNs.wittSubspaceDef_534] at key
      have det_eq_lem_132 : 0 < s ^ 2 := by positivity
      have : s ^ 2 * (matrixNormDef (X₁ 0) (b 0 j) - (Real.circleAverage (fun z => C.sum_eq_lem_32 δ φ (X₁ z) (z • b z j)) 0 1 +
          2 * η' + ε * (derivIntegralDef_2 X₁ (fun z => z • b z j) (a j) + η'))) ≤ 0 := by nlinarith
      nlinarith
    intro t ht
    have h_norm_lt_hyp_54 : t ∈ ball (0 : ℂ) ρ := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
      rw [mem_ball_zero_iff, ht]; exact hs.2
    obtain ⟨h_step_hyp_52078, h_le_hyp_4622, h_mem_hyp_2608, h_tot_deg_le_hyp_96⟩ := analytic_deriv_mem_lem (h_step_hyp_6890 j) h_norm_lt_hyp_54
    obtain ⟨matrix_linear_eq_lem_13028, hz2, hz3⟩ := deriv_exists_of_analytic_lem formHeight h_eq_hyp_4872 C (δ := δ) hφ h_step_hyp_52078 (e := fun z => exp (-t * a j z))
      (fun z hz => ((analyticAt_const.mul (ha₁ j z hz))).cexp) (fun z _ => Complex.exp_ne_zero _) h_le_hyp_4622
    have h_eq_hyp_338 := matrix_linear_eq_lem_13028 x ⟨exp (h_eq_hyp_66 0) * c₀, by rw [h_mem_hyp_2608]; simp only [X₁, hc₀, smul_smul]⟩
    have hg := h_le_hyp_6090 _ h_eq_hyp_338
    simp only [MatrixLinearClassesNs.wittSubspaceDef_534] at hg
    have e2 : C.derivLogNormDef δ φ (fun z => exp (-t * a j z) • Y j t z) = C.derivLogNormDef δ φ (Y j t) := hz2
    have matrix_linear_eq_lem_9940 : matrixNormDef ((fun z => exp (-t * a j z) • Y j t z) 0) (deriv (fun z => exp (-t * a j z) • Y j t z) 0) =
        matrixNormDef (X₁ 0) (deriv X₁ 0 + t • b 0 j) := by
      rw [show (fun z => exp (-t * a j z) • Y j t z) 0 = exp (-t * a j 0) • Y j t 0 from rfl, hz3, h_mem_hyp_2608, h_tot_deg_le_hyp_96,
        (h_step_hyp_14024 j).2]
    rw [e2, matrix_linear_eq_lem_9940] at hg
    simpa [MatrixLinearClassesNs.wittSubspaceDef_534] using hg
  have h_sum_hyp_110 := sum_le_of_analytic_lem formHeight C (δ := δ) hφ h_analytic_hyp_4 hba h_mem_hyp_242 (fun z hz => (h_le_hyp_6578 z hz).1)
  have val_fld_2826 := convex_measure_le_lem_4350 X₁
  have h_finrank_le_hyp_168 : ∑ j, derivIntegralDef_2 X₁ (fun z => z • b z j) (a j) ≤ (2 * n + 1) * max A₀ 0 * (1 + derivIntegralDef X₁) := by
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ha₃ j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_2976 (by linarith : (0:ℝ) ≤ 1 + derivIntegralDef X₁), mul_nonneg hA₁ val_fld_2826]
  have hS := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => core_arithmetic_exists_lem_630 j)
  have hsplit : ∑ j, (Real.circleAverage (fun z => C.sum_eq_lem_32 δ φ (X₁ z) (z • b z j)) 0 1 + 2 * η' +
      ε * (derivIntegralDef_2 X₁ (fun z => z • b z j) (a j) + η')) =
      ∑ j, Real.circleAverage (fun z => C.sum_eq_lem_32 δ φ (X₁ z) (z • b z j)) 0 1 +
        ε * ∑ j, derivIntegralDef_2 X₁ (fun z => z • b z j) (a j) + n * ((2 + ε) * η') := by
    rw [Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    ring
  rw [hsplit] at hS
  have h_eq_hyp_952 := mul_le_mul_of_nonneg_left h_finrank_le_hyp_168 hε.le
  have h_step_hyp_336 : (2 * n + 1) * max A₀ 0 * (1 + derivIntegralDef X₁) ≤ (2 * n + 1) * max A₀ 0 * (1 + derivIntegralDef X) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_eq_hyp_4200 := mul_le_mul_of_nonneg_left h_step_hyp_336 hε.le
  have h_le_hyp_8626 : (n : ℝ) * ((2 + ε) * η') ≤ η := by
    have : (n : ℝ) * ((2 + ε) * η') = n / (n + 1) * η := by
      rw [h_step_hyp_34510]; field_simp
    rw [this]
    have : (n : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have h_step_hyp_49946 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hg0 : 0 < matrixMatrixDef_4 (Fin.cons (X₁ 0) (b 0) : Fin (n + 1) → Space2 N) :=
    ((h_eq_hyp_4872 N (n + 1)).1 _).2.1.2 (hbF 0 h_step_hyp_49946).2.2
  have h_mem_hyp_2498 := log_sum_le_lem_104 h_eq_hyp_4872 (h_mem_hyp_3168 0 h_step_hyp_49946) hg0
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := log_prop_of_analytic_exp_lem formHeight C hφ h_analytic_hyp_4 hba hbF (fun z hz => ⟨h_step_hyp_52550 z hz, (h_le_hyp_6578 z hz).2.2⟩)
  have hcmp := convex_measure_le_of_analytic_lem formHeight h_eq_hyp_4872 h_step_hyp_45564 C hδ hφ h_analytic_hyp_4 h_mem_hyp_242
  have h_step_hyp_52698 : φ (X₁ 0) = φ x := by
    have hc : c₀ ≠ 0 := by
      rintro rfl
      exact (hXC 0 h_step_hyp_49946).1 (by rw [hc₀, zero_smul])
    rw [show X₁ 0 = (exp (h_eq_hyp_66 0) * c₀) • x by simp only [X₁, hc₀, smul_smul]]
    exact hφ.2 _ _ (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have h2 : C.derivLogNormDef δ φ X₁ = C.derivLogNormDef δ φ X := h_step_hyp_50142
  rw [h_step_hyp_52698] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have hfin : (n : ℝ) - ∑ j, matrixNormDef (X₁ 0) (b 0 j) ≤ φ x + C.derivLogNormDef δ φ X := by
    linarith [h_mem_hyp_2498, polynomial_rings_le_of_mvpoly_poly_lem_152, hcmp, h2]
  linarith [hS, h_sum_hyp_110, h_eq_hyp_952, h_eq_hyp_4200, h_le_hyp_8626, hfin]

end Arithmetic2.Hyperbolic
