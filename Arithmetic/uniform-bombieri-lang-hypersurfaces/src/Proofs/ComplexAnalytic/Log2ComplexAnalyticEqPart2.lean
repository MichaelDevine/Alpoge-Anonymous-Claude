import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs1478NormLe182
import Proofs.ConvexMeasure.ConvexMeasureNs202ContEq56
import Proofs.ConvexMeasure.ConvexMeasureNs1598LogSumLe
import Proofs.ConvexMeasure.ConvexMeasureNs1318MvpolyPolyEq

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.Log2

open Arithmetic2.Hyperbolic.ConvexMeasureNs1478 (convex_measure_le_of_integrable_abs_lem polynomial_rings_eq_lem_1604)
open Arithmetic2.Hyperbolic.ConvexMeasureNs202 (convex_measure_exists_lem_132 convex_measure_prop_lem_82 convex_measure_prop_lem_422 norm_le_lem_248 convex_measure_le_lem_4350
  analytic_deriv_mem_lem)
open Arithmetic2.Hyperbolic.ConvexMeasureNs1598 (log_sum_le_lem_104)
open Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs1318 (convex_measure_prop_lem_1586 convex_measure_eq_lem_3384 analytic_eq_of_mvpoly_poly_lem_16 deriv_eq_of_diff_lem_70
  convex_measure_prop_lem_1084)

theorem complex_analytic_eq_lem_906 : IsCoreArithmeticEqPred1988 := by
  intro _ h_step_hyp_45564 h_eq_hyp_4872 h_step_hyp_47220 h_step_hyp_58122 h_step_hyp_47620 h_step_hyp_53590 h_step_hyp_16184 formHeight h_step_hyp_13192 h_step_hyp_55074 matrix_linear_le_lem_2438 h_step_hyp_44224 N n C δ φ hδ hsup
  have hφ : IsMatrixLinearNeZeroPred2 φ := hsup.1
  obtain ⟨A₀, hA₀⟩ := h_step_hyp_55074 N n C δ φ hsup
  have hA₁ : 0 ≤ max A₀ 0 := le_max_right _ _
  have h_le_hyp_2976 : A₀ ≤ max A₀ 0 := le_max_left _ _
  refine ⟨(2 * n + 1) * max A₀ 0, ?_⟩
  intro T ε hε η hη
  obtain ⟨MatrixLinearNs1736, h_eq_hyp_5220⟩ := h_step_hyp_58122 N n C.toCone T
  obtain ⟨SchemesCurvesNs116, h_le_hyp_5486⟩ := h_step_hyp_13192 N n C.toPair (max T MatrixLinearNs1736)
  obtain ⟨coreArithmeticDef_830, h_step_hyp_8726⟩ := hA₀ SchemesCurvesNs116
  obtain ⟨ρ, hρ, h_le_hyp_8124, hT₄⟩ := matrix_linear_le_lem_2438 N n C.toPair (max SchemesCurvesNs116 coreArithmeticDef_830)
  obtain ⟨h_le_hyp_3978, h_mem_hyp_544⟩ := h_step_hyp_53590 N (max (max MatrixLinearNs1736 (N * MatrixLinearNs1736)) h_le_hyp_8124)
  set sum_eq_lem_416 := max (max (max MatrixLinearNs1736 SchemesCurvesNs116) h_le_hyp_8124) h_le_hyp_3978 with h_step_hyp_20156
  have h_le_hyp_9112 : MatrixLinearNs1736 ≤ sum_eq_lem_416 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have h_le_hyp_510 : SchemesCurvesNs116 ≤ sum_eq_lem_416 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have h_le_hyp_9294 : h_le_hyp_8124 ≤ sum_eq_lem_416 := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_le_hyp_10454 : h_le_hyp_3978 ≤ sum_eq_lem_416 := le_max_right _ _
  set η' := η / ((n + 1) * (2 + ε)) with h_step_hyp_34510
  have val_fld_128 : 0 < η' := by positivity
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := ((h_step_hyp_44224 N n C δ φ ρ sum_eq_lem_416 hφ hρ η' val_fld_128).and (h_step_hyp_47620 N n C.toCone ρ sum_eq_lem_416 hρ η' val_fld_128)).and
    (Ioo_mem_nhdsGT hρ)
  obtain ⟨s, ⟨hsC, h_le_hyp_566⟩, hs⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.exists
  have hs0 : 0 < s := hs.1
  refine ⟨s ^ 2 * η', by positivity, ?_⟩
  intro x X c L B M v h_card_eq_hyp_30 h_eq_hyp_9686 hadm hvol hmax
  obtain ⟨h_eq_hyp_66, M', val_fld_4128, val_fld_1424, h_step_hyp_52550, abs_exists_lem_488⟩ := h_eq_hyp_5220 X B M h_eq_hyp_9686
  set X₁ : ℂ → Space2 N := fun z => exp (h_eq_hyp_66 z) • X z with hX₁
  obtain ⟨L', hL'⟩ := h_le_hyp_5486 X c L h_eq_hyp_66 B M B M' (convex_measure_prop_lem_1586 h_card_eq_hyp_30 (le_max_left _ _)) val_fld_4128
    (convex_measure_prop_lem_82 h_eq_hyp_9686 (le_max_left _ _)) (convex_measure_prop_lem_82 val_fld_1424 (le_max_right _ _))
  have h_step_hyp_5936 : AnalyticOnNhd ℂ X (closedBall 0 1) := h_eq_hyp_9686.2.1.1
  have hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.matrix_linear_nonempty_lem_12 := fun z hz => (h_eq_hyp_9686.1 z hz).1.1
  have h_analytic_hyp_4 : AnalyticOnNhd ℂ X₁ (closedBall 0 1) := val_fld_1424.2.1.1
  have h_mem_hyp_242 : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.matrix_linear_nonempty_lem_12 := fun z hz => (val_fld_1424.1 z hz).1.1
  obtain ⟨h_step_hyp_59182, h_step_hyp_50142, h_step_hyp_24524⟩ := ConvexMeasureNs1318.deriv_exists_of_analytic_lem formHeight h_eq_hyp_4872 h_step_hyp_47220 h_step_hyp_16184 C (δ := δ) hφ h_step_hyp_5936
    (e := fun z => exp (h_eq_hyp_66 z)) (fun z hz => (val_fld_4128 z hz).cexp) (fun z _ => Complex.exp_ne_zero _) hXC hadm.1.2
  obtain ⟨c₀, hc₀⟩ := hadm.2.1
  have h_step_hyp_54964 : C.MatrixLinearNs106 x X₁ := h_step_hyp_59182 x ⟨c₀, hc₀⟩
  have h_mem_hyp_4348 : ∀ z ∈ ball (0 : ℂ) 1, X₁ z ∈ C.tot_deg_ne_zero_lem_2 := h_step_hyp_54964.1.2
  have h_le_hyp_5336 : C.wittSubspaceDef_534 δ φ ε X ≤ C.wittSubspaceDef_534 δ φ ε X₁ := by
    simp only [MatrixLinearClassesNs.wittSubspaceDef_534]
    have h3 : matrixNormDef (X₁ 0) (deriv X₁ 0) = matrixNormDef (X 0) (deriv X 0) := h_step_hyp_24524
    have h2 : C.derivLogNormDef δ φ X₁ = C.derivLogNormDef δ φ X := h_step_hyp_50142
    rw [h3, h2]
    nlinarith [abs_exists_lem_488, hε]
  have h_le_hyp_6090 : ∀ Y, C.MatrixLinearNs106 x Y → C.wittSubspaceDef_534 δ φ ε Y ≤ C.wittSubspaceDef_534 δ φ ε X₁ + s ^ 2 * η' :=
    fun Y hY => (hmax Y hY).trans (by linarith)
  obtain ⟨b, h_le_hyp_3448, h_eq_hyp_5670, h_le_hyp_6578, hbF⟩ := h_step_hyp_8726 X₁ c L' hL' h_step_hyp_52550
  have hba : AnalyticOnNhd ℂ b (closedBall 0 1) := h_le_hyp_3448.1
  have hbja : ∀ j, AnalyticOnNhd ℂ (fun z => b z j) (closedBall 0 1) := fun j z hz =>
    analyticAt_pi_iff.1 (hba z hz) j
  set w : Fin n → ℂ → Space2 N := fun j z => schemes_curves_prop_lem_8 C.field (X₁ z) (b z j) with hw
  have hwa : ∀ j, AnalyticOnNhd ℂ (w j) (closedBall 0 1) := fun j => analytic_eq_of_mvpoly_poly_lem_16 C.field h_analytic_hyp_4 (hbja j)
  have h_step_hyp_49658 : ∀ y : Space2 N, y ≠ 0 → ∀ V, 0 ≤ matrixNormDef y V := fun y hy V => ((h_eq_hyp_4872 N 0).2 y hy).2 V |>.2.1
  have h_mem_hyp_3168 : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ≠ 0 := fun z hz => (h_mem_hyp_242 z hz).1
  have h_step_hyp_49946 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have h_exists_hyp_202 : ∀ j, IsAnalyticDerivNormLePred h_le_hyp_8124 (fun z => z • w j z) ∧ ∃ Y, C.ComplexAnalyticStruct8 ρ h_le_hyp_8124 X₁ (fun z => z • w j z) Y ∧
      ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.tot_deg_ne_zero_lem_2 → Y t z ∈ C.tot_deg_ne_zero_lem_2 := fun j =>
    hT₄ X₁ c L' (fun z => b z j) (convex_measure_prop_lem_1586 hL' (le_max_left _ _))
      (convex_measure_exists_lem_132 (convex_measure_eq_lem_3384 h_le_hyp_3448 j) (le_max_right _ _))
  have h_step_hyp_14024 : ∀ j, IsAnalyticDerivNormLePred h_le_hyp_8124 (fun z => z • w j z) := fun j => (h_exists_hyp_202 j).1
  have h_eq_hyp_844 := fun j => (h_exists_hyp_202 j).2
  choose Y hY h_le_hyp_6506 using h_eq_hyp_844
  have h_mem_hyp_744 : ∀ j, deriv (fun z => z • w j z) 0 = w j 0 := fun j =>
    deriv_eq_of_diff_lem_70 ((hwa j 0 h_step_hyp_49946).differentiableAt)
  have h_step_hyp_6890 : ∀ j, C.ComplexAnalyticStruct8 ρ sum_eq_lem_416 X₁ (fun z => z • w j z) (Y j) := fun j => convex_measure_prop_lem_422 (hY j) h_le_hyp_9294
  have hVx : ∀ j, IsAnalyticDerivNormLePred sum_eq_lem_416 (fun z => z • w j z) := fun j => convex_measure_exists_lem_132 (h_step_hyp_14024 j) h_le_hyp_9294
  have h_mem_hyp_1666 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ max (max MatrixLinearNs1736 (N * MatrixLinearNs1736)) h_le_hyp_8124 * ‖X₁ z‖ := fun z hz =>
    (norm_le_lem_248 val_fld_1424 z hz).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _))
  have h_exists_hyp_228 : ∀ j, ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ h_le_hyp_3978 ∧
      derivIntegralDef_2 X₁ (fun z => z • w j z) a ≤
        (∫ z in ball (0 : ℂ) 1, derivDef_60 (fun t => matrixNormDef (X₁ t) (t • w j t)) z 1) + 2 * max A₀ 0 * derivIntegralDef X₁ := by
    intro j
    refine h_mem_hyp_544 X₁ (fun z => z • w j z) (max A₀ 0)
      (convex_measure_exists_lem_132 val_fld_1424.2.1 ((le_max_left _ _).trans (le_max_left _ _))) (convex_measure_exists_lem_132 (h_step_hyp_14024 j) (le_max_right _ _))
      h_mem_hyp_1666 ?_
    intro z hz
    refine ⟨h_step_hyp_52550 z hz, ?_⟩
    have matrix_linear_eq_lem_13028 : ‖z‖ = 1 := by simpa using hz
    have deriv_card_coeff_prop_lem := sphere_subset_closedBall hz
    rw [polynomial_rings_eq_lem_1604, matrix_linear_eq_lem_13028, one_pow, one_mul]
    refine le_trans ?_ ((h_le_hyp_6578 z hz).2.1.trans h_le_hyp_2976)
    exact Finset.single_le_sum (f := fun j => matrixNormDef (X₁ z) (w j z)) (fun i _ => h_step_hyp_49658 _ (h_mem_hyp_3168 z deriv_card_coeff_prop_lem) _)
      (Finset.mem_univ j)
  choose a ha₁ ha₂ ha₃ using h_exists_hyp_228
  have core_arithmetic_exists_lem_630 : ∀ j, matrixNormDef (X₁ 0) (w j 0) ≤ Real.circleAverage (fun z => C.sum_eq_lem_32 δ φ (X₁ z) (z • w j z)) 0 1 +
      2 * η' + ε * (derivIntegralDef_2 X₁ (fun z => z • w j z) (a j) + η') := by
    intro j
    obtain ⟨h_mem_hyp_3966, h_step_hyp_61688⟩ := hsC X₁ c L' _ (Y j) (convex_measure_prop_lem_1586 hL' h_le_hyp_510) (hVx j) (h_step_hyp_6890 j)
    obtain ⟨heI, h_step_hyp_44916⟩ := h_le_hyp_566 X₁ B M' _ (Y j) (a j) (convex_measure_prop_lem_82 val_fld_1424 h_le_hyp_9112) (hVx j) (h_step_hyp_6890 j) (ha₁ j)
      ((ha₂ j).trans h_le_hyp_10454)
    have key := convex_measure_le_of_integrable_abs_lem (y := X₁ 0) (W := deriv X₁ 0) (U := w j 0) (G := C.wittSubspaceDef_534 δ φ ε X₁)
      (θ := s ^ 2 * η') hε.le h_mem_hyp_3966 heI ?_ h_step_hyp_61688 h_step_hyp_44916
    · simp only [MatrixLinearClassesNs.wittSubspaceDef_534] at key
      have det_eq_lem_132 : 0 < s ^ 2 := by positivity
      have : s ^ 2 * (matrixNormDef (X₁ 0) (w j 0) - (Real.circleAverage (fun z => C.sum_eq_lem_32 δ φ (X₁ z) (z • w j z)) 0 1 +
          2 * η' + ε * (derivIntegralDef_2 X₁ (fun z => z • w j z) (a j) + η'))) ≤ 0 := by nlinarith
      nlinarith
    intro t ht
    have h_norm_lt_hyp_54 : t ∈ ball (0 : ℂ) ρ := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
      rw [mem_ball_zero_iff, ht]; exact hs.2
    obtain ⟨h_step_hyp_52078, h_le_hyp_4622, h_mem_hyp_2608, h_tot_deg_le_hyp_96⟩ := analytic_deriv_mem_lem (h_step_hyp_6890 j) h_norm_lt_hyp_54
    obtain ⟨matrix_linear_eq_lem_13028, hz2, hz3⟩ := ConvexMeasureNs1318.deriv_exists_of_analytic_lem formHeight h_eq_hyp_4872 h_step_hyp_47220 h_step_hyp_16184 C (δ := δ) hφ h_step_hyp_52078
      (e := fun z => exp (-t * a j z)) (fun z hz => ((analyticAt_const.mul (ha₁ j z hz))).cexp)
      (fun z _ => Complex.exp_ne_zero _) h_le_hyp_4622
      (fun z hz => h_le_hyp_6506 j t h_norm_lt_hyp_54 z (ball_subset_closedBall hz) (h_mem_hyp_4348 z hz))
    have h_eq_hyp_338 := matrix_linear_eq_lem_13028 x ⟨exp (h_eq_hyp_66 0) * c₀, by rw [h_mem_hyp_2608]; simp only [X₁, hc₀, smul_smul]⟩
    have hg := h_le_hyp_6090 _ h_eq_hyp_338
    simp only [MatrixLinearClassesNs.wittSubspaceDef_534] at hg
    have e2 : C.derivLogNormDef δ φ (fun z => exp (-t * a j z) • Y j t z) = C.derivLogNormDef δ φ (Y j t) := hz2
    have matrix_linear_eq_lem_9940 : matrixNormDef ((fun z => exp (-t * a j z) • Y j t z) 0) (deriv (fun z => exp (-t * a j z) • Y j t z) 0) =
        matrixNormDef (X₁ 0) (deriv X₁ 0 + t • w j 0) := by
      rw [show (fun z => exp (-t * a j z) • Y j t z) 0 = exp (-t * a j 0) • Y j t 0 from rfl, hz3, h_mem_hyp_2608, h_tot_deg_le_hyp_96,
        h_mem_hyp_744 j]
    rw [e2, matrix_linear_eq_lem_9940] at hg
    simpa [MatrixLinearClassesNs.wittSubspaceDef_534] using hg
  have h_sum_hyp_110 := ConvexMeasureNs1318.sum_le_of_analytic_lem formHeight C (δ := δ) hφ h_analytic_hyp_4 (b := fun z j => w j z)
    (fun z hz => analyticAt_pi_iff.2 fun j => hwa j z hz) h_mem_hyp_242 (fun z hz => (h_le_hyp_6578 z hz).1)
  have val_fld_2826 := convex_measure_le_lem_4350 X₁
  have h_finrank_le_hyp_168 : ∑ j, derivIntegralDef_2 X₁ (fun z => z • w j z) (a j) ≤ (2 * n + 1) * max A₀ 0 * (1 + derivIntegralDef X₁) := by
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ha₃ j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hF : ∑ j, ∫ z in ball (0 : ℂ) 1, derivDef_60 (fun t => matrixNormDef (X₁ t) (t • w j t)) z 1 ≤ A₀ * (1 + derivIntegralDef X₁) :=
      hbF
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_2976 (by linarith : (0:ℝ) ≤ 1 + derivIntegralDef X₁), mul_nonneg hA₁ val_fld_2826]
  have hS := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => core_arithmetic_exists_lem_630 j)
  have hsplit : ∑ j, (Real.circleAverage (fun z => C.sum_eq_lem_32 δ φ (X₁ z) (z • w j z)) 0 1 + 2 * η' +
      ε * (derivIntegralDef_2 X₁ (fun z => z • w j z) (a j) + η')) =
      ∑ j, Real.circleAverage (fun z => C.sum_eq_lem_32 δ φ (X₁ z) (z • w j z)) 0 1 +
        ε * ∑ j, derivIntegralDef_2 X₁ (fun z => z • w j z) (a j) + n * ((2 + ε) * η') := by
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
  have polynomial_rings_eq_lem_496 : C.LinearRecurrenceNs4 (X₁ 0) (b 0) := h_eq_hyp_5670 0 h_step_hyp_49946
  have hfr : C.IsFrame (X₁ 0) (Fin.cons (X₁ 0) fun j => w j 0) :=
    ((h_step_hyp_16184 N n C.toPair (X₁ 0) (h_mem_hyp_242 0 h_step_hyp_49946)).2.1 (b 0) polynomial_rings_eq_lem_496).2.1 (h_mem_hyp_4348 0 (by simp))
  have hg0 : 0 < matrixMatrixDef_4 (Fin.cons (X₁ 0) (fun j => w j 0) : Fin (n + 1) → Space2 N) :=
    ((h_eq_hyp_4872 N (n + 1)).1 _).2.1.2 hfr.2.2
  have h_step_hyp_15664 : 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (X₁ 0) (b 0)) := ((h_eq_hyp_4872 C.P (n + 1)).1 _).2.1.2 polynomial_rings_eq_lem_496.2
  have hc : c₀ ≠ 0 := by
    rintro rfl
    exact (hXC 0 h_step_hyp_49946).1 (by rw [hc₀, zero_smul])
  have hα : X₁ 0 = (exp (h_eq_hyp_66 0) * c₀) • x := by simp only [X₁, hc₀, smul_smul]
  have h_step_hyp_57124 : C.MatrixLinearNs1594 (X₁ 0) v := by
    rw [hα]; exact convex_measure_prop_lem_1084 hvol (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have core_arithmetic_le_lem_1142 : 0 < matrixNormSumDef (X₁ 0) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h_mem_hyp_3168 0 h_step_hyp_49946)
    unfold matrixNormSumDef
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
      (Finset.single_le_sum (f := fun j => ‖X₁ 0 j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hV := h_step_hyp_57124 (b 0)
  have h_log_hyp_274 : Real.log (matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (X₁ 0) (b 0))) ≤
      v + ((n + 1) * C.k : ℕ) * Real.log (matrixNormSumDef (X₁ 0)) +
        Real.log (matrixMatrixDef_4 (Fin.cons (X₁ 0) (fun j => w j 0) : Fin (n + 1) → Space2 N)) := by
    have := Real.log_le_log h_step_hyp_15664 hV
    rwa [Real.log_mul (by positivity) hg0.ne', Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_pow] at this
  have h_mem_hyp_2498 := log_sum_le_lem_104 h_eq_hyp_4872 (h_mem_hyp_3168 0 h_step_hyp_49946) hg0
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := ConvexMeasureNs1318.log_prop_of_analytic_exp_lem formHeight C hφ h_analytic_hyp_4 hba h_eq_hyp_5670 (fun z hz => ⟨h_step_hyp_52550 z hz, (h_le_hyp_6578 z hz).2.2⟩)
  have hcmp := ConvexMeasureNs1318.convex_measure_le_of_analytic_lem formHeight h_eq_hyp_4872 h_step_hyp_45564 C hδ hφ h_analytic_hyp_4 h_mem_hyp_242
  have h_step_hyp_52698 : φ (X₁ 0) = φ x := by
    rw [hα]
    exact hφ.2 _ _ (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have h2 : C.derivLogNormDef δ φ X₁ = C.derivLogNormDef δ φ X := h_step_hyp_50142
  rw [h_step_hyp_52698] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have hk : ((((n + 1) * C.k : ℕ) : ℝ)) = (n + 1) * C.k := by push_cast; ring
  rw [hk] at h_log_hyp_274
  have hfin : (n : ℝ) - ∑ j, matrixNormDef (X₁ 0) (w j 0) ≤ φ x + C.derivLogNormDef δ φ X + v := by
    linarith [h_mem_hyp_2498, polynomial_rings_le_of_mvpoly_poly_lem_152, hcmp, h2, h_log_hyp_274]
  linarith [hS, h_sum_hyp_110, h_eq_hyp_952, h_eq_hyp_4200, h_le_hyp_8626, hfin]

end Arithmetic2.Hyperbolic.Log2
