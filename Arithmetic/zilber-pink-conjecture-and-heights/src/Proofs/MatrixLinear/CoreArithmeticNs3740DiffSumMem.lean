import Mathlib
import Proofs.ConvexMeasure.CoreArithmeticNs3740Deriv10
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open MeasureTheory Metric

theorem diff_sum_mem_lem {m : ℕ} {ι : Type} (u : Finset ι) (F : ι → (Fin m → ℂ) → ℂ)
    (h : ∀ i, Differentiable ℂ (F i)) : Differentiable ℂ (fun Z => ∑ i ∈ u, F i Z) := by
  have := Differentiable.sum (u := u) (A := F) (fun i _ => h i)
  convert this using 1
  ext Z
  simp [Finset.sum_apply]

theorem diff_prod_mem_lem_12 {m : ℕ} {ι : Type} (u : Finset ι) (F : ι → (Fin m → ℂ) → ℂ)
    (h : ∀ i, Differentiable ℂ (F i)) : Differentiable ℂ (fun Z => ∏ i ∈ u, F i Z) := by
  classical
  refine Finset.induction_on u (by simp only [Finset.prod_empty]; exact differentiable_const _) ?_
  intro a s ha ih
  simp only [Finset.prod_insert ha]
  exact (h a).mul ih

theorem diff_eq_lem_4 {m : ℕ} (C : CoreArithmeticNs1920 m ℂ) (A : (Fin m → ℂ) → CoreArithmeticNs1920 m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) (i j : Fin m) :
    Differentiable ℂ (fun Z => (C * A Z) i j) := by
  simp only [Matrix.mul_apply]
  exact diff_sum_mem_lem _ (fun l Z => C i l * A Z l j) (fun l => (hA l j).const_mul _)

theorem diff_eq_lem_122 {m : ℕ} (C : CoreArithmeticNs1920 m ℂ) (A : (Fin m → ℂ) → CoreArithmeticNs1920 m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) (i j : Fin m) :
    Differentiable ℂ (fun Z => (A Z * C) i j) := by
  simp only [Matrix.mul_apply]
  exact diff_sum_mem_lem _ (fun l Z => A Z i l * C l j) (fun l => (hA i l).mul_const _)

theorem diff_eq_lem_54 {m : ℕ} (A B : (Fin m → ℂ) → CoreArithmeticNs1920 m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) (hB : ∀ i j, Differentiable ℂ (fun Z => B Z i j)) (i j : Fin m) :
    Differentiable ℂ (fun Z => (A Z * B Z) i j) := by
  simp only [Matrix.mul_apply]
  exact diff_sum_mem_lem _ (fun l Z => A Z i l * B Z l j) (fun l => (hA i l).mul (hB l j))

theorem diff_det_eq_lem_2 {m : ℕ} (A : (Fin m → ℂ) → CoreArithmeticNs1920 m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) : Differentiable ℂ (fun Z => (A Z).det) := by
  simp only [Matrix.det_apply']
  exact diff_sum_mem_lem _ (fun σ Z => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A Z (σ i) i)
    (fun σ => (diff_prod_mem_lem_12 _ (fun i Z => A Z (σ i) i) (fun i => hA _ _)).const_mul _)

theorem diff_matrix_eq_lem (D : PolynomialRingsNs280) (i j : Fin D.n) : Differentiable ℂ (fun Z : IsPolynomialRingsEqPred490 D.n ℂ => ad D.L ℂ Z i j) := by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact diff_sum_mem_lem _ (fun l Z => Z l * ((D.L.c l).map (Int.cast : ℤ → ℂ)) i j) (fun l => (differentiable_apply l).mul_const _)

theorem diff_eq_lem_20 (D : PolynomialRingsNs280) (i j : Fin D.n) : Differentiable ℂ (fun Z : IsPolynomialRingsEqPred490 D.n ℂ => D.e2 Z i j) := by
  have h2 : ∀ i j, Differentiable ℂ (fun Z : IsPolynomialRingsEqPred490 D.n ℂ => (ad D.L ℂ Z ^ 2) i j) := by
    intro i j
    simp only [sq]
    exact diff_eq_lem_54 _ _ (diff_matrix_eq_lem D) (diff_matrix_eq_lem D) i j
  simp only [PolynomialRingsNs280.e2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((differentiable_const _).add (diff_matrix_eq_lem D i j)).add ((h2 i j).const_mul _)

theorem diff_matrix_det_eq_lem_2 (D : PolynomialRingsNs280) (M : CoreArithmeticNs1920 D.n ℂ) : D.ComplexAnalyticNs154 (fun x => D.detDef_26 M x) := by
  refine ⟨fun Z => (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * M * D.e2 Z * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ + (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀)).det, ?_, fun y _ => rfl⟩
  apply Differentiable.differentiableOn
  apply diff_det_eq_lem_2
  intro i j
  simp only [Matrix.add_apply]
  exact (diff_eq_lem_122 _ _ (diff_eq_lem_4 _ _ (diff_eq_lem_20 D)) i j).add (differentiable_const _)

theorem norm_eq_lem_434 (D : PolynomialRingsNs280) (k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (x y : IsPolynomialRingsEqPred490 D.n ℝ)
    (matrix_eq_zero_lem_168 : D.detDef_26 (tensorKronecker D y) x ≠ 0) (hg : 0 < CombinatoricsGraphNs1064.matrixMatrixDef_4 D y) :
    norm_integral_eq_of_measurable_lem D k f x = ‖f x * D.detDef_26 (tensorKronecker D y) x ^ k / ((√(CombinatoricsGraphNs1064.matrixMatrixDef_4 D y ^ k) : ℝ) : ℂ)‖ * √(rho D x y ^ k) := by
  have h_lt_hyp_1466 : 0 < ‖D.detDef_26 (tensorKronecker D y) x‖ := norm_pos_iff.2 matrix_eq_zero_lem_168
  have hgx : 0 ≤ CombinatoricsGraphNs1064.matrixMatrixDef_4 D x := by
    show 0 ≤ ‖D.detDef_26 (tensorKronecker D x) x‖
    exact norm_nonneg _
  have hs : 0 < √(CombinatoricsGraphNs1064.matrixMatrixDef_4 D y ^ k) := Real.sqrt_pos.2 (pow_pos hg k)
  unfold norm_integral_eq_of_measurable_lem rho
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  rw [div_pow, mul_pow, Real.sqrt_div' _ (pow_nonneg (sq_nonneg ‖D.detDef_26 (tensorKronecker D y) x‖) k),
    Real.sqrt_mul (pow_nonneg hgx k),
    show (‖D.detDef_26 (tensorKronecker D y) x‖ ^ 2) ^ k = (‖D.detDef_26 (tensorKronecker D y) x‖ ^ k) ^ 2 by ring,
    Real.sqrt_sq (pow_nonneg (norm_nonneg _) k)]
  field_simp

theorem matrix_linear_le_lem_1940 (c₀ k : ℕ) (hk : 0 < k) : (1 + 1 / (k : ℝ)) ^ (c₀ * k) ≤ 3 ^ c₀ := by
  have h_le_hyp_5810 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / k) := by
    have := Real.add_one_le_exp (1 / (k : ℝ)); linarith
  have h2 : (1 + 1 / (k : ℝ)) ^ k ≤ 3 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp (1 / k) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  rw [mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) h2 c₀

theorem exp_le_lem_634 (N : ℕ) {d : ℝ} (hd : 0 ≤ d) : 1 - N * d ≤ 1 / (1 + d) ^ N := by
  have h1 : (1 + d) ^ N ≤ Real.exp (N * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by have := Real.add_one_le_exp d; linarith) N
  have h2 : Real.exp (-(N * d)) ≤ 1 / (1 + d) ^ N := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h1
  have h3 := Real.add_one_le_exp (-(N * d))
  linarith

theorem matrix_linear_mem_lem_1058 (D : PolynomialRingsNs280) {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) : (D.exp_norm_exists_lem_6 x).PosDef := by
  have h1 : x ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset (matrix_linear_nonempty_lem_12 D.L) D.y₀ hx
  simp only [matrix_linear_nonempty_lem_12, Set.mem_ofPred_eq] at h1
  exact h1.2

theorem matrix_linear_le_lem_1526 (D : PolynomialRingsNs280) {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) (v : IsPolynomialRingsEqPred490 D.n ℝ) : 0 ≤ euclid_norm_eq_lem_8 D x v := by
  have h := (matrix_linear_mem_lem_1058 D hx).posSemidef.dotProduct_mulVec_nonneg v
  simpa [euclid_norm_eq_lem_8] using h

set_option maxHeartbeats 1000000 in
theorem matrix_linear_eq_lem_3026 : IsConvexMeasureEqPred82 := by
  intro h_le_hyp_3118 val_fld_2508 h_step_hyp_62082 n
  obtain ⟨c₀, hc₀, hN⟩ := val_fld_2508 n
  obtain ⟨c₁, hc₁, hC⟩ := h_step_hyp_62082 n
  refine ⟨c₁ + 2 * 3 ^ c₀ * c₁ + c₀ + 1, ?_⟩
  intro D h_exists_hyp_264 t k f r hRA h_ne_hyp_304 hf hk hr supp_coeff_le_of_mvpoly_poly_lem_80 x hx y hy polynomial_rings_eq_lem_148
  have h_mem_hyp_258 : ((c₁ + 2 * 3 ^ c₀ * c₁ + c₀ + 1 : ℕ) : ℝ) = (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by push_cast; ring
  rw [h_mem_hyp_258]
  have h_step_hyp_50516 : y ∈ D.X := hy.1
  have h_step_hyp_58126 : x ∈ D.X := hx.1
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast hk
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_9304 : (1 : ℝ) ≤ c₁ := by exact_mod_cast hc₁
  have h_lt_hyp_368 : (1 : ℝ) ≤ c₀ := by exact_mod_cast hc₀
  have h3 : (1 : ℝ) ≤ 3 ^ c₀ := one_le_pow₀ (by norm_num)
  have hnx : norm_integral_eq_of_measurable_lem D k f x ≤ 1 := supp_coeff_le_of_mvpoly_poly_lem_80 x hx
  have hny : norm_integral_eq_of_measurable_lem D k f y ≤ 1 := supp_coeff_le_of_mvpoly_poly_lem_80 y hy
  have h_le_hyp_15142 : 0 ≤ norm_integral_eq_of_measurable_lem D k f x := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have h_eq_hyp_786 : 0 ≤ norm_integral_eq_of_measurable_lem D k f y := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  by_cases h_eq_hyp_6070 : 1 ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k * r
  · exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  push Not at h_eq_hyp_6070
  have val_fld_5610 : (1 : ℝ) ≤ (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by
    have : (0 : ℝ) ≤ 2 * 3 ^ c₀ * c₁ := by positivity
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
    linarith
  have h_step_hyp_53510 : (1 : ℝ) ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k := one_le_mul_of_one_le_of_one_le val_fld_5610 schemes_curves_mem_lem_272
  have hr1 : r < 1 := by
    calc r = 1 * r := (one_mul r).symm
      _ ≤ (((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k) * r := mul_le_mul_of_nonneg_right h_step_hyp_53510 hr
      _ < 1 := h_eq_hyp_6070
  have h_lt_hyp_372 : (c₁ : ℝ) * k * r < 1 := by
    have h_eq_zero_hyp_128 : (c₁ : ℝ) ≤ (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by
      have : (0 : ℝ) ≤ 2 * 3 ^ c₀ * c₁ := by positivity
      have : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
      linarith
    calc (c₁ : ℝ) * k * r ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k * r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_eq_zero_hyp_128 h_lt_hyp_660.le) hr
      _ < 1 := h_eq_hyp_6070
  have h_eq_hyp_2206 : r ^ 2 ≤ k * r := by
    calc r ^ 2 = r * r := sq r
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hr1.le hr
      _ ≤ k * r := mul_le_mul_of_nonneg_right schemes_curves_mem_lem_272 hr
  have hrr1 : r ^ 2 ≤ r := by
    calc r ^ 2 = r * r := sq r
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hr1.le hr
      _ = r := one_mul r
  have hInv : MatrixLinearNs92 D t y := ⟨hRA, h_ne_hyp_304, hy.2, h_step_hyp_50516⟩
  obtain ⟨d, -, -, β, χ, hch⟩ := hC D h_exists_hyp_264 t y hInv
  have h_diff_hyp_96 : derivDef_10 D y x ≤ r ^ 2 := polynomial_rings_eq_lem_148.2
  have h_step_hyp_16540 : 0 ≤ derivDef_10 D y x := matrix_linear_le_lem_1526 D h_step_hyp_50516 _
  have hsym : derivDef_10 D y x = derivDef_10 D x y := ((h_le_hyp_3118 D y h_step_hyp_50516).2.2.1 x h_step_hyp_58126).2.2.1
  have h_eq_hyp_158 : (c₁ : ℝ) * derivDef_10 D y x < 1 := by
    have e1 : (c₁ : ℝ) * derivDef_10 D y x ≤ c₁ * r ^ 2 := mul_le_mul_of_nonneg_left h_diff_hyp_96 (by positivity)
    have e2 := mul_le_mul_of_nonneg_left h_eq_hyp_2206 (by positivity : (0 : ℝ) ≤ c₁)
    linarith
  obtain ⟨a₀, ha₀, hxa⟩ := hch.combinatorics_graph_eq_lem_462.2 x hx h_eq_hyp_158
  have h_le_hyp_8654 : χ 0 = y := hch.combinatorics_graph_eq_lem_462.1
  have h_mem_hyp_2506 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) 1 := mem_ball_self one_pos
  have h_step_hyp_42188 := hch.pt 0 h_mem_hyp_2506
  have h_eq_hyp_4612 := hch.pt a₀ ha₀
  have h_norm_le_hyp_64 : ‖a₀‖ ^ 2 ≤ c₁ * derivDef_10 D x y := by
    have := ((h_eq_hyp_4612.2.2) 0 h_mem_hyp_2506).1
    rwa [sub_zero, hxa, h_le_hyp_8654] at this
  have h_norm_le_hyp_152 : ‖a₀‖ ≤ c₁ * r := by
    have h2 : ‖a₀‖ ^ 2 ≤ ((c₁ : ℝ) * r) ^ 2 := by
      rw [← hsym] at h_norm_le_hyp_64
      calc ‖a₀‖ ^ 2 ≤ c₁ * derivDef_10 D y x := h_norm_le_hyp_64
        _ ≤ c₁ * r ^ 2 := mul_le_mul_of_nonneg_left h_diff_hyp_96 (by positivity)
        _ = 1 * (c₁ * r ^ 2) := (one_mul _).symm
        _ ≤ c₁ * (c₁ * r ^ 2) := mul_le_mul_of_nonneg_right h_le_hyp_9304 (by positivity)
        _ = ((c₁ : ℝ) * r) ^ 2 := by ring
    calc ‖a₀‖ = √(‖a₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(((c₁ : ℝ) * r) ^ 2) := Real.sqrt_le_sqrt h2
      _ = c₁ * r := Real.sqrt_sq (by positivity)
  have h_ideal_ne_zero_hyp : ∀ x' ∈ D.X, D.detDef_26 (tensorKronecker D y) x' ≠ 0 := fun x' hx' => ((h_le_hyp_3118 D y h_step_hyp_50516).2.2.1 x' hx').2.1
  have hg : 0 < CombinatoricsGraphNs1064.matrixMatrixDef_4 D y := by
    show 0 < ‖D.detDef_26 (tensorKronecker D y) y‖
    exact norm_pos_iff.2 (h_ideal_ne_zero_hyp y h_step_hyp_50516)
  obtain ⟨φ, h_diff_hyp_44, hφ⟩ := ((h_le_hyp_3118 D y h_step_hyp_50516).1 f).1 hf
  obtain ⟨ψ, h_diff_on_diff_hyp_28, hψ⟩ := ((h_le_hyp_3118 D y h_step_hyp_50516).1 (fun x' => D.detDef_26 (tensorKronecker D y) x')).1 (diff_matrix_det_eq_lem_2 D (tensorKronecker D y))
  set s : ℂ := ((√(CombinatoricsGraphNs1064.matrixMatrixDef_4 D y ^ k) : ℝ) : ℂ) with hs
  set F : (Fin d → ℂ) → ℂ := fun b => φ (β b) * ψ (β b) ^ k / s with h_step_hyp_33128
  have h_norm_lt_hyp_86 : ∀ b ∈ ball (0 : Fin d → ℂ) 1, F b = f (χ b) * D.detDef_26 (tensorKronecker D y) (χ b) ^ k / s := by
    intro b hb
    have hpb := hch.pt b hb
    have h_le_hyp_12828 : χ b ∈ D.X := hpb.1.1
    rw [h_step_hyp_33128]
    simp only
    rw [← hpb.2.1, ← hφ _ h_le_hyp_12828, ← hψ _ h_le_hyp_12828]
  have hmaps : Set.MapsTo β (ball 0 1) (D.co y '' D.X) := fun b hb => ⟨χ b, (hch.pt b hb).1.1, (hch.pt b hb).2.1⟩
  have h_diff_hyp_104 : DifferentiableOn ℂ F (ball 0 1) := by
    have h1 : DifferentiableOn ℂ (fun b => φ (β b)) (ball 0 1) := h_diff_hyp_44.comp β.differentiable.differentiableOn hmaps
    have h2 : DifferentiableOn ℂ (fun b => ψ (β b)) (ball 0 1) := h_diff_on_diff_hyp_28.comp β.differentiable.differentiableOn hmaps
    have h3 : DifferentiableOn ℂ (fun b => φ (β b) * ψ (β b) ^ k) (ball 0 1) := h1.mul (h2.pow k)
    rw [h_step_hyp_33128]
    simp only [div_eq_mul_inv]
    exact h3.mul_const s⁻¹
  have h_mem_hyp_2088 : ∀ b ∈ ball (0 : Fin d → ℂ) 1, norm_integral_eq_of_measurable_lem D k f (χ b) = ‖F b‖ * √(rho D (χ b) y ^ k) := by
    intro b hb
    rw [h_norm_lt_hyp_86 b hb]
    exact norm_eq_lem_434 D k f (χ b) y (h_ideal_ne_zero_hyp _ (hch.pt b hb).1.1) hg
  have h_le_hyp_3308 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one h_lt_hyp_660]; exact schemes_curves_mem_lem_272
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < 1 / k := by positivity
  have h_step_hyp_11026 : ∀ b ∈ ball (0 : Fin d → ℂ) (1 / k), ‖F b‖ ≤ 3 ^ c₀ := by
    intro b hb
    have hb1 : b ∈ ball (0 : Fin d → ℂ) 1 := ball_subset_ball h_le_hyp_3308 hb
    have hpb := hch.pt b hb1
    have h_le_hyp_12828 : χ b ∈ D.X := hpb.1.1
    have hnb : norm_integral_eq_of_measurable_lem D k f (χ b) ≤ 1 := supp_coeff_le_of_mvpoly_poly_lem_80 _ hpb.1
    have core_arithmetic_prop_lem_3428 : ‖b‖ < 1 / k := by rwa [mem_ball, dist_zero_right] at hb
    have h_step_hyp_48536 : derivDef_10 D y (χ b) ≤ 1 / k := by
      have h := (h_step_hyp_42188.2.2 b hb1).2
      rw [h_le_hyp_8654, zero_sub, norm_neg] at h
      have h_le_hyp_7696 : ‖b‖ ≤ 1 := le_trans core_arithmetic_prop_lem_3428.le h_le_hyp_3308
      calc derivDef_10 D y (χ b) ≤ ‖b‖ ^ 2 := h
        _ = ‖b‖ * ‖b‖ := sq _
        _ ≤ ‖b‖ * 1 := mul_le_mul_of_nonneg_left h_le_hyp_7696 (norm_nonneg _)
        _ = ‖b‖ := mul_one _
        _ ≤ 1 / k := core_arithmetic_prop_lem_3428.le
    have h_le_hyp_1536 : 0 ≤ derivDef_10 D y (χ b) := matrix_linear_le_lem_1526 D h_step_hyp_50516 _
    obtain ⟨h_lt_hyp_894, -, h_le_hyp_5268, -⟩ := hN D h_exists_hyp_264 (χ b) h_le_hyp_12828 y h_step_hyp_50516
    have hk' : 1 ≤ rho D (χ b) y ^ k * (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by
      calc (1 : ℝ) ≤ (rho D (χ b) y * (1 + derivDef_10 D y (χ b)) ^ c₀) ^ k := one_le_pow₀ h_le_hyp_5268
        _ = rho D (χ b) y ^ k * (1 + derivDef_10 D y (χ b)) ^ (c₀ * k) := by rw [mul_pow, ← pow_mul]
        _ ≤ rho D (χ b) y ^ k * (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by gcongr
    have hE := matrix_linear_le_lem_1940 c₀ k hk
    rw [h_mem_hyp_2088 b hb1] at hnb
    have h_lt_hyp_382 : 0 < rho D (χ b) y ^ k := pow_pos h_lt_hyp_894 k
    have hsq : ‖F b‖ ^ 2 * rho D (χ b) y ^ k ≤ 1 := by
      have h := pow_le_one₀ (n := 2) (by positivity) hnb
      rwa [mul_pow, Real.sq_sqrt h_lt_hyp_382.le] at h
    have h_step_hyp_61424 : (0 : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by positivity
    have e1 := mul_le_mul_of_nonneg_left hk' (sq_nonneg ‖F b‖)
    have e2 := mul_le_mul_of_nonneg_right hsq h_step_hyp_61424
    have h_step_hyp_36580 : (3 : ℝ) ^ c₀ ≤ (3 ^ c₀ : ℝ) ^ 2 := le_self_pow₀ h3 two_ne_zero
    have val_fld_2760 : ‖F b‖ ^ 2 ≤ (3 ^ c₀ : ℝ) ^ 2 := by linarith
    calc ‖F b‖ = √(‖F b‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((3 ^ c₀ : ℝ) ^ 2) := Real.sqrt_le_sqrt val_fld_2760
      _ = 3 ^ c₀ := Real.sqrt_sq (by positivity)
  have h_step_hyp_41260 : DifferentiableOn ℂ F (ball 0 (1 / k)) := h_diff_hyp_104.mono (ball_subset_ball h_le_hyp_3308)
  have mvpoly_poly_coeff_eq_lem_106 : Set.MapsTo F (ball 0 (1 / k)) (closedBall (F 0) (2 * 3 ^ c₀)) := by
    intro b hb
    rw [mem_closedBall, dist_eq_norm]
    have h0 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) (1 / k) := mem_ball_self core_arithmetic_exists_lem_758
    calc ‖F b - F 0‖ ≤ ‖F b‖ + ‖F 0‖ := norm_sub_le _ _
      _ ≤ 3 ^ c₀ + 3 ^ c₀ := add_le_add (h_step_hyp_11026 b hb) (h_step_hyp_11026 0 h0)
      _ = 2 * 3 ^ c₀ := by ring
  have h_mem_hyp_1892 : a₀ ∈ ball (0 : Fin d → ℂ) (1 / k) := by
    rw [mem_ball, dist_zero_right, lt_div_iff₀ h_lt_hyp_660]
    calc ‖a₀‖ * k ≤ c₁ * r * k := mul_le_mul_of_nonneg_right h_norm_le_hyp_152 h_lt_hyp_660.le
      _ = c₁ * k * r := by ring
      _ < 1 := h_lt_hyp_372
  have h_eq_hyp_8662 := dist_le_div_mul_dist_of_mapsTo_ball h_step_hyp_41260 mvpoly_poly_coeff_eq_lem_106 h_mem_hyp_1892
  rw [dist_zero_right, dist_eq_norm, div_div_eq_mul_div, div_one] at h_eq_hyp_8662
  have hxv : norm_integral_eq_of_measurable_lem D k f x = ‖F a₀‖ * √(rho D x y ^ k) := by rw [← hxa]; exact h_mem_hyp_2088 a₀ ha₀
  have h_step_hyp_60226 : rho D y y = 1 := by
    show CombinatoricsGraphNs1064.matrixMatrixDef_4 D y * CombinatoricsGraphNs1064.matrixMatrixDef_4 D y / ‖D.detDef_26 (tensorKronecker D y) y‖ ^ 2 = 1
    have e : CombinatoricsGraphNs1064.matrixMatrixDef_4 D y = ‖D.detDef_26 (tensorKronecker D y) y‖ := rfl
    rw [← e]; field_simp
  have hyv : norm_integral_eq_of_measurable_lem D k f y = ‖F 0‖ := by
    rw [← h_le_hyp_8654, h_mem_hyp_2088 0 h_mem_hyp_2506, h_le_hyp_8654, h_step_hyp_60226, one_pow, Real.sqrt_one, mul_one]
  obtain ⟨h_lt_hyp_894, h_le_hyp_10326, h_le_hyp_5268, -⟩ := hN D h_exists_hyp_264 x h_step_hyp_58126 y h_step_hyp_50516
  have h_le_hyp_13802 : rho D x y ≤ 1 := by
    have : 0 ≤ derivDef_10 D y x / c₀ := div_nonneg h_step_hyp_16540 (Nat.cast_nonneg _)
    calc rho D x y = rho D x y * 1 := (mul_one _).symm
      _ ≤ rho D x y * (1 + derivDef_10 D y x / c₀) := mul_le_mul_of_nonneg_left (by linarith) h_lt_hyp_894.le
      _ ≤ 1 := h_le_hyp_10326
  set P := √(rho D x y ^ k) with hP
  have hu0 : 0 ≤ rho D x y ^ k := pow_nonneg h_lt_hyp_894.le k
  have hu1 : rho D x y ^ k ≤ 1 := pow_le_one₀ h_lt_hyp_894.le h_le_hyp_13802
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hP1 : P ≤ 1 := Real.sqrt_le_one.2 hu1
  have h_val_hyp_196 : rho D x y ^ k ≤ P := by
    have := Real.mul_self_sqrt hu0
    rw [← hP] at this
    calc rho D x y ^ k = P * P := this.symm
      _ ≤ P * 1 := mul_le_mul_of_nonneg_left hP1 hP0
      _ = P := mul_one P
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : 1 / (1 + derivDef_10 D y x) ^ (c₀ * k) ≤ rho D x y ^ k := by
    have h1 : (1 : ℝ) ≤ rho D x y ^ k * (1 + derivDef_10 D y x) ^ (c₀ * k) := by
      calc (1 : ℝ) ≤ (rho D x y * (1 + derivDef_10 D y x) ^ c₀) ^ k := one_le_pow₀ h_le_hyp_5268
        _ = rho D x y ^ k * (1 + derivDef_10 D y x) ^ (c₀ * k) := by rw [mul_pow, ← pow_mul]
    rw [div_le_iff₀ (by positivity)]
    exact h1
  have h_step_hyp_37110 := exp_le_lem_634 (c₀ * k) h_step_hyp_16540
  push_cast at h_step_hyp_37110
  have h1P : 1 - P ≤ c₀ * k * r := by
    have : (c₀ : ℝ) * k * derivDef_10 D y x ≤ c₀ * k * r := by
      have : derivDef_10 D y x ≤ r := le_trans h_diff_hyp_96 hrr1
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hF0 : ‖F 0‖ ≤ 1 := by rw [← hyv]; exact hny
  have h_norm_le_hyp_80 : 0 ≤ ‖F 0‖ := norm_nonneg _
  have hw := abs_norm_sub_norm_le (F a₀) (F 0)
  rw [abs_le] at hw
  rw [hxv, hyv]
  have hw0 : 0 ≤ ‖F a₀ - F 0‖ := norm_nonneg _
  have hfin : ‖F a₀ - F 0‖ ≤ 2 * 3 ^ c₀ * c₁ * k * r := by
    calc ‖F a₀ - F 0‖ ≤ 2 * 3 ^ c₀ * k * ‖a₀‖ := h_eq_hyp_8662
      _ ≤ 2 * 3 ^ c₀ * k * (c₁ * r) := by gcongr
      _ = 2 * 3 ^ c₀ * c₁ * k * r := by ring
  have h_le_hyp_5810 : 0 ≤ (k : ℝ) * r := by positivity
  rw [abs_le]
  have h_le_hyp_12360 : (0 : ℝ) ≤ c₁ * (k * r) := mul_nonneg (Nat.cast_nonneg _) h_le_hyp_5810
  have h_le_hyp_7614 : (0 : ℝ) ≤ c₀ * (k * r) := mul_nonneg (Nat.cast_nonneg _) h_le_hyp_5810
  constructor
  · linarith [h_le_hyp_12360, h_le_hyp_7614, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - ‖F 0‖) (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg (by linarith : (0:ℝ) ≤ ‖F a₀ - F 0‖ + (‖F a₀‖ - ‖F 0‖)) hP0,
      mul_nonneg h_norm_le_hyp_80 (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg hw0 (by linarith : (0:ℝ) ≤ 1 - P)]
  · linarith [h_le_hyp_12360, h_le_hyp_7614, mul_nonneg (by linarith : (0:ℝ) ≤ ‖F a₀ - F 0‖ - (‖F a₀‖ - ‖F 0‖)) hP0,
      mul_nonneg h_norm_le_hyp_80 (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg hw0 (by linarith : (0:ℝ) ≤ 1 - P)]

end PureShimura.CoreArithmeticNs3740
