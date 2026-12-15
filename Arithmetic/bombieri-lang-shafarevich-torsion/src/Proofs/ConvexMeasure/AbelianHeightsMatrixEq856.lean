module
public import Proofs.PolynomialRings.AbelianHeightsMatrixSumMatrixPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MeasureTheory

private theorem matrix_eq_lem_856 {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∃ O : Matrix n n ℝ, O * Oᵀ = 1 ∧ Oᵀ * O = 1 ∧ A = O * diagonal hA.eigenvalues * Oᵀ := by
  refine ⟨hA.eigenvectorUnitary, ?_, ?_, ?_⟩
  · have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  · have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  · conv_lhs => rw [hA.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]

private theorem det_ne_zero_of_matrix_lem_60 {n : Type*} [Fintype n] [DecidableEq n]
    {O : Matrix n n ℝ} (hO : O * Oᵀ = 1) : O.det ≠ 0 := by
  intro h
  have := congrArg det hO
  rw [det_mul, h, zero_mul, det_one] at this
  exact zero_ne_one this

private theorem matrix_det_exists_lem_16 {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : Xᵀ = X) (hY : Y.PosDef) :
    ∃ (P : Matrix n n ℝ) (μ : n → ℝ), P.det ≠ 0 ∧ Pᵀ * diagonal μ * P = X ∧ Pᵀ * P = Y := by
  obtain ⟨U, val_fld_4958, -, h_eq_hyp_98⟩ := matrix_eq_lem_856 hY.1
  have hd := hY.eigenvalues_pos
  set A : Matrix n n ℝ := diagonal (fun j => √(hY.1.eigenvalues j)) * Uᵀ with h_step_hyp_60346
  have h_le_hyp_12510 : Aᵀ * A = Y := by
    rw [h_eq_hyp_98, h_step_hyp_60346, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal,
      ← Matrix.mul_assoc]
    congr 3
    funext j
    exact Real.mul_self_sqrt (hd j).le
  have h_det_ne_zero_hyp_20 : A.det ≠ 0 := by
    rw [h_step_hyp_60346, det_mul, det_diagonal, det_transpose]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
      (det_ne_zero_of_matrix_lem_60 val_fld_4958)
    exact (Real.sqrt_pos.mpr (hd j)).ne'
  have hBA : A⁻¹ * A = 1 := nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h_det_ne_zero_hyp_20)
  set M : Matrix n n ℝ := (A⁻¹)ᵀ * X * A⁻¹ with h_step_hyp_22732
  have hM : M.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, h_step_hyp_22732, transpose_mul, transpose_mul,
      transpose_transpose, hX, Matrix.mul_assoc]
  obtain ⟨V, hV1, -, h_eq_hyp_9254⟩ := matrix_eq_lem_856 hM
  refine ⟨Vᵀ * A, hM.eigenvalues, ?_, ?_, ?_⟩
  · rw [det_mul, det_transpose]
    exact mul_ne_zero (det_ne_zero_of_matrix_lem_60 hV1) h_det_ne_zero_hyp_20
  · have h_le_hyp_8720 : Aᵀ * (A⁻¹)ᵀ = 1 := by rw [← transpose_mul, hBA, transpose_one]
    calc (Vᵀ * A)ᵀ * diagonal hM.eigenvalues * (Vᵀ * A)
        = Aᵀ * (V * diagonal hM.eigenvalues * Vᵀ) * A := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Aᵀ * (A⁻¹)ᵀ * X * (A⁻¹ * A)     := by
          rw [← h_eq_hyp_9254, h_step_hyp_22732]; simp only [Matrix.mul_assoc]
      _ = X := by rw [h_le_hyp_8720, hBA, Matrix.one_mul, Matrix.mul_one]
  · calc (Vᵀ * A)ᵀ * (Vᵀ * A) = Aᵀ * (V * Vᵀ) * A := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Y := by rw [hV1, Matrix.mul_one, h_le_hyp_12510]

private theorem matrix_det_exists_lem_2 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) :
    ∃ (P : Matrix (Fin g) (Fin g) ℝ) (μ : Fin g → ℝ), P.det ≠ 0 ∧
      τ = (P.map ofRealHom)ᵀ * diagonal (fun j => (μ j : ℂ) + I) * P.map ofRealHom := by
  have hX : (τ.map re)ᵀ = τ.map re := by rw [← transpose_map, hτ.1.eq]
  obtain ⟨P, μ, hP, h_eq_hyp_7576, h_step_hyp_49020⟩ := matrix_det_exists_lem_16 hX hτ.2
  refine ⟨P, μ, hP, ?_⟩
  have hD : diagonal (fun j => (μ j : ℂ) + I) = (diagonal μ).map ofRealHom + I • 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [diagonal_apply_ne _ h, one_apply_ne h]
  have mvpoly_poly_coeff_eq_lem_106 : ∀ A B : Matrix (Fin g) (Fin g) ℝ,
      (A.map ofRealHom) * (B.map ofRealHom) = (A * B).map ofRealHom := fun A B =>
    (Matrix.map_mul).symm
  rw [hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    ← transpose_map, mvpoly_poly_coeff_eq_lem_106, mvpoly_poly_coeff_eq_lem_106, mvpoly_poly_coeff_eq_lem_106, h_eq_hyp_7576, h_step_hyp_49020]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, map_apply, ofRealHom_eq_coe, smul_eq_mul]
  rw [mul_comm, re_add_im]

private theorem convex_measure_eq_of_matrix_lem_52 {n : Type*} [Fintype n]
    (A D : Matrix n n ℂ) (v : n → ℂ) :
    v ⬝ᵥ (Aᵀ * D * A) *ᵥ v = (A *ᵥ v) ⬝ᵥ D *ᵥ (A *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem det_abs_eq_of_cont_matrix_lem {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.det ≠ 0) {G : (n → ℝ) → ℂ} (hG : Continuous G) :
    ∫ x, G (P *ᵥ x) = (|P.det|⁻¹ : ℝ) • ∫ y, G y := by
  have mvpoly_poly_coeff_eq_lem_106 := Real.map_matrix_volume_pi_eq_smul_volume_pi hP
  have hcont : Continuous (toLin' P) := LinearMap.continuous_of_finiteDimensional _
  calc ∫ x, G (P *ᵥ x) = ∫ y, G y ∂(Measure.map (toLin' P) volume) := by
        rw [integral_map hcont.aemeasurable hG.aestronglyMeasurable]
        rfl
    _ = _ := by
        rw [mvpoly_poly_coeff_eq_lem_106, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

theorem convex_measure_eq_lem_3562 : IsMatrixDetIntegralExistsPred := by
  intro g τ hτ
  obtain ⟨P, μ, hP, rfl⟩ := matrix_det_exists_lem_2 hτ
  set CoreArithmeticNs3006 := P.map ofRealHom with hPc
  set w : Fin g → ℂ := fun j => -(I * ((μ j : ℂ) + I)) with hw
  set b : Fin g → ℂ := fun j => (Real.pi : ℂ) * w j with hb
  have h_step_hyp_37714 : ∀ j, (μ j : ℂ) + I ≠ 0 := fun j h => by
    simpa using congrArg Complex.im h
  have hw0 : ∀ j, w j ≠ 0 := fun j => neg_ne_zero.mpr (mul_ne_zero I_ne_zero (h_step_hyp_37714 j))
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h_lt_hyp_914 : ∀ j, 0 < (b j).re := fun j => by
    simp [hb, hw, mul_add, Real.pi_pos]
  have h_det_hyp_36 : CoreArithmeticNs3006.det = (P.det : ℂ) := (RingHom.map_det ofRealHom P).symm
  have h_le_hyp_15132 : ∀ z : ℂ, (z ^ (1 / 2 : ℂ)) ^ 2 = z := fun z => by
    rw [← cpow_nat_mul]; norm_num
  refine ⟨((|P.det| : ℝ) : ℂ) * ∏ j, ((Real.pi / b j) ^ (1 / 2 : ℂ))⁻¹, ?_, ?_⟩
  · have hneg : -(I • (CoreArithmeticNs3006ᵀ * diagonal (fun j => (μ j : ℂ) + I) * CoreArithmeticNs3006)) =
        CoreArithmeticNs3006ᵀ * diagonal w * CoreArithmeticNs3006 := by
      have h_deg_hyp_22 : diagonal w = -(I • diagonal (fun j => (μ j : ℂ) + I)) := by
        ext i j
        by_cases h : i = j
        · subst h; simp [hw]
        · simp [diagonal_apply_ne _ h]
      rw [h_deg_hyp_22, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hneg, det_mul, det_mul, det_transpose, det_diagonal, h_det_hyp_36, mul_pow, ← Finset.prod_pow]
    simp only [inv_pow, h_le_hyp_15132, hb, div_mul_cancel_left₀ hpi, inv_inv]
    rw [← ofReal_pow, sq_abs, ofReal_pow]
    ring
  · intro ξ
    set h_step_hyp_54004 : Fin g → ℂ := fun j => (ξ j : ℂ) with h_step_hyp_35494
    set η := (CoreArithmeticNs3006ᵀ)⁻¹ *ᵥ h_step_hyp_54004 with hη
    set c : Fin g → ℂ := fun j => -(2 * Real.pi * I * η j) with hc
    have h_det_hyp_12 : IsUnit CoreArithmeticNs3006ᵀ.det := by
      rw [det_transpose, h_det_hyp_36]
      exact isUnit_iff_ne_zero.mpr (ofReal_ne_zero.mpr hP)
    have hy : ∀ x : Fin g → ℝ,
        (fun j => ((P *ᵥ x) j : ℂ)) = CoreArithmeticNs3006 *ᵥ (fun j => (x j : ℂ)) := fun x => by
      funext j
      exact RingHom.map_mulVec ofRealHom P x j
    have matrixLinearDef_1242 : ∀ x : Fin g → ℝ,
        (fun j => (x j : ℂ)) ⬝ᵥ h_step_hyp_54004 = (fun j => ((P *ᵥ x) j : ℂ)) ⬝ᵥ η := fun x => by
      rw [hy, hη, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul,
        mul_nonsing_inv _ h_det_hyp_12, vecMul_one]
    have h_step_hyp_34564 : ∀ x : Fin g → ℝ, (fun j => (x j : ℂ)) ⬝ᵥ
        (CoreArithmeticNs3006ᵀ * diagonal (fun j => (μ j : ℂ) + I) * CoreArithmeticNs3006) *ᵥ (fun j => (x j : ℂ)) =
          ∑ j, ((μ j : ℂ) + I) * ((P *ᵥ x) j : ℂ) ^ 2 := fun x => by
      rw [convex_measure_eq_of_matrix_lem_52, ← hy]
      simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]
    set G : (Fin g → ℝ) → ℂ := fun v => cexp (-∑ j, b j * (v j : ℂ) ^ 2 + ∑ j, c j * v j)
      with hG
    have h_cont_hyp_150 : Continuous G := by fun_prop
    have hint : ∀ x : Fin g → ℝ,
        cexp (Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ
          (CoreArithmeticNs3006ᵀ * diagonal (fun j => (μ j : ℂ) + I) * CoreArithmeticNs3006) *ᵥ fun j => (x j : ℂ)) -
          2 * Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ h_step_hyp_54004)) = G (P *ᵥ x) := fun x => by
      rw [h_step_hyp_34564 x, matrixLinearDef_1242 x, hG]
      congr 1
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hb, hw, hc]
      ring
    simp_rw [hint]
    rw [det_abs_eq_of_cont_matrix_lem hP h_cont_hyp_150, hG, GaussianFourier.integral_cexp_neg_sum_mul_add h_lt_hyp_914 c]
    have h_le_hyp_11274 : (diagonal fun j => (μ j : ℂ) + I)⁻¹ = diagonal fun j => ((μ j : ℂ) + I)⁻¹ := by
      refine inv_eq_left_inv ?_
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext j
      exact inv_mul_cancel₀ (h_step_hyp_37714 j)
    have matrix_linear_eq_lem_5150 : h_step_hyp_54004 ⬝ᵥ (CoreArithmeticNs3006ᵀ * diagonal (fun j => (μ j : ℂ) + I) * CoreArithmeticNs3006)⁻¹ *ᵥ h_step_hyp_54004 =
        ∑ j, ((μ j : ℂ) + I)⁻¹ * η j ^ 2 := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, h_le_hyp_11274, ← Matrix.mul_assoc,
        show CoreArithmeticNs3006⁻¹ = ((CoreArithmeticNs3006ᵀ)⁻¹)ᵀ by rw [← transpose_nonsing_inv, transpose_transpose],
        convex_measure_eq_of_matrix_lem_52, ← hη]
      simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]
    have h_abs_hyp_36 : ∀ j, c j ^ 2 / (4 * b j) = -(Real.pi * I * (((μ j : ℂ) + I)⁻¹ * η j ^ 2)) := by
      intro j
      simp only [hb, hw, hc]
      field_simp
      ring
    rw [matrix_linear_eq_lem_5150, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_congr rfl fun j _ => h_abs_hyp_36 j,
      Complex.exp_sum, Finset.prod_mul_distrib, mul_inv, Finset.prod_inv_distrib, inv_inv,
      Complex.real_smul, ofReal_inv, mul_assoc]

end Arithmetic2.AbelianHeights
