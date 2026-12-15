import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsNs994

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

variable {g : ℕ}

private lemma matrix_le_lem_80 (i j : Fin g) : ∃ p : complexAnalyticDef_106 g, ∀ y : complexAnalyticDef_90 g, sym y i j = y p := by
  by_cases h : i ≤ j
  · exact ⟨⟨(i, j), h⟩, fun y => by simp [sym, h]⟩
  · exact ⟨⟨(j, i), le_of_not_ge h⟩, fun y => by simp [sym, h]⟩

private def matrixDef_654 (y : complexAnalyticDef_90 g) : Matrix (PolynomialRingsNs1822 g) (Fin g) ℝ :=
  fromRows ((sym y).map re) (1 : Matrix (Fin g) (Fin g) ℝ)

private def matrixDerivDef_2 (y : complexAnalyticDef_90 g) : Matrix (PolynomialRingsNs1822 g) (Fin g) ℝ :=
  fromRows ((sym y).map im) (0 : Matrix (Fin g) (Fin g) ℝ)

private lemma deriv_eq_lem_366 (p : complexAnalyticDef_106 g) (v u : complexAnalyticDef_90 g) :
    fderiv ℝ (fun y : complexAnalyticDef_90 g => (y p).re) v u = (u p).re := by
  have h : (fun y : complexAnalyticDef_90 g => (y p).re) = ⇑(reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h, ContinuousLinearMap.fderiv]; simp

private lemma deriv_eq_lem_678 (p : complexAnalyticDef_106 g) (v u : complexAnalyticDef_90 g) :
    fderiv ℝ (fun y : complexAnalyticDef_90 g => (y p).im) v u = (u p).im := by
  have h : (fun y : complexAnalyticDef_90 g => (y p).im) = ⇑(imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h, ContinuousLinearMap.fderiv]; simp

private lemma analytic_eq_lem_10 (p : complexAnalyticDef_106 g) (s : Set (complexAnalyticDef_90 g)) :
    AnalyticOnNhd ℝ (fun y : complexAnalyticDef_90 g => (y p).re) s := by
  have h : (fun y : complexAnalyticDef_90 g => (y p).re) = ⇑(reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h]; exact ContinuousLinearMap.analyticOnNhd _ s

private lemma analytic_eq_lem_18 (p : complexAnalyticDef_106 g) (s : Set (complexAnalyticDef_90 g)) :
    AnalyticOnNhd ℝ (fun y : complexAnalyticDef_90 g => (y p).im) s := by
  have h : (fun y : complexAnalyticDef_90 g => (y p).im) = ⇑(imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h]; exact ContinuousLinearMap.analyticOnNhd _ s

private lemma abs_eq_lem_1050 (s : Set (complexAnalyticDef_90 g)) : IsAnalyticMatrixMatrixEqPred ℝ (matrixDef_654 (g := g)) s := by
  intro i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := matrix_le_lem_80 i j
    simpa [matrixDef_654, hp] using analytic_eq_lem_10 p s
  · simpa [matrixDef_654] using analyticOnNhd_const

private lemma abs_eq_lem_1070 (s : Set (complexAnalyticDef_90 g)) : IsAnalyticMatrixMatrixEqPred ℝ (matrixDerivDef_2 (g := g)) s := by
  intro i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := matrix_le_lem_80 i j
    simpa [matrixDerivDef_2, hp] using analytic_eq_lem_18 p s
  · simpa [matrixDerivDef_2] using analyticOnNhd_const

private lemma matrix_eq_lem_950 (v u : complexAnalyticDef_90 g) :
    convexMeasureDef_96 ℝ matrixDef_654 v u = fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := matrix_le_lem_80 i j
    simp [convexMeasureDef_96, matrixDef_654, hp, deriv_eq_lem_366]
  · simp [convexMeasureDef_96, matrixDef_654]

private lemma matrix_eq_lem_538 (v u : complexAnalyticDef_90 g) :
    convexMeasureDef_96 ℝ matrixDerivDef_2 v u = fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := matrix_le_lem_80 i j
    simp [convexMeasureDef_96, matrixDerivDef_2, hp, deriv_eq_lem_678]
  · simp [convexMeasureDef_96, matrixDerivDef_2]

private lemma complex_analytic_eq_of_matrix_lem_34 {m n : Type} {F G : complexAnalyticDef_90 g → Matrix m n ℝ} {v : complexAnalyticDef_90 g} (h : F =ᶠ[𝓝 v] G)
    (u : complexAnalyticDef_90 g) : convexMeasureDef_96 ℝ F v u = convexMeasureDef_96 ℝ G v u := by
  ext i j
  simp only [convexMeasureDef_96, of_apply]
  rw [Filter.EventuallyEq.fderiv_eq (h.mono fun y hy => congrFun (congrFun hy i) j)]

private lemma complex_analytic_eq_of_matrix_lem_4 {m n : Type} (F : complexAnalyticDef_90 g → Matrix m n ℝ) (v u : complexAnalyticDef_90 g) :
    convexMeasureDef_96 ℝ (fun y => -F y) v u = -convexMeasureDef_96 ℝ F v u := by
  ext i j
  simp only [convexMeasureDef_96, of_apply, Matrix.neg_apply]
  rw [fderiv_fun_neg]
  rfl

private lemma matrix_eq_zero_lem_218 {m n : Type} (c : Matrix m n ℝ) (v u : complexAnalyticDef_90 g) :
    convexMeasureDef_96 ℝ (fun _ : complexAnalyticDef_90 g => c) v u = 0 := by
  ext i j
  simp [convexMeasureDef_96]

private lemma abs_lt_lem_110 (y : complexAnalyticDef_90 g) : (fromRows (sym y) (1 : ArtinGaloisNs1088 g)).map re = matrixDef_654 y := by
  ext i j
  rcases i with i | i <;> simp [matrixDef_654, one_apply, apply_ite]

private lemma matrix_abs_lt_lem_24 (y : complexAnalyticDef_90 g) : (fromRows (sym y) (1 : ArtinGaloisNs1088 g)).map im = matrixDerivDef_2 y := by
  ext i j
  rcases i with i | i <;> simp [matrixDerivDef_2, one_apply, apply_ite]

private lemma complex_analytic_eq_of_matrix_lem_24 {m n : Type} [Fintype m] (J : Matrix (PolynomialRingsNs1822 g) m ℝ) (M : Matrix m n ℂ) :
    (J.map ofReal * M).map re = J * M.map re := by
  ext i j
  simp [mul_apply, re_sum]

private lemma complex_analytic_eq_of_matrix_lem_12 {m n : Type} [Fintype m] (J : Matrix (PolynomialRingsNs1822 g) m ℝ) (M : Matrix m n ℂ) :
    (J.map ofReal * M).map im = J * M.map im := by
  ext i j
  simp [mul_apply, im_sum]

private lemma complex_analytic_eq_lem_174 (y : complexAnalyticDef_90 g) (J : AbelianHeightsNs14 g ℝ) (h : IsSubmoduleEqPred8 (sym y) J) :
    J * matrixDef_654 y = -matrixDerivDef_2 y ∧ J * matrixDerivDef_2 y = matrixDef_654 y := by
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg (fun M => M.map re) h
  have core_arithmetic_eq_of_has_deriv_lem := congrArg (fun M => M.map im) h
  simp only [complex_analytic_eq_of_matrix_lem_24, complex_analytic_eq_of_matrix_lem_12, abs_lt_lem_110, matrix_abs_lt_lem_24] at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
  constructor
  · rw [core_arithmetic_eq_of_has_deriv_lem_2]; ext i j; simp [← matrix_abs_lt_lem_24]
  · rw [core_arithmetic_eq_of_has_deriv_lem]; ext i j; simp [← abs_lt_lem_110]

private lemma matrix_eq_lem_1642 (w : complexAnalyticDef_90 g) :
    fromRows ((sym (I • w)).map re) (0 : Matrix (Fin g) (Fin g) ℝ) =
      -fromRows ((sym w).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := matrix_le_lem_80 i j
    simp [hp]
  · simp

private lemma matrix_eq_lem_2508 (w : complexAnalyticDef_90 g) :
    fromRows ((sym (I • w)).map im) (0 : Matrix (Fin g) (Fin g) ℝ) =
      fromRows ((sym w).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := matrix_le_lem_80 i j
    simp [hp]
  · simp

theorem complex_analytic_eq_lem_388 : IsComplexAnalyticEqPred50 := by
  intro val_fld_4958 hJ1 val_fld_5744 g v core_arithmetic_eq_lem_15176 w
  obtain ⟨hopen, h_step_hyp_3056, -⟩ := val_fld_5744 g
  have hnhds : ArtinGaloisNs2080 g ∈ 𝓝 v := hopen.mem_nhds core_arithmetic_eq_lem_15176
  have mvpoly_poly_tot_deg_le_lem_206 := (val_fld_4958 ℝ (complexAnalyticDef_90 g) (ArtinGaloisNs2080 g)).1
  have h_step_hyp_33976 : ∀ u, convexMeasureDef_96 ℝ (fun y => IsAbsExistsPred380 y * matrixDef_654 y) v u =
      convexMeasureDef_96 ℝ IsAbsExistsPred380 v u * matrixDef_654 v + IsAbsExistsPred380 v * convexMeasureDef_96 ℝ matrixDef_654 v u := fun u =>
    (mvpoly_poly_tot_deg_le_lem_206 (PolynomialRingsNs1822 g) (PolynomialRingsNs1822 g) (Fin g) IsAbsExistsPred380 matrixDef_654 h_step_hyp_3056 (abs_eq_lem_1050 _)).2 v core_arithmetic_eq_lem_15176 u
  have h_step_hyp_23642 : ∀ u, convexMeasureDef_96 ℝ (fun y => IsAbsExistsPred380 y * matrixDerivDef_2 y) v u =
      convexMeasureDef_96 ℝ IsAbsExistsPred380 v u * matrixDerivDef_2 v + IsAbsExistsPred380 v * convexMeasureDef_96 ℝ matrixDerivDef_2 v u := fun u =>
    (mvpoly_poly_tot_deg_le_lem_206 (PolynomialRingsNs1822 g) (PolynomialRingsNs1822 g) (Fin g) IsAbsExistsPred380 matrixDerivDef_2 h_step_hyp_3056 (abs_eq_lem_1070 _)).2 v core_arithmetic_eq_lem_15176 u
  have h_step_hyp_2348 : convexMeasureDef_96 ℝ (fun y => IsAbsExistsPred380 y * IsAbsExistsPred380 y) v w = convexMeasureDef_96 ℝ IsAbsExistsPred380 v w * IsAbsExistsPred380 v + IsAbsExistsPred380 v * convexMeasureDef_96 ℝ IsAbsExistsPred380 v w :=
    (mvpoly_poly_tot_deg_le_lem_206 (PolynomialRingsNs1822 g) (PolynomialRingsNs1822 g) (PolynomialRingsNs1822 g) IsAbsExistsPred380 IsAbsExistsPred380 h_step_hyp_3056 h_step_hyp_3056).2 v core_arithmetic_eq_lem_15176 w
  have h_step_hyp_41838 : (fun y => IsAbsExistsPred380 y * matrixDef_654 y) =ᶠ[𝓝 v] fun y => -matrixDerivDef_2 y :=
    Filter.mem_of_superset hnhds fun y hy => (complex_analytic_eq_lem_174 y (IsAbsExistsPred380 y) (hJ1 g (sym y) hy).1).1
  have h_eq_hyp_8530 : (fun y => IsAbsExistsPred380 y * matrixDerivDef_2 y) =ᶠ[𝓝 v] matrixDef_654 :=
    Filter.mem_of_superset hnhds fun y hy => (complex_analytic_eq_lem_174 y (IsAbsExistsPred380 y) (hJ1 g (sym y) hy).1).2
  have h_eq_hyp_1664 : (fun y => IsAbsExistsPred380 y * IsAbsExistsPred380 y) =ᶠ[𝓝 v] fun _ => (-1 : AbelianHeightsNs14 g ℝ) :=
    Filter.mem_of_superset hnhds fun y hy => (hJ1 g (sym y) hy).2.1.1
  have polynomial_rings_exists_lem_332 : ∀ u, -fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) = convexMeasureDef_96 ℝ IsAbsExistsPred380 v u * matrixDef_654 v +
      IsAbsExistsPred380 v * fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
    intro u
    have h := h_step_hyp_33976 u
    rw [complex_analytic_eq_of_matrix_lem_34 h_step_hyp_41838, complex_analytic_eq_of_matrix_lem_4, matrix_eq_lem_538, matrix_eq_lem_950] at h
    exact h
  have h_step_hyp_22164 : ∀ u, fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) = convexMeasureDef_96 ℝ IsAbsExistsPred380 v u * matrixDerivDef_2 v +
      IsAbsExistsPred380 v * fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
    intro u
    have h := h_step_hyp_23642 u
    rw [complex_analytic_eq_of_matrix_lem_34 h_eq_hyp_8530, matrix_eq_lem_538, matrix_eq_lem_950] at h
    exact h
  have h_le_hyp_4674 : IsAbsExistsPred380 v * IsAbsExistsPred380 v = -1 := (hJ1 g (sym v) core_arithmetic_eq_lem_15176).2.1.1
  have h1 := polynomial_rings_exists_lem_332 w
  have h2 := h_step_hyp_22164 w
  have h3 := polynomial_rings_exists_lem_332 (I • w)
  have h4 := h_step_hyp_22164 (I • w)
  rw [matrix_eq_lem_1642, matrix_eq_lem_2508] at h3 h4
  set J := IsAbsExistsPred380 v
  set D := convexMeasureDef_96 ℝ IsAbsExistsPred380 v w
  set E := convexMeasureDef_96 ℝ IsAbsExistsPred380 v (I • w)
  set A := fromRows ((sym w).map re) (0 : Matrix (Fin g) (Fin g) ℝ)
  set B := fromRows ((sym w).map im) (0 : Matrix (Fin g) (Fin g) ℝ)
  have kX : (E + J * D) * matrixDef_654 v = 0 := by
    calc (E + J * D) * matrixDef_654 v = E * matrixDef_654 v + J * (D * matrixDef_654 v) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = (-A - J * -B) + J * (-B - J * A) := by
          rw [eq_sub_of_add_eq h3.symm, eq_sub_of_add_eq h1.symm]
      _ = 0 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc J J A, h_le_hyp_4674]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.one_mul]
          abel
  have kY : (E + J * D) * matrixDerivDef_2 v = 0 := by
    calc (E + J * D) * matrixDerivDef_2 v = E * matrixDerivDef_2 v + J * (D * matrixDerivDef_2 v) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = (-B - J * A) + J * (A - J * B) := by
          rw [eq_sub_of_add_eq h4.symm, eq_sub_of_add_eq h2.symm]
      _ = 0 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc J J B, h_le_hyp_4674]
          simp only [Matrix.neg_mul, Matrix.one_mul]
          abel
  have hz : (E + J * D).map ofReal * fromRows (sym v) (1 : ArtinGaloisNs1088 g) = 0 := by
    ext i j
    apply Complex.ext
    · have h := congrFun (congrFun (complex_analytic_eq_of_matrix_lem_24 (E + J * D) (fromRows (sym v) (1 : ArtinGaloisNs1088 g))) i) j
      rw [abs_lt_lem_110, kX] at h
      simpa using h
    · have h := congrFun (congrFun (complex_analytic_eq_of_matrix_lem_12 (E + J * D) (fromRows (sym v) (1 : ArtinGaloisNs1088 g))) i) j
      rw [matrix_abs_lt_lem_24, kY] at h
      simpa using h
  refine ⟨eq_neg_of_add_eq_zero_left ((hJ1 g (sym v) core_arithmetic_eq_lem_15176).2.2 _ hz), ?_⟩
  have hD : D * J + J * D = 0 := by
    rw [← h_step_hyp_2348, complex_analytic_eq_of_matrix_lem_34 h_eq_hyp_1664, matrix_eq_zero_lem_218]
  simpa [pp, LinearMap.mem_ker] using hD

end MatrixLinearNs2372.MatrixLinearNs1428
