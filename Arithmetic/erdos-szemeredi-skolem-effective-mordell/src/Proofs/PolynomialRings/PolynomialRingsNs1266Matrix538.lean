import Proofs.AbelianHeights.MatrixLinearNs2836VectorMatrixLinearNs2306
import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart3

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1266
open MvPolynomial Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ}

def matrixDef_538 (c : CoreArithmeticNs3768 g M) : Fin g → ℝ := fun j => ((c.1 j : ℕ) : ℝ) / M

def mvpolyPolyMatrixDef_152 (c : CoreArithmeticNs3768 g M) : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M

def mvpolyPolyDef_718 (τ : Matrix (Fin g) (Fin g) ℂ) (a a' : Fin g → ℝ) (b b' : Fin g → ℂ) (P : MvPolynomial (Fin g) ℂ)
    (z : Fin g → ℂ) : ℂ := ∑' n : (Fin g → ℤ) × (Fin g → ℤ),
  eval (fun j => ((n.1 j + a j : ℝ) : ℂ) + I * ((n.2 j + a' j : ℝ) : ℂ)) P *
    matrixDef_738 τ (z + b) (fun j => n.1 j + a j) * matrixDef_738 τ (I • z + b') (fun j => n.2 j + a' j)

theorem exp_norm_le_of_mvpoly_poly_lem (P : MvPolynomial (Fin g) ℂ) : ∃ K D : ℝ, 0 ≤ K ∧ 0 ≤ D ∧
    ∀ w : Fin g → ℂ, ‖eval w P‖ ≤ K * Real.exp (D * ∑ j, ‖w j‖) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, 0, norm_nonneg _, le_rfl, fun w => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨K, D, K0, CoreArithmeticNs646, h⟩ := hP
    obtain ⟨K', D', h_step_hyp_3624, h_eq_hyp_8604, h'⟩ := hQ
    refine ⟨K + K', max D D', by positivity, le_max_of_le_left CoreArithmeticNs646, fun w => ?_⟩
    have s0 : 0 ≤ ∑ j, ‖w j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have e1 : Real.exp (D * ∑ j, ‖w j‖) ≤ Real.exp (max D D' * ∑ j, ‖w j‖) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) s0)
    have e2 : Real.exp (D' * ∑ j, ‖w j‖) ≤ Real.exp (max D D' * ∑ j, ‖w j‖) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) s0)
    rw [eval_add]
    calc ‖eval w P + eval w Q‖ ≤ ‖eval w P‖ + ‖eval w Q‖ := norm_add_le _ _
      _ ≤ K * Real.exp (max D D' * ∑ j, ‖w j‖) + K' * Real.exp (max D D' * ∑ j, ‖w j‖) :=
        add_le_add ((h w).trans (mul_le_mul_of_nonneg_left e1 K0))
          ((h' w).trans (mul_le_mul_of_nonneg_left e2 h_step_hyp_3624))
      _ = _ := by ring
  | mul_X P j hP =>
    obtain ⟨K, D, K0, CoreArithmeticNs646, h⟩ := hP
    refine ⟨K, D + 1, K0, by linarith, fun w => ?_⟩
    have hj : ‖w j‖ ≤ Real.exp (∑ i, ‖w i‖) := by
      have := Finset.single_le_sum (f := fun i => ‖w i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      linarith [Real.add_one_le_exp (∑ i, ‖w i‖)]
    rw [eval_mul, eval_X, norm_mul, add_mul, one_mul, Real.exp_add, ← mul_assoc]
    exact mul_le_mul (h w) hj (norm_nonneg _) (by positivity)

theorem exp_norm_abs_eq_lem (hτ : Siegel τ) (a : Fin g → ℝ) (z : Fin g → ℂ) (R : ℝ) :
    Summable fun n : Fin g → ℤ =>
      ‖matrixDef_738 τ z fun j => n j + a j‖ * Real.exp (R * ∑ j, |(n j : ℝ) + a j|) := by
  obtain ⟨δ, hδ, hY⟩ := hτ.sum_le_of_matrix_lem_22
  refine (exp_norm_eq_of_matrix_sum_lem 0 hδ hY a z R).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have h0 : 0 ≤ Real.pi * δ / 2 * ∑ j, ((n j : ℝ) + a j) ^ 2 := by positivity
  simp only [matrixDef_272, Multiset.map_zero, Multiset.prod_zero, norm_one, one_mul]
  gcongr
  linarith

theorem exp_norm_eq_of_mvpoly_poly_lem_2 (hτ : Siegel τ) (P : MvPolynomial (Fin g) ℂ) (a a' : Fin g → ℝ) (z z' : Fin g → ℂ) (R : ℝ) :
    Summable fun n : (Fin g → ℤ) × (Fin g → ℤ) =>
      ‖eval (fun j => ((n.1 j + a j : ℝ) : ℂ) + I * ((n.2 j + a' j : ℝ) : ℂ)) P‖ *
        ‖matrixDef_738 τ z fun j => n.1 j + a j‖ * ‖matrixDef_738 τ z' fun j => n.2 j + a' j‖ *
          Real.exp (R * (∑ j, |(n.1 j : ℝ) + a j| + ∑ j, |(n.2 j : ℝ) + a' j|)) := by
  obtain ⟨K, D, K0, CoreArithmeticNs646, hK⟩ := exp_norm_le_of_mvpoly_poly_lem P
  have h := ((exp_norm_abs_eq_lem hτ a z (D + R)).mul_of_nonneg
    (exp_norm_abs_eq_lem hτ a' z' (D + R)) (fun n => by simp only [Pi.zero_apply]; positivity)
      fun n => by simp only [Pi.zero_apply]; positivity).mul_left K
  refine h.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hw : ∑ j, ‖((n.1 j + a j : ℝ) : ℂ) + I * ((n.2 j + a' j : ℝ) : ℂ)‖ ≤
      ∑ j, |(n.1 j : ℝ) + a j| + ∑ j, |(n.2 j : ℝ) + a' j| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := (hK (fun j => ((n.1 j + a j : ℝ) : ℂ) + I * ((n.2 j + a' j : ℝ) : ℂ))).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hw CoreArithmeticNs646)) K0)
  have e : Real.exp (D * (∑ j, |(n.1 j : ℝ) + a j| + ∑ j, |(n.2 j : ℝ) + a' j|)) *
      Real.exp (R * (∑ j, |(n.1 j : ℝ) + a j| + ∑ j, |(n.2 j : ℝ) + a' j|)) =
      Real.exp ((D + R) * ∑ j, |(n.1 j : ℝ) + a j|) * Real.exp ((D + R) * ∑ j, |(n.2 j : ℝ) + a' j|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc _ ≤ K * Real.exp (D * (∑ j, |(n.1 j : ℝ) + a j| + ∑ j, |(n.2 j : ℝ) + a' j|)) *
        ‖matrixDef_738 τ z fun j => n.1 j + a j‖ * ‖matrixDef_738 τ z' fun j => n.2 j + a' j‖ *
          Real.exp (R * (∑ j, |(n.1 j : ℝ) + a j| + ∑ j, |(n.2 j : ℝ) + a' j|)) := by gcongr
    _ = _ := by
      linear_combination (K * ‖matrixDef_738 τ z fun j => n.1 j + a j‖ * ‖matrixDef_738 τ z' fun j => n.2 j + a' j‖) * e

theorem polynomial_rings_eq_of_mvpoly_poly_lem_992 (hτ : Siegel τ) (P : MvPolynomial (Fin g) ℂ) (a a' : Fin g → ℝ) (z z' : Fin g → ℂ) :
    Summable fun n : (Fin g → ℤ) × (Fin g → ℤ) =>
      eval (fun j => ((n.1 j + a j : ℝ) : ℂ) + I * ((n.2 j + a' j : ℝ) : ℂ)) P *
        matrixDef_738 τ z (fun j => n.1 j + a j) * matrixDef_738 τ z' (fun j => n.2 j + a' j) :=
  Summable.of_norm ((exp_norm_eq_of_mvpoly_poly_lem_2 hτ P a a' z z' 0).congr fun n => by simp [norm_mul])

theorem polynomial_rings_eq_of_mvpoly_poly_lem_876 (hτ : Siegel τ) (a a' : Fin g → ℝ) (b b' : Fin g → ℂ) (P Q : MvPolynomial (Fin g) ℂ)
    (z : Fin g → ℂ) : mvpolyPolyDef_718 τ a a' b b' (P + Q) z = mvpolyPolyDef_718 τ a a' b b' P z + mvpolyPolyDef_718 τ a a' b b' Q z := by
  rw [mvpolyPolyDef_718, mvpolyPolyDef_718, mvpolyPolyDef_718, ← (polynomial_rings_eq_of_mvpoly_poly_lem_992 hτ P a a' _ _).tsum_add
    (polynomial_rings_eq_of_mvpoly_poly_lem_992 hτ Q a a' _ _)]
  exact tsum_congr fun n => by rw [eval_add]; ring

theorem polynomial_rings_eq_lem_6442 (a a' : Fin g → ℝ) (b b' : Fin g → ℂ) (x : ℂ) (z : Fin g → ℂ) :
    mvpolyPolyDef_718 τ a a' b b' (C x) z = x * mvpolyPolyDef_718 τ a a' b b' 1 z := by
  rw [mvpolyPolyDef_718, mvpolyPolyDef_718, ← tsum_mul_left]
  exact tsum_congr fun n => by rw [eval_C, map_one]; ring

theorem polynomial_rings_eq_lem_5454 (hτ : Siegel τ) (a a' : Fin g → ℝ) (b b' : Fin g → ℂ) (z : Fin g → ℂ) :
    mvpolyPolyDef_718 τ a a' b b' 1 z = matrixSumMatrixDef_30 0 τ a (z + b) * matrixSumMatrixDef_30 0 τ a' (I • z + b') := by
  rw [matrixSumMatrixDef_30, matrixSumMatrixDef_30, tsum_mul_tsum_of_summable_norm (norm_eq_of_matrix_lem_6 0 hτ a _)
    (norm_eq_of_matrix_lem_6 0 hτ a' _), mvpolyPolyDef_718]
  exact tsum_congr fun n => by simp [matrixDef_272]

theorem has_deriv_sum_eq_of_mvpoly_poly_lem_2 (hτ : Siegel τ) (a a' : Fin g → ℝ) (b b' : Fin g → ℂ) (P : MvPolynomial (Fin g) ℂ)
    (z v : Fin g → ℂ) : HasDerivAt (fun t : ℂ => mvpolyPolyDef_718 τ a a' b b' P (z + t • v))
      (2 * Real.pi * I * mvpolyPolyDef_718 τ a a' b b' (P * ∑ j, C (v j) * X j) z) 0 := by
  let w : (Fin g → ℤ) × (Fin g → ℤ) → Fin g → ℂ := fun n j => ((n.1 j + a j : ℝ) : ℂ) + I * ((n.2 j + a' j : ℝ) : ℂ)
  let A : (Fin g → ℤ) × (Fin g → ℤ) → ℂ := fun n => eval (w n) P * matrixDef_738 τ (z + b) (fun j => n.1 j + a j) *
    matrixDef_738 τ (I • z + b') (fun j => n.2 j + a' j)
  let c : (Fin g → ℤ) × (Fin g → ℤ) → ℂ := fun n => 2 * Real.pi * I * ∑ j, v j * w n j
  have hf : (fun t : ℂ => mvpolyPolyDef_718 τ a a' b b' P (z + t • v)) = fun t => ∑' n, A n * exp (c n * t) := by
    funext t
    refine tsum_congr fun n => ?_
    have e1 : z + t • v + b = (z + b) + t • v := by abel
    have e2 : I • (z + t • v) + b' = (I • z + b') + t • (I • v) := by rw [smul_add, smul_comm]; abel
    have matrix_linear_eq_lem_9940 : c n * t = 2 * Real.pi * I * ((fun j => (((n.1 j : ℝ) + a j : ℝ) : ℂ)) ⬝ᵥ v) * t +
        2 * Real.pi * I * ((fun j => (((n.2 j : ℝ) + a' j : ℝ) : ℂ)) ⬝ᵥ (I • v)) * t := by
      simp only [c, w, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2, combinatorics_graph_eq_of_matrix_lem_122, combinatorics_graph_eq_of_matrix_lem_122, matrix_linear_eq_lem_9940, exp_add]
    simp only [A]
    ring
  have hw (n : (Fin g → ℤ) × (Fin g → ℤ)) : ‖c n‖ ≤
      2 * Real.pi * ‖v‖ * (∑ j, |(n.1 j : ℝ) + a j| + ∑ j, |(n.2 j : ℝ) + a' j|) := by
    have h1 : ‖∑ j, v j * w n j‖ ≤ ‖v‖ * (∑ j, |(n.1 j : ℝ) + a j| + ∑ j, |(n.2 j : ℝ) + a' j|) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      refine mul_le_mul (norm_le_pi_norm v j) ((norm_add_le _ _).trans (le_of_eq ?_)) (norm_nonneg _)
        (norm_nonneg _)
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
    have h2 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_two, mul_one]
    simp only [c]
    rw [norm_mul, h2, mul_assoc (2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hu : Summable fun n => ‖A n‖ * ‖c n‖ * Real.exp ((‖(0 : ℂ)‖ + 1) * ‖c n‖) := by
    refine (exp_norm_eq_of_mvpoly_poly_lem_2 hτ P a a' (z + b) (I • z + b') (2 * (2 * Real.pi * ‖v‖))).of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le) fun n => ?_
    have k : ‖c n‖ * Real.exp ((‖(0 : ℂ)‖ + 1) * ‖c n‖) ≤ Real.exp (2 * (2 * Real.pi * ‖v‖) *
        (∑ j, |(n.1 j : ℝ) + a j| + ∑ j, |(n.2 j : ℝ) + a' j|)) := by
      rw [norm_zero, zero_add, one_mul]
      calc ‖c n‖ * Real.exp ‖c n‖ ≤ Real.exp ‖c n‖ * Real.exp ‖c n‖ := by
            gcongr
            linarith [Real.add_one_le_exp ‖c n‖]
        _ = Real.exp (2 * ‖c n‖) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have := hw n
          nlinarith
    simp only [A, norm_mul]
    calc _ = ‖eval (w n) P‖ * ‖matrixDef_738 τ (z + b) fun j => (n.1 j : ℝ) + a j‖ *
          ‖matrixDef_738 τ (I • z + b') fun j => (n.2 j : ℝ) + a' j‖ *
            (‖c n‖ * Real.exp ((‖(0 : ℂ)‖ + 1) * ‖c n‖)) := by ring
      _ ≤ _ := by gcongr
  have h0 : Summable fun n => A n * exp (c n * 0) := by
    simp only [mul_zero, exp_zero, mul_one]
    exact polynomial_rings_eq_of_mvpoly_poly_lem_992 hτ P a a' (z + b) (I • z + b')
  rw [hf]
  refine (has_deriv_sum_eq_of_exp_norm_lem A c 0 one_pos hu h0).congr_deriv ?_
  rw [mvpolyPolyDef_718, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [A, c, mul_zero, exp_zero, mul_one, eval_mul, map_sum, eval_C, eval_X, w]
  ring

theorem sum_eq_of_mvpoly_poly_lem_46 (hτ : Siegel τ) (hτ' : Siegel τ') {a a' p p' : Fin g → ℝ} {b b' q q' : Fin g → ℂ}
    (A : Matrix (Fin g) (Fin g) ℂ) (K : ℂ)
    (h : ∀ z, mvpolyPolyDef_718 τ a a' b b' 1 z = K * mvpolyPolyDef_718 τ' p p' q q' 1 (A *ᵥ z)) (P : MvPolynomial (Fin g) ℂ)
    (z : Fin g → ℂ) : mvpolyPolyDef_718 τ a a' b b' P z =
      K * mvpolyPolyDef_718 τ' p p' q q' (aeval (fun j => ∑ i, X i * C (A i j)) P) (A *ᵥ z) := by
  induction P using MvPolynomial.induction_on generalizing z with
  | C x =>
    rw [polynomial_rings_eq_lem_6442, h, aeval_C, MvPolynomial.algebraMap_eq, polynomial_rings_eq_lem_6442]
    ring
  | add P Q hP hQ => rw [map_add, polynomial_rings_eq_of_mvpoly_poly_lem_876 hτ, polynomial_rings_eq_of_mvpoly_poly_lem_876 hτ', hP, hQ]; ring
  | mul_X P j hP =>
    have h1 := has_deriv_sum_eq_of_mvpoly_poly_lem_2 hτ a a' b b' P z (Pi.single j 1)
    have h2 := (has_deriv_sum_eq_of_mvpoly_poly_lem_2 hτ' p p' q q' (aeval (fun j => ∑ i, X i * C (A i j)) P) (A *ᵥ z)
      (A *ᵥ Pi.single j 1)).const_mul K
    have e : (fun t : ℂ => mvpolyPolyDef_718 τ a a' b b' P (z + t • Pi.single j 1)) = fun t =>
        K * mvpolyPolyDef_718 τ' p p' q q' (aeval (fun j => ∑ i, X i * C (A i j)) P) (A *ᵥ z + t • (A *ᵥ Pi.single j 1)) := by
      funext t
      rw [hP, mulVec_add, mulVec_smul]
    rw [e] at h1
    have h3 := h1.unique h2
    have linear_recurrence_eq_lem_486 : (∑ i, C ((Pi.single j (1 : ℂ) : Fin g → ℂ) i) * X i : MvPolynomial (Fin g) ℂ) = X j := by
      simp [Pi.single_apply]
    have linear_recurrence_eq_lem_500 : aeval (fun j => ∑ i, X i * C (A i j)) P * ∑ i, C ((A *ᵥ Pi.single j 1) i) * X i =
        aeval (fun j => ∑ i, X i * C (A i j)) (P * X j) := by
      rw [map_mul, aeval_X]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_single_one, col_apply, mul_comm]
    rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500] at h3
    have h4 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    apply mul_left_cancel₀ h4
    rw [h3]
    ring

theorem polynomial_rings_eq_of_mvpoly_poly_lem_908 (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M)
    (P : MvPolynomial (Fin g) ℂ) : mvpolyPolyDef_22 τ c P =
      mvpolyPolyDef_718 τ (matrixDef_538 c.1) (matrixDef_538 c.2) (mvpolyPolyMatrixDef_152 c.1) (mvpolyPolyMatrixDef_152 c.2) P 0 := by
  simp only [mvpolyPolyDef_22, mvpolyPolyDef_718, zero_add, smul_zero]
  rfl

theorem polynomial_rings_eq_of_matrix_lem_182 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : CoreArithmeticNs3768 g M) :
    matrixDef_900 0 M τ z c = matrixSumMatrixDef_30 0 τ (matrixDef_538 c) (z + mvpolyPolyMatrixDef_152 c) := rfl

theorem sum_eq_of_mvpoly_poly_lem_2 (hτ : Siegel τ) (hτ' : Siegel τ') (c c' : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M)
    (A : Matrix (Fin g) (Fin g) ℂ) (K : ℂ) (h : ∀ z, matrixDef_900 0 M τ z c.1 * matrixDef_900 0 M τ (I • z) c.2 =
      K * (matrixDef_900 0 M τ' (A *ᵥ z) c'.1 * matrixDef_900 0 M τ' (I • (A *ᵥ z)) c'.2))
    (P : MvPolynomial (Fin g) ℂ) : mvpolyPolyDef_22 τ c P = K * mvpolyPolyDef_22 τ' c' (aeval (fun j => ∑ i, X i * C (A i j)) P) := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_908, polynomial_rings_eq_of_mvpoly_poly_lem_908, sum_eq_of_mvpoly_poly_lem_46 hτ hτ' A K (fun z => ?_) P 0, mulVec_zero]
  rw [polynomial_rings_eq_lem_5454 hτ, polynomial_rings_eq_lem_5454 hτ', ← polynomial_rings_eq_of_matrix_lem_182, ← polynomial_rings_eq_of_matrix_lem_182, ← polynomial_rings_eq_of_matrix_lem_182,
    ← polynomial_rings_eq_of_matrix_lem_182]
  exact h z

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1266
