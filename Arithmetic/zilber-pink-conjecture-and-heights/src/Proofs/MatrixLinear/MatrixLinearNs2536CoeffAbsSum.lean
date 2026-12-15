import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Set

namespace OptimalSubvarieties.MatrixLinearNs2536

local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B

variable {G : ℕ}

def coeffAbsSumDef (MatrixLinearNs718 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (Δ : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (MatrixLinearNs718⁻¹ ⬝ₘ Matrix.fromRows Δ 0).toRows₂

theorem matrix_linear_eq_zero_of_matrix_det_lem (MatrixLinearNs718 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (h_step_hyp_39358 : MatrixLinearNs718.det ≠ 0) (T₀ : Matrix (Fin G) (Fin G) ℂ)
    (hcol : ∀ a j, MatrixLinearNs718 a (Sum.inl j) = Matrix.fromRows T₀ 1 a j) (Δ : Matrix (Fin G) (Fin G) ℂ)
    (h : coeffAbsSumDef MatrixLinearNs718 Δ = 0) : Δ = 0 := by
  have h_eq_hyp_2510 : IsUnit MatrixLinearNs718.det := isUnit_iff_ne_zero.2 h_step_hyp_39358
  set Y := MatrixLinearNs718⁻¹ ⬝ₘ Matrix.fromRows Δ 0 with hY
  have h_mem_hyp_2592 : Y = Matrix.fromRows Y.toRows₁ 0 := by
    rw [← h, coeffAbsSumDef, ← hY, Matrix.fromRows_toRows]
  have e : Matrix.fromRows Δ 0 = MatrixLinearNs718 ⬝ₘ Y := by
    rw [hY, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h_eq_hyp_2510, Matrix.one_mul]
  rw [h_mem_hyp_2592] at e
  have e2 : MatrixLinearNs718 ⬝ₘ Matrix.fromRows Y.toRows₁ (0 : Matrix (Fin G) (Fin G) ℂ) = Matrix.fromRows T₀ 1 ⬝ₘ Y.toRows₁ := by
    ext a j
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hcol]
  rw [e2] at e
  have matrix_linear_eq_lem_9940 := congrArg Matrix.toRows₂ e
  simp only [Matrix.toRows₂_fromRows, Matrix.fromRows_mul, Matrix.one_mul] at matrix_linear_eq_lem_9940
  have matrix_linear_eq_lem_662 := congrArg Matrix.toRows₁ e
  simp only [Matrix.toRows₁_fromRows, Matrix.fromRows_mul] at matrix_linear_eq_lem_662
  rw [← matrix_linear_eq_lem_9940, Matrix.mul_zero] at matrix_linear_eq_lem_662
  exact matrix_linear_eq_lem_662

def Ab (MatrixLinearNs718 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (MatrixLinearNs718⁻¹ ⬝ₘ Matrix.fromRows T 1).toRows₁
def matrixDetMatrixDef_18 (MatrixLinearNs718 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (MatrixLinearNs718⁻¹ ⬝ₘ Matrix.fromRows T 1).toRows₂

theorem sum_eq_lem_20 (MatrixLinearNs718 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (h_step_hyp_39358 : MatrixLinearNs718.det ≠ 0) (A k M : Matrix (Fin G) (Fin G) ℂ)
    (e : Matrix.fromRows A 1 ⬝ₘ k = MatrixLinearNs718 ⬝ₘ Matrix.fromRows 1 M) : Ab MatrixLinearNs718 A * k = 1 ∧ matrixDetMatrixDef_18 MatrixLinearNs718 A * k = M := by
  have h_eq_hyp_2510 : IsUnit MatrixLinearNs718.det := isUnit_iff_ne_zero.2 h_step_hyp_39358
  have e2 : (MatrixLinearNs718⁻¹ ⬝ₘ Matrix.fromRows A 1) ⬝ₘ k = Matrix.fromRows 1 M := by
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h_eq_hyp_2510, Matrix.one_mul]
  rw [← Matrix.fromRows_toRows (MatrixLinearNs718⁻¹ ⬝ₘ Matrix.fromRows A 1), Matrix.fromRows_mul] at e2
  exact ⟨by simpa [Ab] using congrArg Matrix.toRows₁ e2, by simpa [matrixDetMatrixDef_18] using congrArg Matrix.toRows₂ e2⟩

theorem matrix_linear_eq_of_matrix_lem_1264 (MatrixLinearNs718 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T Δ : Matrix (Fin G) (Fin G) ℂ) (t : ℂ) :
    matrixDetMatrixDef_18 MatrixLinearNs718 (T + t • Δ) = matrixDetMatrixDef_18 MatrixLinearNs718 T + t • coeffAbsSumDef MatrixLinearNs718 Δ := by
  have e : Matrix.fromRows (T + t • Δ) (1 : Matrix (Fin G) (Fin G) ℂ) =
      Matrix.fromRows T 1 + t • Matrix.fromRows Δ 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [matrixDetMatrixDef_18, coeffAbsSumDef, e, Matrix.mul_add, Matrix.mul_smul]
  ext i j
  simp

theorem matrix_eq_lem_2274 (MatrixLinearNs718 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T Δ : Matrix (Fin G) (Fin G) ℂ) (t : ℂ) :
    Ab MatrixLinearNs718 (T + t • Δ) = Ab MatrixLinearNs718 T + t • (MatrixLinearNs718⁻¹ ⬝ₘ Matrix.fromRows Δ 0).toRows₁ := by
  have e : Matrix.fromRows (T + t • Δ) (1 : Matrix (Fin G) (Fin G) ℂ) =
      Matrix.fromRows T 1 + t • Matrix.fromRows Δ 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [Ab, e, Matrix.mul_add, Matrix.mul_smul]
  ext i j
  simp

theorem has_deriv_mem_of_cont_lem {h : ℂ → ℂ} (hc : ContinuousAt h 0) : HasDerivAt (fun t => t * h t) (h 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have e : ∀ t ∈ ({0}ᶜ : Set ℂ), slope (fun t => t * h t) 0 t = h t := by
    intro t ht
    rw [slope_def_field]
    simp only [zero_mul, sub_zero]
    field_simp [show t ≠ 0 from ht]
  exact (tendsto_nhdsWithin_of_tendsto_nhds hc).congr' (eventually_nhdsWithin_of_forall fun t ht => (e t ht).symm)

open MvPolynomial in
def mvpolyPolyMvpolyDef_246 (MatrixLinearNs718 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) :
    Matrix (Fin G ⊕ Fin G) (Fin G) (MvPolynomial (Fin G × Fin G) ℂ) :=
  (MatrixLinearNs718⁻¹.map C) ⬝ₘ Matrix.fromRows (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin G × Fin G) ℂ)) 1

def mvpolyPolyMatrixDef_12 (MatrixLinearNs718 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) : Matrix (Fin G) (Fin G) (MvPolynomial (Fin G × Fin G) ℂ) :=
  (mvpolyPolyMvpolyDef_246 MatrixLinearNs718).toRows₂ * ((mvpolyPolyMvpolyDef_246 MatrixLinearNs718).toRows₁).adjugate

def mvpolyPolyIdealDef_180 (T : Matrix (Fin G) (Fin G) ℂ) : MvPolynomial (Fin G × Fin G) ℂ →+* ℂ := MvPolynomial.eval fun p => T p.1 p.2

theorem matrix_eq_lem_1604 (MatrixLinearNs718 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) :
    (mvpolyPolyMvpolyDef_246 MatrixLinearNs718).map (mvpolyPolyIdealDef_180 T) = MatrixLinearNs718⁻¹ ⬝ₘ Matrix.fromRows T 1 := by
  ext a j
  simp only [mvpolyPolyMvpolyDef_246, Matrix.map_apply, Matrix.mul_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]
  rcases k with k | k <;> simp [mvpolyPolyIdealDef_180, Matrix.one_apply, apply_ite]
  all_goals (split_ifs <;> simp_all)

theorem matrix_linear_eq_of_matrix_lem_1336 (MatrixLinearNs718 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) :
    (mvpolyPolyMatrixDef_12 MatrixLinearNs718).map (mvpolyPolyIdealDef_180 T) = matrixDetMatrixDef_18 MatrixLinearNs718 T * (Ab MatrixLinearNs718 T).adjugate := by
  have h1 : ((mvpolyPolyMvpolyDef_246 MatrixLinearNs718).toRows₁).map (mvpolyPolyIdealDef_180 T) = Ab MatrixLinearNs718 T := by
    rw [Ab, ← matrix_eq_lem_1604]; rfl
  have h2 : ((mvpolyPolyMvpolyDef_246 MatrixLinearNs718).toRows₂).map (mvpolyPolyIdealDef_180 T) = matrixDetMatrixDef_18 MatrixLinearNs718 T := by
    rw [matrixDetMatrixDef_18, ← matrix_eq_lem_1604]; rfl
  rw [mvpolyPolyMatrixDef_12, Matrix.map_mul, ← h1, ← h2]
  congr 1
  exact (RingHom.map_adjugate (mvpolyPolyIdealDef_180 T) _)

theorem matrix_sum_eq_lem_84 (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ) (M : Matrix (Fin G) (Fin G) ℂ) :
    φ M = ∑ i, ∑ j, M i j * φ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

def CoreArithmeticNs226 (MatrixLinearNs718 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ) :
    MvPolynomial (Fin G × Fin G) ℂ :=
  ∑ i, ∑ j, mvpolyPolyMatrixDef_12 MatrixLinearNs718 i j * MvPolynomial.C (φ (Matrix.single i j 1))

theorem matrix_linear_eq_of_matrix_lem_438 (MatrixLinearNs718 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ)
    (T : Matrix (Fin G) (Fin G) ℂ) : mvpolyPolyIdealDef_180 T (CoreArithmeticNs226 MatrixLinearNs718 φ) = φ (matrixDetMatrixDef_18 MatrixLinearNs718 T * (Ab MatrixLinearNs718 T).adjugate) := by
  rw [matrix_sum_eq_lem_84 φ, ← matrix_linear_eq_of_matrix_lem_1336]
  simp only [CoreArithmeticNs226, map_sum, map_mul, Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [mvpolyPolyIdealDef_180]

theorem convex_measure_eq_lem_7088 (MatrixLinearNs718 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (Δ Δ' : Matrix (Fin G) (Fin G) ℂ) :
    coeffAbsSumDef MatrixLinearNs718 (Δ - Δ') = coeffAbsSumDef MatrixLinearNs718 Δ - coeffAbsSumDef MatrixLinearNs718 Δ' := by
  have e : Matrix.fromRows (Δ - Δ') (0 : Matrix (Fin G) (Fin G) ℂ) = Matrix.fromRows Δ 0 - Matrix.fromRows Δ' 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [coeffAbsSumDef, e, Matrix.mul_sub]
  ext i j
  simp

theorem sum_eq_of_matrix_lem_104 (MatrixLinearNs718 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (X : Matrix (Fin G) (Fin G) ℂ) (i j : Fin G) :
    coeffAbsSumDef MatrixLinearNs718 X i j = ∑ k, MatrixLinearNs718⁻¹ (Sum.inr i) (Sum.inl k) * X k j := by
  simp [coeffAbsSumDef, Matrix.mul_apply, Fintype.sum_sum_type]

theorem combinatorics_graph_eq_lem_3450 {A k : Matrix (Fin G) (Fin G) ℂ} (h : A * k = 1) : k * A = 1 := by
  have hu : IsUnit A.det := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one this)
  rw [← Matrix.inv_eq_right_inv h]
  exact Matrix.nonsing_inv_mul _ hu

theorem matrix_det_ne_zero_of_cont_lem (MatrixLinearNs718 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) : Continuous fun X : Matrix (Fin G) (Fin G) ℂ => Ab MatrixLinearNs718 X := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Ab, Matrix.toRows₁, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr]
  fun_prop

theorem matrix_linear_prop_of_analytic_lin_indep_lem {m : ℕ} (MatrixLinearNs718 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (h_step_hyp_39358 : MatrixLinearNs718.det ≠ 0)
    (T₀ : Matrix (Fin G) (Fin G) ℂ) (hcol : ∀ a j, MatrixLinearNs718 a (Sum.inl j) = Matrix.fromRows T₀ 1 a j)
    {D' : Set (Fin m → ℂ)} (hD' : IsOpen D') (h0 : (0 : Fin m → ℂ) ∈ D')
    (Φ : (Fin m → ℂ) → Matrix (Fin G) (Fin G) ℂ) (Ξ : Fin m → Matrix (Fin G) (Fin G) ℂ)
    (h_step_hyp_60028 : LinearIndependent ℂ Ξ) (han : ∀ i j, AnalyticOnNhd ℂ (fun w => Φ w i j) D') (h_step_hyp_7622 : Φ 0 = T₀)
    (log_height_finrank_le_lem_62 : ∀ c ∈ D', ∃ k : Matrix (Fin G) (Fin G) ℂ, k.det ≠ 0 ∧
      Matrix.fromRows (Φ c) 1 ⬝ₘ k = MatrixLinearNs718 ⬝ₘ Matrix.fromRows 1 (∑ i, c i • Ξ i))
    (V : Set (Matrix (Fin G) (Fin G) ℂ))
    (hV : ∀ Δ, Δ ∈ V ↔ ∃ y, Δ = Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) :
    ∃ 𝒬 : Set (MvPolynomial (Fin G × Fin G) ℂ),
      (∀ P ∈ 𝒬, ∀ T ∈ Φ '' D', MvPolynomial.eval (fun p => T p.1 p.2) P = 0) ∧
      ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => MvPolynomial.eval (fun p => (T₀ + t • Δ) p.1 p.2) P) 0 = 0) → Δ ∈ V := by
  classical
  refine ⟨{P | ∃ φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ, (∀ i, φ (Ξ i) = 0) ∧ P = CoreArithmeticNs226 MatrixLinearNs718 φ}, ?_, ?_⟩
  · rintro P ⟨φ, hφ, rfl⟩ T ⟨c, hc, rfl⟩
    change mvpolyPolyIdealDef_180 (Φ c) (CoreArithmeticNs226 MatrixLinearNs718 φ) = 0
    rw [matrix_linear_eq_of_matrix_lem_438]
    obtain ⟨k, -, hk⟩ := log_height_finrank_le_lem_62 c hc
    obtain ⟨h1, h2⟩ := sum_eq_lem_20 MatrixLinearNs718 h_step_hyp_39358 (Φ c) k _ hk
    have h3 : k * Ab MatrixLinearNs718 (Φ c) = 1 := combinatorics_graph_eq_lem_3450 h1
    have e : matrixDetMatrixDef_18 MatrixLinearNs718 (Φ c) * (Ab MatrixLinearNs718 (Φ c)).adjugate = (Ab MatrixLinearNs718 (Φ c)).det • ∑ i, c i • Ξ i := by
      calc matrixDetMatrixDef_18 MatrixLinearNs718 (Φ c) * (Ab MatrixLinearNs718 (Φ c)).adjugate
          = matrixDetMatrixDef_18 MatrixLinearNs718 (Φ c) * (k * Ab MatrixLinearNs718 (Φ c)) * (Ab MatrixLinearNs718 (Φ c)).adjugate := by rw [h3, Matrix.mul_one]
        _ = (matrixDetMatrixDef_18 MatrixLinearNs718 (Φ c) * k) * (Ab MatrixLinearNs718 (Φ c) * (Ab MatrixLinearNs718 (Φ c)).adjugate) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    rw [e, map_smul, map_sum]
    simp [hφ]
  · intro Δ hΔ
    obtain ⟨linear_recurrence_eq_lem_476, -, core_arithmetic_exists_lem_758⟩ := log_height_finrank_le_lem_62 0 h0
    rw [h_step_hyp_7622] at core_arithmetic_exists_lem_758
    obtain ⟨h_ne_zero_hyp_1368, hB0⟩ := sum_eq_lem_20 MatrixLinearNs718 h_step_hyp_39358 T₀ linear_recurrence_eq_lem_476 _ core_arithmetic_exists_lem_758
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hB0
    have h_step_hyp_22964 : linear_recurrence_eq_lem_476 * Ab MatrixLinearNs718 T₀ = 1 := combinatorics_graph_eq_lem_3450 h_ne_zero_hyp_1368
    have h_deg_ne_hyp : matrixDetMatrixDef_18 MatrixLinearNs718 T₀ = 0 := by
      calc matrixDetMatrixDef_18 MatrixLinearNs718 T₀ = matrixDetMatrixDef_18 MatrixLinearNs718 T₀ * (linear_recurrence_eq_lem_476 * Ab MatrixLinearNs718 T₀) := by rw [h_step_hyp_22964, Matrix.mul_one]
        _ = (matrixDetMatrixDef_18 MatrixLinearNs718 T₀ * linear_recurrence_eq_lem_476) * Ab MatrixLinearNs718 T₀ := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hB0, Matrix.zero_mul]
    have combinatoricsGraphDef_90 : (Ab MatrixLinearNs718 T₀).det ≠ 0 := by
      have := congrArg Matrix.det h_ne_zero_hyp_1368
      rw [Matrix.det_mul, Matrix.det_one] at this
      exact left_ne_zero_of_mul_eq_one this
    have h_step_hyp_12442 : ∀ X : Matrix (Fin G) (Fin G) ℂ, Continuous fun t : ℂ => Ab MatrixLinearNs718 (T₀ + t • X) := by
      intro X
      simp only [matrix_eq_lem_2274]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have diff_deriv_eq_lem_12 : ∀ φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ,
        deriv (fun t : ℂ => mvpolyPolyIdealDef_180 (T₀ + t • Δ) (CoreArithmeticNs226 MatrixLinearNs718 φ)) 0 = φ (coeffAbsSumDef MatrixLinearNs718 Δ * (Ab MatrixLinearNs718 T₀).adjugate) := by
      intro φ
      have e : ∀ t : ℂ, mvpolyPolyIdealDef_180 (T₀ + t • Δ) (CoreArithmeticNs226 MatrixLinearNs718 φ) = t * φ (coeffAbsSumDef MatrixLinearNs718 Δ * (Ab MatrixLinearNs718 (T₀ + t • Δ)).adjugate) := by
        intro t
        rw [matrix_linear_eq_of_matrix_lem_438, matrix_linear_eq_of_matrix_lem_1264, h_deg_ne_hyp, zero_add, Matrix.smul_mul, map_smul, smul_eq_mul]
      simp only [e]
      have hc : ContinuousAt (fun t : ℂ => φ (coeffAbsSumDef MatrixLinearNs718 Δ * (Ab MatrixLinearNs718 (T₀ + t • Δ)).adjugate)) 0 :=
        ((LinearMap.continuous_of_finiteDimensional φ).comp
          (continuous_const.matrix_mul (h_step_hyp_12442 Δ).matrix_adjugate)).continuousAt
      have k := has_deriv_mem_of_cont_lem hc
      simp only [zero_smul, add_zero] at k
      exact k.deriv
    have htan : ∀ y : Fin m → ℂ, coeffAbsSumDef MatrixLinearNs718 (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) =
        (∑ i, y i • Ξ i) * Ab MatrixLinearNs718 T₀ := by
      intro y
      have hdiff : DifferentiableAt ℂ (fun w i j => Φ w i j) 0 :=
        differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => (han i j 0 h0).differentiableAt
      have h_step_hyp_45128 : HasDerivAt (fun s : ℂ => fun i j => Φ (s • y) i j) (fderiv ℂ (fun w i j => Φ w i j) 0 y) 0 := by
        have linear_recurrence_eq_lem_486 : HasDerivAt (fun s : ℂ => s • y) ((1 : ℂ) • y) 0 := (hasDerivAt_id (0 : ℂ)).smul_const y
        rw [one_smul] at linear_recurrence_eq_lem_486
        have linear_recurrence_eq_lem_500 : HasFDerivAt (fun w i j => Φ w i j) (fderiv ℂ (fun w i j => Φ w i j) 0) ((0 : ℂ) • y) := by
          rw [zero_smul]
          exact hdiff.hasFDerivAt
        exact linear_recurrence_eq_lem_500.comp_hasDerivAt (0 : ℂ) linear_recurrence_eq_lem_486
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s in 𝓝 (0 : ℂ), s • y ∈ D' := by
        have : Continuous fun s : ℂ => s • y := continuous_id.smul continuous_const
        exact this.continuousAt.preimage_mem_nhds (by rw [zero_smul]; exact hD'.mem_nhds h0)
      ext i j
      have hL : HasDerivAt (fun s : ℂ => ∑ k, MatrixLinearNs718⁻¹ (Sum.inr i) (Sum.inl k) * (Φ (s • y) k j - T₀ k j))
          (coeffAbsSumDef MatrixLinearNs718 (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) i j) 0 := by
        rw [sum_eq_of_matrix_lem_104]
        refine HasDerivAt.fun_sum fun k _ => ?_
        have := ((hasDerivAt_pi.1 ((hasDerivAt_pi.1 h_step_hyp_45128) k)) j).sub_const (T₀ k j)
        simpa using this.const_mul (MatrixLinearNs718⁻¹ (Sum.inr i) (Sum.inl k))
      have h_le_hyp_12520 : ContinuousAt (fun s : ℂ => ((∑ i, y i • Ξ i) * Ab MatrixLinearNs718 (Φ (s • y))) i j) 0 := by
        have h_cont_hyp_42 : ContinuousAt (fun s : ℂ => Φ (s • y)) 0 :=
          continuousAt_pi.2 fun a => continuousAt_pi.2 fun b =>
            ((hasDerivAt_pi.1 ((hasDerivAt_pi.1 h_step_hyp_45128) a)) b).continuousAt
        have h1 : ContinuousAt (fun s : ℂ => Ab MatrixLinearNs718 (Φ (s • y))) 0 :=
          (matrix_det_ne_zero_of_cont_lem MatrixLinearNs718).continuousAt.comp (f := fun s : ℂ => Φ (s • y)) h_cont_hyp_42
        have h2 : Continuous fun M : Matrix (Fin G) (Fin G) ℂ => (∑ i, y i • Ξ i) * M :=
          continuous_const.matrix_mul continuous_id
        have : ContinuousAt (fun s : ℂ => (∑ i, y i • Ξ i) * Ab MatrixLinearNs718 (Φ (s • y))) 0 :=
          h2.continuousAt.comp (f := fun s : ℂ => Ab MatrixLinearNs718 (Φ (s • y))) h1
        exact (continuousAt_pi.1 (continuousAt_pi.1 this i)) j
      have hR := has_deriv_mem_of_cont_lem h_le_hyp_12520
      have h_zmod_eq_hyp_14 : (fun s : ℂ => ∑ k, MatrixLinearNs718⁻¹ (Sum.inr i) (Sum.inl k) * (Φ (s • y) k j - T₀ k j)) =ᶠ[𝓝 0]
          fun s => s * ((∑ i, y i • Ξ i) * Ab MatrixLinearNs718 (Φ (s • y))) i j := by
        filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with s hs
        obtain ⟨k, -, hk⟩ := log_height_finrank_le_lem_62 (s • y) hs
        obtain ⟨h1, h2⟩ := sum_eq_lem_20 MatrixLinearNs718 h_step_hyp_39358 (Φ (s • y)) k _ hk
        have h3 : k * Ab MatrixLinearNs718 (Φ (s • y)) = 1 := combinatorics_graph_eq_lem_3450 h1
        have hB : matrixDetMatrixDef_18 MatrixLinearNs718 (Φ (s • y)) = s • ((∑ i, y i • Ξ i) * Ab MatrixLinearNs718 (Φ (s • y))) := by
          calc matrixDetMatrixDef_18 MatrixLinearNs718 (Φ (s • y)) = matrixDetMatrixDef_18 MatrixLinearNs718 (Φ (s • y)) * (k * Ab MatrixLinearNs718 (Φ (s • y))) := by rw [h3, Matrix.mul_one]
            _ = (matrixDetMatrixDef_18 MatrixLinearNs718 (Φ (s • y)) * k) * Ab MatrixLinearNs718 (Φ (s • y)) := by rw [Matrix.mul_assoc]
            _ = _ := by
              rw [h2]
              simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, Matrix.smul_mul]
        have val_fld_2436 : matrixDetMatrixDef_18 MatrixLinearNs718 (Φ (s • y)) = coeffAbsSumDef MatrixLinearNs718 (Φ (s • y) - T₀) := by
          have := matrix_linear_eq_of_matrix_lem_1264 MatrixLinearNs718 T₀ (Φ (s • y) - T₀) 1
          rw [one_smul, add_sub_cancel, h_deg_ne_hyp, zero_add, one_smul] at this
          exact this
        have := congrFun (congrFun (val_fld_2436.symm.trans hB) i) j
        rw [sum_eq_of_matrix_lem_104] at this
        simpa [Matrix.smul_apply, smul_eq_mul] using this
      have linear_recurrence_eq_lem_486 := hL.congr_of_eventuallyEq h_zmod_eq_hyp_14.symm
      rw [linear_recurrence_eq_lem_486.unique hR]
      simp [h_step_hyp_7622]
    set S : Submodule ℂ (Matrix (Fin G) (Fin G) ℂ) := Submodule.span ℂ (Set.range Ξ) with hS
    set ψ : Matrix (Fin G) (Fin G) ℂ → Matrix (Fin G) (Fin G) ℂ := fun X => coeffAbsSumDef MatrixLinearNs718 X * (Ab MatrixLinearNs718 T₀).adjugate with hψ
    set L : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin G) (Fin G) ℂ := Fintype.linearCombination ℂ Ξ with h_eq_hyp_5348
    have hL : ∀ c, L c = ∑ i, c i • Ξ i := fun c => Fintype.linearCombination_apply ℂ Ξ c
    have h_inj_hyp_6 : LinearMap.ker L = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      rw [hL] at hc
      funext i
      exact Fintype.linearIndependent_iff.1 h_step_hyp_60028 c hc i
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective L h_inj_hyp_6
    have h_mem_hyp_882 : ∀ c, π (L c) = c := fun c => by simpa using LinearMap.congr_fun hπ c
    have h_step_hyp_8812 : ψ Δ ∈ S := by
      by_contra hn
      have core_arithmetic_eq_lem_15176 : ψ Δ - L (π (ψ Δ)) ≠ 0 := by
        intro e
        apply hn
        rw [sub_eq_zero] at e
        rw [e, hL]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      obtain ⟨i, j, hij⟩ : ∃ i j, (ψ Δ - L (π (ψ Δ))) i j ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact core_arithmetic_eq_lem_15176 (Matrix.ext hc)
      let φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ :=
        { toFun := fun M => (M - L (π M)) i j
          map_add' := by intro x y; simp only [map_add, Matrix.sub_apply, Matrix.add_apply]; ring
          map_smul' := by intro c x; simp only [map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
      have h_step_hyp_22616 : ∀ k, φ (Ξ k) = 0 := by
        intro k
        have e : Ξ k = L (Pi.single k 1) := by
          rw [hL]
          simp [Pi.single_apply]
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [e, h_mem_hyp_882, sub_self, Matrix.zero_apply]
      have k := hΔ (CoreArithmeticNs226 MatrixLinearNs718 φ) ⟨φ, h_step_hyp_22616, rfl⟩
      change deriv (fun t : ℂ => mvpolyPolyIdealDef_180 (T₀ + t • Δ) (CoreArithmeticNs226 MatrixLinearNs718 φ)) 0 = 0 at k
      rw [diff_deriv_eq_lem_12] at k
      exact hij k
    obtain ⟨y', hy'⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h_step_hyp_8812
    set y : Fin m → ℂ := ((Ab MatrixLinearNs718 T₀).det)⁻¹ • y' with hy
    have h_step_hyp_47396 : ψ (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) = ψ Δ := by
      have h_step_hyp_26576 : ∑ i, y' i • Ξ i = coeffAbsSumDef MatrixLinearNs718 Δ * (Ab MatrixLinearNs718 T₀).adjugate := hy'
      simp only [hψ]
      rw [htan, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, ← h_step_hyp_26576, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hy, Pi.smul_apply, smul_eq_mul, smul_smul]
      rw [← mul_assoc, mul_inv_cancel₀ combinatoricsGraphDef_90, one_mul]
    have hinj : ∀ X X', ψ X = ψ X' → X = X' := by
      intro X X' h
      have hadj : IsUnit (Ab MatrixLinearNs718 T₀).adjugate.det := by
        rw [Matrix.det_adjugate]
        exact isUnit_iff_ne_zero.2 (pow_ne_zero _ combinatoricsGraphDef_90)
      have h2 : coeffAbsSumDef MatrixLinearNs718 X = coeffAbsSumDef MatrixLinearNs718 X' := by
        have k := congrArg (· * ((Ab MatrixLinearNs718 T₀).adjugate)⁻¹) h
        simpa [hψ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hadj] using k
      have h3 : coeffAbsSumDef MatrixLinearNs718 (X - X') = 0 := by rw [convex_measure_eq_lem_7088, h2, sub_self]
      exact sub_eq_zero.1 (matrix_linear_eq_zero_of_matrix_det_lem MatrixLinearNs718 h_step_hyp_39358 T₀ hcol _ h3)
    rw [hV]
    exact ⟨y, (hinj _ _ h_step_hyp_47396).symm⟩


end OptimalSubvarieties.MatrixLinearNs2536
