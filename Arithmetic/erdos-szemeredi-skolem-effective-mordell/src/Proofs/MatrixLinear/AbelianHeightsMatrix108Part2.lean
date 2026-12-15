module

public import Proofs.PolynomialRings.AbelianHeightsMatrix878

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private def matrixDef_108 (f : Option (Fin g) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  Matrix.of fun s t => t.elim (f s z) fun j => fderiv ℂ (f s) z (Pi.single j 1)

private theorem sum_eq_of_matrix_lem_136 (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (j : Fin g) : ℓ (A *ᵥ Pi.single j 1) = ∑ k, ℓ (Pi.single k 1) * A k j := by
  have core_arithmetic_eq_lem_15176 : A *ᵥ Pi.single j 1 = ∑ k, A k j • (Pi.single k 1 : Fin g → ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [core_arithmetic_eq_lem_15176, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private def matrixMatrixDef_186 (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  (fromBlocks A 0 0 (1 : Matrix PUnit.{1} PUnit.{1} ℂ)).submatrix
    (Equiv.optionEquivSumPUnit.{0} (Fin g)) (Equiv.optionEquivSumPUnit.{0} (Fin g))

private theorem det_eq_of_matrix_lem_154 (A : Matrix (Fin g) (Fin g) ℂ) : (matrixMatrixDef_186 A).det = A.det := by
  rw [matrixMatrixDef_186, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one]

private theorem det_eq_zero_of_diff_matrix_lem (f h : Option (Fin g) → (Fin g → ℂ) → ℂ)
    (e : (Fin g → ℂ) → ℂ) (ζ : Option (Fin g) → ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (hA : IsUnit A.det) (hf : ∀ s, DifferentiableAt ℂ (f s) z)
    (hh : ∀ s, DifferentiableAt ℂ (h s) (A *ᵥ z)) (he : DifferentiableAt ℂ e z)
    (heq : ∀ s w, h s (A *ᵥ w) = ζ s * (e w * f s w)) (h0 : (matrixDef_108 f z).det = 0) :
    (matrixDef_108 h (A *ᵥ z)).det = 0 := by
  let L : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hL : ∀ w, L w = A *ᵥ w := fun w => rfl
  have hderiv : ∀ s, (fderiv ℂ (h s) (A *ᵥ z)).comp L =
      ζ s • (e z • fderiv ℂ (f s) z + f s z • fderiv ℂ e z) := by
    intro s
    have h1 : HasFDerivAt (fun w => h s (L w)) ((fderiv ℂ (h s) (A *ᵥ z)).comp L) z :=
      (hh s).hasFDerivAt.comp z L.hasFDerivAt
    have h2 : HasFDerivAt (fun w => ζ s * (e w * f s w))
        (ζ s • (e z • fderiv ℂ (f s) z + f s z • fderiv ℂ e z)) z :=
      (he.hasFDerivAt.mul (hf s).hasFDerivAt).const_mul (ζ s)
    have h_eq_hyp_9734 : (fun w => h s (L w)) = fun w => ζ s * (e w * f s w) := by
      funext w
      rw [hL, heq]
    rw [h_eq_hyp_9734] at h1
    exact h1.unique h2
  let C : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun u t =>
    u.elim (t.elim (e z) fun j => fderiv ℂ e z (Pi.single j 1))
      fun k => t.elim 0 fun j => if k = j then e z else 0
  have h_eq_hyp_8270 : matrixDef_108 h (A *ᵥ z) * matrixMatrixDef_186 A =
      diagonal ζ * (matrixDef_108 f z * C) := by
    ext s t
    rw [diagonal_mul]
    cases t with
    | none =>
      simp [matrixDef_108, matrixMatrixDef_186, C, Matrix.mul_apply, Fintype.sum_option, heq, mul_comm]
    | some j =>
      have hj := congrArg (fun ℓ : (Fin g → ℂ) →L[ℂ] ℂ => ℓ (Pi.single j 1)) (hderiv s)
      simp only [ContinuousLinearMap.comp_apply, hL, sum_eq_of_matrix_lem_136] at hj
      simp [matrixDef_108, matrixMatrixDef_186, C, Matrix.mul_apply, Fintype.sum_option, hj]
      ring
  have diff_det_eq_of_matrix_lem_6 := congrArg Matrix.det h_eq_hyp_8270
  rw [det_mul, det_mul, det_mul, h0, zero_mul, mul_zero, det_eq_of_matrix_lem_154] at diff_det_eq_of_matrix_lem_6
  exact (mul_eq_zero.mp diff_det_eq_of_matrix_lem_6).resolve_right hA.ne_zero

private theorem diff_eq_of_matrix_lem_2 (h_step_hyp_57186 : IsMatrixNormExistsPred8) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (c : CoreArithmeticNs3768 g M) (z : Fin g → ℂ) :
    DifferentiableAt ℂ (fun w => matrixDef_362 M τ w c) z := by
  obtain ⟨ε, hε, -, hc⟩ := h_step_hyp_57186 g M τ hτ
  have hmem : Metric.ball (0 : matrixDef_580 g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) ∈
      nhds ((0 : matrixDef_580 g → ℂ), z) :=
    (Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self hε, Set.mem_univ z⟩
  have hd := ((hc c).contDiffAt hmem).differentiableAt (by norm_num)
  have hp : DifferentiableAt ℂ (fun w : Fin g → ℂ => ((0 : matrixDef_580 g → ℂ), w)) z :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have := hd.comp z hp
  simpa [Function.comp_def, matrixSumMatrixDef_22] using this

private theorem matrix_linear_eq_of_diff_matrix_lem_4 (s : ℂ) (N : Matrix (Fin g) (Fin g) ℂ) :
    Differentiable ℂ fun w : Fin g → ℂ => s * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)) := by
  simp only [dotProduct, mulVec]
  fun_prop

theorem matrix_linear_eq_lem_11248 : IsPolynomialRingsEqPred1658 := by
  intro hS hR hT h_step_hyp_57186 IsConvexMeasureExistsPred82 g
  obtain ⟨c, hc, h_step_hyp_26672⟩ := hR g
  obtain ⟨M₁, hM₁⟩ := IsConvexMeasureExistsPred82 g c hc
  refine ⟨2 * max M₁ 1, by positivity, fun M hM hdvd τ hτ z => ?_⟩
  have hM2 : 2 ∣ M := dvd_trans (dvd_mul_right 2 _) hdvd
  have hle : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  obtain ⟨γ, hγ, h_step_hyp_59380⟩ := h_step_hyp_26672 τ hτ
  have h_step_hyp_17702 : Siegel (matrixMatrixDef_50 γ τ) := (hS g γ hγ τ hτ).2.1
  obtain ⟨π, ζ, -, -, matrix_linear_mem_lem_1702⟩ := hT g M hM2 γ hγ
  obtain ⟨s, A, N, -, hA, sumDef_264⟩ := matrix_linear_mem_lem_1702 τ hτ
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hM₁ M hle _ h_step_hyp_17702 h_step_hyp_59380 (A *ᵥ z)
  refine ⟨fun u => π.symm (J u), fun h0 => matrix_eq_zero_lem_168 ?_⟩
  exact det_eq_zero_of_diff_matrix_lem (fun u w => matrixDef_362 M τ w (π.symm (J u)))
    (fun u w => matrixDef_362 M (matrixMatrixDef_50 γ τ) w (J u))
    (fun w => s * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w))) (fun u => ζ (π.symm (J u))) A z hA
    (fun u => diff_eq_of_matrix_lem_2 h_step_hyp_57186 hτ _ z)
    (fun u => diff_eq_of_matrix_lem_2 h_step_hyp_57186 h_step_hyp_17702 _ _)
    ((matrix_linear_eq_of_diff_matrix_lem_4 s N) z)
    (fun u w => by
      have hw := sumDef_264 w (π.symm (J u))
      rw [Equiv.apply_symm_apply] at hw
      rw [hw]
      ring) h0

end Arithmetic2.AbelianHeights
