module

public import Proofs.MvPolynomial.MvpolyMatrixDet47

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private def matrixComplexDerivDef_2 (f : Option (Fin g) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  Matrix.of fun s t => t.elim (f s z) fun j => fderiv ℂ (f s) z (Pi.single j 1)

private theorem sum_eq_of_matrix_complex_lem_12 (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (j : Fin g) : ℓ (A *ᵥ Pi.single j 1) = ∑ k, ℓ (Pi.single k 1) * A k j := by
  have aux_sym_6589 : A *ᵥ Pi.single j 1 = ∑ k, A k j • (Pi.single k 1 : Fin g → ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [aux_sym_6589, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private def matrixComplexOptionDef_9 (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  (fromBlocks A 0 0 (1 : Matrix PUnit.{1} PUnit.{1} ℂ)).submatrix
    (Equiv.optionEquivSumPUnit.{0} (Fin g)) (Equiv.optionEquivSumPUnit.{0} (Fin g))

private theorem det_eq_of_matrix_complex_lem_12 (A : Matrix (Fin g) (Fin g) ℂ) : (matrixComplexOptionDef_9 A).det = A.det := by
  rw [matrixComplexOptionDef_9, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one]

private theorem det_eq_zero_of_matrix_complex_lem (f h : Option (Fin g) → (Fin g → ℂ) → ℂ)
    (e : (Fin g → ℂ) → ℂ) (ζ : Option (Fin g) → ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (hA : IsUnit A.det) (hf : ∀ s, DifferentiableAt ℂ (f s) z)
    (hh : ∀ s, DifferentiableAt ℂ (h s) (A *ᵥ z)) (he : DifferentiableAt ℂ e z)
    (heq : ∀ s w, h s (A *ᵥ w) = ζ s * (e w * f s w)) (h0 : (matrixComplexDerivDef_2 f z).det = 0) :
    (matrixComplexDerivDef_2 h (A *ᵥ z)).det = 0 := by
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
    have h_step_55675 : (fun w => h s (L w)) = fun w => ζ s * (e w * f s w) := by
      funext w
      rw [hL, heq]
    rw [h_step_55675] at h1
    exact h1.unique h2
  let C : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun u t =>
    u.elim (t.elim (e z) fun j => fderiv ℂ e z (Pi.single j 1))
      fun k => t.elim 0 fun j => if k = j then e z else 0
  have h_step_47478 : matrixComplexDerivDef_2 h (A *ᵥ z) * matrixComplexOptionDef_9 A =
      diagonal ζ * (matrixComplexDerivDef_2 f z * C) := by
    ext s t
    rw [diagonal_mul]
    cases t with
    | none =>
      simp [matrixComplexDerivDef_2, matrixComplexOptionDef_9, C, Matrix.mul_apply, Fintype.sum_option, heq, mul_comm]
    | some j =>
      have hj := congrArg (fun ℓ : (Fin g → ℂ) →L[ℂ] ℂ => ℓ (Pi.single j 1)) (hderiv s)
      simp only [ContinuousLinearMap.comp_apply, hL, sum_eq_of_matrix_complex_lem_12] at hj
      simp [matrixComplexDerivDef_2, matrixComplexOptionDef_9, C, Matrix.mul_apply, Fintype.sum_option, hj]
      ring
  have aux_sym_6395 := congrArg Matrix.det h_step_47478
  rw [det_mul, det_mul, det_mul, h0, zero_mul, mul_zero, det_eq_of_matrix_complex_lem_12] at aux_sym_6395
  exact (mul_eq_zero.mp aux_sym_6395).resolve_right hA.ne_zero

private theorem complex_deriv_of_matrix_lem_4 (h_step_50624 : matrixComplexDistDef_5) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (c : aux_sym_10374 g M) (z : Fin g → ℂ) :
    DifferentiableAt ℂ (fun w => aux_sym_3667 M τ w c) z := by
  obtain ⟨ε, hε, -, hc⟩ := h_step_50624 g M τ hτ
  have hmem : Metric.ball (0 : auxDef_8359 g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) ∈
      nhds ((0 : auxDef_8359 g → ℂ), z) :=
    (Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self hε, Set.mem_univ z⟩
  have hd := ((hc c).contDiffAt hmem).differentiableAt (by norm_num)
  have hp : DifferentiableAt ℂ (fun w : Fin g → ℂ => ((0 : auxDef_8359 g → ℂ), w)) z :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have := hd.comp z hp
  simpa [Function.comp_def, matrixComplexSumDef_16] using this

private theorem complex_deriv_of_matrix_lem_26 (s : ℂ) (N : Matrix (Fin g) (Fin g) ℂ) :
    Differentiable ℂ fun w : Fin g → ℂ => s * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)) := by
  simp only [dotProduct, mulVec]
  fun_prop

theorem aux_lem_26600 : auxDef_13905 := by
  intro hS hR hT h_step_50624 aux_sym_5944 g
  obtain ⟨c, hc, h_step_23599⟩ := hR g
  obtain ⟨M₁, hM₁⟩ := aux_sym_5944 g c hc
  refine ⟨2 * max M₁ 1, by positivity, fun M hM hdvd τ hτ z => ?_⟩
  have hM2 : 2 ∣ M := dvd_trans (dvd_mul_right 2 _) hdvd
  have hle : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  obtain ⟨γ, hγ, h_step_52539⟩ := h_step_23599 τ hτ
  have h_step_15608 : AuxNs1421 (matrixComplexDef_22 γ τ) := (hS g γ hγ τ hτ).2.1
  obtain ⟨π, ζ, -, -, aux_sym_6778⟩ := hT g M hM2 γ hγ
  obtain ⟨s, A, N, -, hA, aux_sym_4336⟩ := aux_sym_6778 τ hτ
  obtain ⟨J, aux_sym_5952⟩ := hM₁ M hle _ h_step_15608 h_step_52539 (A *ᵥ z)
  refine ⟨fun u => π.symm (J u), fun h0 => aux_sym_5952 ?_⟩
  exact det_eq_zero_of_matrix_complex_lem (fun u w => aux_sym_3667 M τ w (π.symm (J u)))
    (fun u w => aux_sym_3667 M (matrixComplexDef_22 γ τ) w (J u))
    (fun w => s * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w))) (fun u => ζ (π.symm (J u))) A z hA
    (fun u => complex_deriv_of_matrix_lem_4 h_step_50624 hτ _ z)
    (fun u => complex_deriv_of_matrix_lem_4 h_step_50624 h_step_15608 _ _)
    ((complex_deriv_of_matrix_lem_26 s N) z)
    (fun u w => by
      have hw := aux_sym_4336 w (π.symm (J u))
      rw [Equiv.apply_symm_apply] at hw
      rw [hw]
      ring) h0

end aux_sym_5167.aux_sym_6953
