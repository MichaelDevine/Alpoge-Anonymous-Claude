module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixPred14
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart46
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart14
public import Proofs.TorusFourier.AbelianHeightsTorus2
public import Proofs.ConvexMeasure.AbelianHeightsSumLeMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma core_arithmetic_eq_lem_2026 {u : Fin g → ℤ} (hu : ∀ i, 2 ∣ u i) :
    (fun i => ((u i : ℤ) : ℂ) / 2) = matrixDef_858 (fun i => u i / 2) := by
  ext i
  obtain ⟨k, hk⟩ := hu i
  simp only [matrixDef_858, hk, Int.mul_ediv_cancel_left k two_ne_zero]
  push_cast
  ring

private lemma core_arithmetic_eq_of_matrix_lem_32 (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ)
    (z : Fin g → ℂ) : sumMatrixDef_6 τ (matrixDef_858 u) (matrixDef_858 v) z = sumMatrixDef_6 τ 0 0 z := by
  have h1 := matrix_linear_eq_of_matrix_lem_388 τ 0 (matrixDef_858 v) z u
  have h2 := matrix_linear_eq_of_matrix_lem_910 τ 0 0 z v
  rw [zero_add] at h1 h2
  rw [h1, h2, zero_dotProduct, mul_zero, Complex.exp_zero, one_mul]

private lemma core_arithmetic_dvd_of_matrix_lem_2 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : CoreArithmeticNs3394 2 γ) (i j : Fin g) : 2 ∣ γ.toBlocks₂₁ i j := by
  have := h (Sum.inr i) (Sum.inl j)
  simpa [toBlocks₂₁] using this

private lemma core_arithmetic_dvd_of_matrix_lem_6 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : CoreArithmeticNs3394 2 γ) (i j : Fin g) : 2 ∣ γ.toBlocks₁₂ i j := by
  have := h (Sum.inl i) (Sum.inr j)
  simpa [toBlocks₁₂] using this

private lemma core_arithmetic_prop_of_matrix_lem_64 {n m : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : CoreArithmeticNs3394 (n * m) γ) : CoreArithmeticNs3394 m γ := fun i j =>
  dvd_trans (by exact_mod_cast Dvd.intro_left n rfl) (h i j)

theorem core_arithmetic_ne_zero_of_matrix_lem_8 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h2 : CoreArithmeticNs3394 2 γ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) : ∃ s : ℂ, s ≠ 0 ∧ IsMatrixPropPred14 γ τ s := by
  obtain ⟨s, hs0, hs⟩ := core_arithmetic_eq_of_matrix_lem_564 matrix_linear_eq_lem_14128
    torus_fourier_eq_lem_40 convex_measure_eq_lem_7588 hγ hτ
  have hCD : ∀ i, 2 ∣ (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i := fun i => by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => (core_arithmetic_dvd_of_matrix_lem_2 h2 i k).mul_right _
  have hAB : ∀ i, 2 ∣ (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i := fun i => by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => by
      simpa [transpose_apply] using (core_arithmetic_dvd_of_matrix_lem_6 h2 i k).mul_left (γ.toBlocks₁₁ i k)
  have e1 : (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) =
      matrixDef_858 (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i / 2) := core_arithmetic_eq_lem_2026 hCD
  have e2 : (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) =
      matrixDef_858 (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i / 2) := core_arithmetic_eq_lem_2026 hAB
  refine ⟨s, hs0, fun z => ?_⟩
  have hz := hs z
  rw [e1, e2, core_arithmetic_eq_of_matrix_lem_32] at hz
  exact hz

theorem core_arithmetic_prop_lem_2182 (hF : IsMatrixDetExistsPred6) :
    IsMatrixDetExistsPred74 := by
  intro g
  obtain ⟨K, hK, hF'⟩ := hF g
  refine ⟨2 * K, by omega, fun γ hγ hcong τ hτ z => ?_⟩
  have hK' : CoreArithmeticNs3394 K γ := core_arithmetic_prop_of_matrix_lem_64 hcong
  have h2 : CoreArithmeticNs3394 2 γ := core_arithmetic_prop_of_matrix_lem_64 (by rwa [mul_comm] at hcong)
  obtain ⟨s, -, hs⟩ := core_arithmetic_ne_zero_of_matrix_lem_8 hγ h2 hτ
  have hsq := hF' γ hγ hK' τ hτ s hs
  set q := z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (matrixMatrixDef_60 γ τ)⁻¹ᵀ) *ᵥ z with hq
  have hθ : sumMatrixDef_6 (matrixMatrixDef_20 γ τ) 0 0 ((matrixMatrixDef_60 γ τ)⁻¹ᵀ *ᵥ z) =
      s * sumMatrixDef_6 τ 0 0 z * exp (Real.pi * I * q) := by
    rw [← hs z, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have matrix_linear_eq_lem_5150 : exp (2 * Real.pi * I * q) = exp (Real.pi * I * q) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hθ, ← hsq, matrix_linear_eq_lem_5150]
  ring

theorem core_arithmetic_eq_lem_19508 : IsCoreArithmeticEqPred2576 := by
  intro hC hV g
  obtain ⟨K, hK, hV'⟩ := hV g
  refine ⟨2 * K, by omega, fun γ hγ hcong τ hτ s hs => ?_⟩
  have hK' : CoreArithmeticNs3394 K γ := core_arithmetic_prop_of_matrix_lem_64 hcong
  have h2 : CoreArithmeticNs3394 2 γ := core_arithmetic_prop_of_matrix_lem_64 (by rwa [mul_comm] at hcong)
  obtain ⟨c, hc⟩ := hC g γ hγ h2
  obtain ⟨τ₀, h_step_hyp_15398, s₀, hs₀, h_step_hyp_60306⟩ := hV' γ hγ hK'
  have diff_det_eq_of_matrix_lem_6 : (matrixMatrixDef_60 γ τ₀).det ≠ 0 :=
    (matrix_linear_eq_lem_14128 g γ hγ τ₀ h_step_hyp_15398).1.ne_zero
  have hc₀ := hc τ₀ h_step_hyp_15398 s₀ hs₀
  rw [h_step_hyp_60306] at hc₀
  have hc1 : c = 1 := by
    have h0 : (c - 1) * (matrixMatrixDef_60 γ τ₀).det = 0 := by linear_combination -hc₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right diff_det_eq_of_matrix_lem_6)
  rw [hc τ hτ s hs, hc1, one_mul]

end Arithmetic2.AbelianHeights

