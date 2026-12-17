module
public import Proofs.Matrix.MatrixDetComplex35
public import Proofs.Matrix.MatrixDetComplexEq24
public import Proofs.Matrix.MatrixDetComplexEq19
public import Proofs.Measure.MeasurableMeasureIntegrable3
public import Proofs.Measure.MeasureIntegrableIntegralLe11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private lemma complex_eq_lem_75 {u : Fin g → ℤ} (hu : ∀ i, 2 ∣ u i) :
    (fun i => ((u i : ℤ) : ℂ) / 2) = complexDef_594 (fun i => u i / 2) := by
  ext i
  obtain ⟨k, hk⟩ := hu i
  simp only [complexDef_594, hk, Int.mul_ediv_cancel_left k two_ne_zero]
  push_cast
  ring

private lemma eq_of_matrix_complex_lem_9 (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ)
    (z : Fin g → ℂ) : matrixComplexExpDef_12 τ (complexDef_594 u) (complexDef_594 v) z = matrixComplexExpDef_12 τ 0 0 z := by
  have h1 := eq_of_matrix_complex_lem_79 τ 0 (complexDef_594 v) z u
  have h2 := exp_of_matrix_complex_lem_11 τ 0 0 z v
  rw [zero_add] at h1 h2
  rw [h1, h2, zero_dotProduct, mul_zero, Complex.exp_zero, one_mul]

private lemma of_matrix_lem_139 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : AuxNs5772 2 γ) (i j : Fin g) : 2 ∣ γ.toBlocks₂₁ i j := by
  have := h (Sum.inr i) (Sum.inl j)
  simpa [toBlocks₂₁] using this

private lemma of_matrix_lem_151 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : AuxNs5772 2 γ) (i j : Fin g) : 2 ∣ γ.toBlocks₁₂ i j := by
  have := h (Sum.inl i) (Sum.inr j)
  simpa [toBlocks₁₂] using this

private lemma of_matrix_lem_168 {n m : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : AuxNs5772 (n * m) γ) : AuxNs5772 m γ := fun i j =>
  dvd_trans (by exact_mod_cast Dvd.intro_left n rfl) (h i j)

theorem complex_ne_zero_of_matrix_lem_7 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h2 : AuxNs5772 2 γ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) : ∃ s : ℂ, s ≠ 0 ∧ matrixComplexExpDef_5 γ τ s := by
  obtain ⟨s, hs0, hs⟩ := complex_exp_ne_zero_of_matrix_lem aux_lem_33507
    aux_lem_28445 aux_lem_32920 hγ hτ
  have hCD : ∀ i, 2 ∣ (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i := fun i => by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => (of_matrix_lem_139 h2 i k).mul_right _
  have hAB : ∀ i, 2 ∣ (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i := fun i => by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => by
      simpa [transpose_apply] using (of_matrix_lem_151 h2 i k).mul_left (γ.toBlocks₁₁ i k)
  have e1 : (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) =
      complexDef_594 (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i / 2) := complex_eq_lem_75 hCD
  have e2 : (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) =
      complexDef_594 (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i / 2) := complex_eq_lem_75 hAB
  refine ⟨s, hs0, fun z => ?_⟩
  have hz := hs z
  rw [e1, e2, eq_of_matrix_complex_lem_9] at hz
  exact hz

theorem aux_lem_18403 (hF : matrixDetComplexDef_3) :
    matrixDetComplexDef_72 := by
  intro g
  obtain ⟨K, hK, hF'⟩ := hF g
  refine ⟨2 * K, by omega, fun γ hγ hcong τ hτ z => ?_⟩
  have hK' : AuxNs5772 K γ := of_matrix_lem_168 hcong
  have h2 : AuxNs5772 2 γ := of_matrix_lem_168 (by rwa [mul_comm] at hcong)
  obtain ⟨s, -, hs⟩ := complex_ne_zero_of_matrix_lem_7 hγ h2 hτ
  have hsq := hF' γ hγ hK' τ hτ s hs
  set q := z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (matrixComplexDef_27 γ τ)⁻¹ᵀ) *ᵥ z with hq
  have hθ : matrixComplexExpDef_12 (matrixComplexDef_3 γ τ) 0 0 ((matrixComplexDef_27 γ τ)⁻¹ᵀ *ᵥ z) =
      s * matrixComplexExpDef_12 τ 0 0 z * exp (Real.pi * I * q) := by
    rw [← hs z, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have aux_sym_4200 : exp (2 * Real.pi * I * q) = exp (Real.pi * I * q) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hθ, ← hsq, aux_sym_4200]
  ring

theorem aux_lem_25324 : auxDef_12080 := by
  intro hC hV g
  obtain ⟨K, hK, hV'⟩ := hV g
  refine ⟨2 * K, by omega, fun γ hγ hcong τ hτ s hs => ?_⟩
  have hK' : AuxNs5772 K γ := of_matrix_lem_168 hcong
  have h2 : AuxNs5772 2 γ := of_matrix_lem_168 (by rwa [mul_comm] at hcong)
  obtain ⟨c, hc⟩ := hC g γ hγ h2
  obtain ⟨τ₀, h_step_13602, s₀, hs₀, h_step_53367⟩ := hV' γ hγ hK'
  have aux_sym_6395 : (matrixComplexDef_27 γ τ₀).det ≠ 0 :=
    (aux_lem_33507 g γ hγ τ₀ h_step_13602).1.ne_zero
  have hc₀ := hc τ₀ h_step_13602 s₀ hs₀
  rw [h_step_53367] at hc₀
  have hc1 : c = 1 := by
    have h0 : (c - 1) * (matrixComplexDef_27 γ τ₀).det = 0 := by linear_combination -hc₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right aux_sym_6395)
  rw [hc τ hτ s hs, hc1, one_mul]

end aux_sym_5167.aux_sym_6953

