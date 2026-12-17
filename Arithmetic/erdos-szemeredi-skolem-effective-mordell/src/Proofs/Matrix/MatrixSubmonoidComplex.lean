module
public import Proofs.Matrix.MatrixComplexDeriv15

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

open Matrix

theorem aux_lem_29630 (g M : ℕ) (hmul : matrixComplexDef_81)
    (hfin : matrixComplexDef_91) (h_step_39932 : matrixDef_62)
    (hcong : matrixDef_43 g M) : matrixComplexDef_160 g M := by
  intro γ τ hγ hτ hfix
  rcases hcong γ hγ with h | h
  · left
    obtain ⟨k, hk, aux_sym_5406⟩ := hfin g γ τ hγ.1 hτ hfix
    exact h_step_39932 _ γ 3 k le_rfl hk aux_sym_5406 h
  · right
    have hneg : -γ ∈ symplecticGroup (Fin g) ℤ := SymplecticGroup.neg_mem hγ.1
    have h_step_43676 : matrixComplexDef_3 (-γ) τ = τ := by
      rw [(hmul g γ γ τ hγ.1 hγ.1 hτ).2]
      exact hfix
    obtain ⟨k, hk, aux_sym_5406⟩ := hfin g (-γ) τ hneg hτ h_step_43676
    have h1 : -γ = 1 := h_step_39932 _ (-γ) 3 k le_rfl hk aux_sym_5406 h
    rw [← neg_neg γ, h1]

theorem matrix_complex_lt_lem_2 (hB : matrixComplexDef_192) (hE : matrixComplexDef_118)
    (h_step_51950 : matrixComplexDerivDef_8) (h_step_8240 : matrixComplexContinuousDef_4) (h_step_43811 : matrixComplexDerivDef_30)
    (hInj : matrixComplexDef_117) (aux_sym_5952 : matrixComplexDef_80) (g : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
      ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → AuxNs1421 τ' → matrixComplexDef_166 M τ τ' →
        ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
          AuxNs5772 (M * 2) γ ∧ τ' = matrixComplexDef_3 γ τ := by
  obtain ⟨K, hK, h_step_42058⟩ := hE g 2 le_rfl
  refine ⟨K, hK, fun M hM aux_sym_2075 τ τ' hτ hτ' h_step_1732 => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K, rfl⟩ aux_sym_2075
  have hKM : K ∣ M := dvd_trans ⟨2, by ring⟩ aux_sym_2075
  have h_step_30331 := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 h_step_1732
  obtain ⟨F, h_step_55963, hF⟩ := h_step_51950 g 2 τ τ' le_rfl hτ hτ' (h_step_42058 M hM hKM τ τ' hτ hτ' h_step_30331)
  have hper := h_step_8240 g 2 τ τ' F le_rfl hτ hτ' h_step_55963.continuous hF
  obtain ⟨R, b, hRb⟩ := h_step_43811 g 2 τ F two_pos hτ h_step_55963 hper
  have hF' : ∀ z, matrixComplexDef_174 2 τ τ' z (R *ᵥ z + b) := fun z => by
    rw [← hRb z]
    exact hF z
  have aux_sym_9320 : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ aux_sym_728 τ M p q + b =
      aux_sym_728 τ' M p q + ((2 : ℕ) : ℂ) • aux_sym_8733 τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (aux_sym_728 τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := h_step_30331 p q
    refine hInj g 2 τ' _ _ le_rfl hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact aux_sym_5952 g 2 M τ τ' R b le_rfl hM h2 hτ hτ' hF' aux_sym_9320

theorem aux_lt_lem_618 (hB : matrixComplexDef_192) (hE : matrixComplexDef_118)
    (h_step_51950 : matrixComplexDerivDef_8) (h_step_8240 : matrixComplexContinuousDef_4) (h_step_43811 : matrixComplexDerivDef_30)
    (hInj : matrixComplexDef_117) (aux_sym_5952 : matrixComplexDef_80) (hS : matrixComplexDef_185)
    (g : ℕ) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → matrixComplexDef_196 g M := by
  obtain ⟨K, hK, hC⟩ := matrix_complex_lt_lem_2 hB hE h_step_51950 h_step_8240 h_step_43811 hInj aux_sym_5952 g
  obtain ⟨K₂, hK₂, hS'⟩ := hS g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM aux_sym_2075 τ τ' hτ hτ' h_step_1732 => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ'⟩ :=
    hC M hM (dvd_trans ⟨K₂, rfl⟩ aux_sym_2075) τ τ' hτ hτ' h_step_1732
  refine ⟨γ, hS' M hM (dvd_trans ⟨2 * K, by ring⟩ aux_sym_2075)
    (dvd_trans ⟨K * K₂, by ring⟩ aux_sym_2075) γ τ hγ hcong hτ ?_, hτ'⟩
  rw [← hτ']
  exact h_step_1732

theorem aux_lt_lem_809 (hB : matrixComplexDef_192)
    (hE : matrixComplexDef_118) (h_step_51950 : matrixComplexDerivDef_8) (h_step_8240 : matrixComplexContinuousDef_4)
    (h_step_43811 : matrixComplexDerivDef_30) (hInj : matrixComplexDef_117) (aux_sym_5952 : matrixComplexDef_80)
    (h_step_16678 : matrixDetComplexDef_27) (hmul : matrixComplexDef_81) (aux_sym_3753 : matrixComplexDef_70)
    (hgen : matrixComplexDef_167) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → matrixDef_43 g M := by
  obtain ⟨K, hK, hC⟩ := matrix_complex_lt_lem_2 hB hE h_step_51950 h_step_8240 h_step_43811 hInj aux_sym_5952 g
  obtain ⟨τ₀, h_step_13602, h_step_31574⟩ := hgen g
  refine ⟨2 * K * 3, by positivity, fun M hM aux_sym_2075 γ hγ => ?_⟩
  have h3 : (3 : ℤ) ∣ ((M * 2 : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_trans ⟨2 * K, by ring⟩ (dvd_mul_of_dvd_left aux_sym_2075 2))
  obtain ⟨γ', hγ', hcong, heq⟩ := hC M hM (dvd_trans ⟨3, rfl⟩ aux_sym_2075) τ₀ (matrixComplexDef_3 γ τ₀) h_step_13602
    (h_step_16678 g γ τ₀ hγ.1 h_step_13602).2 (hγ.2 τ₀ h_step_13602)
  let G : symplecticGroup (Fin g) ℤ := ⟨γ', hγ'⟩
  have h_step_22280 : ((G⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) *
      γ' = 1 := congrArg Subtype.val (inv_mul_cancel G)
  have h_step_36479 : γ' * ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1 := congrArg Subtype.val (mul_inv_cancel G)
  set δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
  have hδ : δ ∈ symplecticGroup (Fin g) ℤ := (G⁻¹).2
  have hfix : matrixComplexDef_3 (δ * γ) τ₀ = τ₀ := by
    rw [(hmul g δ γ τ₀ hδ hγ.1 h_step_13602).1, heq, ← (hmul g δ γ' τ₀ hδ hγ' h_step_13602).1, h_step_22280, aux_sym_3753]
  have h_step_25849 : γ = γ' * (δ * γ) := by rw [← mul_assoc, h_step_36479, one_mul]
  rcases h_step_31574 (δ * γ) (Submonoid.mul_mem _ hδ hγ.1) hfix with h | h
  · left
    rw [h_step_25849, h, mul_one]
    exact fun i j => dvd_trans h3 (hcong i j)
  · right
    rw [h_step_25849, h, mul_neg, mul_one, neg_neg]
    exact fun i j => dvd_trans h3 (hcong i j)

end aux_sym_5167.aux_sym_6953
