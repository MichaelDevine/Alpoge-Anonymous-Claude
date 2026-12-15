module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred232

@[expose] public section

namespace Arithmetic2.AbelianHeights

open Matrix

theorem core_arithmetic_prop_lem_3484 (g M : ℕ) (hmul : IsMatrixMemPred)
    (hfin : IsMatrixExistsPred96) (h_eq_hyp_6964 : MatrixStruct12)
    (hcong : IsMatrixEqPred12 g M) : IsMatrixEqPred54 g M := by
  intro γ τ hγ hτ hfix
  rcases hcong γ hγ with h | h
  · left
    obtain ⟨k, hk, deriv_coeff_nat_deg_le_lem_6⟩ := hfin g γ τ hγ.1 hτ hfix
    exact h_eq_hyp_6964 _ γ 3 k le_rfl hk deriv_coeff_nat_deg_le_lem_6 h
  · right
    have hneg : -γ ∈ symplecticGroup (Fin g) ℤ := SymplecticGroup.neg_mem hγ.1
    have h_val_hyp_268 : matrixMatrixDef_20 (-γ) τ = τ := by
      rw [(hmul g γ γ τ hγ.1 hγ.1 hτ).2]
      exact hfix
    obtain ⟨k, hk, deriv_coeff_nat_deg_le_lem_6⟩ := hfin g (-γ) τ hneg hτ h_val_hyp_268
    have h1 : -γ = 1 := h_eq_hyp_6964 _ (-γ) 3 k le_rfl hk deriv_coeff_nat_deg_le_lem_6 h
    rw [← neg_neg γ, h1]

theorem matrix_mem_lem_228 (hB : IsMatrixLtPred48) (hE : IsMatrixExistsPred138)
    (h_step_hyp_58680 : IsDiffMatrixExistsPred2) (h_step_hyp_9386 : IsContMatrixExistsPred) (h_step_hyp_49488 : IsDiffMatrixExistsPred16)
    (hInj : IsMatrixExistsPred136) (matrix_eq_zero_lem_168 : IsMatrixExistsPred90) (g : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
      ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ → Siegel τ' → IsMatrixMatrixExistsPred16 M τ τ' →
        ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
          CoreArithmeticNs3394 (M * 2) γ ∧ τ' = matrixMatrixDef_20 γ τ := by
  obtain ⟨K, hK, h_exp_le_hyp_114⟩ := hE g 2 le_rfl
  refine ⟨K, hK, fun M hM log_height_le_lem_26 τ τ' hτ hτ' h_step_hyp_2004 => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K, rfl⟩ log_height_le_lem_26
  have hKM : K ∣ M := dvd_trans ⟨2, by ring⟩ log_height_le_lem_26
  have h_exists_hyp_262 := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 h_step_hyp_2004
  obtain ⟨F, h_diff_hyp_104, hF⟩ := h_step_hyp_58680 g 2 τ τ' le_rfl hτ hτ' (h_exp_le_hyp_114 M hM hKM τ τ' hτ hτ' h_exists_hyp_262)
  have hper := h_step_hyp_9386 g 2 τ τ' F le_rfl hτ hτ' h_diff_hyp_104.continuous hF
  obtain ⟨R, b, hRb⟩ := h_step_hyp_49488 g 2 τ F two_pos hτ h_diff_hyp_104 hper
  have hF' : ∀ z, IsMatrixExistsPred224 2 τ τ' z (R *ᵥ z + b) := fun z => by
    rw [← hRb z]
    exact hF z
  have val_fld_5684 : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ polynomialRingsDef_88 τ M p q + b =
      polynomialRingsDef_88 τ' M p q + ((2 : ℕ) : ℂ) • matrixMatrixDef_236 τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (polynomialRingsDef_88 τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := h_exists_hyp_262 p q
    refine hInj g 2 τ' _ _ le_rfl hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact matrix_eq_zero_lem_168 g 2 M τ τ' R b le_rfl hM h2 hτ hτ' hF' val_fld_5684

theorem core_arithmetic_lt_lem_408 (hB : IsMatrixLtPred48) (hE : IsMatrixExistsPred138)
    (h_step_hyp_58680 : IsDiffMatrixExistsPred2) (h_step_hyp_9386 : IsContMatrixExistsPred) (h_step_hyp_49488 : IsDiffMatrixExistsPred16)
    (hInj : IsMatrixExistsPred136) (matrix_eq_zero_lem_168 : IsMatrixExistsPred90) (hS : IsMatrixExistsPred232)
    (g : ℕ) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → IsMatrixExistsPred242 g M := by
  obtain ⟨K, hK, hC⟩ := matrix_mem_lem_228 hB hE h_step_hyp_58680 h_step_hyp_9386 h_step_hyp_49488 hInj matrix_eq_zero_lem_168 g
  obtain ⟨K₂, hK₂, hS'⟩ := hS g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM log_height_le_lem_26 τ τ' hτ hτ' h_step_hyp_2004 => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ'⟩ :=
    hC M hM (dvd_trans ⟨K₂, rfl⟩ log_height_le_lem_26) τ τ' hτ hτ' h_step_hyp_2004
  refine ⟨γ, hS' M hM (dvd_trans ⟨2 * K, by ring⟩ log_height_le_lem_26)
    (dvd_trans ⟨K * K₂, by ring⟩ log_height_le_lem_26) γ τ hγ hcong hτ ?_, hτ'⟩
  rw [← hτ']
  exact h_step_hyp_2004

theorem core_arithmetic_lt_lem_542 (hB : IsMatrixLtPred48)
    (hE : IsMatrixExistsPred138) (h_step_hyp_58680 : IsDiffMatrixExistsPred2) (h_step_hyp_9386 : IsContMatrixExistsPred)
    (h_step_hyp_49488 : IsDiffMatrixExistsPred16) (hInj : IsMatrixExistsPred136) (matrix_eq_zero_lem_168 : IsMatrixExistsPred90)
    (h_step_hyp_18876 : IsMatrixDetNeZeroPred2) (hmul : IsMatrixMemPred) (matrix_linear_le_lem_796 : IsMatrixEqPred32)
    (hgen : IsMatrixExistsPred218) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → IsMatrixEqPred12 g M := by
  obtain ⟨K, hK, hC⟩ := matrix_mem_lem_228 hB hE h_step_hyp_58680 h_step_hyp_9386 h_step_hyp_49488 hInj matrix_eq_zero_lem_168 g
  obtain ⟨τ₀, h_step_hyp_15398, h_supp_mem_hyp_54⟩ := hgen g
  refine ⟨2 * K * 3, by positivity, fun M hM log_height_le_lem_26 γ hγ => ?_⟩
  have h3 : (3 : ℤ) ∣ ((M * 2 : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_trans ⟨2 * K, by ring⟩ (dvd_mul_of_dvd_left log_height_le_lem_26 2))
  obtain ⟨γ', hγ', hcong, heq⟩ := hC M hM (dvd_trans ⟨3, rfl⟩ log_height_le_lem_26) τ₀ (matrixMatrixDef_20 γ τ₀) h_step_hyp_15398
    (h_step_hyp_18876 g γ τ₀ hγ.1 h_step_hyp_15398).2 (hγ.2 τ₀ h_step_hyp_15398)
  let G : symplecticGroup (Fin g) ℤ := ⟨γ', hγ'⟩
  have h_matrix_hyp_16 : ((G⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) *
      γ' = 1 := congrArg Subtype.val (inv_mul_cancel G)
  have h_step_hyp_41324 : γ' * ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1 := congrArg Subtype.val (mul_inv_cancel G)
  set δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
  have hδ : δ ∈ symplecticGroup (Fin g) ℤ := (G⁻¹).2
  have hfix : matrixMatrixDef_20 (δ * γ) τ₀ = τ₀ := by
    rw [(hmul g δ γ τ₀ hδ hγ.1 h_step_hyp_15398).1, heq, ← (hmul g δ γ' τ₀ hδ hγ' h_step_hyp_15398).1, h_matrix_hyp_16, matrix_linear_le_lem_796]
  have h_step_hyp_29266 : γ = γ' * (δ * γ) := by rw [← mul_assoc, h_step_hyp_41324, one_mul]
  rcases h_supp_mem_hyp_54 (δ * γ) (Submonoid.mul_mem _ hδ hγ.1) hfix with h | h
  · left
    rw [h_step_hyp_29266, h, mul_one]
    exact fun i j => dvd_trans h3 (hcong i j)
  · right
    rw [h_step_hyp_29266, h, mul_neg, mul_one, neg_neg]
    exact fun i j => dvd_trans h3 (hcong i j)

end Arithmetic2.AbelianHeights
