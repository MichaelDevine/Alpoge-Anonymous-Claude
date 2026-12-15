import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ConvexMeasureNs1494
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmetic472
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleAbsEq
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmeticNs3616
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearMatrix
import Proofs.CoreArithmetic.MatrixLinearNs2372PolynomialRingsMem

set_option autoImplicit false
namespace MatrixLinearNs2372

variable {g : ℕ}

private lemma matrix_eq_lem_772 (a b : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (a * b) = combinatoricsGraphDef_32 a * combinatoricsGraphDef_32 b :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma matrix_eq_lem_1702 : combinatoricsGraphDef_32 (1 : AbelianHeightsNs14 g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma core_arithmetic_eq_lem_24950 (hL2 : ArtinGaloisNs94) (γ δ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction γ.1 (arithmeticAction δ.1 τ) = arithmeticAction (γ * δ).1 τ := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  simp only [h1]
  rw [show ((γ * δ : IsMultiplicativeSpectrumPoint g) : AbelianHeightsNs14 g ℤ) = γ.1 * δ.1 from rfl, matrix_eq_lem_772]
  exact (((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1).symm

private lemma core_arithmetic_eq_lem_15350 (hL2 : ArtinGaloisNs94) (τ : ArtinGaloisNs1088 g) : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  rw [h1, show ((1 : IsMultiplicativeSpectrumPoint g) : AbelianHeightsNs14 g ℤ) = 1 from rfl, matrix_eq_lem_1702]
  exact (h3 τ).1

private lemma core_arithmetic_eq_lem_17706 (hL2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (γ⁻¹).1 (arithmeticAction γ.1 τ) = τ := by
  rw [core_arithmetic_eq_lem_24950 hL2 _ _ hτ, inv_mul_cancel, core_arithmetic_eq_lem_15350 hL2]

private lemma core_arithmetic_eq_lem_540 (hL2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction γ.1 (arithmeticAction (γ⁻¹).1 τ) = τ := by
  rw [core_arithmetic_eq_lem_24950 hL2 _ _ hτ, mul_inv_cancel, core_arithmetic_eq_lem_15350 hL2]

theorem core_arithmetic_eq_lem_19744 : IsLinearRecurrenceExistsPred8 := by
  intro g 𝔩 τ₀ O hN hO ⟨τ₁, h_step_hyp_45066, h_step_hyp_38136⟩
  have hL2 := abelian_heights_eq_lem_1568
  obtain ⟨h_step_hyp_40880, h_step_hyp_35558, -, hsub, -⟩ := matrix_linear_mem_lem_1424 g 𝔩 τ₀ hN
  have h_not_hyp_46 : ∀ γ : IsMultiplicativeSpectrumPoint g, ∃ h_step_hyp_27536 τ', ArtinGaloisNs1668 h_step_hyp_27536 τ' ∧ arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀ = submoduleAbsDef h_step_hyp_27536 τ' ∧
      finrankDef_12 h_step_hyp_27536 τ' = finrankDef_12 𝔩 τ₀ := by
    intro γ
    obtain ⟨h1, h2, -, -⟩ := hL2 g
    obtain ⟨hcj, -, hcon⟩ := det_eq_lem_296 g _ (h2 γ).1
    obtain ⟨h_step_hyp_27536, h_step_hyp_33348⟩ := hcj 𝔩
    obtain ⟨-, -, h_prod_mem_hyp_4⟩ := hcon 𝔩 h_step_hyp_27536 h_step_hyp_33348
    obtain ⟨h_step_hyp_32212, -, -, h_step_hyp_6472, h_finrank_le_hyp_74⟩ := h_prod_mem_hyp_4 τ₀ hN.1
    refine ⟨h_step_hyp_27536, _, h_step_hyp_32212 hN, ?_, h_finrank_le_hyp_74⟩
    rw [← h_step_hyp_6472]
    exact Set.image_congr fun τ _ => h1 _ _
  have h_step_hyp_26318 : ∀ γ : IsMultiplicativeSpectrumPoint g, submoduleAbsDef 𝔩 τ₀ ⊆ arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀ → arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀ = submoduleAbsDef 𝔩 τ₀ := by
    intro γ hXZ
    obtain ⟨h_step_hyp_27536, τ', hN', IsConvexMeasureExistsPred82, h_finrank_le_hyp_74⟩ := h_not_hyp_46 γ
    rw [IsConvexMeasureExistsPred82] at hXZ ⊢
    obtain ⟨-, h_step_hyp_30548, -, -, -⟩ := matrix_linear_mem_lem_1424 g h_step_hyp_27536 τ' hN'
    obtain ⟨h_step_hyp_34744, h_step_hyp_1536, h_finrank_le_hyp_122⟩ := h_step_hyp_30548 τ₀ (hXZ h_step_hyp_40880)
    rw [← h_step_hyp_1536] at hXZ ⊢
    exact (((hsub h_step_hyp_27536 h_step_hyp_34744).2 hXZ).2 (by rw [h_finrank_le_hyp_122, h_finrank_le_hyp_74])).symm
  obtain ⟨O₁, K, h_step_hyp_29690, h_step_hyp_14552, hK, hKs, h_step_hyp_20386⟩ := (matrix_linear_eq_lem_7884 g).2.2.2.2 τ₁ h_step_hyp_38136.1
  have hfin : (IsAbsExistsPred210 (submoduleAbsDef 𝔩 τ₀) K).Finite := (core_arithmetic_eq_lem_12172 g 𝔩 τ₀ hN).1 K hKs hK
  set 𝒳 : Set (Set (ArtinGaloisNs1088 g)) := {Z ∈ IsAbsExistsPred210 (submoduleAbsDef 𝔩 τ₀) K | Z ≠ submoduleAbsDef 𝔩 τ₀}
  have h_finite_hyp_208 : 𝒳.Finite := hfin.subset fun Z IsConvexMeasureExistsPred82 => IsConvexMeasureExistsPred82.1
  have h_exists_hyp_190 : ∀ Z ∈ 𝒳, ∃ h_step_hyp_27536 τ', ArtinGaloisNs1668 h_step_hyp_27536 τ' ∧ Z = submoduleAbsDef h_step_hyp_27536 τ' := by
    rintro Z ⟨⟨⟨γ, rfl⟩, -⟩, -⟩
    obtain ⟨h_step_hyp_27536, τ', hN', IsConvexMeasureExistsPred82, -⟩ := h_not_hyp_46 γ
    exact ⟨h_step_hyp_27536, τ', hN', IsConvexMeasureExistsPred82⟩
  obtain ⟨hN₁, h_mem_hyp_3076, -⟩ := h_step_hyp_35558 τ₁ h_step_hyp_38136
  have hτ₂ : ∃ τ₂ ∈ O ∩ O₁ ∩ submoduleAbsDef 𝔩 τ₀, τ₂ ∉ ⋃₀ 𝒳 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨-, -, -, -, hcov⟩ := matrix_linear_mem_lem_1424 g 𝔩 τ₁ hN₁
    obtain ⟨Z, h_step_hyp_61414, hXZ⟩ := hcov (O ∩ O₁) 𝒳 (hO.inter h_step_hyp_29690) ⟨h_step_hyp_45066, h_step_hyp_14552⟩ h_finite_hyp_208 h_exists_hyp_190
      (by rw [h_mem_hyp_3076]; exact hcon)
    rw [h_mem_hyp_3076] at hXZ
    obtain ⟨⟨⟨γ, rfl⟩, -⟩, coeff_ne_zero_of_val_lem⟩ := h_step_hyp_61414
    exact coeff_ne_zero_of_val_lem (h_step_hyp_26318 γ hXZ)
  obtain ⟨τ₂, ⟨⟨h_step_hyp_3014, h_step_hyp_40986⟩, h_step_hyp_23464⟩, h_step_hyp_62662⟩ := hτ₂
  have hclosed : ∀ τ ∈ absDef_314 g, τ ∈ closure (⋃₀ 𝒳) → τ ∈ ⋃₀ 𝒳 := by
    intro τ h_mem_hyp_4058 h_eq_hyp_2388
    rw [h_finite_hyp_208.closure_sUnion, Set.mem_iUnion₂] at h_eq_hyp_2388
    obtain ⟨Z, IsConvexMeasureExistsPred82, h_mem_hyp_2108⟩ := h_eq_hyp_2388
    obtain ⟨h_step_hyp_27536, τ', hN', rfl⟩ := h_exists_hyp_190 Z IsConvexMeasureExistsPred82
    exact ⟨_, IsConvexMeasureExistsPred82, (matrix_linear_mem_lem_1424 g h_step_hyp_27536 τ' hN').2.2.1 τ h_mem_hyp_4058 h_mem_hyp_2108⟩
  refine ⟨O ∩ O₁ ∩ (closure (⋃₀ 𝒳))ᶜ, fun τ h => h.1.1,
    (hO.inter h_step_hyp_29690).inter isClosed_closure.isOpen_compl,
    ⟨τ₂, ⟨⟨h_step_hyp_3014, h_step_hyp_40986⟩, fun hc => h_step_hyp_62662 (hclosed τ₂ h_step_hyp_23464.1 hc)⟩, h_step_hyp_23464⟩, ?_⟩
  rintro τ ⟨⟨⟨-, h_step_hyp_23336⟩, h_eq_hyp_2388⟩, h_step_hyp_56442⟩ γ h_step_hyp_17702
  have h_mem_hyp_4058 : τ ∈ absDef_314 g := h_step_hyp_56442.1
  have hinv : arithmeticAction (γ⁻¹).1 '' submoduleAbsDef 𝔩 τ₀ = submoduleAbsDef 𝔩 τ₀ := by
    by_contra coeff_ne_zero_of_val_lem
    have h_mem_hyp_2108 : τ ∈ arithmeticAction (γ⁻¹).1 '' submoduleAbsDef 𝔩 τ₀ := ⟨_, h_step_hyp_17702, core_arithmetic_eq_lem_17706 hL2 γ h_mem_hyp_4058⟩
    exact h_eq_hyp_2388 (subset_closure ⟨_, ⟨⟨⟨γ⁻¹, rfl⟩, τ, h_mem_hyp_2108, h_step_hyp_20386 ⟨h_step_hyp_23336, h_mem_hyp_4058⟩⟩, coeff_ne_zero_of_val_lem⟩, h_mem_hyp_2108⟩)
  calc arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀ = arithmeticAction γ.1 '' (arithmeticAction (γ⁻¹).1 '' submoduleAbsDef 𝔩 τ₀) := by rw [hinv]
    _ = submoduleAbsDef 𝔩 τ₀ := by
      rw [Set.image_image]
      exact (Set.image_congr fun x hx => core_arithmetic_eq_lem_540 hL2 γ hx.1).trans                           (Set.image_id _)

end MatrixLinearNs2372
