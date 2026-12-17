import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixTrace7
import Proofs.Matrix.MatrixDetRingHom14
import Proofs.Matrix.MatrixTraceFinrank3
import Proofs.Matrix.MatrixDetTrace7
import Proofs.Matrix.MatrixComplexContinuous3
import Proofs.Matrix.MatrixCompactFinsetMem

set_option autoImplicit false
namespace aux_sym_9078

variable {g : ℕ}

private lemma aux_sym_2869 (a b : AuxNs196 g ℤ) : aux_sym_345 (a * b) = aux_sym_345 a * aux_sym_345 b :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma aux_eq_lem_9282 : aux_sym_345 (1 : AuxNs196 g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma aux_sym_10662 (hL2 : AuxNs459) (γ δ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 γ.1 (aux_sym_47 δ.1 τ) = aux_sym_47 (γ * δ).1 τ := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  simp only [h1]
  rw [show ((γ * δ : aux_sym_5458 g) : AuxNs196 g ℤ) = γ.1 * δ.1 from rfl, aux_sym_2869]
  exact (((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1).symm

private lemma aux_eq_lem_9901 (hL2 : AuxNs459) (τ : aux_sym_3628 g) : aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  rw [h1, show ((1 : aux_sym_5458 g) : AuxNs196 g ℤ) = 1 from rfl, aux_eq_lem_9282]
  exact (h3 τ).1

private lemma aux_eq_lem_11418 (hL2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (γ⁻¹).1 (aux_sym_47 γ.1 τ) = τ := by
  rw [aux_sym_10662 hL2 _ _ hτ, inv_mul_cancel, aux_eq_lem_9901 hL2]

private lemma aux_eq_lem_444 (hL2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 γ.1 (aux_sym_47 (γ⁻¹).1 τ) = τ := by
  rw [aux_sym_10662 hL2 _ _ hτ, mul_inv_cancel, aux_eq_lem_9901 hL2]

theorem aux_lem_25598 : auxDef_1449 := by
  intro g 𝔩 τ₀ O hN hO ⟨τ₁, h_step_39794, h_step_33669⟩
  have hL2 := aux_lem_15994
  obtain ⟨h_step_36108, h_step_31352, -, hsub, -⟩ := aux_lem_17283 g 𝔩 τ₀ hN
  have h_step_11660 : ∀ γ : aux_sym_5458 g, ∃ h_step_24355 τ', aux_sym_5787 h_step_24355 τ' ∧ aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀ = aux_sym_179 h_step_24355 τ' ∧
      aux_sym_5355 h_step_24355 τ' = aux_sym_5355 𝔩 τ₀ := by
    intro γ
    obtain ⟨h1, h2, -, -⟩ := hL2 g
    obtain ⟨hcj, -, hcon⟩ := aux_lem_27086 g _ (h2 γ).1
    obtain ⟨h_step_24355, h_step_29375⟩ := hcj 𝔩
    obtain ⟨-, -, h_step_12352⟩ := hcon 𝔩 h_step_24355 h_step_29375
    obtain ⟨h_step_28412, -, -, h_step_5657, h_step_23904⟩ := h_step_12352 τ₀ hN.1
    refine ⟨h_step_24355, _, h_step_28412 hN, ?_, h_step_23904⟩
    rw [← h_step_5657]
    exact Set.image_congr fun τ _ => h1 _ _
  have h_step_23259 : ∀ γ : aux_sym_5458 g, aux_sym_179 𝔩 τ₀ ⊆ aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀ → aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀ = aux_sym_179 𝔩 τ₀ := by
    intro γ hXZ
    obtain ⟨h_step_24355, τ', hN', aux_sym_5944, h_step_23904⟩ := h_step_11660 γ
    rw [aux_sym_5944] at hXZ ⊢
    obtain ⟨-, h_step_26961, -, -, -⟩ := aux_lem_17283 g h_step_24355 τ' hN'
    obtain ⟨h_step_30615, h_step_1305, h_step_41197⟩ := h_step_26961 τ₀ (hXZ h_step_36108)
    rw [← h_step_1305] at hXZ ⊢
    exact (((hsub h_step_24355 h_step_30615).2 hXZ).2 (by rw [h_step_41197, h_step_23904])).symm
  obtain ⟨O₁, K, h_step_26234, h_step_12828, hK, hKs, h_step_18038⟩ := (aux_lem_18559 g).2.2.2.2 τ₁ h_step_33669.1
  have hfin : (aux_sym_6206 (aux_sym_179 𝔩 τ₀) K).Finite := (aux_lem_15775 g 𝔩 τ₀ hN).1 K hKs hK
  set 𝒳 : Set (Set (aux_sym_3628 g)) := {Z ∈ aux_sym_6206 (aux_sym_179 𝔩 τ₀) K | Z ≠ aux_sym_179 𝔩 τ₀}
  have h_step_51365 : 𝒳.Finite := hfin.subset fun Z aux_sym_5944 => aux_sym_5944.1
  have h_step_20769 : ∀ Z ∈ 𝒳, ∃ h_step_24355 τ', aux_sym_5787 h_step_24355 τ' ∧ Z = aux_sym_179 h_step_24355 τ' := by
    rintro Z ⟨⟨⟨γ, rfl⟩, -⟩, -⟩
    obtain ⟨h_step_24355, τ', hN', aux_sym_5944, -⟩ := h_step_11660 γ
    exact ⟨h_step_24355, τ', hN', aux_sym_5944⟩
  obtain ⟨hN₁, h_step_39756, -⟩ := h_step_31352 τ₁ h_step_33669
  have hτ₂ : ∃ τ₂ ∈ O ∩ O₁ ∩ aux_sym_179 𝔩 τ₀, τ₂ ∉ ⋃₀ 𝒳 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨-, -, -, -, hcov⟩ := aux_lem_17283 g 𝔩 τ₁ hN₁
    obtain ⟨Z, h_step_54346, hXZ⟩ := hcov (O ∩ O₁) 𝒳 (hO.inter h_step_26234) ⟨h_step_39794, h_step_12828⟩ h_step_51365 h_step_20769
      (by rw [h_step_39756]; exact hcon)
    rw [h_step_39756] at hXZ
    obtain ⟨⟨⟨γ, rfl⟩, -⟩, aux_sym_8036⟩ := h_step_54346
    exact aux_sym_8036 (h_step_23259 γ hXZ)
  obtain ⟨τ₂, ⟨⟨h_step_2611, h_step_36201⟩, h_step_20767⟩, h_step_55477⟩ := hτ₂
  have hclosed : ∀ τ ∈ aux_sym_5808 g, τ ∈ closure (⋃₀ 𝒳) → τ ∈ ⋃₀ 𝒳 := by
    intro τ h_step_52148 h_step_13612
    rw [h_step_51365.closure_sUnion, Set.mem_iUnion₂] at h_step_13612
    obtain ⟨Z, aux_sym_5944, h_step_27368⟩ := h_step_13612
    obtain ⟨h_step_24355, τ', hN', rfl⟩ := h_step_20769 Z aux_sym_5944
    exact ⟨_, aux_sym_5944, (aux_lem_17283 g h_step_24355 τ' hN').2.2.1 τ h_step_52148 h_step_27368⟩
  refine ⟨O ∩ O₁ ∩ (closure (⋃₀ 𝒳))ᶜ, fun τ h => h.1.1,
    (hO.inter h_step_26234).inter isClosed_closure.isOpen_compl,
    ⟨τ₂, ⟨⟨h_step_2611, h_step_36201⟩, fun hc => h_step_55477 (hclosed τ₂ h_step_20767.1 hc)⟩, h_step_20767⟩, ?_⟩
  rintro τ ⟨⟨⟨-, h_step_20663⟩, h_step_13612⟩, h_step_49954⟩ γ h_step_15608
  have h_step_52148 : τ ∈ aux_sym_5808 g := h_step_49954.1
  have hinv : aux_sym_47 (γ⁻¹).1 '' aux_sym_179 𝔩 τ₀ = aux_sym_179 𝔩 τ₀ := by
    by_contra aux_sym_8036
    have h_step_27368 : τ ∈ aux_sym_47 (γ⁻¹).1 '' aux_sym_179 𝔩 τ₀ := ⟨_, h_step_15608, aux_eq_lem_11418 hL2 γ h_step_52148⟩
    exact h_step_13612 (subset_closure ⟨_, ⟨⟨⟨γ⁻¹, rfl⟩, τ, h_step_27368, h_step_18038 ⟨h_step_20663, h_step_52148⟩⟩, aux_sym_8036⟩, h_step_27368⟩)
  calc aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀ = aux_sym_47 γ.1 '' (aux_sym_47 (γ⁻¹).1 '' aux_sym_179 𝔩 τ₀) := by rw [hinv]
    _ = aux_sym_179 𝔩 τ₀ := by
      rw [Set.image_image]
      exact (Set.image_congr fun x hx => aux_eq_lem_444 hL2 γ hx.1).trans                           (Set.image_id _)

end aux_sym_9078
