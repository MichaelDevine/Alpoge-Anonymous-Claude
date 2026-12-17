import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixTrace7
import Proofs.Matrix.MatrixDetRingHom14
import Proofs.Matrix.MatrixTraceFinrank3
import Proofs.Matrix.MatrixDetTrace7
import Proofs.Matrix.MatrixComplexContinuous3
import Proofs.Matrix.MatrixDetTraceEq13

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem aux_mem_lem_392 (hL2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := by
  obtain ⟨h₁, h₂, -, h₄⟩ := hL2 g
  rw [h₁]
  exact ((h₄ _ (h₂ γ).1).2 τ hτ).1

private theorem aux_eq_lem_3687 (hL2 : AuxNs459) (δ γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (δ * γ).1 τ = aux_sym_47 δ.1 (aux_sym_47 γ.1 τ) := by
  obtain ⟨h₁, h₂, -, h₄⟩ := hL2 g
  have hmul : aux_sym_345 (δ * γ).1 = aux_sym_345 δ.1 * aux_sym_345 γ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h₁, h₁, h₁, hmul]
  exact ((h₄ _ (h₂ γ).1).2 τ hτ).2.2 _ (h₂ δ).1

private theorem aux_eq_lem_11418 (hL2 : AuxNs459) (δ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 δ⁻¹.1 (aux_sym_47 δ.1 τ) = τ := by
  obtain ⟨h₁, -, h₃, -⟩ := hL2 g
  rw [← aux_eq_lem_3687 hL2 _ _ hτ, inv_mul_cancel, h₁]
  have aux_sym_3753 : aux_sym_345 (1 : aux_sym_5458 g).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [aux_sym_3753]
  exact (h₃ τ).1

private theorem aux_eq_lem_11271 (hL2 : AuxNs459) (aux_sym_9280 : aux_sym_11004) {𝔩 : Lie g} {τ₀ : aux_sym_3628 g} (hN : aux_sym_5787 𝔩 τ₀)
    (γ : aux_sym_5458 g) : ∃ h_step_24355 : Lie g, aux_sym_5787 h_step_24355 (aux_sym_47 γ.1 τ₀) ∧ aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀ = aux_sym_179 h_step_24355 (aux_sym_47 γ.1 τ₀) := by
  obtain ⟨h₁, h₂, -, -⟩ := hL2 g
  have hα := (h₂ γ).1
  obtain ⟨h_step_24355, hC⟩ := (aux_sym_9280 g _ hα).1 𝔩
  have h := ((aux_sym_9280 g _ hα).2.2 𝔩 h_step_24355 hC).2.2 τ₀ hN.1
  have hact : aux_sym_47 γ.1 = complexDef_601 (aux_sym_345 γ.1) := funext (h₁ γ.1)
  exact ⟨h_step_24355, hact ▸ h.1 hN, hact ▸ h.2.2.2.1⟩

private theorem of_compact_lem_2 (hL2 : AuxNs459) (h_step_6398 : aux_sym_6087) (hW : auxDef_3095) {𝔩 : Lie g} {τ₀ : aux_sym_3628 g}
    (hN : aux_sym_5787 𝔩 τ₀) (K : Set (aux_sym_3628 g)) (hK : K ⊆ aux_sym_5808 g) (hKc : IsCompact K) :
    (aux_sym_6206 (aux_sym_179 𝔩 τ₀) K).Finite := by
  obtain ⟨c, G, hc, hG⟩ := (h_step_6398 g).2.2.2.1 K hK hKc
  have hF := hW g c 𝔩 τ₀ hc hN
  refine (G.finite_toSet.biUnion fun δ _ => hF.image fun Z => aux_sym_47 δ⁻¹.1 '' Z).subset ?_
  rintro Z ⟨⟨γ, rfl⟩, κ, h_step_26804, h_step_24181⟩
  obtain ⟨δ, h_step_2080, hδ⟩ := hG κ h_step_24181
  have hcomp : aux_sym_47 δ.1 '' (aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀) = aux_sym_47 (δ * γ).1 '' aux_sym_179 𝔩 τ₀ := by
    rw [Set.image_image]
    exact Set.image_congr fun τ hτ => (aux_eq_lem_3687 hL2 δ γ hτ.1).symm
  have h_step_23599 : aux_sym_47 δ.1 '' (aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀) ∈ aux_sym_6206 (aux_sym_179 𝔩 τ₀) {τ | AuxNs143 c τ} :=
    ⟨⟨δ * γ, hcomp⟩, aux_sym_47 δ.1 κ, Set.mem_image_of_mem _ h_step_26804, hδ⟩
  have h_step_14939 : aux_sym_47 δ⁻¹.1 '' (aux_sym_47 δ.1 '' (aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀)) = aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀ := by
    rw [Set.image_image]
    conv_rhs => rw [← Set.image_id (aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀)]
    refine Set.image_congr ?_
    rintro σ ⟨τ, hτ, rfl⟩
    exact aux_eq_lem_11418 hL2 δ (aux_mem_lem_392 hL2 γ hτ.1)
  exact Set.mem_biUnion (Finset.mem_coe.2 h_step_2080) ⟨_, h_step_23599, h_step_14939⟩

theorem aux_lem_15775 : compactDef_3 := by
  have hL2 := aux_lem_15994
  have aux_sym_9456 := aux_lem_17283
  have aux_sym_9280 := aux_lem_27086
  have h_step_6398 := aux_lem_18559
  have hW := aux_lem_23447
  intro g 𝔩 τ₀ hN
  refine ⟨of_compact_lem_2 hL2 h_step_6398 hW hN, fun Γ => ?_⟩
  have aux_sym_9871 : ∀ (O K : Set (aux_sym_3628 g)), IsCompact K → K ⊆ aux_sym_5808 g → O ∩ aux_sym_5808 g ⊆ K →
      ∃ 𝒳 : Set (Set (aux_sym_3628 g)), 𝒳.Finite ∧ (∀ Z ∈ 𝒳, ∃ γ ∈ Γ, Z = aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀) ∧
        O ∩ aux_sym_1032 Γ (aux_sym_179 𝔩 τ₀) ⊆ ⋃₀ 𝒳 := by
    intro O K hKc hKs h_step_22432
    refine ⟨{Z ∈ aux_sym_6206 (aux_sym_179 𝔩 τ₀) K | ∃ γ ∈ Γ, Z = aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀},
      (of_compact_lem_2 hL2 h_step_6398 hW hN K hKs hKc).subset fun Z aux_sym_5944 => aux_sym_5944.1, fun Z aux_sym_5944 => aux_sym_5944.2, ?_⟩
    rintro σ ⟨h_step_11270, γ, hγ, τ, hτ, rfl⟩
    have hs : aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := aux_mem_lem_392 hL2 γ hτ.1
    exact ⟨aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀, ⟨⟨⟨γ, rfl⟩, aux_sym_47 γ.1 τ, Set.mem_image_of_mem _ hτ, h_step_22432 ⟨h_step_11270, hs⟩⟩,
      γ, hγ, rfl⟩, Set.mem_image_of_mem _ hτ⟩
  refine ⟨fun τ hτ aux_sym_446 => ?_, fun h_step_24355 τ' hN' hsub => ?_⟩
  · obtain ⟨O, K, hO, h_step_55849, hKc, hKs, h_step_22432⟩ := (h_step_6398 g).2.2.2.2 τ hτ
    obtain ⟨𝒳, h_step_15878, aux_sym_5944, hcov⟩ := aux_sym_9871 O K hKc hKs h_step_22432
    have h_step_42591 : τ ∈ closure (⋃₀ 𝒳) := closure_mono hcov (hO.inter_closure ⟨h_step_55849, aux_sym_446⟩)
    rw [h_step_15878.closure_sUnion, Set.mem_iUnion₂] at h_step_42591
    obtain ⟨Z, h_step_54346, h_step_27368⟩ := h_step_42591
    obtain ⟨γ, hγ, rfl⟩ := aux_sym_5944 Z h_step_54346
    obtain ⟨h_step_45841, h_step_48616, heq⟩ := aux_eq_lem_11271 hL2 aux_sym_9280 hN γ
    rw [heq] at h_step_27368
    have hmem := (aux_sym_9456 g h_step_45841 _ h_step_48616).2.2.1 τ hτ h_step_27368
    rw [← heq] at hmem
    obtain ⟨τ'', h_step_45830, rfl⟩ := hmem
    exact ⟨γ, hγ, τ'', h_step_45830, rfl⟩
  · obtain ⟨O, K, hO, h_step_55849, hKc, hKs, h_step_22432⟩ := (h_step_6398 g).2.2.2.2 τ' hN'.1
    obtain ⟨𝒳, h_step_15878, aux_sym_5944, hcov⟩ := aux_sym_9871 O K hKc hKs h_step_22432
    have hws : ∀ Z ∈ 𝒳, ∃ h_step_45841 τ'', aux_sym_5787 h_step_45841 τ'' ∧ Z = aux_sym_179 h_step_45841 τ'' := by
      intro Z h_step_54346
      obtain ⟨γ, -, rfl⟩ := aux_sym_5944 Z h_step_54346
      obtain ⟨h_step_45841, h_step_48616, heq⟩ := aux_eq_lem_11271 hL2 aux_sym_9280 hN γ
      exact ⟨h_step_45841, _, h_step_48616, heq⟩
    obtain ⟨Z, h_step_54346, h_step_36483⟩ := (aux_sym_9456 g h_step_24355 τ' hN').2.2.2.2 O 𝒳 hO h_step_55849 h_step_15878 hws
      fun σ hσ => hcov ⟨hσ.1, hsub hσ.2⟩
    obtain ⟨γ, hγ, rfl⟩ := aux_sym_5944 Z h_step_54346
    exact ⟨γ, hγ, h_step_36483⟩

end aux_sym_9078
