module
public import Proofs.NumberField.NumberFieldDerivationMatrix

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs5360
open aux_sym_4157 NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.V.aux_sym_956 AuxNs4790

variable {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ}

theorem le_of_derivation_lem_126 (hFE : numberFieldDerivationLinearMapDef) (h_step_11496 : AuxNs6223) (hCF : numberFieldDef_35)
    (𝒜 : V.AuxStruct20 q s) (aux_sym_1508 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (aux_sym_2511 : ∀ a b, aux_sym_1508 b (𝒜.τ a) = if a = b then 1 else 0) {K : V.AuxNs84} {φ κ : V.K} {i : Fin (q + 1)}
    (hK : K.auxDef_13528 (φ • aux_sym_245 𝒜.τ)) (hκ : K.auxDef_9563 (𝒜.U i) κ) (hU : ∃ x, x ∈ (𝒜.U i).1)
    (O : ValuationSubring V.K) (hO : AuxNs711 O (𝒜.t i)) :
    ∃ I : Fin V.dim → Fin s, 1 ≤ O.valuation (κ / φ * aux_sym_211 (⇑aux_sym_1508) (𝒜.t i ∘ I)) := by
  obtain ⟨x, hx⟩ := hU
  have h_step_18868 : κ ≠ 0 := by
    intro h0
    exact (hκ x hx).1 (by simp [h0])
  have h_step_1004 : φ ≠ 0 := by
    intro h0
    exact hK.1 (by simp [h0])
  obtain ⟨I, c, h_step_29086, hc⟩ := hCF k V (𝒜.U i) s (𝒜.t i) K (φ • aux_sym_245 𝒜.τ) κ O ⟨x, hx⟩
    (𝒜.aux_sym_9165 i) hK hκ hO
  obtain ⟨E, hE, -⟩ := hFE k V.K V.dim (h_step_11496 k V) aux_sym_1508
  have h_step_53491 : ∀ z : Fin V.dim → V.K, E (aux_sym_245 z) = aux_sym_211 (⇑aux_sym_1508) z := fun z => hE z
  have hτ : E (aux_sym_245 𝒜.τ) = 1 := by
    rw [h_step_53491]
    unfold aux_sym_211
    have : (Matrix.of fun a b => aux_sym_1508 b (𝒜.τ a)) = (1 : Matrix (Fin V.dim) (Fin V.dim) V.K) := by
      ext a b
      simp [aux_sym_2511, Matrix.one_apply]
    rw [this, Matrix.det_one]
  have key : κ⁻¹ * φ = c * aux_sym_211 (⇑aux_sym_1508) (𝒜.t i ∘ I) := by
    have := congrArg E hc
    rw [map_smul, map_smul, map_smul, hτ, h_step_53491] at this
    simpa [smul_eq_mul, mul_assoc] using this
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp [h_step_18868, h_step_1004] at key
  refine ⟨I, ?_⟩
  have aux_sym_1515 : κ / φ * aux_sym_211 (⇑aux_sym_1508) (𝒜.t i ∘ I) = c⁻¹ := by
    have hj : aux_sym_211 (⇑aux_sym_1508) (𝒜.t i ∘ I) = κ⁻¹ * φ / c := by
      rw [key]; field_simp
    rw [hj]; field_simp
  rw [aux_sym_1515]
  have hle : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 h_step_29086
  calc (1 : _) = O.valuation (c * c⁻¹) := by rw [mul_inv_cancel₀ hc0, map_one]
    _ = O.valuation c * O.valuation c⁻¹ := map_mul _ _ _
    _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_left' hle

end aux_sym_5167.AuxNs416.AuxNs5360
