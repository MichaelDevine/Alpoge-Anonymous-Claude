module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly41
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs973
open NumberField Module TopologicalSpace aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 AuxNs4790

theorem exists_of_number_field_lem (hR : AuxNs6223) (hD : auxDef_13547) (hE : numberFieldDerivationLinearMapDef) {k : Type}
    [Field k] [NumberField k] {V : AuxNs4790 k} (K : V.AuxNs84) (hK : K.AuxNs3658) (τ : Fin V.dim → V.K)
    (hτ : AlgebraicIndependent ℚ τ) : ∃ φ : V.K, K.auxDef_13528 (φ • aux_sym_245 τ) := by
  obtain ⟨ω, hω⟩ := hK
  obtain ⟨-, aux_sym_1508, aux_sym_2511⟩ := hD k V τ hτ
  obtain ⟨E, h_step_54047, h_step_53596⟩ := hE k V.K V.dim (hR k V) aux_sym_1508
  have h1 : E (aux_sym_245 τ) = 1 := by
    have hm : (Matrix.of fun i j => aux_sym_1508 j (τ i)) = 1 := by
      ext i j
      simp [aux_sym_2511, Matrix.one_apply]
    rw [aux_sym_245, h_step_54047, hm, Matrix.det_one]
  refine ⟨E ω, ?_⟩
  have h_step_22505 : ω = E ω • aux_sym_245 τ := by
    apply h_step_53596
    rw [map_smul, h1, smul_eq_mul, mul_one]
  rwa [← h_step_22505]

end aux_sym_5167.AuxNs416.AuxNs973
