module
public import Proofs.Scheme.SchemeIntermediateFieldNumberField

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open NumberField Module AuxNs4886

def AuxNs6221 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AuxNs6036 K)
  (m : AuxNs1953 K A.auxDef_212 A.dim), m.AuxNs315 → ∃ h : ℝ, m.ringHomComplexLogDef = (finrank ℚ K * h : ℝ) ∧
    ∀ H, (AuxNs50 K A.auxDef_212 fun L' K' _ _ _ _ _ =>
      auxDef_3860 m (smoothMultipliers_2 L' (𝓞 L') (m.kaehlerAlgHomCoeffDef L' K')) H) → h ≤ H

end aux_sym_5167.aux_sym_6953.Dual
