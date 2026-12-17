module
public import Proofs.General.AuxDefs20

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs4218
open NumberField AuxNs4886 Dual

def algHomSubalgebraCoeffDef_2 : Prop := AuxStruct299 → numberFieldRingHomDef_7 fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : AuxNs1953 L K g)
  (O : Subalgebra (𝓞 L) K), AuxNs769 (ψ m.coeff) (fun j => ψ (m.coord j)) → IsSmoothPlaceInternal L O →
    (∀ c : L, algebraMap L K c ∈ O) → RegularOnInternal L (O : Set K) (m.kaehlerAlgHomCoeffDef L K)

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs4218
