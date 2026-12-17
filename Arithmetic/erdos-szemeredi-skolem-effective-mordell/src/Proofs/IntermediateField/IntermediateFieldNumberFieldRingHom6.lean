import Proofs.Scheme.SchemeIntermediateFieldNumberField

namespace aux_sym_5167.aux_sym_6953.AuxNs289
open AlgebraicGeometry NumberField AuxNs4886

def intermediateFieldNumberFieldRingHomDef_5 : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
  (A : AuxNs6036 K), A.dim = g ∧ ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L),
    ∃ (A' : AuxNs6036 L) (ψ : A.auxDef_212 →+* A'.auxDef_212) (𝒩 : AuxNs4412 A' (𝓞 L)),
      IsCompositumInternal a (algebraMap K _) (algebraMap L _) ψ ∧ 𝒩.schemeAlgHomDef_3

end aux_sym_5167.aux_sym_6953.AuxNs289
