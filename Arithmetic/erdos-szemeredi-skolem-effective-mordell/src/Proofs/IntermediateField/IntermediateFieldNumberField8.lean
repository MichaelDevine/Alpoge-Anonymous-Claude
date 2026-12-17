import Proofs.Scheme.SchemeNumberFieldRingHom6

noncomputable section
namespace aux_sym_5167.aux_sym_6953.aux_sym_8254
open CategoryTheory AlgebraicGeometry NumberField AuxNs4886

def intermediateFieldDef_60 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (A : AuxNs6036 K)
  (O : ValuationSubring K) (G : schemeDef_252 O), IsProper G.X.hom → Flat G.X.hom →
    Nonempty (Grp.mk A.toOver ≅ aux_sym_125 O.subtype G) → GeometricallyConnected G.X.hom

def AuxNs5097 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AuxNs6036 K)
  (𝒩 : AuxNs4412 A (𝓞 K)) (law : GrpObj (Over.mk 𝒩.hom)), IsProper 𝒩.hom → AuxNs3158 𝒩 law →
    GeometricallyIntegral 𝒩.hom ∧ ringHomDef_76 𝒩

def auxDef_14058 : Prop := AuxNs2185 → AuxNs1289 → aux_sym_8238 → intermediateFieldDef_60 → AuxNs5097

end aux_sym_5167.aux_sym_6953.aux_sym_8254
