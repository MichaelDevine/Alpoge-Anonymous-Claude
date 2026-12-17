module
public import Proofs.Measure.MeasureMvpolyLinIndepDefs

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

def auxDef_4854 : Prop :=
  ∃ (F : AuxNs4083 ℤ (RatFunc ℚ) 0) (i : F.Open) (E : Fin 0 → F.fld_1262),
    F.den i * F.minor E = 1 ∧ ∀ (k : Type) [Field k], Nonempty (F.AuxNs353 k)

def auxDef_4229 : Prop := AuxNs41.mvpolyIdealLocalizationDef_6 → auxDef_4854

end aux_sym_5167.aux_sym_6953.AuxNs1443
