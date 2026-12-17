module
public import Proofs.NumberField.NumberFieldMvpolyPoly35

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276
open Polynomial NumberField aux_sym_5167.One aux_sym_5167.aux_sym_10678.AuxNs6472

def AuxNs6014 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ), IsNonarchimedean w →
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
    IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z

def AuxNs4890 : Prop :=
  AuxNs6102 → numberFieldPowerSeriesFinrankDef → polyPowerSeriesPrimeDef → polyPowerSeriesCoeffDef → AuxNs6014 → AuxNs5515

theorem aux_lem_9679 (hE : AuxNs6014) (hB : AuxNs4890) : AuxNs2497 :=
  fun h₁ h₂ h₃ h₄ => hB h₁ h₂ h₃ h₄ hE

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276
