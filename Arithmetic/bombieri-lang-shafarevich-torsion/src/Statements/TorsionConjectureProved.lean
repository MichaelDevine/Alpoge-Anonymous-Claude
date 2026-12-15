import Statements.TorsionConjecture
import Proofs.CoreArithmetic.TorsionPointsCoreArithmeticEq

namespace AbelianHeightsNs146

open Module

theorem definitions_rfl_bridge :
    @TorsionConjecture.AbelianSetting.Algebraic = @_root_.AbelianSetting.Algebraic2 ∧
    @TorsionConjecture.AbelianSetting.Ground = @_root_.AbelianSetting.Ground ∧
    @TorsionConjecture.AbelianSetting.specMap = @_root_.AbelianSetting.specMap ∧
    @TorsionConjecture.TorsionPoints.bound = @_root_.TorsionPoints.bound ∧
    @TorsionConjecture.TorsionPoints.IsCM = @_root_.TorsionPoints.IsCM ∧
    @TorsionConjecture.TorsionPoints.CMFieldProperties = @_root_.TorsionPoints.CMFieldProperties :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

noncomputable def schemeDef_26 {F : Type} [Field F] (A : TorsionConjecture.AbelianSetting.AbelianVariety F) : _root_.AbelianSetting.AbelianVariety F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

noncomputable def schemeDef_256 {F : Type} [Field F] (A : _root_.AbelianSetting.AbelianVariety F) : TorsionConjecture.AbelianSetting.AbelianVariety F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

theorem inverse {F : Type} [Field F] :
    (∀ A : TorsionConjecture.AbelianSetting.AbelianVariety F, schemeDef_256 (schemeDef_26 A) = A) ∧
      ∀ A : _root_.AbelianSetting.AbelianVariety F, schemeDef_26 (schemeDef_256 A) = A :=
  ⟨fun _ => rfl, fun _ => rfl⟩

def Clause : Prop := ∀ g d (K : _root_.AbelianSetting.Ground) [NumberField K] (A : _root_.AbelianSetting.AbelianVariety K),
  finrank ℚ K ≤ d → A.primeSpectrumDef_2 ≤ g → _root_.TorsionPoints.IsNcardAbsLePred18 (_root_.TorsionPoints.bound g d) A

theorem abelian_heights_iff_lem_182 : TorsionConjecture.Torsion ↔ Clause :=
  ⟨fun h g d K _ A => h g d K (schemeDef_256 A), fun h g d K _ A => h g d K (schemeDef_26 A)⟩

theorem abelian_heights_iff_lem_108 (h : _root_.TorsionPoints.PolynomialRingsNs24) : Clause :=
  fun g d K _ A hd hg => (h g d K A A hd hg hg).2.2.2.2.1

theorem iff : TorsionConjecture.Statement ↔ (Clause ∧ (type_of% @TorsionPoints.IsCombinatoricsGraphIffPred16)) :=
  and_congr abelian_heights_iff_lem_182 Iff.rfl

theorem conjecture_proved_entry : TorsionConjecture.Statement :=
  iff.2 ⟨abelian_heights_iff_lem_108 TorsionPoints.galois_finrank_exists_lem_2, TorsionPoints.IsCombinatoricsGraphIffPred16⟩

end AbelianHeightsNs146
