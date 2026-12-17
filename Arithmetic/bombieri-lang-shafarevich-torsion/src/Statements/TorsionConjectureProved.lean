import Statements.TorsionConjecture
import Proofs.General.AuxLemmas187

namespace TorsionConjectureProof

open Module

theorem aux_eq_lem_11606 :
    @TorsionConjecture.AbelianSetting.Algebraic = @_root_.AuxNs4536.aux_sym_335 ∧
    @TorsionConjecture.AbelianSetting.Ground = @_root_.AuxNs4536.aux_decl_563 ∧
    @TorsionConjecture.AbelianSetting.specMap = @_root_.AuxNs4536.schemeRingHomDef_27 ∧
    @TorsionConjecture.TorsionPoints.bound = @_root_.aux_sym_9716.bound ∧
    @TorsionConjecture.TorsionPoints.IsCM = @_root_.aux_sym_9716.complexDef_637 ∧
    @TorsionConjecture.TorsionPoints.CMFieldProperties = @_root_.aux_sym_9716.aux_sym_8238 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

noncomputable def auxDef_1636 {F : Type} [Field F] (A : TorsionConjecture.AbelianSetting.AbelianVariety F) : _root_.AuxNs4536.AuxNs6036 F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

noncomputable def auxDef_12715 {F : Type} [Field F] (A : _root_.AuxNs4536.AuxNs6036 F) : TorsionConjecture.AbelianSetting.AbelianVariety F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

theorem inverse {F : Type} [Field F] :
    (∀ A : TorsionConjecture.AbelianSetting.AbelianVariety F, auxDef_12715 (auxDef_1636 A) = A) ∧
      ∀ A : _root_.AuxNs4536.AuxNs6036 F, auxDef_1636 (auxDef_12715 A) = A :=
  ⟨fun _ => rfl, fun _ => rfl⟩

def Clause : Prop := ∀ g d (K : _root_.AuxNs4536.aux_decl_563) [NumberField K] (A : _root_.AuxNs4536.AuxNs6036 K),
  finrank ℚ K ≤ d → A.aux_decl_432 ≤ g → _root_.aux_sym_9716.TorsionCMInternal (_root_.aux_sym_9716.bound g d) A

theorem torsion_iff_clause : TorsionConjecture.Torsion ↔ Clause :=
  ⟨fun h g d K _ A => h g d K (auxDef_12715 A), fun h g d K _ A => h g d K (auxDef_1636 A)⟩

theorem aux_lem_19450 (h : _root_.aux_sym_9716.AuxNs92) : Clause :=
  fun g d K _ A hd hg => (h g d K A A hd hg hg).2.2.2.2.1

theorem iff : TorsionConjecture.Statement ↔ (Clause ∧ (type_of% @aux_sym_9716.aux_sym_4681)) :=
  and_congr torsion_iff_clause Iff.rfl

theorem aux_sym_8590 : TorsionConjecture.Statement :=
  iff.2 ⟨aux_lem_19450 aux_sym_9716.aux_sym_2496, aux_sym_9716.aux_sym_4681⟩

end TorsionConjectureProof
