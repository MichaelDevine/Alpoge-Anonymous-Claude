import Statements.BombieriLangHypersurface
import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler8
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation79

namespace BombieriLangHypersurfaceProof

theorem aux_eq_lem_11606 :
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_6190 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_9536 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.aux_sym_5167.V.aux_sym_7037.AuxNs6360 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.aux_sym_5167.V.aux_sym_956.wedgeD_2 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.aux_sym_5167.V.aux_sym_956.PluriFormInternal ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.aux_sym_5167.V.aux_sym_956.auxDef_11757 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.aux_sym_5167.V.aux_sym_956.HasTrdeg2 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.aux_sym_5167.V.aux_sym_956.mvpolyAlgHomAevalDef_18 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.aux_sym_5167.V.aux_sym_956.IndependentRatios2 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.aux_sym_5167.V.aux_sym_956.IsGeneralTypeInternal ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial = @_root_.aux_sym_5167.V.aux_sym_956.BigDivisorialInternal :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def auxDef_1636 {k : Type} [Field k] (V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) : _root_.aux_sym_5167.V.aux_sym_956.ProjVarietyInternal k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

def auxDef_12715 {k : Type} [Field k] (V : _root_.aux_sym_5167.V.aux_sym_956.ProjVarietyInternal k) : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

theorem inverse {k : Type} [Field k] :
    (∀ V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k, auxDef_12715 (auxDef_1636 V) = V) ∧
      ∀ V : _root_.aux_sym_5167.V.aux_sym_956.ProjVarietyInternal k, auxDef_1636 (auxDef_12715 V) = V :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem aux_iff_lem_530 (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.DivisorialModels.OneHypersurface G ↔ _root_.aux_sym_5167.aux_sym_6159.OneHypersurfaceInternal G :=
  ⟨fun h g k _ _ θ V => h g k θ (auxDef_12715 V), fun h g k _ _ θ V => h g k θ (auxDef_1636 V)⟩

theorem aux_iff_lem_2073 (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver G ↔ _root_.aux_sym_5167.AuxNs4873.GeneralOverInternal G :=
  ⟨fun h g k _ _ θ V => h g k θ (auxDef_12715 V), fun h g k _ _ θ V => h g k θ (auxDef_1636 V)⟩

theorem aux_iff_lem_144 (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.OneHypersurfaceOver G ↔ _root_.aux_sym_5167.AuxNs4873.OneHypersurfaceOverInternal G :=
  ⟨fun h g k _ _ θ V => h g k θ (auxDef_12715 V), fun h g k _ _ θ V => h g k θ (auxDef_1636 V)⟩

theorem sizedDataExist_iff : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist ↔ _root_.aux_sym_5167.V.aux_sym_956.SizedDataExistInternal :=
  ⟨fun h k _ _ V => h k (auxDef_12715 V), fun h k _ _ V => h k (auxDef_1636 V)⟩

theorem iff : BombieriLangHypersurface.Statement ↔ ((type_of% @aux_sym_5167.aux_sym_6159.oneHypersurface) ∧
    ((type_of% @aux_sym_5167.AuxNs4873.generalOver) ∧ (type_of% @aux_sym_5167.AuxNs4873.oneHypersurfaceOver)) ∧
      (type_of% @aux_sym_5167.V.aux_sym_956.sizedDataExist)) :=
  and_congr (aux_iff_lem_530 _) (and_congr (and_congr (aux_iff_lem_2073 _) (aux_iff_lem_144 _)) sizedDataExist_iff)

theorem aux_sym_8590 : BombieriLangHypersurface.Statement :=
  iff.2 ⟨aux_sym_5167.aux_sym_6159.oneHypersurface, ⟨aux_sym_5167.AuxNs4873.generalOver,
    aux_sym_5167.AuxNs4873.oneHypersurfaceOver⟩, aux_sym_5167.V.aux_sym_956.sizedDataExist⟩

end BombieriLangHypersurfaceProof
