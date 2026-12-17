import Statements.BombieriLangConjecture
import Proofs.General.AuxLemmas706

namespace BombieriLangConjectureProofA

theorem aux_eq_lem_11606 :
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_6190 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_9536 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.aux_sym_5167.V.aux_sym_7037.AuxNs6360 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.aux_sym_5167.V.aux_sym_956.wedgeD_2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.aux_sym_5167.V.aux_sym_956.PluriFormInternal ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.aux_sym_5167.V.aux_sym_956.auxDef_11757 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.aux_sym_5167.V.aux_sym_956.HasTrdeg2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.aux_sym_5167.V.aux_sym_956.mvpolyAlgHomAevalDef_18 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.aux_sym_5167.V.aux_sym_956.IndependentRatios2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.aux_sym_5167.V.aux_sym_956.IsGeneralTypeInternal ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial = @_root_.aux_sym_5167.V.aux_sym_956.BigDivisorialInternal :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def auxDef_1636 {k : Type} [Field k] (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) : _root_.aux_sym_5167.V.aux_sym_956.ProjVarietyInternal k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

def auxDef_12715 {k : Type} [Field k] (V : _root_.aux_sym_5167.V.aux_sym_956.ProjVarietyInternal k) : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

theorem inverse {k : Type} [Field k] :
    (∀ V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k, auxDef_12715 (auxDef_1636 V) = V) ∧
      ∀ V : _root_.aux_sym_5167.V.aux_sym_956.ProjVarietyInternal k, auxDef_1636 (auxDef_12715 V) = V :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem bombieriLang_iff : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang ↔ _root_.aux_sym_5167.V.aux_sym_956.auxDef_8873 :=
  ⟨fun h k _ _ V => h k (auxDef_12715 V), fun h k _ _ V => h k (auxDef_1636 V)⟩

theorem aux_iff_lem_532 (G : ℕ → ℕ) : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith G ↔ _root_.aux_sym_5167.V.aux_sym_956.auxDef_7548 G :=
  ⟨fun h g k _ _ θ V => h g k θ (auxDef_12715 V), fun h g k _ _ θ V => h g k θ (auxDef_1636 V)⟩

theorem iff : BombieriLangConjecture.BombieriLangBound ↔
    ((type_of% @aux_sym_5167.aux_sym_6159.aux_sym_6875) ∧ (type_of% @aux_sym_5167.aux_sym_6159.bombieriLangWith_ack)) :=
  and_congr bombieriLang_iff (aux_iff_lem_532 _)

theorem aux_sym_8590 : BombieriLangConjecture.BombieriLangBound :=
  iff.2 ⟨aux_sym_5167.aux_sym_6159.aux_sym_6875, aux_sym_5167.aux_sym_6159.bombieriLangWith_ack⟩

end BombieriLangConjectureProofA
