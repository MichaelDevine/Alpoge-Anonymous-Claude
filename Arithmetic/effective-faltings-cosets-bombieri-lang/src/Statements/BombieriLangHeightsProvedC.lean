import Statements.BombieriLangHeights
import Proofs.General.AuxLemmas706

namespace BombieriLangHeightsProofC

theorem aux_eq_lem_11606 :
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_6190 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_9536 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.aux_sym_5167.V.aux_sym_7037.AuxNs6360 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Specialises = @_root_.aux_sym_5167.V.aux_sym_7037.AuxNs3351 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.aux_sym_5167.V.aux_sym_956.mvpolyAlgHomAevalDef_18 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def toPair (P : BombieriLangHeights.AbcStatement.Pair) : _root_.aux_sym_4157.Pair :=
  @_root_.aux_sym_4157.Pair.mk P.K P.field P.charZero P.M P.x P.x_zero P.x_ne P.adjoin_x P.n P.der P.r P.g P.deg P.homogeneous P.proper

def aux_sym_2525 (P : _root_.aux_sym_4157.Pair) : BombieriLangHeights.AbcStatement.Pair :=
  @BombieriLangHeights.AbcStatement.Pair.mk P.K P.field P.charZero P.M P.x P.x_zero P.x_ne P.intermediate_field_fld_3 P.n P.aux_sym_1508 P.r P.g P.deg P.homogeneous P.proper

theorem inverse : (∀ P, aux_sym_2525 (toPair P) = P) ∧ ∀ P, toPair (aux_sym_2525 P) = P :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem aux_iff_lem_532 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.DivisorialModels.LangVojtaWith G ↔ _root_.aux_sym_5167.aux_sym_6159.auxDef_13057 G :=
  ⟨fun h g P => h g (aux_sym_2525 P), fun h g P => h g (toPair P)⟩

theorem logFormsAreDivisorial_iff : BombieriLangHeights.LogFormsAreDivisorial ↔ (type_of% @aux_sym_5167.aux_sym_6159.aux_lem_23257) :=
  ⟨fun h {P m k f} => h (aux_sym_2525 P) m k f, fun h P m k f => @h (toPair P) m k f⟩

theorem iff : BombieriLangHeights.WithForms ↔ ((type_of% @aux_sym_5167.aux_sym_6159.langVojtaWith) ∧
    (type_of% @aux_sym_5167.aux_sym_6159.aux_lem_23257)) :=
  and_congr (aux_iff_lem_532 _) logFormsAreDivisorial_iff

theorem aux_sym_8590 : BombieriLangHeights.WithForms :=
  iff.2 ⟨aux_sym_5167.aux_sym_6159.langVojtaWith, @aux_sym_5167.aux_sym_6159.aux_lem_23257⟩

end BombieriLangHeightsProofC
