import Statements.EffectiveFaltings
import Proofs.NumberField.NumberFieldMvpolyFinrank87

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace AuxNs3476

theorem aux_eq_lem_11606 :
    @EffectiveFaltings.AbelianSetting.Algebraic = @_root_.AuxNs4536.aux_sym_335 ∧
    @EffectiveFaltings.AbelianSetting.Ground = @_root_.AuxNs4536.aux_decl_563 ∧
    @EffectiveFaltings.AbelianSetting.specMap = @_root_.AuxNs4536.schemeRingHomDef_27 ∧
    @EffectiveFaltings.AbelianSetting.value = @_root_.AuxNs4536.aux_sym_42 ∧
    @EffectiveFaltings.Corollaries.LogCotangent.Homogeneous = @_root_.AuxNs3019.AuxNs3294.AuxNs70 ∧
    @EffectiveFaltings.Corollaries.LogCotangent.coeffHeight = @_root_.AuxNs3019.AuxNs3294.aux_decl_970 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev auxDef_2500 {K : Type} [Field K] (A : EffectiveFaltings.AbelianSetting.AbelianVariety K) :
    _root_.AuxNs4536.AuxNs6036 K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev auxDef_1372 {K : EffectiveFaltings.AbelianSetting.Ground} {A : EffectiveFaltings.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m) : _root_.AuxNs4536.AuxNs6036.AuxNs6103 (K := K) (auxDef_2500 A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev auxDef_9625 {K : Type} [Field K] (A : _root_.AuxNs4536.AuxNs6036 K) :
    EffectiveFaltings.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev auxDef_12413 {K : _root_.AuxNs4536.aux_decl_563} {A : _root_.AuxNs4536.AuxNs6036 K} {m : ℕ}
    (c : A.AuxNs6103 m) : EffectiveFaltings.AbelianSetting.AbelianVariety.Charts (K := K) (auxDef_9625 A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.aux_sym_6992, c.inf_eq, c.ratio_mul, c.generate⟩

theorem aux_sym_5990 (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltings.AbelianSetting.OffCosetsWith a B ↔ _root_.AuxNs4536.OffCosetsWithInternal a B := by
  constructor
  · intro h g K aux_sym_7635 A r c
    exact @h g K aux_sym_7635 (auxDef_9625 A) r (auxDef_12413 c)
  · intro h g K aux_sym_7635 A r c
    exact @h g K aux_sym_7635 (auxDef_2500 A) r (auxDef_1372 c)

theorem aux_sym_8186 : EffectiveFaltings.AbelianSetting.AdditionLawsExist ↔ _root_.AuxNs4536.AdditionLawsExistInternal := by
  constructor
  · intro h K aux_sym_7635 A r c
    exact @h K aux_sym_7635 (auxDef_9625 A) r (auxDef_12413 c)
  · intro h K aux_sym_7635 A r c
    exact @h K aux_sym_7635 (auxDef_2500 A) r (auxDef_1372 c)

end AuxNs3476

end
