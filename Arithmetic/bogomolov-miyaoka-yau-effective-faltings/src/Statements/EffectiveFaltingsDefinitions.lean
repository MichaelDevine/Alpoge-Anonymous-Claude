import Statements.EffectiveFaltings
import Proofs.AbelianHeights.AbelianSettingMvpolyPolyPred190

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace AbelianHeightsNs300

theorem definitions_rfl_bridge :
    @EffectiveFaltings.AbelianSetting.Algebraic = @_root_.AbelianSetting.Algebraic2 ∧
    @EffectiveFaltings.AbelianSetting.Ground = @_root_.AbelianSetting.Ground ∧
    @EffectiveFaltings.AbelianSetting.specMap = @_root_.AbelianSetting.specMap ∧
    @EffectiveFaltings.AbelianSetting.value = @_root_.AbelianSetting.value_2 ∧
    @EffectiveFaltings.Corollaries.LogCotangent.Homogeneous = @_root_.Corollaries.LogCotangent.Homogeneous2 ∧
    @EffectiveFaltings.Corollaries.LogCotangent.coeffHeight = @_root_.Corollaries.LogCotangent.coeffHeight :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev abelianHeightsDef_172 {K : Type} [Field K] (A : EffectiveFaltings.AbelianSetting.AbelianVariety K) :
    _root_.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev abelianHeightsDef_90 {K : EffectiveFaltings.AbelianSetting.Ground} {A : EffectiveFaltings.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m) : _root_.AbelianSetting.AbelianVariety.WittSubspaceNs1084 (K := K) (abelianHeightsDef_172 A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev abelianHeightsDef_586 {K : Type} [Field K] (A : _root_.AbelianSetting.AbelianVariety K) :
    EffectiveFaltings.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev abelianHeightsDef_746 {K : _root_.AbelianSetting.Ground} {A : _root_.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.WittSubspaceNs1084 m) : EffectiveFaltings.AbelianSetting.AbelianVariety.Charts (K := K) (abelianHeightsDef_586 A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

theorem artin_galois_prop_lem_1718 (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltings.AbelianSetting.OffCosetsWith a B ↔ _root_.AbelianSetting.OffCosetsWith a B := by
  constructor
  · intro h g K core_arithmetic_le_lem_4728 A r c
    exact @h g K core_arithmetic_le_lem_4728 (abelianHeightsDef_586 A) r (abelianHeightsDef_746 c)
  · intro h g K core_arithmetic_le_lem_4728 A r c
    exact @h g K core_arithmetic_le_lem_4728 (abelianHeightsDef_172 A) r (abelianHeightsDef_90 c)

theorem witt_subspace_eq_of_mvpoly_poly_lem_350 : EffectiveFaltings.AbelianSetting.AdditionLawsExist ↔ _root_.AbelianSetting.AdditionLawsExist := by
  constructor
  · intro h K core_arithmetic_le_lem_4728 A r c
    exact @h K core_arithmetic_le_lem_4728 (abelianHeightsDef_586 A) r (abelianHeightsDef_746 c)
  · intro h K core_arithmetic_le_lem_4728 A r c
    exact @h K core_arithmetic_le_lem_4728 (abelianHeightsDef_172 A) r (abelianHeightsDef_90 c)

end AbelianHeightsNs300

end
