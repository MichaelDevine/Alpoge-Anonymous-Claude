import Statements.EffectiveFaltingsCosets
import Proofs.AbelianHeights.AbelianSettingAbelianHeightsPred12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace AbelianHeightsNs362

theorem definitions_rfl_bridge :
    @EffectiveFaltingsCosets.AbelianSetting.Algebraic = @_root_.AbelianSetting.Algebraic2 ∧
    @EffectiveFaltingsCosets.AbelianSetting.Ground = @_root_.AbelianSetting.Ground ∧
    @EffectiveFaltingsCosets.AbelianSetting.specMap = @_root_.AbelianSetting.specMap ∧
    @EffectiveFaltingsCosets.AbelianSetting.value = @_root_.AbelianSetting.value_2 ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.Arithmetic2.V.EffectiveForm.jump ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.Arithmetic2.V.EffectiveForm.Bounded2 ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.Arithmetic2.V.EffectiveForm.Exceptional ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.Arithmetic2.V.EffectiveForm.AlgOfSize ∧
    @EffectiveFaltingsCosets.Arithmetic.AmpleCotangent.Tangent = @_root_.Arithmetic2.AmpleCotangent.Tangent2 ∧
    @EffectiveFaltingsCosets.Corollaries.GeneratedCotangent.specialise = @_root_.Corollaries.GeneratedCotangent.specialise ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Homogeneous = @_root_.Corollaries.LogCotangent.Homogeneous2 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Interior = @_root_.Corollaries.LogCotangent.Interior ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.logValue = @_root_.Corollaries.LogCotangent.logValue ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Sized = @_root_.Corollaries.LogCotangent.Sized2 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.coeffHeight = @_root_.Corollaries.LogCotangent.coeffHeight :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev abelianHeightsDef_172 {K : Type} [Field K] (A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K) :
    _root_.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev abelianHeightsDef_586 {K : Type} [Field K] (A : _root_.AbelianSetting.AbelianVariety K) :
    EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev abelianHeightsDef_90 {K : EffectiveFaltingsCosets.AbelianSetting.Ground} {A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m) : _root_.AbelianSetting.AbelianVariety.WittSubspaceNs1084 (K := K) (abelianHeightsDef_172 A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev abelianHeightsDef_746 {K : _root_.AbelianSetting.Ground} {A : _root_.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.WittSubspaceNs1084 m) : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety.Charts (K := K) (abelianHeightsDef_586 A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev mvpolyPolyDef_1318 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ) : _root_.Corollaries.LogCotangent.PolynomialRingsNs1216 ρ :=
  ⟨ω.M, ω.g, ω.c, ω.Λ, ω.homogeneous, ω.unit, ω.radial, ω.glue⟩

abbrev mvpolyPolyDef_266 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ} (G : ω.GroupLaw) : _root_.Corollaries.LogCotangent.PolynomialRingsNs1216.PolynomialRingsNs1508 (mvpolyPolyDef_1318 ω) :=
  ⟨G.group, G.n, G.law, G.complete, G.sound, G.invariant⟩

abbrev mvpolyPolyDef_76 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : _root_.Corollaries.LogCotangent.PolynomialRingsNs1216 ρ) : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ :=
  ⟨ω.M, ω.g, ω.c, ω.Λ, ω.homogeneous, ω.unit, ω.polynomialRingsDef_106, ω.glue⟩

abbrev mvpolyPolyDef_1140 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : _root_.Corollaries.LogCotangent.PolynomialRingsNs1216 ρ} (G : ω.PolynomialRingsNs1508) : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms.GroupLaw (mvpolyPolyDef_76 ω) :=
  ⟨G.group, G.n, G.law, G.complete, G.sound, G.invariant⟩

theorem witt_subspace_eq_of_mvpoly_poly_lem_350 :
    EffectiveFaltingsCosets.AbelianSetting.AdditionLawsExist ↔ _root_.AbelianSetting.AdditionLawsExist := by
  constructor
  · intro h K core_arithmetic_le_lem_4728 A r c
    exact @h K core_arithmetic_le_lem_4728 (abelianHeightsDef_586 A) r (abelianHeightsDef_746 c)
  · intro h K core_arithmetic_le_lem_4728 A r c
    exact @h K core_arithmetic_le_lem_4728 (abelianHeightsDef_172 A) r (abelianHeightsDef_90 c)

theorem artin_galois_prop_lem_1718 (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a B ↔ _root_.AbelianSetting.OffCosetsWith a B := by
  constructor
  · intro h g K core_arithmetic_le_lem_4728 A r c
    exact @h g K core_arithmetic_le_lem_4728 (abelianHeightsDef_586 A) r (abelianHeightsDef_746 c)
  · intro h g K core_arithmetic_le_lem_4728 A r c
    exact @h g K core_arithmetic_le_lem_4728 (abelianHeightsDef_172 A) r (abelianHeightsDef_90 c)

open Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective Corollaries.LogCotangent Arithmetic2.CoreArithmeticNs1306.LogCotangent in
theorem abelian_heights_iff_lem_70 (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a fun g d => a (g + d)) ↔ _root_.AbelianSetting.OffCosetsWith a (wittSubspaceDef_390 a) :=
  AbelianHeightsNs362.artin_galois_prop_lem_1718 a _

theorem uniform (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetsUniform a B ↔ _root_.Corollaries.LogCotangent.CosetsUniform a B := by
  constructor
  · intro h g k core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 r ι ι' core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 ρ hρ ω G
    exact @h g k core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 r ι ι' core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 ρ hρ (mvpolyPolyDef_76 ω) (mvpolyPolyDef_1140 G)
  · intro h g k core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 r ι ι' core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 ρ hρ ω G
    exact @h g k core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 r ι ι' core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 ρ hρ (mvpolyPolyDef_1318 ω) (mvpolyPolyDef_266 G)

open Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective Corollaries.LogCotangent Arithmetic2.CoreArithmeticNs1306.LogCotangent in
theorem abelian_heights_iff_lem_180 (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetsUniform a fun g d => a (g + d)) ↔ _root_.Corollaries.LogCotangent.CosetsUniform a (wittSubspaceDef_390 a) :=
  AbelianHeightsNs362.uniform a _

theorem list (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetListWith a B ↔ _root_.Corollaries.LogCotangent.CosetListWith a B := by
  constructor
  · intro h g k core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 θ r ι ι' core_arithmetic_le_lem_3670 ρ hρ ω G
    exact @h g k core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 θ r ι ι' core_arithmetic_le_lem_3670 ρ hρ (mvpolyPolyDef_76 ω) (mvpolyPolyDef_1140 G)
  · intro h g k core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 θ r ι ι' core_arithmetic_le_lem_3670 ρ hρ ω G
    exact @h g k core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 θ r ι ι' core_arithmetic_le_lem_3670 ρ hρ (mvpolyPolyDef_1318 ω) (mvpolyPolyDef_266 G)

open Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective Corollaries.LogCotangent Arithmetic2.CoreArithmeticNs1306.LogCotangent in
theorem listSum (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetListWith a fun g d => a (g + d)) ↔ _root_.Corollaries.LogCotangent.CosetListWith a (wittSubspaceDef_390 a) :=
  AbelianHeightsNs362.list a _

theorem abelian_heights_eq_lem_824 : @EffectiveFaltingsCosets.Arithmetic.ConstantTuple.constantSizeC = @_root_.Arithmetic2.ConstantTuple.constantSizeC := rfl

theorem abelian_heights_eq_lem_444 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant = @_root_.Arithmetic2.E.ConstantFamily.comparisonConstant := rfl

theorem abelian_heights_eq_lem_2936 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal = @_root_.Arithmetic2.E.ConstantFamily.comparisonConstantDiagonal := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal _root_.Arithmetic2.E.ConstantFamily.comparisonConstantDiagonal
  rw [abelian_heights_eq_lem_444]

theorem abelian_heights_eq_lem_1820 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.auxiliaryConstant = @_root_.Arithmetic2.E.auxiliaryConstant := rfl

theorem abelian_heights_eq_lem_2336 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantM = @_root_.Arithmetic2.E.constantM := rfl

theorem abelian_heights_eq_lem_1368 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantC = @_root_.Arithmetic2.E.constantC := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantC _root_.Arithmetic2.E.constantC
  rw [abelian_heights_eq_lem_824]

theorem deriv_eq_lem_544 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantH = @_root_.Arithmetic2.E.constantH := rfl

theorem deriv_eq_lem_184 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.derivativeConstant = @_root_.Arithmetic2.E.derivativeConstant := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.derivativeConstant _root_.Arithmetic2.E.derivativeConstant
  rw [deriv_eq_lem_544, abelian_heights_eq_lem_1368, abelian_heights_eq_lem_2336]

theorem abelian_heights_eq_lem_330 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero = @_root_.Arithmetic2.E.constantZero := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero _root_.Arithmetic2.E.constantZero
  rw [deriv_eq_lem_184, abelian_heights_eq_lem_2936, abelian_heights_eq_lem_1820]

theorem abelian_heights_eq_lem_2400 : @EffectiveFaltingsCosets.Arithmetic.primitiveElementConstant = @_root_.Arithmetic2.primitiveElementConstant := rfl

theorem abelian_heights_eq_lem_666 : @EffectiveFaltingsCosets.Arithmetic.normFormConstant = @_root_.Arithmetic2.normFormConstant := rfl

theorem abelian_heights_eq_lem_1478 : @EffectiveFaltingsCosets.Arithmetic.cRel = @_root_.Arithmetic2.cRel := rfl

theorem abelian_heights_eq_lem_1070 : @EffectiveFaltingsCosets.Arithmetic.blockSize = @_root_.Arithmetic2.blockSize := by
  delta EffectiveFaltingsCosets.Arithmetic.blockSize _root_.Arithmetic2.blockSize
  rw [abelian_heights_eq_lem_1478, abelian_heights_eq_lem_666, abelian_heights_eq_lem_2400]

theorem abelian_heights_eq_lem_2544 : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.Arithmetic2.V.EffectiveForm.jump := rfl

theorem abelian_heights_eq_lem_3082 : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.baseBound = @_root_.Arithmetic2.V.EffectiveForm.baseBound := rfl

theorem abelian_heights_eq_lem_1292 : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.vojtaBound = @_root_.Arithmetic2.V.EffectiveForm.vojtaBound := by
  delta EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.vojtaBound _root_.Arithmetic2.V.EffectiveForm.vojtaBound
  rw [abelian_heights_eq_lem_2544, abelian_heights_eq_lem_3082]

theorem computable_iff_lem_26 : @EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst = @_root_.Arithmetic2.VojtaEffective.vojtaConst := by
  delta EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst _root_.Arithmetic2.VojtaEffective.vojtaConst
  rw [abelian_heights_eq_lem_1292, abelian_heights_eq_lem_330, abelian_heights_eq_lem_1070]

theorem computable_iff_lem_8 : EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst ↔
    ((∀ j : ℕ, Computable (_root_.Arithmetic2.V.EffectiveForm.jump^[j] _root_.Arithmetic2.VojtaEffective.vojtaConst)) ∧
      (type_of% @_root_.Arithmetic2.CoreArithmeticNs3600.polynomial_rings_eq_lem_4394) ∧
      (type_of% @_root_.AbelianSetting.core_arithmetic_eq_lem_7724) ∧
      (type_of% @_root_.AbelianSetting.core_arithmetic_eq_lem_326) ∧
      (type_of% @_root_.Arithmetic2.CoreArithmeticNs1306.LogCotangent.core_arithmetic_eq_lem_4460) ∧
      (type_of% @_root_.Arithmetic2.CoreArithmeticNs1306.LogCotangent.core_arithmetic_prop_lem_528)) := by
  rw [computable_iff_lem_26]
  unfold EffectiveFaltingsCosets.ExplicitWith
  rw [abelian_heights_eq_lem_2544, witt_subspace_eq_of_mvpoly_poly_lem_350, abelian_heights_iff_lem_70 (_root_.Arithmetic2.V.EffectiveForm.jump^[5] _root_.Arithmetic2.VojtaEffective.vojtaConst),
    abelian_heights_iff_lem_180 (_root_.Arithmetic2.V.EffectiveForm.jump^[4] _root_.Arithmetic2.VojtaEffective.vojtaConst), listSum (_root_.Arithmetic2.V.EffectiveForm.jump^[6] _root_.Arithmetic2.VojtaEffective.vojtaConst)]

theorem core_arithmetic_iff_lem_438 : EffectiveFaltingsCosets.AckermannBounds ↔
    ((type_of% @_root_.AbelianSetting.core_arithmetic_eq_lem_3484) ∧
      (type_of% @_root_.Arithmetic2.CoreArithmeticNs1306.LogCotangent.core_arithmetic_eq_lem_6020)) := by
  unfold EffectiveFaltingsCosets.AckermannBounds
  rw [artin_galois_prop_lem_1718, list]

theorem cut (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) :
    EffectiveFaltingsCosets.AbelianSetting.OffCutCosetsWith a B e ↔ _root_.AbelianSetting.OffCutCosetsWith a B e := by
  constructor
  · intro h g K core_arithmetic_le_lem_4728 A r c
    exact @h g K core_arithmetic_le_lem_4728 (abelianHeightsDef_586 A) r (abelianHeightsDef_746 c)
  · intro h g K core_arithmetic_le_lem_4728 A r c
    exact @h g K core_arithmetic_le_lem_4728 (abelianHeightsDef_172 A) r (abelianHeightsDef_90 c)

theorem computable_iff_lem_30 : EffectiveFaltingsCosets.CutOutInWeight ↔ (type_of% @_root_.AbelianSetting.abelian_heights_eq_lem_940) := by
  unfold EffectiveFaltingsCosets.CutOutInWeight
  rw [AbelianHeightsNs362.cut]

theorem statement_type_bridge : EffectiveFaltingsCosets.Statement ↔
    (((∀ j : ℕ, Computable (_root_.Arithmetic2.V.EffectiveForm.jump^[j] _root_.Arithmetic2.VojtaEffective.vojtaConst)) ∧
      (type_of% @_root_.Arithmetic2.CoreArithmeticNs3600.polynomial_rings_eq_lem_4394) ∧
      (type_of% @_root_.AbelianSetting.core_arithmetic_eq_lem_7724) ∧
      (type_of% @_root_.AbelianSetting.core_arithmetic_eq_lem_326) ∧
      (type_of% @_root_.Arithmetic2.CoreArithmeticNs1306.LogCotangent.core_arithmetic_eq_lem_4460) ∧
      (type_of% @_root_.Arithmetic2.CoreArithmeticNs1306.LogCotangent.core_arithmetic_prop_lem_528)) ∧
      ((type_of% @_root_.AbelianSetting.core_arithmetic_eq_lem_3484) ∧
      (type_of% @_root_.Arithmetic2.CoreArithmeticNs1306.LogCotangent.core_arithmetic_eq_lem_6020)) ∧
      (type_of% @_root_.AbelianSetting.abelian_heights_eq_lem_940)) :=
  and_congr computable_iff_lem_8 (and_congr core_arithmetic_iff_lem_438 computable_iff_lem_30)

theorem abelian_heights_eq_lem_3114 : EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst :=
  computable_iff_lem_8.mpr ⟨fun j => (_root_.Arithmetic2.CoreArithmeticNs1306.LogCotangent.computable_abs_eq_lem_2 j).1,
    @_root_.Arithmetic2.CoreArithmeticNs3600.polynomial_rings_eq_lem_4394,
    @_root_.AbelianSetting.core_arithmetic_eq_lem_7724,
    @_root_.AbelianSetting.core_arithmetic_eq_lem_326,
    @_root_.Arithmetic2.CoreArithmeticNs1306.LogCotangent.core_arithmetic_eq_lem_4460,
    @_root_.Arithmetic2.CoreArithmeticNs1306.LogCotangent.core_arithmetic_prop_lem_528⟩

theorem abelian_heights_eq_lem_1086 : EffectiveFaltingsCosets.AckermannBounds :=
  core_arithmetic_iff_lem_438.mpr ⟨_root_.AbelianSetting.core_arithmetic_eq_lem_3484, _root_.Arithmetic2.CoreArithmeticNs1306.LogCotangent.core_arithmetic_eq_lem_6020⟩

theorem abelian_heights_eq_lem_2462 : EffectiveFaltingsCosets.CutOutInWeight :=
  computable_iff_lem_30.mpr _root_.AbelianSetting.abelian_heights_eq_lem_940

theorem conjecture_proved_entry : EffectiveFaltingsCosets.Statement :=
  ⟨abelian_heights_eq_lem_3114, abelian_heights_eq_lem_1086, abelian_heights_eq_lem_2462⟩

end AbelianHeightsNs362

end
