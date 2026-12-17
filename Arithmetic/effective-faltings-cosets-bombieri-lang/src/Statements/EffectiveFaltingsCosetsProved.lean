import Statements.EffectiveFaltingsCosets
import Proofs.NumberField.NumberFieldMvpolyFinrank114

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace EffectiveFaltingsCosetsProof

theorem aux_eq_lem_11606 :
    @EffectiveFaltingsCosets.AbelianSetting.Algebraic = @_root_.AuxNs4536.aux_sym_335 ∧
    @EffectiveFaltingsCosets.AbelianSetting.Ground = @_root_.AuxNs4536.aux_decl_563 ∧
    @EffectiveFaltingsCosets.AbelianSetting.specMap = @_root_.AuxNs4536.schemeRingHomDef_27 ∧
    @EffectiveFaltingsCosets.AbelianSetting.value = @_root_.AuxNs4536.aux_sym_42 ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_1727 ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388 ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_6190 ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_9536 ∧
    @EffectiveFaltingsCosets.Arithmetic.AmpleCotangent.Tangent = @_root_.aux_sym_5167.AuxNs3151.AuxNs332 ∧
    @EffectiveFaltingsCosets.Corollaries.GeneratedCotangent.specialise = @_root_.AuxNs3019.AuxNs4389.aux_sym_9076 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Homogeneous = @_root_.AuxNs3019.AuxNs3294.AuxNs70 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Interior = @_root_.AuxNs3019.AuxNs3294.InteriorInternal ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.logValue = @_root_.AuxNs3019.AuxNs3294.auxDef_5937 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Sized = @_root_.AuxNs3019.AuxNs3294.AuxNs302 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.coeffHeight = @_root_.AuxNs3019.AuxNs3294.aux_decl_970 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev auxDef_2500 {K : Type} [Field K] (A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K) :
    _root_.AuxNs4536.AuxNs6036 K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev auxDef_9625 {K : Type} [Field K] (A : _root_.AuxNs4536.AuxNs6036 K) :
    EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev auxDef_1372 {K : EffectiveFaltingsCosets.AbelianSetting.Ground} {A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m) : _root_.AuxNs4536.AuxNs6036.AuxNs6103 (K := K) (auxDef_2500 A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev auxDef_12413 {K : _root_.AuxNs4536.aux_decl_563} {A : _root_.AuxNs4536.AuxNs6036 K} {m : ℕ}
    (c : A.AuxNs6103 m) : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety.Charts (K := K) (auxDef_9625 A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.aux_sym_6992, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev mvpolyDef_318 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ) : _root_.AuxNs3019.AuxNs3294.AuxNs3590 ρ :=
  ⟨ω.M, ω.g, ω.c, ω.Λ, ω.homogeneous, ω.unit, ω.radial, ω.glue⟩

abbrev mvpolyDef_59 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ} (G : ω.GroupLaw) : _root_.AuxNs3019.AuxNs3294.AuxNs3590.AuxNs4382 (mvpolyDef_318 ω) :=
  ⟨G.group, G.n, G.law, G.complete, G.sound, G.invariant⟩

abbrev mvpolyDef_16 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : _root_.AuxNs3019.AuxNs3294.AuxNs3590 ρ) : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ :=
  ⟨ω.M, ω.g, ω.c, ω.Λ, ω.homogeneous, ω.unit, ω.aux_sym_931, ω.glue⟩

abbrev mvpolyDef_271 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : _root_.AuxNs3019.AuxNs3294.AuxNs3590 ρ} (G : ω.AuxNs4382) : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms.GroupLaw (mvpolyDef_16 ω) :=
  ⟨G.group, G.n, G.law, G.complete, G.sound, G.invariant⟩

theorem aux_sym_8186 :
    EffectiveFaltingsCosets.AbelianSetting.AdditionLawsExist ↔ _root_.AuxNs4536.AdditionLawsExistInternal := by
  constructor
  · intro h K aux_sym_7635 A r c
    exact @h K aux_sym_7635 (auxDef_9625 A) r (auxDef_12413 c)
  · intro h K aux_sym_7635 A r c
    exact @h K aux_sym_7635 (auxDef_2500 A) r (auxDef_1372 c)

theorem aux_sym_5990 (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a B ↔ _root_.AuxNs4536.OffCosetsWithInternal a B := by
  constructor
  · intro h g K aux_sym_7635 A r c
    exact @h g K aux_sym_7635 (auxDef_9625 A) r (auxDef_12413 c)
  · intro h g K aux_sym_7635 A r c
    exact @h g K aux_sym_7635 (auxDef_2500 A) r (auxDef_1372 c)

open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs5844 AuxNs3019.AuxNs3294 aux_sym_5167.AuxNs2305.AuxNs3294 in
theorem offCosetsWith_sum_iff (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a fun g d => a (g + d)) ↔ _root_.AuxNs4536.OffCosetsWithInternal a (auxDef_4561 a) :=
  EffectiveFaltingsCosetsProof.aux_sym_5990 a _

theorem uniform (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetsUniform a B ↔ _root_.AuxNs3019.AuxNs3294.CosetsUniformInternal a B := by
  constructor
  · intro h g k aux_sym_7635 aux_sym_4725 r ι ι' aux_sym_5959 aux_sym_6145 ρ hρ ω G
    exact @h g k aux_sym_7635 aux_sym_4725 r ι ι' aux_sym_5959 aux_sym_6145 ρ hρ (mvpolyDef_16 ω) (mvpolyDef_271 G)
  · intro h g k aux_sym_7635 aux_sym_4725 r ι ι' aux_sym_5959 aux_sym_6145 ρ hρ ω G
    exact @h g k aux_sym_7635 aux_sym_4725 r ι ι' aux_sym_5959 aux_sym_6145 ρ hρ (mvpolyDef_318 ω) (mvpolyDef_59 G)

open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs5844 AuxNs3019.AuxNs3294 aux_sym_5167.AuxNs2305.AuxNs3294 in
theorem cosetsUniform_sum_iff (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetsUniform a fun g d => a (g + d)) ↔ _root_.AuxNs3019.AuxNs3294.CosetsUniformInternal a (auxDef_4561 a) :=
  EffectiveFaltingsCosetsProof.uniform a _

theorem list (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetListWith a B ↔ _root_.AuxNs3019.AuxNs3294.CosetListWithInternal a B := by
  constructor
  · intro h g k aux_sym_7635 aux_sym_4725 θ r ι ι' aux_sym_5959 ρ hρ ω G
    exact @h g k aux_sym_7635 aux_sym_4725 θ r ι ι' aux_sym_5959 ρ hρ (mvpolyDef_16 ω) (mvpolyDef_271 G)
  · intro h g k aux_sym_7635 aux_sym_4725 θ r ι ι' aux_sym_5959 ρ hρ ω G
    exact @h g k aux_sym_7635 aux_sym_4725 θ r ι ι' aux_sym_5959 ρ hρ (mvpolyDef_318 ω) (mvpolyDef_59 G)

open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs5844 AuxNs3019.AuxNs3294 aux_sym_5167.AuxNs2305.AuxNs3294 in
theorem listSum (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetListWith a fun g d => a (g + d)) ↔ _root_.AuxNs3019.AuxNs3294.CosetListWithInternal a (auxDef_4561 a) :=
  EffectiveFaltingsCosetsProof.list a _

theorem constantSizeC_eq : @EffectiveFaltingsCosets.Arithmetic.ConstantTuple.constantSizeC = @_root_.aux_sym_5167.aux_sym_10514.aux_sym_5464 := rfl

theorem comparisonConstant_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant = @_root_.aux_sym_5167.E.aux_sym_5792.aux_decl_712 := rfl

theorem comparisonConstantDiagonal_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal = @_root_.aux_sym_5167.E.aux_sym_5792.aux_decl_896 := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal _root_.aux_sym_5167.E.aux_sym_5792.aux_decl_896
  rw [comparisonConstant_eq]

theorem auxiliaryConstant_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.auxiliaryConstant = @_root_.aux_sym_5167.E.aux_decl_982 := rfl

theorem constantM_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantM = @_root_.aux_sym_5167.E.aux_decl_915 := rfl

theorem constantC_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantC = @_root_.aux_sym_5167.E.aux_decl_628 := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantC _root_.aux_sym_5167.E.aux_decl_628
  rw [constantSizeC_eq]

theorem constantH_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantH = @_root_.aux_sym_5167.E.aux_sym_3576 := rfl

theorem derivativeConstant_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.derivativeConstant = @_root_.aux_sym_5167.E.aux_decl_1003 := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.derivativeConstant _root_.aux_sym_5167.E.aux_decl_1003
  rw [constantH_eq, constantC_eq, constantM_eq]

theorem constantZero_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero = @_root_.aux_sym_5167.E.aux_sym_9577 := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero _root_.aux_sym_5167.E.aux_sym_9577
  rw [derivativeConstant_eq, comparisonConstantDiagonal_eq, auxiliaryConstant_eq]

theorem primitiveElementConstant_eq : @EffectiveFaltingsCosets.Arithmetic.primitiveElementConstant = @_root_.aux_sym_5167.aux_sym_1105 := rfl

theorem normFormConstant_eq : @EffectiveFaltingsCosets.Arithmetic.normFormConstant = @_root_.aux_sym_5167.aux_decl_541 := rfl

theorem cRel_eq : @EffectiveFaltingsCosets.Arithmetic.cRel = @_root_.aux_sym_5167.auxDef_4974 := rfl

theorem blockSize_eq : @EffectiveFaltingsCosets.Arithmetic.blockSize = @_root_.aux_sym_5167.aux_sym_10515 := by
  delta EffectiveFaltingsCosets.Arithmetic.blockSize _root_.aux_sym_5167.aux_sym_10515
  rw [cRel_eq, normFormConstant_eq, primitiveElementConstant_eq]

theorem jump_eq : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_1727 := rfl

theorem baseBound_eq : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.baseBound = @_root_.aux_sym_5167.V.aux_sym_7037.finsetSumDef_54 := rfl

theorem vojtaBound_eq : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.vojtaBound = @_root_.aux_sym_5167.V.aux_sym_7037.auxDef_3659 := by
  delta EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.vojtaBound _root_.aux_sym_5167.V.aux_sym_7037.auxDef_3659
  rw [jump_eq, baseBound_eq]

theorem vojtaConst_eq : @EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst = @_root_.aux_sym_5167.AuxNs5844.vojtaConstInternal := by
  delta EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst _root_.aux_sym_5167.AuxNs5844.vojtaConstInternal
  rw [vojtaBound_eq, constantZero_eq, blockSize_eq]

theorem explicitWith_iff : EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst ↔
    ((∀ j : ℕ, Computable (_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[j] _root_.aux_sym_5167.AuxNs5844.vojtaConstInternal)) ∧
      (type_of% @_root_.aux_sym_5167.IteratedHeightBounds.aux_sym_6674) ∧
      (type_of% @_root_.AuxNs4536.additionLawsExist) ∧
      (type_of% @_root_.AuxNs4536.offCosets) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2305.AuxNs3294.cosetsUniform_four_jumps) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2305.AuxNs3294.cosetList_six_jumps)) := by
  rw [vojtaConst_eq]
  unfold EffectiveFaltingsCosets.ExplicitWith
  rw [jump_eq, aux_sym_8186, offCosetsWith_sum_iff (_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[5] _root_.aux_sym_5167.AuxNs5844.vojtaConstInternal),
    cosetsUniform_sum_iff (_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[4] _root_.aux_sym_5167.AuxNs5844.vojtaConstInternal), listSum (_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[6] _root_.aux_sym_5167.AuxNs5844.vojtaConstInternal)]

theorem aux_iff_lem_823 : EffectiveFaltingsCosets.AckermannBounds ↔
    ((type_of% @_root_.AuxNs4536.offCosetsWith_ack) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2305.AuxNs3294.cosetListWith_ack)) := by
  unfold EffectiveFaltingsCosets.AckermannBounds
  rw [aux_sym_5990, list]

theorem cut (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) :
    EffectiveFaltingsCosets.AbelianSetting.OffCutCosetsWith a B e ↔ _root_.AuxNs4536.OffCutCosetsWithInternal a B e := by
  constructor
  · intro h g K aux_sym_7635 A r c
    exact @h g K aux_sym_7635 (auxDef_9625 A) r (auxDef_12413 c)
  · intro h g K aux_sym_7635 A r c
    exact @h g K aux_sym_7635 (auxDef_2500 A) r (auxDef_1372 c)

theorem cutOutInWeight_iff : EffectiveFaltingsCosets.CutOutInWeight ↔ (type_of% @_root_.AuxNs4536.offCutCosets) := by
  unfold EffectiveFaltingsCosets.CutOutInWeight
  rw [EffectiveFaltingsCosetsProof.cut]

theorem aux_sym_1626 : EffectiveFaltingsCosets.Statement ↔
    (((∀ j : ℕ, Computable (_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[j] _root_.aux_sym_5167.AuxNs5844.vojtaConstInternal)) ∧
      (type_of% @_root_.aux_sym_5167.IteratedHeightBounds.aux_sym_6674) ∧
      (type_of% @_root_.AuxNs4536.additionLawsExist) ∧
      (type_of% @_root_.AuxNs4536.offCosets) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2305.AuxNs3294.cosetsUniform_four_jumps) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2305.AuxNs3294.cosetList_six_jumps)) ∧
      ((type_of% @_root_.AuxNs4536.offCosetsWith_ack) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2305.AuxNs3294.cosetListWith_ack)) ∧
      (type_of% @_root_.AuxNs4536.offCutCosets)) :=
  and_congr explicitWith_iff (and_congr aux_iff_lem_823 cutOutInWeight_iff)

theorem aux_lem_32045 : EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst :=
  explicitWith_iff.mpr ⟨fun j => (_root_.aux_sym_5167.AuxNs2305.AuxNs3294.computable_lem_286 j).1,
    @_root_.aux_sym_5167.IteratedHeightBounds.aux_sym_6674,
    @_root_.AuxNs4536.additionLawsExist,
    @_root_.AuxNs4536.offCosets,
    @_root_.aux_sym_5167.AuxNs2305.AuxNs3294.cosetsUniform_four_jumps,
    @_root_.aux_sym_5167.AuxNs2305.AuxNs3294.cosetList_six_jumps⟩

theorem ackermannBounds : EffectiveFaltingsCosets.AckermannBounds :=
  aux_iff_lem_823.mpr ⟨_root_.AuxNs4536.offCosetsWith_ack, _root_.aux_sym_5167.AuxNs2305.AuxNs3294.cosetListWith_ack⟩

theorem cutOutInWeight : EffectiveFaltingsCosets.CutOutInWeight :=
  cutOutInWeight_iff.mpr _root_.AuxNs4536.offCutCosets

theorem aux_sym_8590 : EffectiveFaltingsCosets.Statement :=
  ⟨aux_lem_32045, ackermannBounds, cutOutInWeight⟩

end EffectiveFaltingsCosetsProof

end
