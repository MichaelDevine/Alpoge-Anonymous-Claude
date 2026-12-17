import Statements.BombieriLangHeights
import Proofs.General.AuxLemmas1025
import Proofs.General.AuxLemmas1067

namespace BombieriLangHeightsProofA

theorem aux_eq_lem_11606 :
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_6190 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_9536 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Specialises = @_root_.aux_sym_5167.V.aux_sym_7037.AuxNs3351 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.aux_sym_5167.V.aux_sym_956.wedgeD_2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.aux_sym_5167.V.aux_sym_956.PluriFormInternal ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.aux_sym_5167.V.aux_sym_956.auxDef_11757 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.aux_sym_5167.V.aux_sym_956.HasTrdeg2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.aux_sym_5167.V.aux_sym_956.mvpolyAlgHomAevalDef_18 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.aux_sym_5167.V.aux_sym_956.IndependentRatios2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.aux_sym_5167.V.aux_sym_956.IsGeneralTypeInternal ∧
    @BombieriLangHeights.Arithmetic.HeightTransfer.count = @_root_.aux_sym_5167.AuxNs228.aux_decl_297 ∧
    @BombieriLangHeights.Arithmetic.HeightTransfer.Data = @_root_.aux_sym_5167.AuxNs228.AuxStruct29 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Space = @_root_.aux_sym_5167.AuxNs5459.AuxStruct22 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.NoEntireCurve = @_root_.aux_sym_5167.AuxNs5459.NoEntireCurve2 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.OffBoundary = @_root_.aux_sym_5167.AuxNs5459.AuxNs376.OffBoundary2 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.IsLogOn = @_root_.aux_sym_5167.AuxNs5459.AuxNs376.IsLogOnInternal ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.IsLogGeneralType = @_root_.aux_sym_5167.AuxNs5459.AuxNs376.IsLogGeneralTypeInternal ∧
    @BombieriLangHeights.Arithmetic.Brody.value = @_root_.aux_sym_5167.AuxNs3700.aux_sym_42 ∧
    @BombieriLangHeights.Arithmetic.Brody.IsForm = @_root_.aux_sym_5167.AuxNs3700.AuxNs2025 ∧
    @BombieriLangHeights.Arithmetic.Brody.cone = @_root_.aux_sym_5167.AuxNs3700.aux_decl_194 ∧
    @BombieriLangHeights.Arithmetic.Brody.boundary = @_root_.aux_sym_5167.AuxNs3700.auxDef_20 ∧
    @BombieriLangHeights.Arithmetic.ProjectiveHeights.zerosAt = @_root_.aux_sym_5167.AuxNs4873.zerosAt_2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def auxDef_9014 {M : ℕ} (X : BombieriLangHeights.Arithmetic.HeightTransfer.Site M) : _root_.aux_sym_5167.AuxNs228.AuxNs2966 M :=
  @_root_.aux_sym_5167.AuxNs228.AuxNs2966.mk M X.K X.field X.charZero X.n X.x X.T X.D X.one X.top X.basis X.dual

def auxDef_6403 {M : ℕ} (X : _root_.aux_sym_5167.AuxNs228.AuxNs2966 M) : BombieriLangHeights.Arithmetic.HeightTransfer.Site M :=
  @BombieriLangHeights.Arithmetic.HeightTransfer.Site.mk M X.K X.field X.charZero X.n X.x X.T X.D X.one X.top X.basis X.dual

theorem inverse {M : ℕ} : (∀ X : BombieriLangHeights.Arithmetic.HeightTransfer.Site M, auxDef_6403 (auxDef_9014 X) = X) ∧
    ∀ X : _root_.aux_sym_5167.AuxNs228.AuxNs2966 M, auxDef_9014 (auxDef_6403 X) = X :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem iff_of_complex_lem_114 {N : ℕ} (S : Set (Fin N → ℂ)) (L : ℝ) (p q : Fin N → ℂ) :
    BombieriLangHeights.Arithmetic.Hyperbolic.Chain S L p q ↔ _root_.aux_sym_5167.AuxNs5459.AuxNs423 S L p q := by
  constructor
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih

theorem iff_of_complex_lem_12 {N : ℕ} (S Δ : Set (Fin N → ℂ)) :
    BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo S Δ ↔ _root_.aux_sym_5167.AuxNs5459.HyperbolicModuloInternal S Δ :=
  ⟨fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (iff_of_complex_lem_114 S L p q).2 hL.2⟩,
    fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (iff_of_complex_lem_114 S L p q).1 hL.2⟩⟩

theorem aux_iff_lem_321 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.LevelWith G ↔ _root_.aux_sym_5167.AuxNs4873.LevelWithInternal G :=
  ⟨fun h g M r m B e X => h g M r m B e (auxDef_6403 X),
    fun h g M r m B e X => h g M r m B e (auxDef_9014 X)⟩

theorem aux_iff_lem_2073 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.GeneralWith G ↔ _root_.aux_sym_5167.AuxNs4873.numberFieldFinrankLogDef_68 G :=
  ⟨fun h g M X => h g M (auxDef_6403 X),
    fun h g M X => h g M (auxDef_9014 X)⟩

theorem aux_iff_lem_1400 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.SpecialWith G ↔ _root_.aux_sym_5167.AuxNs4873.numberFieldFinrankLogDef_9 G :=
  ⟨fun h g M hM F _ _ y hy => (h g M hM F y hy).elim Or.inl fun hX => hX.elim fun X hX => Or.inr ⟨auxDef_9014 X, hX⟩,
    fun h g M hM F _ _ y hy => (h g M hM F y hy).elim Or.inl fun hX => hX.elim fun X hX => Or.inr ⟨auxDef_6403 X, hX⟩⟩

theorem aux_iff_lem_565 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.HyperbolicWith G ↔ _root_.aux_sym_5167.AuxNs4873.numberFieldMvpolyFinrankDef_74 G :=
  ⟨fun h g M E hM hE F _ _ σ θ hθ y hy aux_sym_6598 => h g M E hM hE F σ θ hθ y hy (aux_sym_6598.elim (fun x => Or.inl x)
      fun ⟨s, a, f, h1, h2, h3⟩ => Or.inr ⟨s, a, f, h1, h2, (iff_of_complex_lem_12 _ _).2 h3⟩),
    fun h g M E hM hE F _ _ σ θ hθ y hy aux_sym_6598 => h g M E hM hE F σ θ hθ y hy (aux_sym_6598.elim (fun x => Or.inl x)
      fun ⟨s, a, f, h1, h2, h3⟩ => Or.inr ⟨s, a, f, h1, h2, (iff_of_complex_lem_12 _ _).1 h3⟩)⟩

theorem aux_iff_lem_476 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.GeneralWith G ↔ _root_.aux_sym_5167.AuxNs1180.numberFieldFinrankLogDef_68 G :=
  ⟨fun h g M r e B X => h g M r e B (auxDef_6403 X),
    fun h g M r e B X => h g M r e B (auxDef_9014 X)⟩

theorem aux_iff_lem_1276 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.SpecialWith G ↔ _root_.aux_sym_5167.AuxNs1180.numberFieldFinrankLogDef_9 G :=
  ⟨fun h g M r e B hD F _ _ y hy hB => (h g M r e B hD F y hy hB).elim (fun x => Or.inl x)
      fun hX => hX.elim fun X hX => Or.inr ⟨auxDef_9014 X, hX⟩,
    fun h g M r e B hD F _ _ y hy hB => (h g M r e B hD F y hy hB).elim (fun x => Or.inl x)
      fun hX => hX.elim fun X hX => Or.inr ⟨auxDef_6403 X, hX⟩⟩

theorem aux_iff_lem_184 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.HyperbolicWith G ↔ _root_.aux_sym_5167.AuxNs1180.numberFieldMvpolyFinrankDef_74 G :=
  ⟨fun h g M r s e a' t E a B f h1 h2 h3 h4 F _ _ σ θ hθ hm =>
      h g M r s e a' t E a B f h1 h2 h3 h4 F σ θ hθ ((iff_of_complex_lem_12 _ _).2 hm),
    fun h g M r s e a' t E a B f h1 h2 h3 h4 F _ _ σ θ hθ hm =>
      h g M r s e a' t E a B f h1 h2 h3 h4 F σ θ hθ ((iff_of_complex_lem_12 _ _).1 hm)⟩

theorem iff : BombieriLangHeights.FromEquations ↔
    ((type_of% @aux_sym_5167.AuxNs4873.aux_sym_217) ∧
      (type_of% @aux_sym_5167.AuxNs4873.aux_sym_2811) ∧
      (type_of% @aux_sym_5167.AuxNs4873.aux_sym_2069) ∧
      (type_of% @aux_sym_5167.AuxNs4873.aux_sym_10445) ∧
      (type_of% @aux_sym_5167.AuxNs1180.aux_sym_2811) ∧
      (type_of% @aux_sym_5167.AuxNs1180.aux_sym_2069) ∧
      (type_of% @aux_sym_5167.AuxNs1180.aux_sym_10445)) :=
  and_congr (aux_iff_lem_321 _) (and_congr (aux_iff_lem_2073 _) (and_congr (aux_iff_lem_1400 _) (and_congr (aux_iff_lem_565 _)
    (and_congr (aux_iff_lem_476 _) (and_congr (aux_iff_lem_1276 _) (aux_iff_lem_184 _))))))

theorem aux_sym_8590 : BombieriLangHeights.FromEquations :=
  iff.2 ⟨aux_sym_5167.AuxNs4873.aux_sym_217, aux_sym_5167.AuxNs4873.aux_sym_2811, aux_sym_5167.AuxNs4873.aux_sym_2069, aux_sym_5167.AuxNs4873.aux_sym_10445, aux_sym_5167.AuxNs1180.aux_sym_2811, aux_sym_5167.AuxNs1180.aux_sym_2069, aux_sym_5167.AuxNs1180.aux_sym_10445⟩

end BombieriLangHeightsProofA
