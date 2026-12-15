import Statements.BombieriLangHeights
import Proofs.CoreArithmetic.ProjectiveHeightsCoreArithmeticEq
import Proofs.CoreArithmetic.LogarithmicHeightsAbs100

namespace SchemesCurvesNs630

theorem definitions_rfl_bridge :
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.Arithmetic2.V.EffectiveForm.Bounded2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.Arithmetic2.V.EffectiveForm.Exceptional ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.Arithmetic2.V.EffectiveForm.AlgOfSize ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Specialises = @_root_.Arithmetic2.V.EffectiveForm.Specialises ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.Arithmetic2.V.SchemeSetting.wedgeD ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.Arithmetic2.V.SchemeSetting.PluriForm ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.Arithmetic2.V.SchemeSetting.IsRegularOn ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.Arithmetic2.V.SchemeSetting.HasTrdeg ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.Arithmetic2.V.SchemeSetting.IsDivisorial ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.Arithmetic2.V.SchemeSetting.IndependentRatios ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.Arithmetic2.V.SchemeSetting.IsGeneralType ∧
    @BombieriLangHeights.Arithmetic.HeightTransfer.count = @_root_.Arithmetic2.HeightTransfer.count_2 ∧
    @BombieriLangHeights.Arithmetic.HeightTransfer.Data = @_root_.Arithmetic2.HeightTransfer.Data2 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Space = @_root_.Arithmetic2.Hyperbolic.Space2 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.NoEntireCurve = @_root_.Arithmetic2.Hyperbolic.NoEntireCurve ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.OffBoundary = @_root_.Arithmetic2.Hyperbolic.Log2.OffBoundary ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.IsLogOn = @_root_.Arithmetic2.Hyperbolic.Log2.IsLogOn ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.IsLogGeneralType = @_root_.Arithmetic2.Hyperbolic.Log2.IsLogGeneralType ∧
    @BombieriLangHeights.Arithmetic.Brody.value = @_root_.Arithmetic2.Brody.value_2 ∧
    @BombieriLangHeights.Arithmetic.Brody.IsForm = @_root_.Arithmetic2.Brody.IsForm ∧
    @BombieriLangHeights.Arithmetic.Brody.cone = @_root_.Arithmetic2.Brody.cone_2 ∧
    @BombieriLangHeights.Arithmetic.Brody.boundary = @_root_.Arithmetic2.Brody.boundary_2 ∧
    @BombieriLangHeights.Arithmetic.ProjectiveHeights.zerosAt = @_root_.Arithmetic2.ProjectiveHeights.zerosAt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def schemesCurvesDef_566 {M : ℕ} (X : BombieriLangHeights.Arithmetic.HeightTransfer.Site M) : _root_.Arithmetic2.HeightTransfer.ConvexMeasureIncNs M :=
  @_root_.Arithmetic2.HeightTransfer.ConvexMeasureIncNs.mk M X.K X.field X.charZero X.n X.x X.T X.D X.one X.top X.basis X.dual

def IsSchemesCurvesEqPred190 {M : ℕ} (X : _root_.Arithmetic2.HeightTransfer.ConvexMeasureIncNs M) : BombieriLangHeights.Arithmetic.HeightTransfer.Site M :=
  @BombieriLangHeights.Arithmetic.HeightTransfer.Site.mk M X.K X.field X.charZero X.n X.x X.T X.D X.one X.top X.basis X.dual

theorem inverse {M : ℕ} : (∀ X : BombieriLangHeights.Arithmetic.HeightTransfer.Site M, IsSchemesCurvesEqPred190 (schemesCurvesDef_566 X) = X) ∧
    ∀ X : _root_.Arithmetic2.HeightTransfer.ConvexMeasureIncNs M, schemesCurvesDef_566 (IsSchemesCurvesEqPred190 X) = X :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem schemes_curves_iff_lem_220 {N : ℕ} (S : Set (Fin N → ℂ)) (L : ℝ) (p q : Fin N → ℂ) :
    BombieriLangHeights.Arithmetic.Hyperbolic.Chain S L p q ↔ _root_.Arithmetic2.Hyperbolic.Chain2 S L p q := by
  constructor
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih

theorem schemes_curves_iff_lem_32 {N : ℕ} (S Δ : Set (Fin N → ℂ)) :
    BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo S Δ ↔ _root_.Arithmetic2.Hyperbolic.IsPolynomialRingsExistsPred476 S Δ :=
  ⟨fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (schemes_curves_iff_lem_220 S L p q).2 hL.2⟩,
    fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (schemes_curves_iff_lem_220 S L p q).1 hL.2⟩⟩

theorem schemes_curves_iff_lem_38 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.LevelWith G ↔ _root_.Arithmetic2.ProjectiveHeights.LevelWith G :=
  ⟨fun h g M r m B e X => h g M r m B e (IsSchemesCurvesEqPred190 X),
    fun h g M r m B e X => h g M r m B e (schemesCurvesDef_566 X)⟩

theorem polynomial_rings_iff_lem_558 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.GeneralWith G ↔ _root_.Arithmetic2.ProjectiveHeights.GeneralWith G :=
  ⟨fun h g M X => h g M (IsSchemesCurvesEqPred190 X),
    fun h g M X => h g M (schemesCurvesDef_566 X)⟩

theorem schemes_curves_iff_lem_164 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.SpecialWith G ↔ _root_.Arithmetic2.ProjectiveHeights.SpecialWith G :=
  ⟨fun h g M hM F _ _ y hy => (h g M hM F y hy).elim Or.inl fun hX => hX.elim fun X hX => Or.inr ⟨schemesCurvesDef_566 X, hX⟩,
    fun h g M hM F _ _ y hy => (h g M hM F y hy).elim Or.inl fun hX => hX.elim fun X hX => Or.inr ⟨IsSchemesCurvesEqPred190 X, hX⟩⟩

theorem schemes_curves_iff_lem_72 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.HyperbolicWith G ↔ _root_.Arithmetic2.ProjectiveHeights.HyperbolicWith G :=
  ⟨fun h g M E hM hE F _ _ σ θ hθ y hy matrix_eq_of_mvpoly_poly_lem_14 => h g M E hM hE F σ θ hθ y hy (matrix_eq_of_mvpoly_poly_lem_14.elim (fun x => Or.inl x)
      fun ⟨s, a, f, h1, h2, h3⟩ => Or.inr ⟨s, a, f, h1, h2, (schemes_curves_iff_lem_32 _ _).2 h3⟩),
    fun h g M E hM hE F _ _ σ θ hθ y hy matrix_eq_of_mvpoly_poly_lem_14 => h g M E hM hE F σ θ hθ y hy (matrix_eq_of_mvpoly_poly_lem_14.elim (fun x => Or.inl x)
      fun ⟨s, a, f, h1, h2, h3⟩ => Or.inr ⟨s, a, f, h1, h2, (schemes_curves_iff_lem_32 _ _).1 h3⟩)⟩

theorem schemes_curves_iff_lem_52 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.GeneralWith G ↔ _root_.Arithmetic2.LogarithmicHeights.GeneralWith G :=
  ⟨fun h g M r e B X => h g M r e B (IsSchemesCurvesEqPred190 X),
    fun h g M r e B X => h g M r e B (schemesCurvesDef_566 X)⟩

theorem schemes_curves_iff_lem_144 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.SpecialWith G ↔ _root_.Arithmetic2.LogarithmicHeights.SpecialWith G :=
  ⟨fun h g M r e B hD F _ _ y hy hB => (h g M r e B hD F y hy hB).elim (fun x => Or.inl x)
      fun hX => hX.elim fun X hX => Or.inr ⟨schemesCurvesDef_566 X, hX⟩,
    fun h g M r e B hD F _ _ y hy hB => (h g M r e B hD F y hy hB).elim (fun x => Or.inl x)
      fun hX => hX.elim fun X hX => Or.inr ⟨IsSchemesCurvesEqPred190 X, hX⟩⟩

theorem schemes_curves_iff_lem_22 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.HyperbolicWith G ↔ _root_.Arithmetic2.LogarithmicHeights.HyperbolicWith G :=
  ⟨fun h g M r s e a' t E a B f h1 h2 h3 h4 F _ _ σ θ hθ hm =>
      h g M r s e a' t E a B f h1 h2 h3 h4 F σ θ hθ ((schemes_curves_iff_lem_32 _ _).2 hm),
    fun h g M r s e a' t E a B f h1 h2 h3 h4 F _ _ σ θ hθ hm =>
      h g M r s e a' t E a B f h1 h2 h3 h4 F σ θ hθ ((schemes_curves_iff_lem_32 _ _).1 hm)⟩

theorem iff : BombieriLangHeights.FromEquations ↔
    ((type_of% @Arithmetic2.ProjectiveHeights.artinGaloisDef_40) ∧
      (type_of% @Arithmetic2.ProjectiveHeights.core_arithmetic_eq_lem_6186) ∧
      (type_of% @Arithmetic2.ProjectiveHeights.mvpolyPolyDef_276) ∧
      (type_of% @Arithmetic2.ProjectiveHeights.core_arithmetic_eq_lem_24464) ∧
      (type_of% @Arithmetic2.LogarithmicHeights.core_arithmetic_eq_lem_6186) ∧
      (type_of% @Arithmetic2.LogarithmicHeights.mvpolyPolyDef_276) ∧
      (type_of% @Arithmetic2.LogarithmicHeights.core_arithmetic_eq_lem_24464)) :=
  and_congr (schemes_curves_iff_lem_38 _) (and_congr (polynomial_rings_iff_lem_558 _) (and_congr (schemes_curves_iff_lem_164 _) (and_congr (schemes_curves_iff_lem_72 _)
    (and_congr (schemes_curves_iff_lem_52 _) (and_congr (schemes_curves_iff_lem_144 _) (schemes_curves_iff_lem_22 _))))))

theorem conjecture_proved_entry : BombieriLangHeights.FromEquations :=
  iff.2 ⟨Arithmetic2.ProjectiveHeights.artinGaloisDef_40, Arithmetic2.ProjectiveHeights.core_arithmetic_eq_lem_6186, Arithmetic2.ProjectiveHeights.mvpolyPolyDef_276, Arithmetic2.ProjectiveHeights.core_arithmetic_eq_lem_24464, Arithmetic2.LogarithmicHeights.core_arithmetic_eq_lem_6186, Arithmetic2.LogarithmicHeights.mvpolyPolyDef_276, Arithmetic2.LogarithmicHeights.core_arithmetic_eq_lem_24464⟩

end SchemesCurvesNs630
