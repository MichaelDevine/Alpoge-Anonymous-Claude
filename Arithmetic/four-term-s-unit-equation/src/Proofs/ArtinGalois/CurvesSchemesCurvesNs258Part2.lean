module
public import Proofs.ArtinGalois.CurvesDefsValue2Part2
public import Proofs.WittSubspace.EffectiveFormCardLePred42

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128

def SchemesCurvesNs258 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K],
  (∀ O : points_2 F K, ∃ φ : O.1 →+* F, (∀ f : O.1, φ f = value_2 O f) ∧ (∀ c : F, value_2 O (algebraMap F K c) = c) ∧
    ∀ f, value_2 O f ≠ 0 → f⁻¹ ∈ O.1) ∧
  ∀ t : K, Transcendental F t → FiniteDimensional F⟮t⟯ K → ∀ c : F,
    {O : points_2 F K | value_2 O t = c}.encard ≤ (2 * finrank F⟮t⟯ K : ℕ)

def NcardStruct8 (G : ℕ → ℕ) : Prop := ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F]
  [Algebra F₀ F] [Field K] [Algebra F K] (P : F₀[X][X]) (t y : K) (g : ℕ), MatrixLinearNs232 F K → DegreeLe P g →
    IsModel (P.map (mapRingHom (algebraMap F₀ F))) t y →
      ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra F₀ K₀) (t₀ y₀ : K₀) (B : Set (points_2 F K)), MatrixLinearNs232 F₀ K₀ ∧
        IsModel P t₀ y₀ ∧ genus F₀ K₀ = genus F K ∧ B.encard ≤ G g ∧
        (∀ (P' : F₀[X][X]) (t' y' : K₀), IsModel P' t' y' →
          ∃ t'' y'' : K, IsModel (P'.map (mapRingHom (algebraMap F₀ F))) t'' y'') ∧
        ∀ O ∉ B, ∀ a b : F₀, algebraMap F₀ F a = value_2 O t → algebraMap F₀ F b = value_2 O y →
          ∃ h_step_hyp_54108 : points_2 F₀ K₀, value_2 h_step_hyp_54108 t₀ = a ∧ value_2 h_step_hyp_54108 y₀ = b

def NcardAbsStruct26 (G : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (P : k[X][X])
  (t y : K) (n : ℕ), MatrixLinearNs232 k K → IsModel P t y → DegreeLe P n →
    (P.IsPrimitive → {p : k × k | P.evalEval p.1 p.2 = 0}.encard ≤ (points_2 k K).encard + G n) ∧ genus k K ≤ G n

def ArtinGaloisStruct248 (G : ℕ → ℕ) : Prop := ∀ (L : Type) [Field L] [CharZero L] (g : ℕ),
  let A : ℕ → PowerSeries L → Prop := fun n f => ∃ W : L[X][X], W ≠ 0 ∧ DegreeLe W n ∧
    W.eval₂ (Polynomial.coeToPowerSeries.ringHom) f = 0
  (∀ f, A g f → PowerSeries.X ^ (g + 1) ∣ f → f = 0) ∧ (∀ f, A g f → A (G g) (PowerSeries.derivativeFun f)) ∧
    ∀ (n : ℕ) (a : Fin n → PowerSeries L) (W : Polynomial (MvPolynomial (Fin n) L)) (f : PowerSeries L), n ≤ g →
      (∀ i, A g (a i)) → W.natDegree ≤ g → (∀ j, (W.coeff j).totalDegree ≤ g) →
      W.map (MvPolynomial.aeval a : MvPolynomial (Fin n) L →ₐ[L] PowerSeries L).toRingHom ≠ 0 →
      W.eval₂ (MvPolynomial.aeval a : MvPolynomial (Fin n) L →ₐ[L] PowerSeries L).toRingHom f = 0 → A (G g) f

def SumStruct112 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K) (ι : Type)
  [DecidableEq ι] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) (Y : ArtinGaloisDefsNs P) (e : ℕ), ∃ Φ : Curves.CoreArithmeticNs1128 Y e, ∀ p a b,
    Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.kernel p) a b =
      (∑ l, P.x p (𝓑.dual l) * algebraMap k P.L ((𝓑.table l b a).eval (e : k))) / ((e : P.L) - P.x p 𝓑.t)

def IsArtinGaloisEqPred1570 : Prop := MatrixLinearStruct164 → LinIndepSubmoduleBijStruct → ArtinGaloisStruct368 matrix_linear_eq_lem_1754
def IsArtinGaloisEqPred2122 : Prop := SchemesCurvesNs258 → CombinatoricsGraphNs518 → ∀ G G', Lift G G' → IsSumLePred28 G → IsConvexMeasureExistsPred98 G'
def ArtinGaloisRegularNs2 : Prop := IsPolynomialRingsLePred138 → ArtinGaloisNs2778 → WittSubspaceNs276 → LinIndepSubmoduleBijStruct → CombinatoricsGraphNs518 → ∀ G G', CoreArithmeticNs78 1 G G' →
  IsSumLePred28 G → IsConvexMeasureExistsPred98 G → ArtinGaloisStruct280 G'
def PolynomialRingsNs1570 : Prop := SchemesCurvesNs258 → LinIndepSubmoduleBijStruct → CombinatoricsGraphNs518 → ∀ G G', Lift G G' → IsSumLePred28 G → IsConvexMeasureExistsPred98 G →
  CardStruct60 G'
def IsArtinGaloisEqPred1620 : Prop := SchemesCurvesNs258 → ArtinGaloisStruct440
def IsArtinGaloisEqPred916 : Prop := ∀ G G', Lift G G' → ArtinGaloisStruct248 G'
def IsArtinGaloisEqPred576 : Prop := PolyMatrixDetStruct2 → CoreArithmeticNs144.ArtinGaloisStruct72 → LinIndepSubmoduleBijStruct → MatrixLinearFlowNs → SchemesCurvesNs258 →
  ∀ G G', Lift G G' → IsConvexMeasureExistsPred98 G → ArtinGaloisStruct248 G → MvpolyPolyCardStruct4 G'
def IsArtinGaloisEqPred28 : Prop := IsPolynomialRingsLePred138 → SchemesCurvesNs258 → ∀ G G', CoreArithmeticNs78 1 G G' → IsSumLePred28 G → IsConvexMeasureExistsPred98 G → CardCoeffStruct G'
def IsArtinGaloisEqPred116 : Prop := MatrixLinearStruct262 → ArtinGaloisInjectiveNs2 → ArtinGaloisStruct440 → LinIndepStruct14 → CoreArithmeticNs3020 → SumStruct112 →
  MvpolyPolyCoeffStruct24 → MvpolyPolyMatrixStruct12 → MatrixLinearFlowNs → MatrixDetCardStruct6 → MvpolyPolyCardStruct24 → CoeffStruct →
    ∀ G G', Lift G G' → IsConvexMeasureExistsPred98 G → CardStruct112 G → CardStruct114 G'
def IsArtinGaloisEqPred1484 : Prop := IsPolynomialRingsLePred138 → SchemesCurvesNs258 → ArtinGaloisStruct440 → CombinatoricsGraphNs518 → ∀ G G', CoreArithmeticNs78 1 G G' → IsConvexMeasureExistsPred98 G →
  IsArtinGaloisLePred40 G'
def IsArtinGaloisEqPred1070 : Prop := IsPolynomialRingsLePred138 → SchemesCurvesNs258 → MatrixLinearStruct262 → ArtinGaloisStruct440 → MatrixLinearFlowNs → LinIndepSubmoduleBijStruct → LinIndepMatrixDetStruct6 →
  WittSubspaceStruct124 → MatrixDetCardStruct6 → MvpolyPolyCardStruct24 → CombinatoricsGraphNs518 → ∀ G G', CoreArithmeticNs78 1 G G' → IsConvexMeasureExistsPred98 G → CardStruct60 G →
    MvpolyPolyCardStruct4 G → CardCoeffStruct G → CardStruct114 G → MvpolyPolyCardStruct32 G → CardStruct72 G'
def IsArtinGaloisEqPred846 : Prop := SchemesCurvesNs258 → LinIndepSubmoduleBijStruct → ArtinGaloisStruct368 matrix_linear_eq_lem_1754 → ∀ G G', Lift G G' → IsSumLePred28 G →
  MatrixCardStruct2 G'
def WittSubspaceRepNs : Prop := SchemesCurvesNs258 → LinIndepSubmoduleBijStruct → MatrixLinearStruct262 → ∀ G G', Lift G G' → IsConvexMeasureExistsPred98 G → ArtinGaloisStruct280 G →
  CardStruct60 G → IsArtinGaloisLePred40 G → IsDiscrFinrankLogLePred8 G'
def IsArtinGaloisEqPred1552 : Prop := SchemesCurvesNs258 → LinIndepSubmoduleBijStruct → MatrixLinearStruct262 → ∀ G G', Lift G G' → IsConvexMeasureExistsPred98 G → ArtinGaloisStruct280 G →
  IsArtinGaloisLePred40 G → CardStruct72 G → MatrixCardStruct2 G → IsDiscrFinrankLogLePred G'
def IsArtinGaloisEqPred1556 : Prop := SchemesCurvesNs258 → WittSubspaceStruct268 → WittSubspaceStruct254 → WittSubspaceStruct → ∀ G G', Lift G G' → NcardStruct8 G'
def IsArtinGaloisEqPred446 : Prop := WittSubspaceNs276 → ∀ G G', Lift G G' → NcardAbsStruct26 G'
def AbelianHeightsNs572 : Prop := IsConvexMeasureExistsPred10 matrix_linear_eq_lem_1754 → ∀ G G', Lift G G' → IsDiscrFinrankLogLePred8 G → IsDiscrFinrankLogLePred G →
  IsWittSubspaceEqPred96 G → DiscrFinrankLogStruct32 G'
def ArtinGaloisNs876 : Prop := SchemesCurvesNs258 → IsConvexMeasureExistsPred10 matrix_linear_eq_lem_1754 → ArtinGaloisNs2138 → ∀ G G', Lift G G' →
  DiscrFinrankLogStruct6 G → NcardStruct8 G → IsDiscrFinrankLogLePred8 G → IsDiscrFinrankLogLePred G → IsWittSubspaceLePred134 G → FinrankNcardStruct2 G'
def IsArtinGaloisEqPred1014 : Prop := ∀ G G', Lift G G' → NcardAbsStruct26 G → FinrankNcardStruct2 G → IsFinrankNcardAbsEqZeroPred G'

end Corollaries.Curves
