import Proofs.CoreArithmetic.CoreArithmeticNs3958ComplexAnalyticStruct8

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs60
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ}

def IsDisjointExistsPred2 (I : Finset CombinatoricsGraphNs16) (g : SchemesCurvesNs400) : Prop := ∃ K : Finset CombinatoricsGraphNs16, Disjoint I K ∧ Renaming g.1 K

def IsCoreArithmeticExistsPred368 (S : CoreArithmeticNs1672 d n) (I : Finset CombinatoricsGraphNs16) (y : A.M.F) (e m : ℝ) : Prop :=
  S.CoreArithmeticNs3990 m fun P => ∃ (Γ : Type) (E : towerBound → Γ) (w : (A.res P).M.F), Indep E (MatrixLinearNs370.IsPrimeLePred116 I) ∧
    (∀ h : SchemesCurvesNs400, convex_measure_eq_lem_1760 h E = E → h • w = w) ∧ dist (A.primeDef_126 P y) w ≤ e

def IsMvpolyPolyPropPred200 (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → convexMeasureDef_228) (y :
    A.M.F)
    (e p m : ℝ) : Prop :=
  S.CoreArithmeticNs3990 m fun P => ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ n), ConvexMeasureNs634 ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : SchemesCurvesNs400, (∀ α, convex_measure_eq_lem_1760 h (E α) = E α) → h • w = w) ∧ dist (A.primeDef_126 P y) w ≤ e

def IsCoreArithmeticPropPred20 (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset CombinatoricsGraphNs16)
    (F : σ → convexMeasureDef_228) (g : SchemesCurvesNs400) (p m : ℝ) : Prop :=
  S.CoreArithmeticNs3990 m fun P => ∃ E : σ → towerBound → ZMod ((P : ℕ) ^ n), ConvexMeasureNs634 ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => convex_measure_eq_lem_1760 g⁻¹ (E α) ω) (MatrixLinearNs370.IsPrimeLePred116 I)

structure CoreArithmeticNs910 (S : CoreArithmeticNs1672 d n) (I : Finset CombinatoricsGraphNs16) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.ArtinGaloisNs2078 y → S.ArtinGaloisNs2078 z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : SchemesCurvesNs400) (y : A.M.F), IsDisjointExistsPred2 I g → S.ArtinGaloisNs2078 y → Φ y - a' * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.ArtinGaloisNs2078 y → Φ y ≤ a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254

def DisjointStruct : Prop :=
  ∀ {Γ : Type} (E : towerBound → Γ) (I K K' : Finset CombinatoricsGraphNs16) (g : SchemesCurvesNs400), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) → MatrixLinearNs370.CombinatoricsGraphNs702 g K K' →
      Indep E (MatrixLinearNs370.IsPrimeLePred116 I) →
    Indep (convex_measure_eq_lem_1760 g E) E ∧ Indep (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) E) (MatrixLinearNs370.IsPrimeLePred116 I)

def CoreArithmeticStruct416 : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction SchemesCurvesNs400 X] [IsIsometricSMul SchemesCurvesNs400 X] {Γ : Type} (E : towerBound → Γ)
    (w : X) (g g' : SchemesCurvesNs400), (∀ h : SchemesCurvesNs400, convex_measure_eq_lem_1760 h E = E → h • w = w) → Indep (convex_measure_eq_lem_1760 g E) E →
    Indep (convex_measure_eq_lem_1760 g' E) E → dist w (g • w) = dist w (g' • w)

def IsDisjointExistsPred14 : Prop :=
  ∀ {A : MatrixLinearNs110} (y : A.M.F), A.ConvexMeasureReductionNs2 y → ∀ N : Finset CombinatoricsGraphNs16, ∃ (g : SchemesCurvesNs400)
    (N' : Finset CombinatoricsGraphNs16), Disjoint N N' ∧ dist y (g • y) ^ 2 = 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2 ∧
    ∀ {Γ : Type} (E : towerBound → Γ), DependsOn E (N : Set CombinatoricsGraphNs16) → DependsOn (convex_measure_eq_lem_1760 g E) (N' : Set CombinatoricsGraphNs16)

def IsSqrtCardExistsPred : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) (I : Finset CombinatoricsGraphNs16) (y : A.M.F) (e m : ℝ),
    S.ArtinGaloisNs2078 y → IsCoreArithmeticExistsPred368 S I y e m → 0 ≤ e → m + 2 * S.coreArithmeticDef_304 < S.IsDisjointAbsPrimeEventuallyPred.card →
    ∃ g : SchemesCurvesNs400, IsDisjointExistsPred2 I g ∧ norm_integral_eq_of_measurable_lem (y ⊞₂ g • y).matrix_linear_eq_lem_3254 ≤ Real.sqrt 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + (4 * e +
        S.coreArithmeticDef_2036) ∧
      IsCoreArithmeticExistsPred368 S I (y ⊞₂ g • y) (2 * e + S.coreArithmeticDef_2036) (m + S.coreArithmeticDef_304)

def IsCoreArithmeticLePred166 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) (I : Finset CombinatoricsGraphNs16) (Φ : A.M.F → ℝ) (a a'
      μ : ℝ),
    CoreArithmeticNs910 S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.coreArithmeticDef_304 → ∀ (j : ℕ) (y : A.M.F) (ρ :
        ℕ)
      (D e m : ℝ), A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y ρ → d.D y ≤ D → 2 ^ j * ρ ≤ S.core_arithmetic_le_lem_1038 →
      2 ^ j * (D + 2 * S.schemesCurvesDef_788 * (S.core_arithmetic_le_lem_1038 : ℝ) ^ 2) ≤ S.abelianHeightsDef_622 → IsCoreArithmeticExistsPred368 S I y
          e m → 0 ≤ e →
      m + 2 * j * S.coreArithmeticDef_304 < S.IsDisjointAbsPrimeEventuallyPred.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + 4 * j * (a + 2 * a') * (e +
          S.coreArithmeticDef_2036) + μ

def IsCoreArithmeticLePred430 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) (I : Finset CombinatoricsGraphNs16) (y : A.M.F) (e m e' m'
      : ℝ),
    IsCoreArithmeticExistsPred368 S I y e m → e ≤ e' → m ≤ m' → IsCoreArithmeticExistsPred368 S I y e' m'

def DisjointZmodStruct6 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → convexMeasureDef_228) (I I' : Finset
      CombinatoricsGraphNs16)
    (E₀ : σ → towerBound → ZMod q) (p : ℝ), (∀ α, DependsOn (V α) (I' : Set CombinatoricsGraphNs16)) → Disjoint I I' →
    ConvexMeasureNs634 q V E₀ p →
      ∃ E : σ → towerBound → ZMod q, ConvexMeasureNs634 q V E p ∧ Indep (fun ω α => E α ω) (MatrixLinearNs370.IsPrimeLePred116 I)

def IsCoreArithmeticEqPred916 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (I : Finset CombinatoricsGraphNs16) (F : σ → convexMeasureDef_228) (g : SchemesCurvesNs400) (y : A.M.F) (e p m m' : ℝ), IsMvpolyPolyPropPred200 S F y e p m
        →
    IsCoreArithmeticPropPred20 S I F g p m' → IsCoreArithmeticExistsPred368 S I (g⁻¹ • y) e (m + m')

def IsPrimeZmodEqPred6 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    {τ : Type} [Fintype τ] [DecidableEq τ] (F : σ → convexMeasureDef_228) (Z : τ → convexMeasureDef_228) (w :
        CoreArithmeticNs3958.primeZmodDef_42 A n τ) (y : A.M.F)
      (e p m m' : ℝ) (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    CoreArithmeticNs3958.CombinatoricsGraphNs180 S Z w y e p m → CoreArithmeticNs3958.IsCoreArithmeticMemPred36 S w → S.CoreArithmeticNs3990 m'
        (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    IsMvpolyPolyPropPred200 S F y e p (m + m')

def IsCoreArithmeticEqPred1818 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → convexMeasureDef_228) (y y' : A.M.F) (e e' p m m' : ℝ), IsMvpolyPolyPropPred200 S F y e p m → IsMvpolyPolyPropPred200 S F y' e' p
        m' →
    S.ArtinGaloisNs2078 y → S.ArtinGaloisNs2078 y' → IsMvpolyPolyPropPred200 S F (y ⊞₂ y') (e + e' + S.coreArithmeticDef_2036) p (m + m' +
        S.coreArithmeticDef_304)

def IsCoreArithmeticEqPred1422 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → convexMeasureDef_228) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0), IsMvpolyPolyPropPred200 S F y e p m →
    IsMvpolyPolyPropPred200 S F (ξ • y) (ξ * e) p m

def IsCoreArithmeticLePred108 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → convexMeasureDef_228) (y y' : A.M.F) (e e' p m : ℝ), IsMvpolyPolyPropPred200 S F y e p m → dist y' y ≤ e' →
    IsMvpolyPolyPropPred200 S F y' (e + e') p m

def IsCoreArithmeticLePred270 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → convexMeasureDef_228) (y : A.M.F) (e p m e' p' m' : ℝ), IsMvpolyPolyPropPred200 S F y e p m → e ≤ e' → p' ≤ p → m
        ≤ m' →
    IsMvpolyPolyPropPred200 S F y e' p' m'

def IsCoreArithmeticEqPred810 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → convexMeasureDef_228) (y : A.M.F) (e p m : ℝ) (φ : ℝ → ℝ) (hφ : PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs412 φ), LipschitzWith 1
        φ →
    IsMvpolyPolyPropPred200 S F y e p m → IsMvpolyPolyPropPred200 S F (PlacedTensorLiouville.FilteredRingGrading.comp φ hφ y) e p m

def IsCoreArithmeticEqPred446 : Prop :=
  DisjointStruct ∧ CoreArithmeticStruct416 ∧ IsDisjointExistsPred14 ∧ IsSqrtCardExistsPred ∧ IsCoreArithmeticLePred166 ∧ IsCoreArithmeticLePred430 ∧
    DisjointZmodStruct6 ∧ IsCoreArithmeticEqPred916 ∧ IsPrimeZmodEqPred6 ∧ IsCoreArithmeticEqPred1818 ∧ IsCoreArithmeticEqPred1422 ∧ IsCoreArithmeticLePred108 ∧
    IsCoreArithmeticLePred270 ∧ IsCoreArithmeticEqPred810

end ExplicitBounds.CoreArithmeticNs60
