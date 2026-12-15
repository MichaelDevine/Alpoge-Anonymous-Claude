import Proofs.CoreArithmetic.CoreArithmeticNs48DisjointExistsPred12Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs48
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42

def DisjointStruct8 : Prop :=
  ∀ {Γ : Type} (E : towerBound → Γ) (I K K' : Finset CombinatoricsGraphNs16) (g : SchemesCurvesNs400), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) → MatrixLinearNs370.CombinatoricsGraphNs702 g K K' →
        Indep E (MatrixLinearNs370.IsPrimeLePred116 I) →
    Indep (convex_measure_eq_lem_1760 g E) E ∧ Indep (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) E) (MatrixLinearNs370.IsPrimeLePred116 I)

def CoreArithmeticStruct270 : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction SchemesCurvesNs400 X] [IsIsometricSMul SchemesCurvesNs400 X] {Γ : Type} (E : towerBound → Γ)
      (w : X) (g g' : SchemesCurvesNs400),
    (∀ h : SchemesCurvesNs400, convex_measure_eq_lem_1760 h E = E → h • w = w) → Indep (convex_measure_eq_lem_1760 g E) E → Indep (convex_measure_eq_lem_1760 g' E) E → dist w (g • w) =
        dist w (g' • w)

def IsDisjointExistsPred10 : Prop :=
  ∀ {A : MatrixLinearNs110} (y : A.M.F), A.ConvexMeasureReductionNs2 y → ∀ N : Finset CombinatoricsGraphNs16, ∃ (g : SchemesCurvesNs400) (N' : Finset CombinatoricsGraphNs16),
      Disjoint N N' ∧
    dist y (g • y) ^ 2 = 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2 ∧
    ∀ {Γ : Type} (E : towerBound → Γ), DependsOn E (N : Set CombinatoricsGraphNs16) → DependsOn (convex_measure_eq_lem_1760 g E) (N' : Set CombinatoricsGraphNs16)

def IsCardExistsPred28 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (I : Finset CombinatoricsGraphNs16) (y : A.M.F) (e m : ℝ),
    S.AbelianHeightsNs112 y → IsCoreArithmeticExistsPred16 S I y e m → 0 ≤ e → m + 2 * S.coreArithmeticDef_1400 < S.W.card →
    ∃ g : SchemesCurvesNs400, IsDisjointExistsPred12 I g ∧ norm_integral_eq_of_measurable_lem (y ⊞₂ g • y).matrix_linear_eq_lem_3254 ≤ Real.sqrt 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + (4 * e + S.mvpoly_poly_eq_lem_4) ∧
      IsCoreArithmeticExistsPred16 S I (y ⊞₂ g • y) (2 * e + S.mvpoly_poly_eq_lem_4) (m + S.coreArithmeticDef_1400)

def CoreArithmeticNs3658 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (I : Finset CombinatoricsGraphNs16) (Φ : A.M.F → ℝ) (a a' μ : ℝ),
    WittSubspaceWeightsNs S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.coreArithmeticDef_1400 →
    ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D e m : ℝ), A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y ρ → d.D y ≤ D →
        2 ^ j * ρ ≤ S.CombinatoricsGraphNs470 →
      2 ^ j * (D + 2 * S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2) ≤ S.AbelianHeightsNs490 → IsCoreArithmeticExistsPred16 S I y e m → 0 ≤ e →
          m + 2 * j * S.coreArithmeticDef_1400 < S.W.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + 4 * j * (a + 2 * a') * (e + S.mvpoly_poly_eq_lem_4) + μ

def IsCoreArithmeticLePred32 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (I : Finset CombinatoricsGraphNs16) (y : A.M.F) (e m e' m' : ℝ),
    IsCoreArithmeticExistsPred16 S I y e m → e ≤ e' → m ≤ m' → IsCoreArithmeticExistsPred16 S I y e' m'

def DisjointZmodStruct4 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → convexMeasureDef_52) (I I' : Finset CombinatoricsGraphNs16)
      (E₀ : σ → towerBound → ZMod q)
    (p : ℝ), (∀ α, DependsOn (V α) (I' : Set CombinatoricsGraphNs16)) → Disjoint I I' → IsZmodZmodExistsPred4 q V E₀ p →
    ∃ E : σ → towerBound → ZMod q, IsZmodZmodExistsPred4 q V E p ∧ Indep (fun ω α => E α ω) (MatrixLinearNs370.IsPrimeLePred116 I)

def IsCoreArithmeticEqPred1156 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (I : Finset CombinatoricsGraphNs16) (F : σ → convexMeasureDef_52)
    (g : SchemesCurvesNs400) (y : A.M.F) (e p m m' : ℝ), IsMvpolyPolyPropPred200 S F y e p m → WittSubspaceNs64 S I F g p m' →
        IsCoreArithmeticExistsPred16 S I (g⁻¹ • y) e (m + m')

def IsPrimeSurjZmodEqPred : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ]
    (F : σ → convexMeasureDef_52) (Z : τ → convexMeasureDef_52) (w : IsMvpolyPolyExistsPred66 A n τ) (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    IsCoreArithmeticLePred354 S Z w y e p m → IsConvexMeasureLePred124 S w →
    S.ConvexMeasureNs2124 m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    IsMvpolyPolyPropPred200 S F y e p (m + m')

def IsCoreArithmeticEqPred2904 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → convexMeasureDef_52) (y y' : A.M.F)
    (e e' p m m' : ℝ), IsMvpolyPolyPropPred200 S F y e p m → IsMvpolyPolyPropPred200 S F y' e' p m' → S.AbelianHeightsNs112 y → S.AbelianHeightsNs112 y' →
    IsMvpolyPolyPropPred200 S F (y ⊞₂ y') (e + e' + S.mvpoly_poly_eq_lem_4) p (m + m' + S.coreArithmeticDef_1400)

def IsCoreArithmeticEqPred1422 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → convexMeasureDef_52) (y : A.M.F)
    (e p m : ℝ) (ξ : ℝ≥0), IsMvpolyPolyPropPred200 S F y e p m → IsMvpolyPolyPropPred200 S F (ξ • y) (ξ * e) p m

def IsCoreArithmeticLePred108 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → convexMeasureDef_52) (y y' : A.M.F)
    (e e' p m : ℝ), IsMvpolyPolyPropPred200 S F y e p m → dist y' y ≤ e' → IsMvpolyPolyPropPred200 S F y' (e + e') p m

def IsCoreArithmeticLePred270 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → convexMeasureDef_52) (y : A.M.F)
    (e p m e' p' m' : ℝ), IsMvpolyPolyPropPred200 S F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → IsMvpolyPolyPropPred200 S F y e' p' m'

def IsCoreArithmeticEqPred810 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → convexMeasureDef_52) (y : A.M.F)
    (e p m : ℝ) (φ : ℝ → ℝ) (hφ : PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs412 φ), LipschitzWith 1 φ →
    IsMvpolyPolyPropPred200 S F y e p m → IsMvpolyPolyPropPred200 S F (PlacedTensorLiouville.FilteredRingGrading.comp φ hφ y) e p m

def IsCoreArithmeticEqPred2432 : Prop :=
  DisjointStruct8 ∧ CoreArithmeticStruct270 ∧ IsDisjointExistsPred10 ∧ IsCardExistsPred28 ∧ CoreArithmeticNs3658 ∧ IsCoreArithmeticLePred32 ∧
  DisjointZmodStruct4 ∧ IsCoreArithmeticEqPred1156 ∧ IsPrimeSurjZmodEqPred ∧ IsCoreArithmeticEqPred2904 ∧ IsCoreArithmeticEqPred1422 ∧ IsCoreArithmeticLePred108 ∧ IsCoreArithmeticLePred270 ∧
      IsCoreArithmeticEqPred810

end Arithmetic2.E.CoreArithmeticNs48
