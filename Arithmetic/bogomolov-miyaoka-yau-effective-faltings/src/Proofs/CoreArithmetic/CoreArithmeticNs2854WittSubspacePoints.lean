import Proofs.CoreArithmetic.CoreArithmeticNs2854GeneratorsCoreArithmeticGenerato

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open PlacedTensorLiouville.MatrixLinearNs370 (mvpoly_poly_eq_lem_28 IsPrimeLePred116)
open Arithmetic2.E (convexMeasureDef_52 IsZmodZmodExistsPred4)

def WittSubspacePointsNs4 (I₀ : Finset CombinatoricsGraphNs16) (g : SchemesCurvesNs400) : Prop := convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀

namespace CoreArithmeticNs106
variable {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
def IsCoreArithmeticExistsPred332 (I₀ I : Finset CombinatoricsGraphNs16) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.ConvexMeasureNs2124 m fun P => ∃ (Γ : Type) (E : towerBound → Γ) (x : (A.tensor_liouville_le_lem_2 P).M.F), Indep E (IsPrimeLePred116 I) ∧
    (∀ h : SchemesCurvesNs400, WittSubspacePointsNs4 I₀ h → convex_measure_eq_lem_1760 h E = E → h • x = x) ∧
    (∀ g : SchemesCurvesNs400, WittSubspacePointsNs4 I₀ g → Indep (convex_measure_eq_lem_1760 g E) (mvpoly_poly_eq_lem_28 E (IsPrimeLePred116 I₀)) → dist x (g • x) ≤ δ) ∧ dist (A.primeDef_126 P y) x ≤ e
def IsAbsExistsPred344 (I₀ I : Finset CombinatoricsGraphNs16) (F : 𝒜 → convexMeasureDef_52) (g : SchemesCurvesNs400) (p m : ℝ) : Prop :=
  S.ConvexMeasureNs2124 m fun P => ∃ E : ConvexMeasureNs1482 A n P 𝒜, IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) F E p ∧ ∃ (Γ : Type) (V : towerBound → Γ), Indep V (IsPrimeLePred116 I) ∧
    ∀ h : SchemesCurvesNs400, WittSubspacePointsNs4 I₀ h → convex_measure_eq_lem_1760 h V = V → ∀ α, convex_measure_eq_lem_1760 h (convex_measure_eq_lem_1760 g (E α)) = convex_measure_eq_lem_1760 g (E α)
end CoreArithmeticNs106

def IsAbsPropPred24 {R 𝒮 𝒜 σ : Type} [Zero R] (w : σ → 𝒮 ⊕ 𝒜 → R) : σ ⊕ σ → 𝒮 ⊕ 𝒜 ⊕ 𝒜 → R
  | .inl α => Sum.elim (w α ∘ .inl) (Sum.elim (w α ∘ .inr) 0)
  | .inr α => Sum.elim (w α ∘ .inl) (Sum.elim 0 (w α ∘ .inr))

def DisjointStruct10 : Prop := ∀ {Γ : Type} (E : towerBound → Γ) (I K K' : Finset CombinatoricsGraphNs16) (g : SchemesCurvesNs400), Disjoint I (K ∪ K') → Disjoint K' K →
  DependsOn E ((I ∪ K : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) → MatrixLinearNs370.CombinatoricsGraphNs702 g K K' → Indep E (IsPrimeLePred116 I) →
  WittSubspacePointsNs4 I g ∧ Indep (convex_measure_eq_lem_1760 g E) (IsPrimeLePred116 (I ∪ K))
def DisjointZmodStruct6 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → convexMeasureDef_52) (I I' : Finset CombinatoricsGraphNs16)
  (E₀ : σ → towerBound → ZMod q) (p : ℝ), (∀ α, DependsOn (V α) (I' : Set CombinatoricsGraphNs16)) → Disjoint I I' → IsZmodZmodExistsPred4 q V E₀ p →
  ∃ (E : σ → towerBound → ZMod q) (J : Finset CombinatoricsGraphNs16), IsZmodZmodExistsPred4 q V E p ∧ Disjoint I J ∧ ∀ α, DependsOn (E α) (J : Set CombinatoricsGraphNs16)
def IsCoreArithmeticEqPred206 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (F : 𝒜 → convexMeasureDef_52)
  (I₀ I : Finset CombinatoricsGraphNs16) (g : SchemesCurvesNs400) (y : A.M.F) (e p m m' : ℝ), S.IsMvpolyPolyPropPred200 F y e p m → S.IsAbsExistsPred344 I₀ I F g p m' →
  S.IsCoreArithmeticExistsPred332 I₀ I (g • y) (2 * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + e)) e (m + m')
def CoreArithmeticStruct86 : Prop := ∀ {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Γ : Type} (E : towerBound → Γ) (I₀ : Finset CombinatoricsGraphNs16) (x : W.M.F)
  (δ : ℝ), Indep E (IsPrimeLePred116 I₀) → (∀ h : SchemesCurvesNs400, WittSubspacePointsNs4 I₀ h → convex_measure_eq_lem_1760 h E = E → h • x = x) →
  (∀ g : SchemesCurvesNs400, WittSubspacePointsNs4 I₀ g → Indep (convex_measure_eq_lem_1760 g E) (mvpoly_poly_eq_lem_28 E (IsPrimeLePred116 I₀)) → dist x (g • x) ≤ δ) →
  (∀ h : SchemesCurvesNs400, WittSubspacePointsNs4 I₀ h → dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : SchemesCurvesNs400, WittSubspacePointsNs4 I₀ g → WittSubspacePointsNs4 I₀ g' →
    Indep (convex_measure_eq_lem_1760 g E) (mvpoly_poly_eq_lem_28 E (IsPrimeLePred116 I₀)) → Indep (convex_measure_eq_lem_1760 g' (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) E)) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) E) (IsPrimeLePred116 I₀)) →
    dist (x ⊞₂ g • x) (g' • (x ⊞₂ g • x)) ≤ √2 * δ
def IsCardExistsPred122 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) (I₀ I : Finset CombinatoricsGraphNs16) (y : A.M.F) (δ e m : ℝ), I₀ ⊆ I →
  S.AbelianHeightsNs112 y → S.IsCoreArithmeticExistsPred332 I₀ I y δ e m →
  (∃ g : SchemesCurvesNs400, E.CoreArithmeticNs48.IsDisjointExistsPred12 I g ∧ S.IsCoreArithmeticExistsPred332 I₀ I (y ⊞₂ g • y) (√2 * δ) (2 * e + S.mvpoly_poly_eq_lem_4) (m + S.coreArithmeticDef_1400)) ∧
  (m + S.coreArithmeticDef_1400 < S.card → ∀ h : SchemesCurvesNs400, WittSubspacePointsNs4 I₀ h → dist y (h • y) ≤ 2 * δ + 2 * e + S.mvpoly_poly_eq_lem_4)
def CoreArithmeticNs3908 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) (I₀ I : Finset CombinatoricsGraphNs16) (Φ : A.M.F → ℝ) {j₀ : ℕ}
  (h : Fin j₀ → SchemesCurvesNs400) (a₀ a₁ a' μ : ℝ), I₀ ⊆ I → (∀ l, WittSubspacePointsNs4 I₀ (h l)) → S.WittSubspaceWeightsNs I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' →
  0 ≤ μ → ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.ConvexMeasureNs4 ρ D y → 2 ^ j * ρ ≤ S.CombinatoricsGraphNs470 → 2 ^ j * (D + S.coreArithmeticDef_2634) ≤ S.AbelianHeightsNs490 →
  S.IsCoreArithmeticExistsPred332 I₀ I y δ e m → 0 ≤ δ → 0 ≤ e → m + (j + 1) * S.coreArithmeticDef_1400 < S.card →
  Φ y ≤ (a₀ + j * a') * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.mvpoly_poly_eq_lem_4)) + μ

def IsCoreArithmeticEqPred3030 : Prop := IsCoreArithmeticEqPred2042 → IsCoreArithmeticEqPred206
def IsCoreArithmeticEqPred1256 : Prop := DisjointStruct10 → CoreArithmeticStruct86
def IsCoreArithmeticEqPred1664 : Prop := IsCoreArithmeticEqPred2042 → HeightTransfer → DisjointStruct10 → CoreArithmeticStruct86 → IsCardExistsPred122
def IsCoreArithmeticEqPred1638 : Prop := HeightTransfer → IsCardExistsPred122 → CoreArithmeticNs3908

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
