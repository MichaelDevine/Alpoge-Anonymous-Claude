import Proofs.CoreArithmetic.CoreArithmeticNs2854ConvexMeasureNs4Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 sumDef_428 CoreArithmeticNs82)

structure CoreArithmeticNs106 (A : ConvexMeasureReductionNs) (n : ℕ) where
  c₀ : ℝ
  witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134 A c₀
  W : Finset A.CoreArithmeticInjNs2
  pmin : ℕ
  artinGaloisDef_1300 : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P.1 : ℕ) ∧ Real.log (P.1 : ℕ) ≤ artinGaloisDef_1300
  lam : ℝ≥0
  κ : ℝ
  prop_fld_2326 : 0 ≤ κ
  ζ : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.A₀.res P) n
  ξ : ∀ P : Nat.Primes, MatrixZmodStruct10 (p := P) (A.A₀.res P) n
  cont : ∀ P ∈ W, WittSubspaceNs702 (ζ P.1) (ξ P.1) κ lam
  CombinatoricsGraphNs470 : ℕ
  AbelianHeightsNs490 : ℝ
  η : ℝ
  one_le : 1 ≤ CombinatoricsGraphNs470
  val_fld_6058 : 0 < η

def sum_eq_lem_32 {R 𝒜 σ : Type} [CommRing R] [Fintype 𝒜] (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) : R :=
  ∑ l, w α l * (v l : R)
def CoreArithmeticEvalNs {𝒜 𝒜' : Type} (φ : (𝒜' → ℤ) → 𝒜 → ℤ) : Prop :=
  (∀ v v', φ (v + v') = φ v + φ v') ∧ Function.Surjective φ
def IsCoreArithmeticPropPred62 {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜'] (φ : (𝒜' → ℤ) → 𝒜 → ℤ)
    (w : σ → 𝒜 → R)
    (w' : σ → 𝒜' → R) : Prop := CoreArithmeticEvalNs φ ∧ ∀ α v, sum_eq_lem_32 w' α v = sum_eq_lem_32 w α (φ v)
def coreArithmeticDef_198 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → R)
    (w : σ → 𝒜 → R) :
    σ → 𝒜 → R := fun α l => w α l + ∑ β, if top β = α then c β * w (bot β) l else 0
abbrev ConvexMeasureNs1482 (A : ConvexMeasureReductionNs) (n : ℕ) (P : A.CoreArithmeticInjNs2) (𝒜 : Type) : Type := 𝒜 → towerBound → ZMod ((P.1 : ℕ) ^ n)
def ConvexMeasureNs2250 {A : ConvexMeasureReductionNs} {𝒜 σ : Type} (P : A.CoreArithmeticInjNs2) (w : σ → 𝒜 → A.CoreArithmeticNs16) : Prop :=
  IsFrame (Matrix.of fun α l => P.2 (w α l))

namespace CoreArithmeticNs106
variable {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n)
def card : ℝ := S.W.card / A.dim
def AbelianHeightsNs112 (y : A.M.F) : Prop := A.ConvexMeasureNs4 S.CombinatoricsGraphNs470 S.AbelianHeightsNs490 y
def coreArithmeticDef_2634 : ℝ := 2 * S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2
def coreArithmeticDef_1400 : ℝ := 12 * (S.AbelianHeightsNs490 + S.coreArithmeticDef_2634) / S.η
def mvpoly_poly_eq_lem_4 : ℝ := √(8 * S.CombinatoricsGraphNs470 * S.η)
def coreArithmeticDef_620 (p : ℝ) : ℝ := 4 * (S.lam * n) * √(Real.binEntropy p + p * (n * S.artinGaloisDef_1300))
def ConvexMeasureNs2124 (m : ℝ) (q : A.CoreArithmeticInjNs2 → Prop) : Prop :=
  ∃ B : Finset A.CoreArithmeticInjNs2, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → q P

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def IsConvexMeasureExistsPred2 (w : σ → 𝒜 → A.CoreArithmeticNs16) (a : σ × Fin n → ℝ≥0) (P : A.CoreArithmeticInjNs2) (E : ConvexMeasureNs1482 A n P 𝒜) : (A.tensor_liouville_le_lem_2 P).M.F :=
  S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
def ConvexMeasureNs1988 (Z : 𝒜 → convexMeasureDef_52) (p : ℝ) : Prop := ∀ P ∈ S.W, ∃ E : ConvexMeasureNs1482 A n P 𝒜, IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) Z E p
def AbelianHeightsLogDerivNs (P : A.CoreArithmeticInjNs2) (Z : 𝒜 → convexMeasureDef_52) (w : σ → 𝒜 → A.CoreArithmeticNs16) (a : σ × Fin n → ℝ≥0) (y : A.M.F)
    (e p : ℝ) : Prop :=
  ConvexMeasureNs2250 P w ∧ ∀ E : ConvexMeasureNs1482 A n P 𝒜, IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) Z E p →
      dist (A.primeDef_126 P y) (S.IsConvexMeasureExistsPred2 w a P E) ≤ e
def MatrixLinearCommNs (Z : 𝒜 → convexMeasureDef_52) (w : σ → 𝒜 → A.CoreArithmeticNs16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.ConvexMeasureNs2124 m fun P => S.AbelianHeightsLogDerivNs P Z w a y e p
def IsCoreArithmeticExistsPred16 (I : Finset CombinatoricsGraphNs16) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.ConvexMeasureNs2124 m fun P => ∃ (Γ : Type) (E : towerBound → Γ) (x : (A.tensor_liouville_le_lem_2 P).M.F), Indep E (MatrixLinearNs370.IsPrimeLePred116 I) ∧
    (∀ h : SchemesCurvesNs400, convex_measure_eq_lem_1760 h E = E → h • x = x) ∧ (∀ g : SchemesCurvesNs400, Indep (convex_measure_eq_lem_1760 g E) E → dist x (g • x) ≤ δ) ∧
        dist (A.primeDef_126 P y) x ≤ e
def IsMvpolyPolyPropPred200 (F : 𝒜 → convexMeasureDef_52) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.ConvexMeasureNs2124 m fun P => ∀ E : ConvexMeasureNs1482 A n P 𝒜, IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) F E p →
    ∃ x : (A.tensor_liouville_le_lem_2 P).M.F, (∀ h : SchemesCurvesNs400, (∀ α, convex_measure_eq_lem_1760 h (E α) = E α) → h • x = x) ∧ dist (A.primeDef_126 P y) x ≤ e
def WittSubspaceNs64 (I : Finset CombinatoricsGraphNs16) (F : 𝒜 → convexMeasureDef_52) (g : SchemesCurvesNs400) (p m : ℝ) : Prop :=
  S.ConvexMeasureNs2124 m fun P => ∃ E : ConvexMeasureNs1482 A n P 𝒜, IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) F E p ∧
      Indep (fun ω α => convex_measure_eq_lem_1760 g (E α) ω) (MatrixLinearNs370.IsPrimeLePred116 I)
structure WittSubspaceWeightsNs (I : Finset CombinatoricsGraphNs16) (Φ : A.M.F → ℝ) {j : ℕ} (h : Fin j → SchemesCurvesNs400) (a₀ a₁ a' μ : ℝ) :
    Prop where
  box : ∀ y z : A.M.F, S.AbelianHeightsNs112 y → S.AbelianHeightsNs112 z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : SchemesCurvesNs400) (y : A.M.F), E.CoreArithmeticNs48.IsDisjointExistsPred12 I g → S.AbelianHeightsNs112 y → Φ y - a' * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ Φ (g • y)
  le : ∀ (y : A.M.F) (ε : ℝ), S.AbelianHeightsNs112 y → 0 ≤ ε → (∀ l, dist y (h l • y) ≤ ε) → Φ y ≤
      a₀ * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + a₁ * ε
end CoreArithmeticNs106

variable {A : ConvexMeasureReductionNs} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
def polynomialRingsDef_1168 (S : CoreArithmeticNs106 A n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * matrixMatrixDef_4 σ n S.κ x y * b y
def tac_step_4 (S : CoreArithmeticNs106 A n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(polynomialRingsDef_1168 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
