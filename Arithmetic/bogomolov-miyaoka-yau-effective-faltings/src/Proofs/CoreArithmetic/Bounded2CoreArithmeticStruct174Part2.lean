import Proofs.CoreArithmetic.Bounded2LawsCoreArithmeticNs104Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 sumDef_428 CoreArithmeticNs82)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

structure CoreArithmeticStruct174 {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n) : Prop where
  low : ∀ c y, K.ConvexMeasureNs408 c y → c ≤ K.Q ^ 200 → K.S.AbelianHeightsNs112 y
  mid : ∀ c y, K.ConvexMeasureNs408 c y → c ≤ K.Q ^ 10 → K.CoreArithmeticNs2922 y
  prop_fld_2192 : ∀ y, K.CoreArithmeticNs2922 y → K.S.AbelianHeightsNs112 y
  mono : ∀ c c' y, K.ConvexMeasureNs408 c y → c ≤ c' → K.ConvexMeasureNs408 c' y
  mv : ∀ (g : SchemesCurvesNs400) y, A.ConvexMeasureReductionNs2 y → A.D (g • y) = A.D y ∧ norm_integral_eq_of_measurable_lem (g • y).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ∧ (∀ c, K.ConvexMeasureNs408 c y → K.ConvexMeasureNs408 c (g • y)) ∧
    (K.TensorLiouvilleNs118 y → K.TensorLiouvilleNs118 (g • y)) ∧ (K.CoreArithmeticNs2922 y → K.CoreArithmeticNs2922 (g • y))
  box : ∀ c c' y y', K.ConvexMeasureNs408 c y → K.ConvexMeasureNs408 c' y' → c + c' ≤ K.Q ^ 60 → K.ConvexMeasureNs408 (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.ConvexMeasureNs408 c y → K.ConvexMeasureNs408 (N * c) ((N : ℝ≥0) • y)
  card_eq_lem_318 : ∀ y, K.TensorLiouvilleNs118 y → K.ConvexMeasureNs408 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.ConvexMeasureNs408 c y → A.ConvexMeasureNs104 (y.step l) ∧ -A.deg_ne_lem (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.ConvexMeasureNs104 T → -A.deg_ne_lem T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.ConvexMeasureNs408 1 x →
    K.CoreArithmeticNs2922 ((N : ℝ≥0) • FilteredRingGrading.propIndicator T) ∧ K.CoreArithmeticNs2922 (x ⊞₂ (N : ℝ≥0) • FilteredRingGrading.propIndicator T)
  zero : K.ConvexMeasureNs408 0 0
def CoreArithmeticNs1654 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n), K.CoreArithmeticNs1444 → CoreArithmeticStruct174 K

structure CoreArithmeticStruct292 {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → convexMeasureDef_52) (w : σ → 𝒜 → A.CoreArithmeticNs16) : Prop where
  mono : ∀ a y e e' i i' c c', K.CoreArithmeticNs3162 Z w a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.CoreArithmeticNs3162 Z w a y e' i' c'
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → convexMeasureDef_52) φ (w' : σ → 𝒜' → A.CoreArithmeticNs16) (g : SchemesCurvesNs400) a y e (i i' : ℕ) c,
    (∀ α, Loc (Z α)) → MatrixLinearNs2764 (convexMeasureDef_90 g Z) (matrix_linear_exists_lem_20 φ Z') (i' * K.π) → IsCoreArithmeticPropPred62 φ w w' → K.CoreArithmeticNs3162 Z w a y e (i + i') c →
    K.CoreArithmeticNs3162 Z' w' a (g • y) e i c
  back : ∀ φ ψ (w' : σ → 𝒜 → A.CoreArithmeticNs16) (g : SchemesCurvesNs400) a y e i c, (∀ α, Loc (Z α)) → MatrixLinearNs2764 (convexMeasureDef_90 g Z) (matrix_linear_exists_lem_20 φ Z) K.π →
    (∀ v, ψ (φ v) = v) → IsCoreArithmeticPropPred62 ψ w w' → K.CoreArithmeticNs3162 Z w a y e (i + 1) c → K.CoreArithmeticNs3162 Z w' a (g⁻¹ • y) e i c
  box : ∀ a b y y' e e' i c c', K.CoreArithmeticNs3162 Z w a y e i c → K.CoreArithmeticNs3162 Z w b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.CoreArithmeticNs3162 Z w (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ a y e i c (N : ℕ), K.CoreArithmeticNs3162 Z w a y e i c → K.CoreArithmeticNs3162 Z w ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  card_eq_lem_318 : ∀ a y e i, K.TensorLiouvilleNs118 y → K.CoreArithmeticNs3162 Z w a y e i 1 → K.CoreArithmeticNs3162 Z w ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ i, (∀ P, ConvexMeasureNs2250 P w) → K.CoreArithmeticNs3162 Z w 0 0 0 i 0
  wittSubspaceDef_454 : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.CoreArithmeticNs16) (a : σ × Fin n → ℝ≥0) y e i m, CoreArithmeticNs82 top bot →
    (∀ β, c β = 0 ∨ ∀ l, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (top β, j)) l ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (bot β, j)) l) →
    (K.CoreArithmeticNs3162 Z (coreArithmeticDef_198 top bot c w) a y e i m ↔ K.CoreArithmeticNs3162 Z w a y e i m)
  core_arithmetic_prop_lem_586 : ∀ a y e i c, K.CoreArithmeticNs3162 Z w a y e i c → K.S.IsMvpolyPolyPropPred200 Z y e (i * K.π) (c * K.μ)
def WittSubspaceNs928 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n), K.CoreArithmeticNs1444 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → convexMeasureDef_52) (w : σ → 𝒜 → A.CoreArithmeticNs16), CoreArithmeticStruct292 K Z w
structure InjStruct58 {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n) (σ : Type) [Fintype σ] [DecidableEq σ] [WittSubspaceNs18 σ] : Prop where
  frame : ∀ P, ConvexMeasureNs2250 P (K.polynomial_rings_eq_lem_4394 σ)
  comp : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [WittSubspaceNs18 τ] (f : τ → σ), Function.Injective f →
    (∀ β, WittSubspaceNs18.int (f β) = WittSubspaceNs18.int β) → IsCoreArithmeticPropPred62 (fun v => v ∘ Prod.map f id) (K.polynomial_rings_eq_lem_4394 τ) (K.polynomial_rings_eq_lem_4394 σ ∘ f)
  add : ∀ (α γ : σ) (u : ℤ), α ≠ γ → WittSubspaceNs18.int γ = true →
    IsCoreArithmeticPropPred62 (coreArithmeticDef_2408 (coreArithmeticDef_478 α γ u)) (K.polynomial_rings_eq_lem_4394 σ) (coreArithmeticDef_198 (fun _ : Unit => α) (fun _ => γ) (fun _ => (u : A.CoreArithmeticNs16)) (K.polynomial_rings_eq_lem_4394 σ))
  wittSubspaceDef_454 : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), CoreArithmeticNs82 top bot →
    (∀ v, coreArithmeticDef_2272 top bot (-c) (coreArithmeticDef_2272 top bot c v) = v) ∧ CoreArithmeticEvalNs (coreArithmeticDef_2272 top bot c) ∧
    ((∀ β, WittSubspaceNs18.int (top β) = false ∧ WittSubspaceNs18.int (bot β) = true) → ∀ e : B → A.CoreArithmeticNs16,
      IsCoreArithmeticPropPred62 (coreArithmeticDef_2272 top bot c) (coreArithmeticDef_198 top bot e (K.polynomial_rings_eq_lem_4394 σ)) (coreArithmeticDef_198 top bot (fun β => e β + K.val (c β)) (K.polynomial_rings_eq_lem_4394 σ)))
def CombinatoricsGraphNs776 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n), (∀ (σ : Type) [Fintype σ] [DecidableEq σ] [WittSubspaceNs18 σ], InjStruct58 K σ) ∧
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z z' : ι → K.C → ℤ), coreArithmeticDef_1100 K dep 0 = K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep) ∧
    coreArithmeticDef_356 K dep 0 = id ∧ (∀ v, coreArithmeticDef_356 K dep (-z) (coreArithmeticDef_356 K dep z v) = v) ∧ IsCoreArithmeticPropPred62 (coreArithmeticDef_356 K dep z) (coreArithmeticDef_1100 K dep z') (coreArithmeticDef_1100 K dep (z' + z)) ∧
    (∀ P, ConvexMeasureNs2250 P (coreArithmeticDef_1100 K dep z)) ∧ coreArithmeticDef_1100 K dep z =
      coreArithmeticDef_198 (fun β : WittSubspaceNs122 dep => ((β, false) : MatrixLinearNs1586 dep)) (fun β => (β, true)) (fun β => K.val (z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β))) (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep))
def CoreArithmeticNs2440 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n), K.CoreArithmeticNs1444 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [WittSubspaceNs18 σ] {τ : Type} [Fintype τ] [DecidableEq τ] [WittSubspaceNs18 τ] (f : τ → σ)
  (Z : σ × K.C → convexMeasureDef_52) (a : σ × Fin n → ℝ≥0) (b : τ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), (∀ α, Loc (Z α)) →
  Function.Injective f → (∀ β, WittSubspaceNs18.int (f β) = WittSubspaceNs18.int β) → (∀ β j, a (f β, j) = b (β, j)) →
  (∀ x, x.1 ∉ Set.range f → a x = 0) → K.CoreArithmeticNs3162 (Z ∘ Prod.map f id) (K.polynomial_rings_eq_lem_4394 τ) b y e i c → K.CoreArithmeticNs3162 Z (K.polynomial_rings_eq_lem_4394 σ) a y e i c
def IsCoreArithmeticIffPred46 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n), K.CoreArithmeticNs1444 → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : MatrixLinearNs1586 dep × K.C → convexMeasureDef_52)
  (z z' : ι → K.C → ℤ) (s t : WittSubspaceNs122 dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ),
  (∀ β, s β ≤ t β ∨ z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = z' (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) →
  K.CoreArithmeticNs3162 F (coreArithmeticDef_1100 K dep z) (ξ • G.wt dep s t) y e i m → K.CoreArithmeticNs3162 F (coreArithmeticDef_1100 K dep z') (ξ • G.wt dep s t) y e i m
def CoreArithmeticNs1594 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n), K.CoreArithmeticNs1444 → (∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → convexMeasureDef_52) (z : 𝒜 → ℝ) (i : ℕ), ConvexMeasureNs2086 Z z 0 →
    (∀ α, K.val_fld_6270 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i → K.S.ConvexMeasureNs1988 Z (i * K.π) ∧ K.S.ConvexMeasureNs1988 Z (K.π / 4)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ × K.C → convexMeasureDef_52) (z : σ → ℝ), ConvexMeasureNs2086 Z (K.IsMatrixLinearLePred z) 0 → Fintype.card σ ≤ K.Q ^ 15 →
    ((∀ α, K.val_fld_6270 ≤ z α) → ∀ i : ℕ, 1 ≤ i → K.S.ConvexMeasureNs1988 Z (i * K.π)) ∧
    (∀ (α γ : σ) (u : ℤ), α ≠ γ → K.val_fld_6270 ≤ z γ → |(u : ℝ)| * Real.exp (z γ + K.val_fld_6270) ≤ Real.exp (z α) →
      ∃ g : SchemesCurvesNs400, MatrixLinearNs2764 (convexMeasureDef_90 g Z) (matrix_linear_exists_lem_20 (coreArithmeticDef_2408 (coreArithmeticDef_478 α γ u)) Z) (K.π / (K.Q : ℝ) ^ 20)) ∧
    ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), CoreArithmeticNs82 top bot → (∀ β, K.val_fld_6270 ≤ z (bot β)) →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + K.val_fld_6270) ≤ Real.exp (z (top β) - K.IsTensorLiouvilleLtPred I)) →
      ∃ g : SchemesCurvesNs400, MatrixLinearNs2764 (convexMeasureDef_90 g Z) (matrix_linear_exists_lem_20 (coreArithmeticDef_2272 top bot c) Z) (K.π / 4)
def IsAbsEqZeroPred4 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n), K.CoreArithmeticNs1444 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → convexMeasureDef_52)
  (w : σ → 𝒜 → A.CoreArithmeticNs16) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ) (i i' c c' : ℕ), K.S.ConvexMeasureNs1988 Z ((10 : ℕ) * K.π) →
  K.CoreArithmeticNs3162 Z w a y e i c → K.CoreArithmeticNs3162 Z w b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 → |dist y y' - tac_step_4 K.S a b| ≤ e + e' + 1 ∧
  |tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 - polynomialRingsDef_1168 K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * tac_step_4 K.S b 0 + e' * (tac_step_4 K.S a 0 + 2 * e) + 1 ∧
  |norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 - tac_step_4 K.S a 0| ≤ e ∧ |y.integrable_integral_eq_of_tendsto_lem| ≤ e ∧ tac_step_4 K.S a a = 0
def IsPrimeLePred4 : Prop := ∀ {X : Type} [MetricSpace X] [MulAction SchemesCurvesNs400 X] [IsIsometricSMul SchemesCurvesNs400 X] {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_52)
  (pt : X), (∀ α, Loc (Z α)) → CombinatoricsGraphNs820 Z pt id 0 0 ∧ (∀ φ p δ p' δ', CombinatoricsGraphNs820 Z pt φ p δ → p ≤ p' → δ ≤ δ' → CombinatoricsGraphNs820 Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', CombinatoricsGraphNs820 Z pt φ p δ → CombinatoricsGraphNs820 Z pt φ' p' δ' → CombinatoricsGraphNs820 Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (mvpoly_poly_eq_zero_lem_82 : X), CombinatoricsGraphNs820 Z pt φ p δ → CombinatoricsGraphNs820 Z mvpoly_poly_eq_zero_lem_82 φ p (δ + 2 * dist pt mvpoly_poly_eq_zero_lem_82)
def IsCardSumExistsPred18 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [WittSubspaceNs18 σ] (Z : σ × K.C → convexMeasureDef_52) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  ConvexMeasureNs2086 Z (K.IsMatrixLinearLePred z) 0 → (∀ α, K.PolynomialRingsNs10 (WittSubspaceNs18.int α) (z α)) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.TensorLiouvilleNs118 y ∧ K.CoreArithmeticNs3162 Z (K.polynomial_rings_eq_lem_4394 σ) a y (K.coreArithmeticDef_1504 60) 100 1 ∧ A.D y ≤ K.affineHeight z a + K.coreArithmeticDef_1504 60 * K.lam * K.J
def CoreArithmeticNs420 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n), K.CoreArithmeticNs1444 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → convexMeasureDef_52)
  (w w' : σ → 𝒜 → A.CoreArithmeticNs16) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (N : Fin K.k → ℤ) (g : Fin K.k → SchemesCurvesNs400)
  (φ : Fin K.k → (𝒜 → ℤ) → 𝒜 → ℤ), (∀ l, Loc (Z l)) → α ≠ γ → IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)) →
  Function.Injective N → (∀ v, |N v| ≤ K.k) → K.TensorLiouvilleNs118 y → K.CoreArithmeticNs3162 Z w a y (K.coreArithmeticDef_1504 60) 100 1 → (∀ P, ConvexMeasureNs2250 P w') →
  (∀ v, MatrixLinearNs2764 (convexMeasureDef_90 (g v) Z) (matrix_linear_exists_lem_20 (φ v) Z) K.π ∧
    IsCoreArithmeticPropPred62 (φ v) w (coreArithmeticDef_198 (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.CoreArithmeticNs16)) w')) →
  ∃ C : A.CoreArithmeticNs2430 K.k K.ρ₀ K.k N fun v => g v • y, ∑ v, A.D (g v • y) = K.k * A.D y ∧ ∀ s : A.CoreArithmeticNs16, logHeightFinrankDef_2 s ≤ 3 * K.J →
    (∀ v, s ≠ N v) → K.CoreArithmeticNs3162 Z (coreArithmeticDef_198 (fun _ : Unit => α) (fun _ => γ) (fun _ => s) w') ((K.k : ℝ≥0) • a) (C.convex_measure_eq_lem_120 s)
      (K.k * (2 * K.coreArithmeticDef_1504 60)) 99 2
def CoreArithmeticNs2080 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n), K.CoreArithmeticNs1444 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [WittSubspaceNs18 σ] (Z : σ × K.C → convexMeasureDef_52) (z : σ → ℝ) (α γ : σ)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F), ConvexMeasureNs2086 Z (K.IsMatrixLinearLePred z) 0 → (∀ δ, K.val_fld_6270 ≤ z δ) → Fintype.card σ ≤ K.Q ^ 15 → α ≠ γ →
  WittSubspaceNs18.int γ = true → z γ + 2 * K.val_fld_6270 ≤ z α → K.TensorLiouvilleNs118 y → K.CoreArithmeticNs3162 Z (K.polynomial_rings_eq_lem_4394 σ) a y (K.coreArithmeticDef_1504 60) 100 1 →
  IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)) → K.S.ConvexMeasureNs2124 K.μ fun P => ∀ m : ℕ,
    m * Real.log (P.1 : ℕ) + z γ + K.val_fld_6270 ≤ z α → m * Real.log (P.1 : ℕ) ≤ K.J →
    CombinatoricsGraphNs820 (X := A.X P.1) Z ((A.mvpoly_poly_coeff_ne_zero_lem P.1).nu_2 ((m : ℝ≥0) • y)) (coreArithmeticDef_2408 (coreArithmeticDef_478 α γ (((P.1 : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20)
      (m * K.coreArithmeticDef_1504 59)
def CoreArithmeticNs2218 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n), K.CoreArithmeticNs1444 → ∀ {𝒮 𝒜 σ : Type} [Fintype 𝒮] [DecidableEq 𝒮] [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z₀ : 𝒮 → convexMeasureDef_52) (Z : 𝒜 → convexMeasureDef_52) (z₀ : 𝒮 → ℝ) (z : 𝒜 → ℝ) (I₀ I : Finset CombinatoricsGraphNs16)
  (w : σ → 𝒮 ⊕ 𝒜 → A.CoreArithmeticNs16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), ConvexMeasureNs2086 (Sum.elim Z₀ Z) (Sum.elim z₀ z) 0 →
  Disjoint I₀ I → (∀ s, DependsOn (Z₀ s) (I₀ : Set CombinatoricsGraphNs16)) → (∀ α, DependsOn (Z α) (I : Set CombinatoricsGraphNs16)) →
  (∀ P, ConvexMeasureNs2250 P fun α => w α ∘ Sum.inr) → K.CoreArithmeticNs3162 (Sum.elim Z₀ Z) w a y e i c → 2 * c ≤ K.Q ^ 60 →
  ∃ (h : SchemesCurvesNs400) (Z' : 𝒜 → convexMeasureDef_52) (I' : Finset CombinatoricsGraphNs16), WittSubspacePointsNs4 I₀ h ∧ Disjoint I₀ I' ∧
    (∀ α, DependsOn (Sum.elim Z Z' α) (I' : Set CombinatoricsGraphNs16)) ∧ (∀ P, ConvexMeasureNs2250 P fun α => IsAbsPropPred24 w α ∘ Sum.inr) ∧
    ConvexMeasureNs2086 (Sum.elim Z₀ (Sum.elim Z Z')) (Sum.elim z₀ (Sum.elim z z)) 0 ∧
    K.CoreArithmeticNs3162 (Sum.elim Z₀ (Sum.elim Z Z')) (IsAbsPropPred24 w) (absDef_178 a a) (y ⊞₂ h • y) (2 * e + 1) i (2 * c + 1) ∧
    tac_step_4 K.S (absDef_178 a a) 0 = √2 * tac_step_4 K.S a 0
def ConvexMeasureNs2000 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n), K.CoreArithmeticNs1444 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [WittSubspaceNs18 σ]
  (Z : σ × K.C → convexMeasureDef_52) (z : σ → ℝ) (I₀ I : Finset CombinatoricsGraphNs16) (a : σ × Fin n → ℝ≥0) (y : A.M.F), ConvexMeasureNs2086 Z (K.IsMatrixLinearLePred z) 0 →
  Fintype.card σ ≤ K.Q ^ 15 → Disjoint I₀ I → (∀ α c, c ≠ ∅ → DependsOn (Z (α, c)) (I₀ : Set CombinatoricsGraphNs16)) →
  (∀ α, DependsOn (Z (α, ∅)) (I : Set CombinatoricsGraphNs16)) → K.CoreArithmeticNs3162 Z (K.polynomial_rings_eq_lem_4394 σ) a y (K.coreArithmeticDef_1504 60) 100 1 →
  ∃ (U : ℕ → A.M.F) (h : ℕ → SchemesCurvesNs400), (∀ l, WittSubspacePointsNs4 I₀ (h l)) ∧ U 0 = y ∧ (∀ l, U (l + 1) = U l ⊞₂ h l • U l) ∧
    ∀ l ≤ K.j₀, K.ConvexMeasureNs408 (K.Q ^ 43) (U l) ∧ norm_integral_eq_of_measurable_lem (U l).matrix_linear_eq_lem_3254 ≤ √2 ^ l * tac_step_4 K.S a 0 + 2 ^ l * (2 * K.coreArithmeticDef_1504 60)

def IsLogPrimeEqZeroPred : Prop := ∀ {A : ConvexMeasureReductionNs} (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), LogPrimeAbsStruct A C → 1 ≤ R → k ≤ R → A.ConvexMeasureReductionNs2 x → ConvexMeasureNs2026.ConvexMeasureNs836 x R → A.ConvexMeasureNs104 T → (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 Λ = 0 →
  (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + δ) →
  Real.log (q : ℕ) * (A.mvpoly_poly_coeff_ne_zero_lem q).b x Λ + J * tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 - δ * J * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ≤ Real.log (q : ℕ) * (A.mvpoly_poly_coeff_ne_zero_lem q).b x p →
  -A.logPrimeDef_12 q Λ (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T) ≤ X → A.logPrimeDef_12 q Λ x ≤ Y →
  k * A.MatrixLinearNs1182 q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 + (k : ℝ) ^ 2 / 2 + δ * (2 * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + k))
def IsLogPrimeEqZeroPred2 : Prop := ∀ {A : ConvexMeasureReductionNs} (C J c combinatoricsGraphDef_120 eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : SchemesCurvesNs400)
  (x x' : A.M.F) (S K : A.M.Sub Unit), LogPrimeAbsStruct A C → A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 K → (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → A.MatrixLinearNs1182 q p T ≤ J * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 + combinatoricsGraphDef_120) →
  (∀ T, A.MatrixLinearNs1182 q Λ T + J * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 - eL ≤ A.MatrixLinearNs1182 q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  A.B.logPrimeDef_2 q S K ≤ J * c * ConvexMeasureNs2062.rel S K - A.MatrixLinearNs1182 q (g • Λ) S - A.MatrixLinearNs1182 q Λ K + 4 + 2 * combinatoricsGraphDef_120 + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
