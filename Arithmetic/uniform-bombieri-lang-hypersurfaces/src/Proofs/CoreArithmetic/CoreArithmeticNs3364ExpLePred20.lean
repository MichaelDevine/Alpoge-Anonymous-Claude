import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticNs104

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

def IsExpLePred20 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), CoreArithmeticNs228 S b C J t Q →
  4000 ≤ t ∧ t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) ∧
    Real.exp (-t) ≤ J⁻¹
def IsCoreArithmeticEqPred1612 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), CoreArithmeticNs228 S b C J t Q → (coreArithmeticDef_2936 S b J t Q).CoreArithmeticNs1444
def IsCoreArithmeticEqPred662 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), CoreArithmeticNs228 S b C J t Q → (coreArithmeticDef_2936 S b J t Q).IsCardSumExistsPred18
def IsCoreArithmeticEqPred610 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), CoreArithmeticNs228 S b C J t Q → (coreArithmeticDef_2936 S b J t Q).ExpStruct8
def IsCoreArithmeticEqPred746 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), CoreArithmeticNs228 S b C J t Q → (coreArithmeticDef_2936 S b J t Q).ExpStruct30

structure CoreArithmeticStruct174 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (K : CoreArithmeticNs104 d n) : Prop where
  low : ∀ c y, K.ConvexMeasureNs408 c y → c ≤ K.Q ^ 60 → K.S.AbelianHeightsNs112 y
  mid : ∀ c y, K.ConvexMeasureNs408 c y → c ≤ K.Q ^ 10 → K.CoreArithmeticNs2922 y
  prop_fld_2192 : ∀ y, K.CoreArithmeticNs2922 y → K.S.AbelianHeightsNs112 y
  mono : ∀ c c' y, K.ConvexMeasureNs408 c y → c ≤ c' → K.ConvexMeasureNs408 c' y
  mv : ∀ (g : SchemesCurvesNs400) y, A.ConvexMeasureReductionNs2 y → d.D (g • y) = d.D y ∧ norm_integral_eq_of_measurable_lem (g • y).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ∧ (∀ c, K.ConvexMeasureNs408 c y → K.ConvexMeasureNs408 c (g • y)) ∧
    (K.TensorLiouvilleNs118 y → K.TensorLiouvilleNs118 (g • y)) ∧ (K.CoreArithmeticNs2922 y → K.CoreArithmeticNs2922 (g • y))
  box : ∀ c c' y y', K.ConvexMeasureNs408 c y → K.ConvexMeasureNs408 c' y' → c + c' ≤ K.Q ^ 60 → K.ConvexMeasureNs408 (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.ConvexMeasureNs408 c y → K.ConvexMeasureNs408 (N * c) ((N : ℝ≥0) • y)
  card_eq_lem_318 : ∀ y, A.ConvexMeasureReductionNs2 y → K.TensorLiouvilleNs118 y → K.ConvexMeasureNs408 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.ConvexMeasureNs408 c y → A.ConvexMeasureNs104 (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.ConvexMeasureNs104 T → -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.ConvexMeasureNs408 1 x →
    K.CoreArithmeticNs2922 ((N : ℝ≥0) • FilteredRingGrading.propIndicator T) ∧ K.CoreArithmeticNs2922 (x ⊞₂ (N : ℝ≥0) • FilteredRingGrading.propIndicator T)
  zero : K.ConvexMeasureNs408 0 0
def CoreArithmeticNs1654 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (K : CoreArithmeticNs104 d n), K.CoreArithmeticNs1444 → CoreArithmeticStruct174 K

structure CoreArithmeticStruct292 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (K : CoreArithmeticNs104 d n) (σ : Type) [Fintype σ] [DecidableEq σ] : Prop where
  mono : ∀ (Z : σ → convexMeasureDef_52) a y e e' i i' c c', K.CoreArithmeticNs3162 Z a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.CoreArithmeticNs3162 Z a y e' i' c'
  mv : ∀ (Z : σ → convexMeasureDef_52) a y e i c (g : SchemesCurvesNs400), (∀ α, Loc (Z α)) → K.CoreArithmeticNs3162 Z a y e i c → K.CoreArithmeticNs3162 (convexMeasureDef_90 g Z) a (g • y) e i c
  off : ∀ (Z Z' : σ → convexMeasureDef_52) a y e i c, MatrixLinearNs2764 Z Z' K.π → K.CoreArithmeticNs3162 Z a y e (i + 1) c → K.CoreArithmeticNs3162 Z' a y e i c
  box : ∀ (Z : σ → convexMeasureDef_52) a b y y' e e' i c c', K.CoreArithmeticNs3162 Z a y e i c → K.CoreArithmeticNs3162 Z b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.CoreArithmeticNs3162 Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ (Z : σ → convexMeasureDef_52) a y e i c (N : ℕ), K.CoreArithmeticNs3162 Z a y e i c → K.CoreArithmeticNs3162 Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  card_eq_lem_318 : ∀ (Z : σ → convexMeasureDef_52) a y e i, K.TensorLiouvilleNs118 y → K.CoreArithmeticNs3162 Z a y e i 1 → K.CoreArithmeticNs3162 Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ (Z : σ → convexMeasureDef_52) i, K.CoreArithmeticNs3162 Z 0 0 0 i 0
  ext : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ) (Z : σ → convexMeasureDef_52) (a : σ × Fin n → ℝ≥0) b y e i c,
    Function.Injective f → (∀ β j, a (f β, j) = b (β, j)) → (∀ x, x.1 ∉ Set.range f → a x = 0) →
    K.CoreArithmeticNs3162 (Z ∘ f) b y e i c → K.CoreArithmeticNs3162 Z a y e i c
  core_arithmetic_prop_lem_586 : ∀ (Z : σ → convexMeasureDef_52) a y e i c, K.CoreArithmeticNs3162 Z a y e i c → CoreArithmeticNs48.IsMvpolyPolyPropPred200 K.S Z y e (i * K.π) (c * K.μ)
def WittSubspaceNs928 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (K : CoreArithmeticNs104 d n), K.CoreArithmeticNs1444 → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], CoreArithmeticStruct292 K σ

def IsCardLePred58 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (K : CoreArithmeticNs104 d n), K.CoreArithmeticNs1444 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z Z' : σ → convexMeasureDef_52) (z : σ → ℝ) (g : SchemesCurvesNs400),
  ConvexMeasureNs2086 Z z 0 → (∀ α, K.val_fld_6270 ≤ z α) → Fintype.card σ ≤ K.Q ^ 15 →
  ConvexMeasureNs1988 K.S Z K.π 0 ∧ ConvexMeasureNs1988 K.S Z (10 * K.π) 0 ∧ (MatrixLinearNs2764 (convexMeasureDef_90 g Z) Z' K.π → ConvexMeasureNs1988 K.S Z' (10 * K.π) 0)
def IsAbsEqZeroPred4 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (K : CoreArithmeticNs104 d n), K.CoreArithmeticNs1444 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_52) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ)
  (i i' c c' : ℕ), ConvexMeasureNs1988 K.S Z (10 * K.π) 0 → K.CoreArithmeticNs3162 Z a y e i c → K.CoreArithmeticNs3162 Z b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 →
  |dist y y' - tac_step_4 K.S a b| ≤ e + e' + 1 ∧
  |tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 - polynomialRingsDef_1168 K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * tac_step_4 K.S b 0 + e' * (tac_step_4 K.S a 0 + 2 * e) + 1 ∧
  |norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 - tac_step_4 K.S a 0| ≤ e ∧ |y.integrable_integral_eq_of_tendsto_lem| ≤ e ∧ tac_step_4 K.S a a = 0

def IsExpCardAbsExistsPred2 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (K : CoreArithmeticNs104 d n), K.CoreArithmeticNs1444 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ)
  (Z : σ → convexMeasureDef_52) (z : σ → ℝ), CoreArithmeticNs82 top bot → Fintype.card B ≤ K.Q → ConvexMeasureNs2086 Z z 0 →
  (∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.val_fld_6270) ≤ Real.exp (z (top β))) →
  ∃ g : SchemesCurvesNs400, MatrixLinearNs2764 (convexMeasureDef_90 g Z) (matrix_linear_exists_lem_20 (sumDef_428 top bot c) Z) (K.π / 4)
def IsCoreArithmeticIffPred62 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (K : CoreArithmeticNs104 d n) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ)
  (c : B → ℤ) (Z : σ → convexMeasureDef_52) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), CoreArithmeticNs82 top bot →
  (∀ β, c β = 0 ∨ ∀ l, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (top β, j)) l ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (bot β, j)) l) →
  (K.CoreArithmeticNs3162 (matrix_linear_exists_lem_20 (sumDef_428 top bot c) Z) a y e i m ↔ K.CoreArithmeticNs3162 Z a y e i m)
def IsCoreArithmeticIffPred46 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (K : CoreArithmeticNs104 d n) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : MatrixLinearNs1586 dep → convexMeasureDef_52)
  (z : ι → ℤ) (s t : WittSubspaceNs122 dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), (∀ β, s β ≤ t β ∨ z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = 0) →
  (K.CoreArithmeticNs3162 (G.matrix_linear_exists_lem dep z F) (ξ • G.wt dep s t) y e i m ↔ K.CoreArithmeticNs3162 F (ξ • G.wt dep s t) y e i m)
def IsPrimeLePred4 : Prop := ∀ {A : MatrixLinearNs110} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_52) (pt : A.X q), (∀ α, Loc (Z α)) →
  CombinatoricsGraphNs820 Z pt id 0 0 ∧ (∀ φ p δ p' δ', CombinatoricsGraphNs820 Z pt φ p δ → p ≤ p' → δ ≤ δ' → CombinatoricsGraphNs820 Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', CombinatoricsGraphNs820 Z pt φ p δ → CombinatoricsGraphNs820 Z pt φ' p' δ' → CombinatoricsGraphNs820 Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (mvpoly_poly_eq_zero_lem_82 : A.X q), CombinatoricsGraphNs820 Z pt φ p δ → CombinatoricsGraphNs820 Z mvpoly_poly_eq_zero_lem_82 φ p (δ + 2 * dist pt mvpoly_poly_eq_zero_lem_82)
def CoreArithmeticNs2080 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (K : CoreArithmeticNs104 d n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F),
  K.CoreArithmeticStruct466 Z z α γ a y → K.S.ConvexMeasureNs2124 K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.val_fld_6270 ≤ z α →
    m * Real.log (q : ℕ) ≤ K.J → CombinatoricsGraphNs820 (A := A) (q := q) Z ((A.pl q).nu_2 ((m : ℝ≥0) • y))
      (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) (K.π / (K.Q : ℝ) ^ 20) (m * K.coreArithmeticDef_1504 59)

def IsLogPrimeEqZeroPred : Prop := ∀ {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), d.IsLogLePred24 C → 1 ≤ R → k ≤ R → A.ConvexMeasureReductionNs2 x → ConvexMeasureNs2026.ConvexMeasureNs836 x R → A.ConvexMeasureNs104 T → (A.pl q).convex_measure_eq_lem_7024 Λ = 0 →
  (A.pl q).convex_measure_eq_lem_7024 p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + δ) →
  Real.log (q : ℕ) * (A.pl q).b x Λ + J * tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 - δ * J * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ≤ Real.log (q : ℕ) * (A.pl q).b x p →
  -logPrimeDef_12 d q Λ (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T) ≤ X → logPrimeDef_12 d q Λ x ≤ Y →
  k * MatrixLinearNs1182 d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 + (k : ℝ) ^ 2 / 2 + δ * (2 * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + k))
def IsLogPrimeEqZeroPred2 : Prop := ∀ {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (J c combinatoricsGraphDef_120 eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : SchemesCurvesNs400)
  (x x' : A.M.F) (S K : A.M.Sub Unit), A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 K → (A.pl q).convex_measure_eq_lem_7024 p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → MatrixLinearNs1182 d q p T ≤ J * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 + combinatoricsGraphDef_120) →
  (∀ T, MatrixLinearNs1182 d q Λ T + J * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 - eL ≤ MatrixLinearNs1182 d q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  logPrimeDef_2 A q S K ≤ J * c * ConvexMeasureNs2062.rel S K - MatrixLinearNs1182 d q (g • Λ) S - MatrixLinearNs1182 d q Λ K + 4 + 2 * combinatoricsGraphDef_120 + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end Arithmetic2.E.CoreArithmeticNs3364
