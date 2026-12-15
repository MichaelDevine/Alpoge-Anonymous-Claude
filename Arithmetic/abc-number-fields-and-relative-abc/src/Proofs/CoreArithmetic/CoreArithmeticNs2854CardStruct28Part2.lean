import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticNs106Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 sumDef_428 CoreArithmeticNs82)

structure CardStruct28 {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) : Prop where
  mono : ∀ {m m' q q'}, S.ConvexMeasureNs2124 m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.ConvexMeasureNs2124 m' q'
  and : ∀ {m m' q q'}, S.ConvexMeasureNs2124 m q → S.ConvexMeasureNs2124 m' q' → S.ConvexMeasureNs2124 (m + m') fun P => q P ∧ q' P
  all : ∀ {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → A.CoreArithmeticInjNs2 → Prop), (∀ i ∈ s, S.ConvexMeasureNs2124 m (r i)) →
    S.ConvexMeasureNs2124 (s.card * m) fun P => ∀ i ∈ s, r i P
  card_exists_fld : ∀ {m q}, S.ConvexMeasureNs2124 m q → m < S.card → ∃ P ∈ S.W, q P
  of_forall : ∀ {q}, (∀ P ∈ S.W, q P) → S.ConvexMeasureNs2124 0 q
  prop_fld_698 : ∀ {f g} {X ε : ℝ}, A.Below f g → IsPadicValLogPrimeLePred g X → 0 < ε →
      S.ConvexMeasureNs2124 (2 * X / ε) fun P => f P ≤ ε
  of_prime : ∀ {g} {X ε : ℝ}, IsPadicValLogPrimeLePred g X → 0 < ε → S.ConvexMeasureNs2124 (2 * X / ε) fun P => g P.1 ≤ ε
  unit : ∀ (u : A.CoreArithmeticNs16) (X : ℝ), u ≠ 0 → logNorm u ≤ X → S.ConvexMeasureNs2124 (2 * X) fun P => IsUnit (P.2 u)
  ne : ∀ q : Nat.Primes, S.ConvexMeasureNs2124 1 fun P => P.1 ≠ q
  depth : ∀ (M : A.CoreArithmeticNs16) (X : ℝ), M ≠ 0 → logNorm M ≤ X → S.ConvexMeasureNs2124 (2 * X) fun P =>
    ∀ (u : A.CoreArithmeticNs16) (G : ℕ), u ∣ M → logNorm (u ^ G) = G * logNorm u ∧ G * (logNorm u - S.artinGaloisDef_1300) ≤
        padicValFinrankLogDef P.1 (u ^ G)
def IsCoreArithmeticEqPred2042 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n), CardStruct28 S
def WittSubspaceNs340 : Prop := ∀ {F : Type} [Field F] [NumberField F] (x y : 𝓞 F), 0 ≤ logNorm x ∧
    logNorm x ≤ logHeightFinrankDef_2 x ∧
  logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y ∧ logHeightFinrankDef_2 (x + y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y + 1 ∧ logHeightFinrankDef_2 (-x) = logHeightFinrankDef_2 x ∧
           (y ≠ 0 → x ∣ y → logNorm x ≤ logNorm y) ∧
  (∀ (N : ℤ) (X : ℝ), 0 ≤ X → |(N : ℝ)| ≤ Real.exp X → logHeightFinrankDef_2 (N : 𝓞 F) ≤ X) ∧ 0 ≤ finrankLogDef_16 F ∧
  ∀ {ι : Type} [Fintype ι] (f : ι → 𝓞 F) (X : ℝ), 0 ≤ X → (∀ i, logHeightFinrankDef_2 (f i) ≤ X) →
    logHeightFinrankDef_2 (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) ∧ logHeightFinrankDef_2 (∏ i, f i) ≤ Fintype.card ι * X
def HeightTransfer : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) (y y' : A.M.F), S.AbelianHeightsNs112 y → S.AbelianHeightsNs112 y' →
  A.D (y ⊞₂ y') ≤ A.D y + A.D y' + S.coreArithmeticDef_2634 ∧ 0 ≤ S.coreArithmeticDef_1400 ∧ S.ConvexMeasureNs2124 S.coreArithmeticDef_1400 fun P =>
      A.B.suppSumDef P.1 y y' ≤ S.η ∧
    dist (A.primeDef_126 P (y ⊞₂ y')) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P y') ≤ S.mvpoly_poly_eq_lem_4 ∧
    dist y y' ≤ dist (A.primeDef_126 P y) (A.primeDef_126 P y') + S.mvpoly_poly_eq_lem_4 ∧ tensorLiouvilleDef_126 (A.primeDef_126 P y) (A.primeDef_126 P y') ≤
        tensorLiouvilleDef_126 y y' + S.mvpoly_poly_eq_lem_4 ^ 2 / 2
def IsAbsSumEqZeroPred : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a b : σ × Fin n → ℝ≥0),
  tac_step_4 S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ∧ tac_step_4 S a 0 ≤
      √(n * S.κ) * ∑ x, (a x : ℝ) ∧ tac_step_4 S a a = 0
structure CoreArithmeticStruct500 {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) (P : A.CoreArithmeticInjNs2) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (w : σ → 𝒜 → A.CoreArithmeticNs16) (E : ConvexMeasureNs1482 A n P 𝒜) : Prop where
  metric : ∀ a b, dist (S.IsConvexMeasureExistsPred2 w a P E) (S.IsConvexMeasureExistsPred2 w b P E) = tac_step_4 S a b ∧ norm_integral_eq_of_measurable_lem (S.IsConvexMeasureExistsPred2 w a P E) = tac_step_4 S a 0 ∧
      (S.IsConvexMeasureExistsPred2 w a P E).integrable_integral_eq_of_tendsto_lem = 0 ∧
    tensorLiouvilleDef_126 (S.IsConvexMeasureExistsPred2 w a P E) (S.IsConvexMeasureExistsPred2 w b P E) = polynomialRingsDef_1168 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)
  fix : ∀ a (h : SchemesCurvesNs400), (∀ α, convex_measure_eq_lem_1760 h (E α) = E α) → h • S.IsConvexMeasureExistsPred2 w a P E = S.IsConvexMeasureExistsPred2 w a P E
  sub : ∀ {τ : Type} [Fintype τ] (f : τ → σ) (a : σ × Fin n → ℝ≥0) b, Function.Injective f →
      (∀ β j, a (f β, j) = b (β, j)) →
    (∀ x, x.1 ∉ Set.range f → a x = 0) → ConvexMeasureNs2250 P (w ∘ f) ∧ S.IsConvexMeasureExistsPred2 w a P E = S.IsConvexMeasureExistsPred2 (w ∘ f) b P E
  wittSubspaceDef_454 : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.CoreArithmeticNs16), CoreArithmeticNs82 top bot →
      ConvexMeasureNs2250 P (coreArithmeticDef_198 top bot c w) ∧
    ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (top β, j)) l ≤
        core_arithmetic_eq_of_matrix_lem_476 (fun j => a (bot β, j)) l) →
      S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot c w) a P E = S.IsConvexMeasureExistsPred2 w a P E
  clip : ∀ a (x : ℝ≥0), 0 < x → dist ((S.IsConvexMeasureExistsPred2 w a P E).convex_measure_le_lem_8 x) (S.IsConvexMeasureExistsPred2 w a P E) ≤ 2 * tac_step_4 S a 0 ^ 2 / x
def WittSubspaceNs398 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) (P : A.CoreArithmeticInjNs2) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (w : σ → 𝒜 → A.CoreArithmeticNs16) (E : ConvexMeasureNs1482 A n P 𝒜), P ∈ S.W → ConvexMeasureNs2250 P w → MatrixLinearNs1134 (fun ω α => E α ω) →
      CoreArithmeticStruct500 S P w E
structure CoreArithmeticStruct64 {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) (P : A.CoreArithmeticInjNs2) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (Z : 𝒜 → convexMeasureDef_52) (w : σ → 𝒜 → A.CoreArithmeticNs16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) :
        Prop where
  sum_ne_zero_of_abs_lem : ∀ y' e' p', dist y' y + e ≤ e' → p' ≤ p → S.AbelianHeightsLogDerivNs P Z w a y' e' p'
  smul : ∀ x : ℝ≥0, S.AbelianHeightsLogDerivNs P Z w (x • a) (x • y) (x * e) p
  box : ∀ b y' e' t, S.AbelianHeightsLogDerivNs P Z w b y' e' p →
      dist (A.primeDef_126 P (y ⊞₂ y')) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P y') ≤ t →
    S.AbelianHeightsLogDerivNs P Z w (a + b) (y ⊞₂ y') (e + e' + t) p
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → convexMeasureDef_52) (φ : (𝒜' → ℤ) → 𝒜 → ℤ)
      (w' : σ → 𝒜' → A.CoreArithmeticNs16) (g : SchemesCurvesNs400)
    (p' : ℝ), (∀ α, Loc (Z α)) → MatrixLinearNs2764 (convexMeasureDef_90 g Z) (matrix_linear_exists_lem_20 φ Z') p' → IsCoreArithmeticPropPred62 φ w w' →
        S.AbelianHeightsLogDerivNs P Z' w' a (g • y) e (p - p')
  reset : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → convexMeasureDef_52) (φ : (𝒜 → ℤ) → 𝒜' → ℤ)
      (w' : σ → 𝒜' → A.CoreArithmeticNs16) (g : SchemesCurvesNs400)
    (p' p'' : ℝ), (∀ α, Loc (Z α)) → (∃ E : ConvexMeasureNs1482 A n P 𝒜, IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) Z E p) →
        MatrixLinearNs2764 (convexMeasureDef_90 g (matrix_linear_exists_lem_20 φ Z)) Z' p' →
    IsCoreArithmeticPropPred62 φ w' w → p + p' + p'' ≤ 1 / 2 →
    S.AbelianHeightsLogDerivNs P Z' w' a (g • y) (e + (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * S.coreArithmeticDef_620 (p + p' + p'')) p''
def IsCoreArithmeticMemPred48 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) (P : A.CoreArithmeticInjNs2) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → convexMeasureDef_52) (w : σ → 𝒜 → A.CoreArithmeticNs16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ), P ∈ S.W →
      S.AbelianHeightsLogDerivNs P Z w a y e p →
  CoreArithmeticStruct64 S P Z w a y e p
def CombinatoricsGraphNs1022 : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → convexMeasureDef_52) (z : 𝒜 → ℝ) (x : ℝ),
    ConvexMeasureNs2086 Z z 0 →
  (∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n), (∀ α, x ≤ z α) →
      S.ConvexMeasureNs1988 Z (2 * Fintype.card 𝒜 * Real.exp (n * S.artinGaloisDef_1300 - x))) ∧
  ∀ (s : Set 𝒜) (f : (𝒜 → ℤ) → 𝒜 → ℤ), (∀ α, DependsOn (fun v => f v α) sᶜ) →
      (∀ v, ∀ α ∉ s, f v α = 0) →
    (∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x)) →
    ∃ g : SchemesCurvesNs400, MatrixLinearNs2764 (convexMeasureDef_90 g Z) (matrix_linear_exists_lem_20 (fun v => v + f v) Z) (2 * Fintype.card 𝒜 * Real.exp (-x))
def ConvexMeasureNs428 : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 ⊕ 𝒜 → convexMeasureDef_52) (z z₁ : 𝒜 → ℝ)
    (u : ℕ) (x : ℝ), 0 < u →
  0 ≤ x → ConvexMeasureNs2086 Z (Sum.elim z₁ fun α => z α - Real.log u) 0 →
      (∀ α, Real.log u + x ≤ z₁ α ∧ z₁ α + x ≤ z α) →
  ConvexMeasureNs2086 (matrix_linear_exists_lem_20 (fun v α => v (.inl α) + u * v (.inr α)) Z) z (20 * Fintype.card 𝒜 * Real.exp (-x))
def CombinatoricsGraphNs330 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → convexMeasureDef_52) (w : σ → 𝒜 → A.CoreArithmeticNs16) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
      S.ConvexMeasureNs1988 Z p → S.AbelianHeightsNs112 y → S.AbelianHeightsNs112 y' →
  S.MatrixLinearCommNs Z w a y e p m → S.MatrixLinearCommNs Z w b y' e' p m' → m + m' + S.coreArithmeticDef_1400 < S.card →
  |dist y y' - tac_step_4 S a b| ≤ e + e' + S.mvpoly_poly_eq_lem_4 ∧ |tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 - polynomialRingsDef_1168 S (fun x => (a x : ℝ)) fun x =>
      (b x : ℝ)| ≤
    e * tac_step_4 S b 0 + e' * (tac_step_4 S a 0 + 2 * e) + S.mvpoly_poly_eq_lem_4 ^ 2 / 2 ∧ |norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 - tac_step_4 S a 0| ≤
        e ∧ |norm_integral_eq_of_measurable_lem y - tac_step_4 S a 0| ≤ e ∧ |y.integrable_integral_eq_of_tendsto_lem| ≤ e
def CombinatoricsGraphNs726 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] {ι : Type} [Fintype ι]
  (Z : 𝒜 → convexMeasureDef_52) (w : σ → 𝒜 → A.CoreArithmeticNs16) (a : ι → σ × Fin n → ℝ≥0) (y : ι → A.M.F) (R : ℕ) (D e : ι → ℝ)
  (p m : ℝ),
  (∀ i, A.ConvexMeasureNs4 R (D i) (y i)) → Fintype.card ι * R ≤ S.CombinatoricsGraphNs470 → ∑ i, (D i + S.coreArithmeticDef_2634) ≤ S.AbelianHeightsNs490 →
  S.ConvexMeasureNs2124 m (fun P => ConvexMeasureNs2250 P w ∧ ∀ i, S.AbelianHeightsLogDerivNs P Z w (a i) (y i) (e i) p) →
  ∃ x, A.ConvexMeasureNs4 (Fintype.card ι * R) (∑ i, (D i + S.coreArithmeticDef_2634)) x ∧
    S.MatrixLinearCommNs Z w (∑ i, a i) x (∑ i, (e i + S.mvpoly_poly_eq_lem_4)) p (m + Fintype.card ι * S.coreArithmeticDef_1400)
def IsInjSumZmodNePred : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) {k R H : ℕ} {N : Fin k → ℤ}
    {z : Fin k → A.M.F} (C : A.CoreArithmeticNs2430 k R H N z)
  (s : A.CoreArithmeticNs16) (X T : ℝ), (∀ v, s ≠ N v) → 2 * H < S.pmin → ∑ v, A.D (z v) + logDef_84 S.c₀ k R H ≤
      X → logHeightFinrankDef_2 s + H + 1 ≤ T →
  S.ConvexMeasureNs2124 (4 * (k * R) * X / S.η + 2 * k * T) fun P =>
      Function.Injective (fun v => (N v : ZMod P.1)) ∧
    (∀ v, IsUnit (P.2 s - (N v : WittSubspaceNs46 P.1))) ∧ dist (A.primeDef_126 P (C.convex_measure_eq_lem_120 s))
      (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) (fun v => A.primeDef_126 P (z v)) (coeffDef_52 (P.2 s))) ≤
               √(4 * (k * R) * S.η)
def WittSubspaceNs660 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → convexMeasureDef_52) (w : σ → 𝒜 → A.CoreArithmeticNs16) (a : σ × Fin n → ℝ≥0) (top bot : B → σ) {k R H : ℕ}
  {N : Fin k → ℤ} {z : Fin k → A.M.F}
  (C : A.CoreArithmeticNs2430 k R H N z) (s : A.CoreArithmeticNs16) (e p m X T μ : ℝ), Function.Injective (Sum.elim top bot) →
  (∀ β, IsConvexMeasureLePred8 (fun j => a (top β, j)) fun j => a (bot β, j)) →
  ∑ β, (mass_2 n S.κ (fun j => a (top β, j)) - mass_2 n S.κ fun j => a (bot β, j)) ≤ μ →
      (∀ v, s ≠ N v) → 2 * H < S.pmin →
  ∑ v, A.D (z v) + logDef_84 S.c₀ k R H ≤ X → logHeightFinrankDef_2 s + H + 1 ≤ T →
  S.ConvexMeasureNs2124 m (fun P => ConvexMeasureNs2250 P w ∧ ∀ v, S.AbelianHeightsLogDerivNs P Z (coreArithmeticDef_198 top bot (fun _ => N v) w) a (z v) e p) →
  S.MatrixLinearCommNs Z (coreArithmeticDef_198 top bot (fun _ => s) w) ((k : ℝ≥0) • a) (C.convex_measure_eq_lem_120 s)
      (k * e + √(4 * (k * R) * S.η) + √(2 * k * μ)) p
    (m + (4 * (k * R) * X / S.η + 2 * k * T))

structure CoreArithmeticStruct418 {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    (F : 𝒜 → convexMeasureDef_52) : Prop where
  rep : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → 𝒜 → A.CoreArithmeticNs16) a y e p m,
      S.MatrixLinearCommNs F w a y e p m → S.IsMvpolyPolyPropPred200 F y e p m
  mono : ∀ y e p m e' p' m', S.IsMvpolyPolyPropPred200 F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → S.IsMvpolyPolyPropPred200 F y e' p' m'
  box : ∀ y y' e e' p m m', S.IsMvpolyPolyPropPred200 F y e p m → S.IsMvpolyPolyPropPred200 F y' e' p m' → S.AbelianHeightsNs112 y → S.AbelianHeightsNs112 y' →
    S.IsMvpolyPolyPropPred200 F (y ⊞₂ y') (e + e' + S.mvpoly_poly_eq_lem_4) p (m + m' + S.coreArithmeticDef_1400)
  comp : ∀ y e p m (φ : ℝ → ℝ) (hφ : FilteredRingGrading.ConvexMeasureNs412 φ), LipschitzWith 1 φ → S.IsMvpolyPolyPropPred200 F y e p m →
      S.IsMvpolyPolyPropPred200 F (FilteredRingGrading.comp φ hφ y) e p m
  move : ∀ (φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ) (g : SchemesCurvesNs400) y e p p' m, (∀ α, Loc (F α)) →
      MatrixLinearNs2764 (convexMeasureDef_90 g F) (matrix_linear_exists_lem_20 φ F) p' → CoreArithmeticEvalNs ψ →
    (∀ v, ψ (φ v) = v) → S.IsMvpolyPolyPropPred200 F y e (p + p') m → S.IsMvpolyPolyPropPred200 F (g⁻¹ • y) e p m
  sym : ∀ I (g : SchemesCurvesNs400) y e p m m', S.IsMvpolyPolyPropPred200 F y e p m → S.WittSubspaceNs64 I F g p m' →
      S.IsCoreArithmeticExistsPred16 I (g • y) (2 * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + e)) e (m + m')
def IsCoreArithmeticEqPred1860 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    (F : 𝒜 → convexMeasureDef_52), CoreArithmeticStruct418 S F
def CoreArithmeticNs1316 : Prop := ∀ {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Γ : Type} (E : towerBound → Γ)
    (x : W.M.F) (δ : ℝ), Loc E →
  (∀ h : SchemesCurvesNs400, convex_measure_eq_lem_1760 h E = E → h • x = x) → (∀ g : SchemesCurvesNs400, Indep (convex_measure_eq_lem_1760 g E) E → dist x (g • x) ≤ δ) →
  (∀ h : SchemesCurvesNs400, dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : SchemesCurvesNs400, Indep (convex_measure_eq_lem_1760 g E) E →
    Indep (convex_measure_eq_lem_1760 g' (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) E)) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) E) →
        dist (x ⊞₂ g • x) (g' • (x ⊞₂ g • x)) ≤ √2 * δ
def IsCardExistsPred28 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) (I : Finset CombinatoricsGraphNs16) (y : A.M.F)
    (δ e m : ℝ), S.AbelianHeightsNs112 y → S.IsCoreArithmeticExistsPred16 I y δ e m →
  (∃ g : SchemesCurvesNs400, E.CoreArithmeticNs48.IsDisjointExistsPred12 I g ∧ S.IsCoreArithmeticExistsPred16 I (y ⊞₂ g • y) (√2 * δ) (2 * e + S.mvpoly_poly_eq_lem_4) (m + S.coreArithmeticDef_1400)) ∧
  (m + S.coreArithmeticDef_1400 < S.card → ∀ h : SchemesCurvesNs400, dist y (h • y) ≤ 2 * δ + 2 * e + S.mvpoly_poly_eq_lem_4)
def CoreArithmeticNs3658 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) (I : Finset CombinatoricsGraphNs16) (Φ : A.M.F → ℝ)
    {j₀ : ℕ} (h : Fin j₀ → SchemesCurvesNs400) (a₀ a₁ a' μ : ℝ),
  S.WittSubspaceWeightsNs I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' → 0 ≤ μ →
      ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.ConvexMeasureNs4 ρ D y →
  2 ^ j * ρ ≤ S.CombinatoricsGraphNs470 → 2 ^ j * (D + S.coreArithmeticDef_2634) ≤ S.AbelianHeightsNs490 → S.IsCoreArithmeticExistsPred16 I y δ e m → 0 ≤ δ → 0 ≤ e →
      m + (j + 1) * S.coreArithmeticDef_1400 < S.card →
  Φ y ≤ (a₀ + j * a') * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.mvpoly_poly_eq_lem_4)) + μ
def CoreArithmeticNs142 : Prop := ∀ {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) (x x' T : FilteredRingGrading 𝔏) (c : ℝ),
  v.b x' (v.nu_2 x) - tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 ≤ c → v.b x (v.nu_2 x') - tensorLiouvilleDef_126 x'.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 ≤ c →
  (v.b T (v.nu_2 x) + v.b T (v.nu_2 x')) / 2 - norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 * √(2 * c + norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 * √c) ≤
      v.b T (v.nu_2 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
