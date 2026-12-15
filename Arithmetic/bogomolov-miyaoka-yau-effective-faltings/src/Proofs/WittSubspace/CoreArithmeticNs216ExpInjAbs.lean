import Proofs.CoreArithmetic.CoreArithmeticNs216SchemesCurvesNs262

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs216
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42

def IsExpInjAbsNePred : Prop :=
  ∀ {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (α γ : σ) (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    ConvexMeasureNs2086 Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y ρ →
    Nonempty (SchemesCurvesNs262 Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))

def IsInjAbsLePred6 : Prop :=
  ∀ {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_52) (α γ : σ) (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π' : ℝ),
    (∀ δ, Loc (Z δ)) → 0 ≤ π' → (∀ v, absMeasurableDef (schemes_curves_eq_lem_2 Z) (schemes_curves_eq_lem_2 (convexMeasureDef_476 Z α γ 1 (N v))) ≤ π') → Function.Injective N →
    (∀ v, |N v| ≤ H) → 1 ≤ H → A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y ρ → Nonempty (SchemesCurvesNs262 Z α γ y ρ k N H π')

def ExpDisjointAbsStruct2 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_52) (α γ : σ) (I I' : Finset CombinatoricsGraphNs16) (x c π : ℝ) (χ : ℤ),
    α ≠ γ → CoreArithmeticNs822 (fun _ : Unit => Z α) (fun _ => x) I' → Disjoint I I' → (∀ δ, δ ≠ α → DependsOn (Z δ) (I : Set CombinatoricsGraphNs16)) →
    card_abs_prod_le_lem (fun ω => Real.exp c < |(Z γ ω : ℝ)|) ≤ π → absMeasurableDef (schemes_curves_eq_lem_2 Z) (schemes_curves_eq_lem_2 (convexMeasureDef_476 Z α γ 1 χ)) ≤ π + 2 * |(χ : ℝ)| * Real.exp (c - x)

def IsWittSubspaceEqPred1260 : Prop :=
  ∀ {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_52} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SchemesCurvesNs262 Z α γ y ρ k N H π') (s : ℤ × ℤ), F.ConvexMeasureSitesNs2 s → F.E.MatrixLinearNs2764 (primeDef s)

def CoreArithmeticNs714 : Prop :=
  ∀ {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_52} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SchemesCurvesNs262 Z α γ y ρ k N H π') {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (s : ℤ × ℤ),
    A.ConvexMeasureReductionNs2 y → F.ConvexMeasureSitesNs2 s → A.ConvexMeasureReductionNs2 (F.convex_measure_eq_lem_120 s) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (F.convex_measure_eq_lem_120 s) (k * ρ) ∧ (F.convex_measure_eq_lem_120 s).integrable_integral_eq_of_tendsto_lem = k * y.integrable_integral_eq_of_tendsto_lem ∧
      d.D (F.convex_measure_eq_lem_120 s) ≤ F.witt_subspace_eq_lem_40 S + (k * ρ : ℝ) ^ 2 * ht s

def IsWittSubspaceEqPred1072 : Prop :=
  ∀ {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_52} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SchemesCurvesNs262 Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.ConvexMeasureSitesNs2 s → F.ConvexMeasureSitesNs2 s' → norm_integral_eq_of_measurable_lem (F.convex_measure_eq_lem_120 s).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem (F.convex_measure_eq_lem_120 s').matrix_linear_eq_lem_3254

def CoreArithmeticNs1142 : Prop :=
  ∀ {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_52} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SchemesCurvesNs262 Z α γ y ρ k N H π') {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.ConvexMeasureReductionNs2 y → MatrixLinearCommNs S Z a y e p m →
    IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin → F.ConvexMeasureSitesNs2 s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := mass_2 n S.κ (fun j => a (α, j)) - mass_2 n S.κ (fun j => a (γ, j)) + S.val_fld_3810 k (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.witt_subspace_eq_lem_40 S / S.η + 2 * (k + 1) * T
    MatrixLinearCommNs S (convexMeasureDef_476 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.convex_measure_eq_lem_120 s) (δ / k + √(2 * μ / k)) (p - π') m' ∧
      ∀ m'', ConvexMeasureNs1988 S Z (p - π') m'' → m' + m'' < S.W.card →
        k * tac_step_4 S a 0 ^ 2 - μ - δ * tac_step_4 S a 0 ≤ norm_integral_eq_of_measurable_lem (F.convex_measure_eq_lem_120 s).matrix_linear_eq_lem_3254 * tac_step_4 S a 0 ∧ norm_integral_eq_of_measurable_lem (F.convex_measure_eq_lem_120 s).matrix_linear_eq_lem_3254 ≤ k * tac_step_4 S a 0 + δ

def CoreArithmeticNs3096 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (κ κ₁ : ℝ) (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → towerBound → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    ZmodZmodStruct ζ κ κ₁ l → IsPolynomialRingsEqPred228 ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → MatrixLinearNs1134 (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v) (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a) ≤ e₀) →
    dist x (primeDef_4 (K := AlgebraicClosure (ZMod p)) p (fun v => zmodZmodDef_250 (N v : ZMod p)) u (zmodZmodDef_250 ((s₁ : ZMod p) / s₂))) ≤ b →
    let artinGaloisDef_162 := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := norm_integral_eq_of_measurable_lem (ζ E a)
    let δ := k * e₀ + b
    let μ := mass_2 n κ (fun j => a (α, j)) - mass_2 n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ tensorLiouvilleDef_126 x (ζ artinGaloisDef_162 a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ artinGaloisDef_162 a) ≤ δ / k + √(2 * μ / k) ∧
      norm_integral_eq_of_measurable_lem x ≤ k * r + δ

def CombinatoricsGraphNs486 : Prop :=
  ∀ {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_52} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SchemesCurvesNs262 Z α γ y ρ k N H π') {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (s : ℤ × ℤ) (T : ℝ),
    F.ConvexMeasureSitesNs2 s → 2 * H < S.pmin → ht s + Real.log (H + 1) ≤ T →
    S.ConvexMeasureNs2124 (4 * (k * ρ) * F.witt_subspace_eq_lem_40 S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.primeDef_126 P (F.convex_measure_eq_lem_120 s)) (primeDef_4 (K := AlgebraicClosure (ZMod P)) P (fun v => zmodZmodDef_250 (N v : ZMod P))
        (fun v => A.primeDef_126 P (F.E.z v)) (zmodZmodDef_250 ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)

def WittSubspaceNs528 : Prop :=
  ∀ {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_52} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SchemesCurvesNs262 Z α γ y ρ k N H π') {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n),
    A.ConvexMeasureReductionNs2 y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.witt_subspace_eq_lem_40 S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).nu_2 (m • (k : ℝ≥0)⁻¹ • F.convex_measure_eq_lem_120 (0, 1))) ((A.pl ℓ).nu_2 (m • (k : ℝ≥0)⁻¹ • F.convex_measure_eq_lem_120 ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (norm_integral_eq_of_measurable_lem (F.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)

def IsWittSubspaceLePred198 : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → IsConvexMeasureLePred8 a a' →
    0 ≤ mass_2 n κ a - mass_2 n κ a' ∧ mass_2 n κ a - mass_2 n κ a' ≤ n * κ

def IsWittSubspaceEqPred970 : Prop := CoreArithmeticNs3096 ∧ CombinatoricsGraphNs486 ∧ IsInjAbsLePred6 ∧ ExpDisjointAbsStruct2 ∧ IsExpInjAbsNePred ∧ IsWittSubspaceEqPred1260 ∧ CoreArithmeticNs714 ∧ IsWittSubspaceEqPred1072 ∧ CoreArithmeticNs1142 ∧ WittSubspaceNs528 ∧ IsWittSubspaceLePred198

def IsSumNePred4 : Prop :=
  ∀ {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_52} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SchemesCurvesNs262 Z α γ y ρ k N H π') {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    CombinatoricsGraphNs S b J t → ContainsSpecialLinear n b C S.c₀ J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.ConvexMeasureReductionNs2 y → MatrixLinearCommNs S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.ConvexMeasureSitesNs2 s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.witt_subspace_eq_lem_40 S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.convex_measure_eq_lem_120 s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      MatrixLinearCommNs S (convexMeasureDef_476 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.convex_measure_eq_lem_120 s) (e + 1 + S.lam * √(n / k)) (p - π') (m + J ^ 5)

def IsWittSubspaceEqPred1234 : Prop := CoreArithmeticNs3096 ∧ CombinatoricsGraphNs486 ∧ IsExpInjAbsNePred ∧ IsWittSubspaceEqPred1260 ∧ CoreArithmeticNs714 ∧ IsWittSubspaceEqPred1072 ∧ CoreArithmeticNs1142 ∧ WittSubspaceNs528 ∧ IsWittSubspaceLePred198

def IsWittSubspaceEqPred868 : Prop := IsSumNePred4

end Arithmetic2.E.CoreArithmeticNs216
