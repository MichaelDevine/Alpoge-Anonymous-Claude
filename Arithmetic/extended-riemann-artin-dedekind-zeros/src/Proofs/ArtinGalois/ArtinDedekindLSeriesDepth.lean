module

public import Proofs.ArtinGalois.QuantitativeArtinGaloisNs718
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def CoreArithmeticNs3364.depth (sc : CoreArithmeticNs3364) (m : ℕ) : CoreArithmeticNs3364 where
  ω := sc.ω
  n := max 1 (min m sc.n)
  T := sc.T
  e := sc.e
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  computable_exists_lem_38 := sc.computable_exists_lem_38
  core_arithmetic_le_lem_838 := le_max_left _ _
  log_le_fld_60 := by
    rcases le_or_gt 0 (Real.log sc.Y) with h | h
    · calc ((max 1 (min m sc.n) : ℕ) : ℝ) * Real.log sc.Y ≤ (sc.n : ℝ) * Real.log sc.Y := by
            apply mul_le_mul_of_nonneg_right _ h
            exact_mod_cast max_le sc.core_arithmetic_le_lem_838 (min_le_right _ _)
        _ ≤ sc.T := sc.log_le_fld_60
    · have h0 : ((max 1 (min m sc.n) : ℕ) : ℝ) * Real.log sc.Y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le
      linarith [sc.artin_galois_le_lem_1846]
  artin_galois_le_lem_1846 := sc.artin_galois_le_lem_1846
  polynomial_rings_le_lem_1844 := sc.polynomial_rings_le_lem_1844
  polynomial_rings_lt_lem_40 := sc.polynomial_rings_lt_lem_40
  tot_deg_le_lem_36 := sc.tot_deg_le_lem_36
  core_arithmetic_lt_lem_244 := sc.core_arithmetic_lt_lem_244
  prop_fld_2020 := sc.prop_fld_2020
  prop_fld_1558 := sc.prop_fld_1558

theorem CoreArithmeticNs3364.artin_galois_eq_lem_5298 {sc : CoreArithmeticNs3364} {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ sc.n) : (CoreArithmeticNs3364.depth sc m).n = m := by
  show max 1 (min m sc.n) = m
  rw [min_eq_left h2, max_eq_right h1]

theorem CoreArithmeticNs3364.artin_galois_eq_lem_5818 (sc : CoreArithmeticNs3364) (m : ℕ) :
    (CoreArithmeticNs3364.depth sc m).ω = sc.ω ∧ (CoreArithmeticNs3364.depth sc m).T = sc.T ∧ (CoreArithmeticNs3364.depth sc m).e = sc.e ∧
      (CoreArithmeticNs3364.depth sc m).τ = sc.τ ∧ (CoreArithmeticNs3364.depth sc m).G = sc.G ∧ (CoreArithmeticNs3364.depth sc m).lo = sc.lo ∧
      (CoreArithmeticNs3364.depth sc m).Y = sc.Y :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev ConvexMeasureNs884 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0

def ConvexMeasureNs884.ArtinGaloisNs2186 (g : CoreArithmeticNs2422) (m : ℕ) (a : ConvexMeasureNs884 L) : Prop :=
  ∀ τ, ConvexMeasureNs1910 m (a τ) ∧ g.CoreArithmeticNs2604 (a τ) ∧ ∀ k μ, a τ k μ ≤ 1

def sumDef_634 (m : ℕ) (a a' : ConvexMeasureNs884 L) : ℝ := ∑ τ, sumIntegralDef m (a τ) (a' τ)

def sumDef_566 (m : ℕ) (a : ConvexMeasureNs884 L) : ℝ := ∑ τ, IsPrimeSumIntegralNeZeroPred m (a τ)

def artinGaloisDef_168 (m : ℕ) (a a' : ConvexMeasureNs884 L) : ℝ := sumDef_634 m a a + sumDef_634 m a' a' - 2 * sumDef_634 m a a'

def ArtinGaloisNs2378 (w : Quantitative.CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (c : ℕ) (B : ℝ) (m : ℕ) (a : ConvexMeasureNs884 L) : Prop :=
  1 ≤ m ∧ m ≤ sc.n ∧ ∃ g : CoreArithmeticNs2422, w.ArtinGaloisNs1530 c sc g ∧ g.β * sc.T ≤ B ∧ ConvexMeasureNs884.ArtinGaloisNs2186 g m a

def ConvexMeasureNs1540 (w : Quantitative.CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (m q : ℕ) : Prop :=
  sc.Y ^ m * sc.lo ≤ q ∧ (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T

structure ArtinGaloisNs36 (w : Quantitative.CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (c : ℕ) (B : ℝ) where
  matrix_linear_exists_lem_470 : ConvexMeasureNs884 L → (q : ℕ) → [NeZero q] → (towerBound → convexMeasureDef_696 w.D q) → w.W.M.F
  eqv : ∀ {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L}, ArtinGaloisNs2378 w sc c B m a → ConvexMeasureNs1540 w sc m q → Eqv (matrix_linear_exists_lem_470 a q)
  coreArithmeticDef_824 : ∀ {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (X : towerBound → convexMeasureDef_696 w.D q), ArtinGaloisNs2378 w sc c B m a → ConvexMeasureNs1540 w sc m q →
    MatrixLinearNs1134 X → ConvexMeasureConeNs14 (matrix_linear_exists_lem_470 a q X)
  fix : ∀ {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (X : towerBound → convexMeasureDef_696 w.D q), ArtinGaloisNs2378 w sc c B m a → ConvexMeasureNs1540 w sc m q →
    MatrixLinearNs1134 X → ConvexMeasureConeNs2 X (matrix_linear_exists_lem_470 a q X)
  approx : ∀ {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (X : towerBound → convexMeasureDef_696 w.D q), ArtinGaloisNs2378 w sc c B m a → ConvexMeasureNs1540 w sc m q →
    MatrixLinearNs1134 X → w.ConvexMeasureNs14 (matrix_linear_exists_lem_470 a q X) sc.G sc.G (sc.e / sc.T ^ 2)
  zero : ∀ (q : ℕ) [NeZero q] (X : towerBound → convexMeasureDef_696 w.D q), matrix_linear_exists_lem_470 0 q X = 0
  prop_fld_2346 : ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → ConvexMeasureNs884 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, towerBound → convexMeasureDef_696 w.D (q i)) (κ : ν → ℝ≥0), (Fintype.card ν : ℝ) ≤ sc.T →
    (∀ i, ArtinGaloisNs2378 w sc c B m (a i)) → (∀ i, ConvexMeasureNs1540 w sc m (q i)) → (∀ i, MatrixLinearNs1134 (X i)) → (∀ i, κ i ≤ 1) →
    w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth sc m) (fun p => κ p.1 • a p.1 p.2) (fun i => w.artinGaloisDef_1058 1 (X i))
      (core_arithmetic_prop_lem_1546 Finset.univ fun i => κ i • matrix_linear_exists_lem_470 (a i) (q i) (X i))

end ArtinDedekindLSeries
