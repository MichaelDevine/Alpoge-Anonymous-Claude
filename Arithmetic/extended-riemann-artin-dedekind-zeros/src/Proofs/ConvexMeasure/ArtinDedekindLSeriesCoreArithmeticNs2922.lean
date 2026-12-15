module

public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticNs3832

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

structure CoreArithmeticNs2922 (c : ℕ) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ) : Prop where
  exp_eventually_lem_18 : ConvexMeasureNs326 c sc g
  prop_fld_696 : 100 ≤ z
  core_arithmetic_le_lem_4808 : z ≤ S
  prop_fld_548 : S ^ c ≤ sc.T
  inj_le_lem_42 : (sc.n : ℝ) ≤ z
  log_le_fld_60 : sc.n * Real.log sc.Y ≤ z
  core_arithmetic_ne_lem_180 : (g.K : ℝ) ≤ S
  exp_le_of_log_lem_10 : Real.exp (g.K * g.η) ≤ 2
  prop_fld_1322 : g.η ≤ (z ^ 3)⁻¹
  prop_fld_2206 : (g.β * sc.T) ^ c ≤ sc.G

def sumIntegralDef_12 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ)

def expDef_66 (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) : ℝ := sc.n * g.β * Real.exp (g.K * g.η)

def _root_.AnalyticZeroFree.WittSubspaceNs8.expSumDef {g : CoreArithmeticNs2422} (s : WittSubspaceNs8 g) : ℝ :=
  ∑ i ∈ Finset.range g.K, g.η * s.φ i * (s.f i * (g.β * Real.exp (i * g.η)))

structure Frame {σ : Type} [Fintype σ] (c : ℕ) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ) (N : ℕ)
    (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ) : Prop where
  card_le : (Fintype.card σ : ℝ) ≤ S
  convex_measure_le_lem_1188 : S ^ 20 ≤ N
  exp_le_lem_612 : (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ)
  tiles : ∀ α, g.CoreArithmeticNs2604 (a α)
  artin_galois_le_lem_504 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α
  log_le_fld_12 : ∀ α, Real.log (q α) ≤ z
  prop_fld_1414 : ∀ α, Ω α ∣ q α
  prop_fld_964 : ∀ α, sc.T ^ c * Ω α ≤ q α
  exp_le_fld_12 : ∀ α, (q α : ℝ) ≤ 2 * sc.T ^ c * Ω α

def primeProdPrimeDef_2 {σ : Type} [DecidableEq σ] {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ) (α : σ) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j => α ∈ A j), (Q j : ℕ)

variable (w : CombinatoricsGraphNs232)

def _root_.AnalyticZeroFree.CombinatoricsGraphNs232.IsZmodPrimeEqPred (P : Nat.Primes) (y z : w.A.M.F) : ℝ := (w.A.pl P).b y ((w.A.pl P).nu_2 z)

variable {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def _root_.AnalyticZeroFree.CombinatoricsGraphNs232.zmodDef_132 (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α))
    (X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) : w.A.M.F :=
  w.IsZmodEqPred2 (fun k : σ × Fin N => J k.1) X

def _root_.AnalyticZeroFree.CombinatoricsGraphNs232.core_arithmetic_eq_lem_2 (N : ℕ) (t : ℝ) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) : w.A.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A) fun k =>
    t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))

def zmodZmodDef_180 {σ : Type} [DecidableEq σ] {N : ℕ} {q q' CoreArithmeticNs3504 : σ → ℕ} (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) (E : ∀ k : σ × Fin N, towerBound → ZMod (CoreArithmeticNs3504 k.1))
    (X' : ∀ k : σ × Fin N, towerBound → ZMod (q' k.1)) : ∀ k : σ × Fin N, towerBound → ZMod (q k.1) :=
  fun k ω => if k.1 ∈ ch then X₁ k ω + ((E k ω).val : ZMod (q k.1)) + ((CoreArithmeticNs3504 k.1 * (X' k ω).val : ℕ) : ZMod (q k.1))
    else X₁ k ω

def _root_.AnalyticZeroFree.CombinatoricsGraphNs232.zmodDef_34 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q CoreArithmeticNs3504 : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (CoreArithmeticNs3504 α)] (ch : Finset σ) (X₁ : ∀ k : σ × Fin N, towerBound → ZMod (q k.1))
    (E : ∀ k : σ × Fin N, towerBound → ZMod (CoreArithmeticNs3504 k.1)) : w.A.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ ch) fun k =>
    IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k))

end ArtinDedekindLSeries
