import Proofs.CoreArithmetic.GModWittSubspaceNs122Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleBasicConvexMeasureNs1682
import Proofs.CoreArithmetic.CoreArithmeticNs2860LogSum28
import Proofs.CoreArithmetic.CoreArithmeticNs3958ComplexAnalyticStruct8

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

structure CombinatoricsGraphNs514 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (n : ℕ) where
  level : CoreArithmeticNs1672 d n
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  val_fld_3760 : ℝ
  val_fld_486 : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  k : ℕ

def coreArithmeticDef_2882 {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → convexMeasureDef_228) : τ → convexMeasureDef_228 :=
  fun β ω => φ (fun α => Z α ω) β

def coreArithmeticDef_1782 {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ)
    (v : σ → ℤ) : σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0

def IsPrimeInjNePred {B σ : Type} (top bot : B → σ) : Prop :=
  Function.Injective top ∧ ∀ β β', top β ≠ bot β'

def CoreArithmeticNs650 {A : MatrixLinearNs110} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_228)
    (pt : A.X q) (φ : (σ → ℤ) → σ → ℤ) (p δ : ℝ) : Prop :=
  ∃ g : SchemesCurvesNs400, IsConvexMeasureExistsPred96 (convexMeasureDef_894 g Z) (coreArithmeticDef_2882 φ Z) p ∧ dist (g • pt) pt ≤ δ

namespace CombinatoricsGraphNs514
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (K : CombinatoricsGraphNs514 d n)

def coreArithmeticDef_152 : ℝ := K.level.lam

def mvpolyPolyFinrankDef (i : ℕ) : ℝ := K.level.lam / (K.Q : ℝ) ^ i

def coreArithmeticDef_2540 : ℝ := K.J / (K.Q : ℝ) ^ 13

def coreArithmeticDef_1074 : ℝ := √K.level.κ'

def CoreArithmeticNs656 (c : ℕ) (y : A.M.F) : Prop :=
  A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y (c * K.ρ) ∧ d.D y ≤ c * K.D₀

def CoreArithmeticNs540 (y : A.M.F) : Prop := ConvexMeasureNs2026.ConvexMeasureNs836 y K.ρ₀ ∧ d.D y ≤ K.D₁

def PolynomialRingsNs1056 (y : A.M.F) : Prop :=
  A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y (K.Q ^ 10 * K.ρ) ∧ d.D y ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀

def CoreArithmeticNs3568 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_228) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop :=
  K.CoreArithmeticNs656 c y ∧ CoreArithmeticNs3958.CoreArithmeticNs2784 K.level Z a y e (i * K.π) (c * K.μ)

def logHeightFinrankDef_6 {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, Heights.mass_2 n K.level.κ (fun j => a (α, j)) * z α

structure CombinatoricsGraphNs1010 : Prop where
  prop_fld_278 : 100 ≤ K.Q
  core_arithmetic_le_lem_538 : 0 < n
  inj_le_lem_42 : n ≤ K.Q
  combinatorics_graph_le_lem_480 : (K.Q : ℝ) ^ 60 ≤ K.J
  prop_fld_492 : (K.Q : ℝ) ^ 60 ≤ K.coreArithmeticDef_152
  artinGaloisDef_72 : K.coreArithmeticDef_152 ^ 2 / 3 ≤ K.level.κ ∧ K.level.κ ≤ K.level.κ' ∧
    K.level.κ' ≤ 2 / 5 * K.coreArithmeticDef_152 ^ 2
  prop_fld_1426 : 0 ≤ K.level.coreArithmeticDef_684 ∧ K.level.coreArithmeticDef_684 * (K.Q : ℝ) ^ 2 ≤ K.mvpolyPolyFinrankDef 60
  trace : K.level.coreArithmeticDef_2036 ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.level.η ≤ 1 / (K.Q : ℝ) ^ 60
  matrix_linear_le_lem_536 : 2 * K.level.schemesCurvesDef_788 * (K.level.core_arithmetic_le_lem_1038 : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 60 * K.ρ ≤ K.level.core_arithmetic_le_lem_1038 ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.level.abelianHeightsDef_622 ∧
      K.J ≤ K.D₀ ∧
    K.coreArithmeticDef_152 ≤ K.ρ
  coreArithmeticDef_1400 : 0 ≤ K.level.coreArithmeticDef_304 ∧ K.level.coreArithmeticDef_304 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.level.η * K.μ
  exp_eventually_lem_18 : (K.Q : ℝ) ^ 60 * K.μ < K.level.IsDisjointAbsPrimeEventuallyPred.card
  normDef_24 : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.val_fld_3760) ≤ K.π ∧
    (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.val_fld_5290 - K.val_fld_3760) ≤ K.π
  abelian_heights_le_lem_248 : 0 ≤ K.val_fld_3760 ∧ 0 ≤ K.level.val_fld_5290 ∧ K.val_fld_3760 + K.level.val_fld_5290 ≤ K.J / (K.Q
      : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.val_fld_3760 ≤ K.val_fld_486 ∧ K.val_fld_486 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  abs_lt_lem_514 : K.val_fld_3760 ∈ K.level.sizes ∧
    ∀ i : ℕ, i ≤ K.Q ^ 13 + 1 → K.val_fld_486 + i * K.coreArithmeticDef_2540 ∈ K.level.sizes
  contNormDef : ∀ P ∈ K.level.IsDisjointAbsPrimeEventuallyPred, K.coreArithmeticDef_152 ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀

def CardSumStruct6 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_228) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
    (∀ α, z α ∈ K.level.sizes ∧ NormAbsStruct (Z α) (z α) 0) → Fintype.card σ ≤ K.Q ^ 15 →
    ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
    ∃ y, K.CoreArithmeticNs540 y ∧ K.CoreArithmeticNs3568 Z a y (K.mvpolyPolyFinrankDef 60) 100 1 ∧
      d.D y ≤ K.logHeightFinrankDef_6 z a + K.mvpolyPolyFinrankDef 60 * K.coreArithmeticDef_152 * K.J

structure CoreArithmeticStruct166 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_228) (z : σ → ℝ)
    (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) : Prop where
  val_fld_160 : IsConvexMeasureLePred44 Z z 0
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ δ, K.val_fld_3760 ≤ z δ
  card : Fintype.card σ ≤ K.Q ^ 15
  ne : α ≠ γ
  abelian_heights_eq_lem_3072 : z γ + K.val_fld_3760 ≤ z α
  card_eq_lem_318 : K.CoreArithmeticNs540 y
  rep : K.CoreArithmeticNs3568 Z a y (K.mvpolyPolyFinrankDef 60) 100 1
  abs_lt_lem_508 : IsConvexMeasureLePred8 (fun j => a (α, j)) fun j => a (γ, j)
  sum_le : ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28

def ExpStruct2 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_228) (z : σ → ℝ) (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.CoreArithmeticStruct166 Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ u : ℕ, (u : ℝ) ≤ Real.exp K.J →
      K.CoreArithmeticNs3568 (convexMeasureDef_582 Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.mvpolyPolyFinrankDef 60)) 98 2)
          ∧
    K.level.CoreArithmeticNs3990 K.μ fun q => ∀ m : ℕ, dist ((A.pl q).nu_2 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0))
      ((A.pl q).nu_2 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h ((q : ℕ) ^ m))) ≤ m * K.mvpolyPolyFinrankDef 60

def ExpStruct16 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_228) (z : σ → ℝ) (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.CoreArithmeticStruct166 Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ s : ℕ, (s : ℝ) ≤ Real.exp (3 * K.J) →
      K.CoreArithmeticNs3568 (convexMeasureDef_582 Z α γ 1 (-(s : ℤ))) ((K.k : ℝ≥0) • a) (h s)
        (K.k * (2 * K.mvpolyPolyFinrankDef 60)) 98 2) ∧
    ∀ (s u G L : ℕ) (a₀ : ℤ), 0 < s → u ∣ s → 0 < L → ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      L * CoreArithmeticNs2860.logSumDef_28 A u G ((h 0).step c) ((h s).step ((c : ℝ) - G * K.k)) ≤
        K.k * d.D y - d.D (h 0) + K.J

structure CombinatoricsGraphNs192 : Prop where
  core_arithmetic_eq_lem_8706 : K.CombinatoricsGraphNs1010
  core_arithmetic_prop_lem_2318 : K.CardSumStruct6
  witt_subspace_prop_lem_460 : K.ExpStruct2
  combinatorics_graph_prop_lem_1380 : K.ExpStruct16

end CombinatoricsGraphNs514

def coreArithmeticDef_752 (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2

open Classical in
def coreArithmeticDef_2370 (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image
    fun i : ℕ => coreArithmeticDef_752 J t Q + i * (J / (Q : ℝ) ^ 13))

def coreArithmeticDef_2792 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) (b : ℕ) (J t : ℝ) (Q : ℕ)
    :
    CombinatoricsGraphNs514 d n where
  level := S
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  val_fld_3760 := t ^ 2
  val_fld_486 := coreArithmeticDef_752 J t Q
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := ⌊t ^ (b + 16)⌋₊
  k := Q ^ 122

structure CoreArithmeticNs490 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) (b C : ℕ) (J t : ℝ)
    (Q : ℕ) : Prop where
  num : CardStruct30 S b J t
  matrix_linear_mem_of_mvpoly_poly_lem_134 : LogStruct44 n b C S.schemesCurvesDef_788 J t
  prop_fld_278 : 100 ≤ Q
  core_arithmetic_le_lem_538 : 0 < n
  inj_le_lem_42 : n ≤ Q
  prop_fld_270 : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = coreArithmeticDef_2370 J t Q

end ExplicitBounds.CoreArithmeticNs3364
