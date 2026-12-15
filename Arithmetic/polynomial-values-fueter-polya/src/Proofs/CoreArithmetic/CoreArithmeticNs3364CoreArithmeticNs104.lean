import Proofs.CoreArithmetic.EConvexMeasureNs412
import Proofs.CoreArithmetic.CoreArithmeticNs48DisjointExistsPred12
import Proofs.CoreArithmetic.PolynomialRingsNs34MatrixLinearNs1182
import Proofs.CoreArithmetic.GModWittSubspaceNs122

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34

structure CoreArithmeticNs104 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (n : ℕ) where
  S : ConvexMeasureNs412 d n
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  val_fld_6270 : ℝ
  val_fld_610 : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  k : ℕ

def matrix_linear_exists_lem_20 {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → convexMeasureDef_52) : τ → convexMeasureDef_52 := fun β ω => φ (fun α => Z α ω) β
def sumDef_428 {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) : σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
def CoreArithmeticNs82 {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'
def CombinatoricsGraphNs820 {A : MatrixLinearNs110} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_52) (pt : A.X q) (φ : (σ → ℤ) → σ → ℤ) (p δ : ℝ) : Prop :=
  ∃ g : SchemesCurvesNs400, MatrixLinearNs2764 (convexMeasureDef_90 g Z) (matrix_linear_exists_lem_20 φ Z) p ∧ dist (g • pt) pt ≤ δ

namespace CoreArithmeticNs104
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (K : CoreArithmeticNs104 d n)
def lam : ℝ := K.S.lam
def coreArithmeticDef_1504 (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ'
def ConvexMeasureNs408 (c : ℕ) (y : A.M.F) : Prop := A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y (c * K.ρ) ∧ d.D y ≤ c * K.D₀
def TensorLiouvilleNs118 (y : A.M.F) : Prop := ConvexMeasureNs2026.ConvexMeasureNs836 y K.ρ₀ ∧ d.D y ≤ K.D₁
def CoreArithmeticNs2922 (y : A.M.F) : Prop := A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y (K.Q ^ 10 * K.ρ) ∧ d.D y ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀
def CoreArithmeticNs3162 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_52) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop :=
  K.ConvexMeasureNs408 c y ∧ MatrixLinearCommNs K.S Z a y e (i * K.π) (c * K.μ)
def affineHeight {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, Heights.mass_2 n K.S.κ (fun j => a (α, j)) * z α

structure CoreArithmeticNs1444 : Prop where
  prop_fld_278 : 100 ≤ K.Q
  core_arithmetic_le_lem_538 : 0 < n
  inj_le_lem_42 : n ≤ K.Q
  combinatorics_graph_le_lem_480 : (K.Q : ℝ) ^ 60 ≤ K.J
  convex_measure_le_lem_2478 : (K.Q : ℝ) ^ 60 ≤ K.lam
  ackermannBound : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ K.S.κ' ∧ K.S.κ' ≤ 2 / 5 * K.lam ^ 2
  zmodDef_180 : 0 ≤ K.S.zmodDef_180 ∧ K.S.zmodDef_180 * (K.Q : ℝ) ^ 2 ≤ K.coreArithmeticDef_1504 60
  tr : K.S.mvpoly_poly_eq_lem_4 ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  coreArithmeticDef_2634 : 2 * K.S.c₀ * (K.S.CombinatoricsGraphNs470 : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 60 * K.ρ ≤ K.S.CombinatoricsGraphNs470 ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.S.AbelianHeightsNs490 ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  coreArithmeticDef_1400 : 0 ≤ K.S.coreArithmeticDef_1400 ∧ K.S.coreArithmeticDef_1400 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ
  exp_eventually_lem_18 : (K.Q : ℝ) ^ 60 * K.μ < K.S.W.card
  normDef_24 : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.val_fld_6270) ≤ K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) ≤ K.π
  IsSchemesCurvesNeZeroPred10 : 0 ≤ K.val_fld_6270 ∧ 0 ≤ K.S.artinGaloisDef_1300 ∧ K.val_fld_6270 + K.S.artinGaloisDef_1300 ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.val_fld_6270 ≤ K.val_fld_610 ∧ K.val_fld_610 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  sizes : K.val_fld_6270 ∈ K.S.sizes ∧ ∀ i : ℕ, i ≤ K.Q ^ 13 + 1 → K.val_fld_610 + i * K.L ∈ K.S.sizes
  coreArithmeticDef_804 : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀

def IsCardSumExistsPred18 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  (∀ α, z α ∈ K.S.sizes ∧ Sized2 (Z α) (z α) 0) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.TensorLiouvilleNs118 y ∧ K.CoreArithmeticNs3162 Z a y (K.coreArithmeticDef_1504 60) 100 1 ∧ d.D y ≤ K.affineHeight z a + K.coreArithmeticDef_1504 60 * K.lam * K.J
structure CoreArithmeticStruct466 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) : Prop where
  val_fld_160 : ConvexMeasureNs2086 Z z 0
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ δ, K.val_fld_6270 ≤ z δ
  card : Fintype.card σ ≤ K.Q ^ 15
  ne : α ≠ γ
  abelian_heights_eq_lem_3072 : z γ + K.val_fld_6270 ≤ z α
  card_eq_lem_318 : K.TensorLiouvilleNs118 y
  IsMvpolyPolyCoeffEventuallyPred : K.CoreArithmeticNs3162 Z a y (K.coreArithmeticDef_1504 60) 100 1
  absDef_184 : IsConvexMeasureLePred8 (fun j => a (α, j)) fun j => a (γ, j)
  sum : ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28
def ExpStruct8 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.CoreArithmeticStruct466 Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ u : ℕ, (u : ℝ) ≤ Real.exp K.J → K.CoreArithmeticNs3162 (convexMeasureDef_476 Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.coreArithmeticDef_1504 60)) 98 2) ∧
    K.S.ConvexMeasureNs2124 K.μ fun q => ∀ m : ℕ, dist ((A.pl q).nu_2 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0))
      ((A.pl q).nu_2 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h ((q : ℕ) ^ m))) ≤ m * K.coreArithmeticDef_1504 60
def ExpStruct30 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.CoreArithmeticStruct466 Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ s : ℕ, (s : ℝ) ≤ Real.exp (3 * K.J) →
      K.CoreArithmeticNs3162 (convexMeasureDef_476 Z α γ 1 (-(s : ℤ))) ((K.k : ℝ≥0) • a) (h s) (K.k * (2 * K.coreArithmeticDef_1504 60)) 98 2) ∧
    ∀ (s u G L : ℕ) (a₀ : ℤ), 0 < s → u ∣ s → 0 < L → ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      L * CoreArithmeticNs908.logSumDef_22 A u G ((h 0).step c) ((h s).step ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (h 0) + K.J
structure Std : Prop where
  num : K.CoreArithmeticNs1444
  prime_mem_lem_22 : K.IsCardSumExistsPred18
  step : K.ExpStruct8
  con : K.ExpStruct30
end CoreArithmeticNs104

def coreArithmeticDef_784 (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2
open Classical in
def coreArithmeticDef_1970 (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image fun i : ℕ => coreArithmeticDef_784 J t Q + i * (J / (Q : ℝ) ^ 13))
def coreArithmeticDef_2936 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (b : ℕ) (J t : ℝ) (Q : ℕ) : CoreArithmeticNs104 d n where
  S := S
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  val_fld_6270 := t ^ 2
  val_fld_610 := coreArithmeticDef_784 J t Q
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := ⌊t ^ (b + 16)⌋₊
  k := Q ^ 122
structure CoreArithmeticNs228 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (b C : ℕ) (J t : ℝ) (Q : ℕ) : Prop where
  num : CombinatoricsGraphNs S b J t
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ContainsSpecialLinear n b C S.c₀ J t
  prop_fld_278 : 100 ≤ Q
  core_arithmetic_le_lem_538 : 0 < n
  inj_le_lem_42 : n ≤ Q
  prop_fld_270 : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = coreArithmeticDef_1970 J t Q

end Arithmetic2.E.CoreArithmeticNs3364
