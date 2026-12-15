module
public import Proofs.ConvexMeasure.ConeZmod324
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

abbrev AbsAbsStruct (r : ℕ) : Type := Fin (r + 1) → ℕ → ℝ → ℝ≥0

def matrixDef_820 {R : Type*} [CommRing R] (r : ℕ) (s : R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => ((l : ℕ).choose i : R) * s ^ ((l : ℕ) - i)

def sumDef_528 {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) : Fin (r + 1) → R :=
  (matrixDef_820 r s).mulVec Z

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}

def zmodZmodDef_46 {r : ℕ} (S : WittSubspaceNs1120 D) (n : ℕ) (a : AbsAbsStruct r) (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) (v : ℤ) : W.M.F :=
  AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a fun ω => sumDef_528 (v : ZMod (p ^ n)) (Z ω)

def zmodDef_228 {r : ℕ} (S : WittSubspaceNs1120 D) (n : ℕ) (a : AbsAbsStruct r) (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) : W.M.F :=
  AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (a ∘ Fin.rev) Z

abbrev Node2 : Type := Option ℤ

def Node2.IsSubmoduleIffPred (p : ℕ) : Node2 → OnePoint (ZMod p)
  | none => OnePoint.infty
  | some v => OnePoint.some (v : ZMod p)

def IsAbsZmodPropPred8 {r : ℕ} (S : WittSubspaceNs1120 D) (n : ℕ) (a : AbsAbsStruct r) (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) : Node2 → W.M.F
  | none => zmodDef_228 S n a Z
  | some v => zmodZmodDef_46 S n a Z v

def IsConvexMeasureEqPred56 {r : ℕ} (n : ℕ) (a : AbsAbsStruct r) : Prop := ∀ i, AnalyticZeroFree.ConvexMeasureNs1910 n (a i)

def ConvexMeasureNs1216 (p : ℕ) {r : ℕ} (a : AbsAbsStruct r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ matrix_linear_eq_lem_80 p, a i.succ j μ ≤ a i.castSucc j μ

def IsConvexMeasureLePred114 (p : ℕ) {r : ℕ} (a : AbsAbsStruct r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ matrix_linear_eq_lem_80 p, a i.castSucc j μ ≤ a i.succ j μ

def IsConvexMeasureLePred148 (p : ℕ) {r : ℕ} (a : AbsAbsStruct r) : Prop :=
  ConvexMeasureNs1216 p a ∧ ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ matrix_linear_eq_lem_80 p, a i.castSucc (j + 1) μ ≤ a i.succ j μ

def IsPrimeLePred16 (p : ℕ) {r : ℕ} (g : ℝ → ℝ≥0) (a : AbsAbsStruct r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ matrix_linear_eq_lem_80 p, a i.castSucc j μ ≤ a i.succ j μ + g μ

def primeSumPrimeDef (p n : ℕ) [Fact p.Prime] {r : ℕ} (a b : AbsAbsStruct r) : ℝ := ∑ i, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a i) (b i)

def primePrimeDef_12 (p n : ℕ) [Fact p.Prime] {r : ℕ} (a b : AbsAbsStruct r) : ℝ := primeSumPrimeDef p n a (b ∘ Fin.rev)

def sumPrimeDef_8 (p n : ℕ) [Fact p.Prime] {r : ℕ} (a : AbsAbsStruct r) : ℝ := ∑ i, AnalyticZeroFree.Cone.mass_2 p n (a i)

def rho (r : ℕ) (i : Fin (r + 1)) : ℝ := (r : ℝ) / 2 - i

def sumPrimeDef_10 (p n : ℕ) [Fact p.Prime] {r : ℕ} (a : AbsAbsStruct r) : ℝ :=
  2 * ∑ i, rho r i * ∑ j ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => μ.toNNReal)

def convexMeasureDef_56 (r n : ℕ) (γ : ℝ → ℝ≥0) : AbsAbsStruct r := fun i => (r - (i : ℕ)) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n γ

def artinGaloisDef_1596 (r n : ℕ) (γ : ℝ → ℝ≥0) : AbsAbsStruct r := fun _ => r • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n γ

def IsConvexMeasureEqZeroPred4 {r : ℕ} (n : ℕ) (c : Fin (r + 1) → ℕ → ℝ≥0) : Prop :=
  (∀ i, Antitone (c i)) ∧ ∀ i j, n ≤ j → c i j = 0

def convexMeasureDef_830 {r : ℕ} (c : Fin (r + 1) → ℕ → ℝ≥0) (U : Set ℝ) : AbsAbsStruct r := fun i j => c i j • PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U

def convexMeasureDef_4 {r : ℕ} (n : ℕ) (c : Fin (r + 1) → ℕ → ℝ≥0) : Fin (r + 1) × Fin n → ℝ≥0 :=
  fun q => c q.1 q.2 - c q.1 (q.2 + 1)

end ArtinDedekindLSeries.ConvexMeasureNs188

