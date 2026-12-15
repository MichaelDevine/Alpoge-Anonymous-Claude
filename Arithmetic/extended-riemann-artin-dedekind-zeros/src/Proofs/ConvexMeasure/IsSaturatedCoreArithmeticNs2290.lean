module

public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.IsSaturated
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}

structure CoreArithmeticNs2290 (p n : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : Prop where
  measurable : Measurable f
  le : ∀ μ, f μ ≤ n
  prop_fld_1660 : ∀ μ, μ ∉ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) → f μ = 0
  val_fld_3798 : Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) ⊆ matrix_linear_eq_lem_80 p

def propIndicator (f : ℝ → ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ => if j < f μ then 1 else 0

def zmodDef_272 {m : ℕ} (c : Fin (m + 1) → ℕ) (f : ℝ → ℕ) : AbsAbsStruct m := fun i => c i • propIndicator f

def primeDef_168 (p : ℕ) : Finset (OnePoint (ZMod p)) := by
  classical
  exact {Node2.IsSubmoduleIffPred p (some (-1)), Node2.IsSubmoduleIffPred p (some (-2)), Node2.IsSubmoduleIffPred p none}

def primeDef_210 (S : WittSubspaceNs1120 D) (n : ℕ) {q : ℕ} (t₁ t₂ t₃ : AbsAbsStruct q) (Z : towerBound → Fin (q + 1) → ZMod (p ^ n)) :
    OnePoint (ZMod p) → W.M.F := by
  classical
  exact fun v => if v = Node2.IsSubmoduleIffPred p none then IsAbsZmodPropPred8 S n t₃ Z none
    else if v = Node2.IsSubmoduleIffPred p (some (-2)) then IsAbsZmodPropPred8 S n t₂ Z (some (-2)) else IsAbsZmodPropPred8 S n t₁ Z (some (-1))

def core_arithmetic_eq_lem_134 (S : WittSubspaceNs1120 D) (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (f : ℝ → ℕ) (Z : towerBound → Fin (m + 1) → ZMod (p ^ n)) : W.M.F :=
  ϖ⁻¹ • zmodDef_6 p (primeDef_168 p)
    (primeDef_210 S n (ϖ • zmodDef_272 (fun i => 3 * (m - i)) f) (ϖ • zmodDef_272 (fun i => 3 * (m - i)) f)
      (ϖ • zmodDef_272 (fun i => 4 * (m - i + k)) f) Z) (Node2.IsSubmoduleIffPred p (some 0))

def CoreArithmeticNs1482 (r m k : ℕ) (f : ℝ → ℕ) : AbsAbsStruct m :=
  fun i j μ => if (i : ℕ) + j < f μ then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0

def IsPolynomialRingsExistsPred124 (r : ℕ) (f : ℝ → ℕ) : AbsAbsStruct r :=
  fun i j μ => if j < f μ then ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ) : ℕ) : ℝ≥0) else 0

def core_arithmetic_eq_lem_18000 (r k : ℕ) {m : ℕ} (a : AbsAbsStruct m) : AbsAbsStruct r :=
  fun i j μ => if h : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m then a ⟨(i : ℕ) - k, by omega⟩ j μ else 0

def convexMeasureDef_206 (r k : ℕ) (f : ℝ → ℕ) : AbsAbsStruct r :=
  fun i j μ => (Finset.range (k + 1)).sup fun k' => core_arithmetic_eq_lem_18000 r k' (CoreArithmeticNs1482 r (r - k') k' f) i j μ

def core_arithmetic_prop_lem_12 (r k m : ℕ) {R : Type*} [CommRing R] (Z : Fin (r + 1) → R) : Fin (m + 1) → R :=
  fun l => if h : (l : ℕ) + k ≤ r then ((((l : ℕ) + k).choose k : ℕ) : R) * Z ⟨(l : ℕ) + k, by omega⟩ else 0

end ArtinDedekindLSeries.IsSaturated
