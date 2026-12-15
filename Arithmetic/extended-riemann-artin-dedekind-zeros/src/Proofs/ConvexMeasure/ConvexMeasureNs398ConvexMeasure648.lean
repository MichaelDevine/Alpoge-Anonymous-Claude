module

public import Proofs.ConvexMeasure.CutOutInWeightLogExpLe
public import Proofs.ConvexMeasure.CoreArithmeticNs32PrimeZmod54

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

variable (h η β : ℝ) (r : ℕ) (k₀ : ℤ)

def convexMeasureDef_648 : ℝ≥0 := Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r)

def convexMeasureDef_458 (i l : ℕ) : AbelianHeightsNs136 := fun j k =>
  (((convexMeasureDef_68 β r - l : ℕ) : ℝ≥0) * IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) j k + mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) j k) /
    (((convexMeasureDef_68 β r - l : ℕ) : ℝ≥0) + 2 * r)

def convexMeasureDef_680 (i l : ℕ) : ℕ → ℝ → ℝ≥0 := (convexMeasureDef_458 h η β r k₀ i l).convex_measure_eq_lem_2594 h η

open Classical in
def IsConvexMeasureLtPred18 : ℕ → ℝ → ℝ≥0 :=
  AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => if j < r ∧ IsSumLePred60 η k₀ k then 1 else 0) h η

def CoreArithmeticNs3722 (sc : CoreArithmeticNs3364) (h_step_hyp_43606 US : ℝ) (MatrixLinearNs900 Q : ℕ) : Prop :=
  (4 : ℝ) ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900 ∧ h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 ∧ Real.log MatrixLinearNs900 ≤ US ∧
    2 * Real.log MatrixLinearNs900 ≤ sc.T ^ (1 / 1000 : ℝ) ∧ 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q

def convexMeasureDef_834 (Φ : Type) (Q : ℕ) :
    CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => Q) ≃ (Φ × Fin (r + 1) → CoreArithmeticNs2200.Box fun _ : Unit × Fin (convexMeasureDef_68 β r + 1) => Q) where
  toFun X α b := X (α, b.2)
  invFun Y x := Y x.1 ((), x.2)
  left_inv _ := rfl
  right_inv _ := rfl

def IsConvexMeasureEqPred32 (sc : CoreArithmeticNs3364) : ℕ := ⌈convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2⌉₊ + 2

def core_arithmetic_eq_lem_17920 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {MatrixLinearNs900 : ℕ} [NeZero MatrixLinearNs900] (Q : ℕ) [NeZero Q]
    (J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 (convexMeasureDef_680 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1)) :
    ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Unit × Fin (convexMeasureDef_68 β r + 1) => Q) :=
  PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_68 (0, 1) (convexMeasureDef_648 h β r) (IsConvexMeasureEqPred32 h β r sc) fun v =>
    ConvexMeasureNs1988.smul ((convexMeasureDef_276 β r : ℝ≥0)⁻¹)
      (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (convexMeasureDef_68 β r + 1) => Q) (some (primeDef_168 v)) (2 * r : ℝ≥0)
        (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : Unit × Fin (convexMeasureDef_68 β r + 1) => MatrixLinearNs900) (2 * r : ℝ≥0) fun b => J (α, b.2)))

open Classical in
def primeZmodDef_2 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (n i : ℕ) (P : Nat.Primes)
    (E : towerBound → Unit × Fin (convexMeasureDef_68 β r + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  (((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r)⁻¹ •
    zmodDef_6 (P : ℕ) (Finset.univ.image fun v : Fin 3 => Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 v)))
      (CoreArithmeticNs32.zmodPrimeZmodDef_4 (w := w) P n primeDef_168 (fun v => some (primeDef_168 v)) (convexMeasureDef_648 h β r) (fun _ => (convexMeasureDef_276 β r : ℝ≥0)⁻¹)
        (fun _ => (2 * r : ℝ≥0)) (fun _ b => convexMeasureDef_680 h η β r k₀ i (b.2 : ℕ)) E)
      (CoreArithmeticNs32.primeZmodDef_54 (P : ℕ) (0, 1))

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398
