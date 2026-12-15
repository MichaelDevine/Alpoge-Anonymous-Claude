module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart53
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (ConvexMeasureExactNs2 core_arithmetic_prop_lem_2 exp_le_of_measurable_lem absDef_484)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

section MatrixLinearNs1846
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
open Classical in
def IsConvexMeasureExistsPred82 {k : ℕ} (c : Fin k → ℤ) (z : Fin k → M.F) (s : ℤ) : M.F :=
  convexMeasureDef_844 p (Finset.univ.image fun i => ((c i : K) : OnePoint K))
    (fun v => if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0)
    ((s : K) : OnePoint K)
end MatrixLinearNs1846

def convexMeasureDef_106 : Fin 3 → ℕ := ![0, 2, 3]
def convexMeasureDef_858 (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def convexMeasureDef_912 (η l : ℝ) : ℝ≥0 := (polynomial_rings_prop_lem_12 η l).toNNReal
def zmodDef_76 (η l : ℝ) : ℝ≥0 := (lo η l).toNNReal
def mvpolyPolyDef_42 {m : ℕ} (E₁ E₂ : towerBound → ZMod m) (s : ℤ) : towerBound → ZMod m := fun ω => E₁ ω + (s : ZMod m) * E₂ ω
def primeDef_64 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (α : ℝ) (x y : X) : X :=
  (1 - α).toNNReal • x ⊞₂ α.toNNReal • y

variable {p : ℕ} [Fact p.Prime] [NeZero p]
structure TowerConstants (W : primeZmodDef_40 p) (n : ℕ) (lam η : ℝ) where
  G : ℕ → (towerBound → ZMod (p ^ n)) → W.M.F
  q : ℕ → (towerBound → ZMod (p ^ n)) → W.M.F
  f : ℕ → (towerBound → ZMod (p ^ n)) → W.M.F
  convex_measure_eq_zero_lem_32 : ∀ E, MatrixLinearNs1134 E → G 0 E = 0
  convex_measure_le_lem_3974 : ∀ j ≤ n, ConvexMeasureStruct116 (G j)
  prop_fld_906 : ∀ j ≤ n, Le (G j) (G j)
  prop_fld_650 : ∀ j ≤ n, ∀ E, MatrixLinearNs1134 E → G j (fun ω => -E ω) = G j E
  zmod_le_fld : ∀ j ≤ n, ∀ E E', MatrixLinearNs1134 E → MatrixLinearNs1134 E' → (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) →
    G j E = G j E'
  convex_measure_prop_lem_922 : ∀ j ≤ n, Le (G j) (IsMvpolyPolyIdealEqZeroPred12 W)
  prop_fld_1926 : ∀ j ≤ n, ∀ E, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (G j E) ^ 2 = j * absDef_16 η ∧ ConvexMeasureExactNs2 (G j E)
  convex_measure_prop_lem_406 : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, ConvexMeasureStruct116 fun E => primeDef_64 α (G j E) (G (j + 1) E)
  zmod_eq_lem_122 : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, Le (fun E => primeDef_64 α (G j E) (G (j + 1) E)) (IsMvpolyPolyIdealEqZeroPred12 W)
  core_arithmetic_le_of_zmod_lem_14 : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ E, MatrixLinearNs1134 E → ConvexMeasureExactNs2 (primeDef_64 α (G j E) (G (j + 1) E)) ∧
    norm_integral_eq_of_measurable_lem (primeDef_64 α (G j E) (G (j + 1) E)) ^ 2 ≤ (j + 1) * absDef_16 η ∧
    dist (primeDef_64 α (G j E) (G (j + 1) E)) (G (j + 1) E) ^ 2 = (1 - α) ^ 2 * absDef_16 η
  prop_fld_360 : ∀ j < n, ConvexMeasureStruct116 (q j)
  core_arithmetic_eq_lem_5852 : ∀ j < n, Le (q j) fun E => convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W E
  prop_fld_494 : ∀ j < n, ∀ E, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (q j E) ≤ 2 * lam * √(n + 1)
  convex_measure_eq_lem_4822 : ∀ j < n, ConvexMeasureStruct116 (f j)
  val_le_lem_24 : ∀ j < n, Le (f j) (IsMvpolyPolyIdealEqZeroPred12 W)
  log_lt_fld : ∀ j < n, ∀ E, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (f j E) ^ 2 = Real.log p + j * absDef_16 η
  prop_fld_890 : ∀ j < n, ∀ E₁ E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) → ConvexMeasureExactNs2 (q j E₁ ⊞₂ convexMeasureDef_912 η lam • G j E₂)
  prop_fld_334 : ∀ j < n, ∀ E₁ E₂ (s s' : ℤ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) → (p : ℤ) ∣ s - s' →
    q j (mvpolyPolyDef_42 E₁ E₂ s) ⊞₂ convexMeasureDef_912 η lam • G j E₂ = q j (mvpolyPolyDef_42 E₁ E₂ s') ⊞₂ convexMeasureDef_912 η lam • G j E₂
  core_arithmetic_prop_lem_3838 : ∀ j < n, ∀ (r : (towerBound → ZMod (p ^ n)) → W.M.F), r = f j ∨ r = G (j + 1) →
    ∀ E₁ E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
    let x := fun v : Fin 3 => lam.toNNReal • r (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) ⊞₂ lam.toNNReal • G j E₂
    let u := IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) x 6
    ConvexMeasureConeNs14 u ∧ core_arithmetic_prop_lem_2 W (convexMeasureDef_858 η lam) u = q j (mvpolyPolyDef_42 E₁ E₂ 6) ⊞₂ convexMeasureDef_912 η lam • G j E₂ ∧
    ∀ {Δ : Type} (Z : towerBound → Δ) (y : Fin 3 → W.M.F), Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z → (∀ v, ConvexMeasureConeNs2 Z (y v)) →
      IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) y 6
  prop_fld_464 : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ E, MatrixLinearNs1134 E →
    ConvexMeasureConeNs14 (exp_le_of_measurable_lem W lam.toNNReal (fun E' => ρ • q j E') E) ∧
    dist (exp_le_of_measurable_lem W lam.toNNReal (fun E' => ρ • q j E') E) (lam.toNNReal • G (j + 1) E) ^ 2 ≤
      lam ^ 2 / ρ
  prop_fld_1330 : ∀ j < n, ∀ ϱ : ℝ≥0, lam ≤ ϱ → ∀ E E', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') →
    absDef_484 E (lam.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_42 E E' p) ⊞₂ ϱ • G j E') = lam.toNNReal • f j E
  core_arithmetic_prop_of_exp_lem_12 : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) (α : ℝ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → 2 * Real.exp (absDef_16 η) / k ≤ α → α ≤ 1 →
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
    let x := fun v : Fin k =>
      zmodDef_76 η lam • (primeDef_64 α (G j (mvpolyPolyDef_42 E₁ E₂ (c v))) (G (j + 1) (mvpolyPolyDef_42 E₁ E₂ (c v))) ⊞₂ G j E₂)
    (∀ v, (k * norm_integral_eq_of_measurable_lem (x v)) ^ 2 - norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred82 p c x s) ^ 2 ≤ 2 * k * lo η lam * (polynomial_rings_prop_lem_12 η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * zmodDef_76 η lam)⁻¹ • IsConvexMeasureExistsPred82 p c x s)
      (primeDef_64 (α - 1 / k) (G j (mvpolyPolyDef_42 E₁ E₂ s)) (G (j + 1) (mvpolyPolyDef_42 E₁ E₂ s)) ⊞₂
        primeDef_64 (1 / k) (G j E₂) (G (j + 1) E₂)) ≤
        η * √(2 * absDef_16 η) / k
  core_arithmetic_le_lem_6334 : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
    dist (IsConvexMeasureExistsPred82 p c (fun v => q j (mvpolyPolyDef_42 E₁ E₂ (c v)) ⊞₂ convexMeasureDef_912 η lam • G j E₂) s)
      ((k : ℝ≥0) • (q j (mvpolyPolyDef_42 E₁ E₂ s) ⊞₂ convexMeasureDef_912 η lam • G j E₂)) ≤ 7 * lam * √(absDef_16 η)

def TowerConstants.PolynomialRingsNs2238 {W : primeZmodDef_40 p} {n : ℕ} {lam η : ℝ} (T : TowerConstants W n lam η) (j : ℕ) (α : ℝ)
    (E : towerBound → ZMod (p ^ n)) : W.M.F := primeDef_64 α (T.G j E) (T.G (j + 1) E)

structure ConvexMeasureIncNs (CoreArithmeticNs632 : primeZmodDef_40 p) (n : ℕ) (lam η : ℝ) where
  W : primeZmodDef_40 p
  [dense : W.IsDense]
  φ : W.M.toCoreArithmeticNs170.Hom CoreArithmeticNs632.M.toCoreArithmeticNs170
  matrixLinearDef_900 : ∀ S : W.M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := CoreArithmeticNs632.M) (φ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S
  convex_measure_eq_lem_3386 : ∀ (g : convexMeasureDef_312) (y : W.M.F), ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ matrixLinearDef_900 (g • y) = g • ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ matrixLinearDef_900 y
  prop_fld_184 : ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.CombinatoricsGraphNs34 → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ matrixLinearDef_900 (W.F x) = CoreArithmeticNs632.F x
  T : TowerConstants W n lam η
attribute [instance] ConvexMeasureIncNs.dense
def ConvexMeasureIncNs.convexMeasureDef_4 {CoreArithmeticNs632 : primeZmodDef_40 p} {n : ℕ} {lam η : ℝ} (S : ConvexMeasureIncNs CoreArithmeticNs632 n lam η) (y : S.W.M.F) : CoreArithmeticNs632.M.F :=
  ConvexMeasureNs826.matrix_linear_prop_lem_2170 S.φ S.matrixLinearDef_900 y

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
