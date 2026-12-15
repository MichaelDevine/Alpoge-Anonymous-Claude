module
public import Proofs.ConvexMeasure.MatrixLinearNs1650MatrixLinearEq
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2898ComputableEq18
import Proofs.ConvexMeasure.ConvexMeasureConeNs16ConeConvexMeasureCone

@[expose] public section
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p}

structure WittSubspaceNs1120 (D : ConvexMeasureNs90 W) where
  Z : (ℝ → ℝ≥0) → ∀ j, ConvexMeasureNs1340 W j
  val_fld_5902 : 7 ≤ p
  zero : ∀ γ E, CombinatoricsGraphNs812 p γ → MatrixLinearNs1134 E → Z γ 0 E = 0
  convex_measure_eq_lem_1910 : ∀ γ j, CombinatoricsGraphNs812 p γ → ConvexMeasureStruct116 (Z γ j)
  unit : ∀ γ j (β : (ZMod (p ^ j))ˣ) E, CombinatoricsGraphNs812 p γ → MatrixLinearNs1134 E → Z γ j (fun ω => β * E ω) = Z γ j E
  sh : ∀ γ (n j j' : ℕ) (i : Fin 2), CombinatoricsGraphNs812 p γ → j ≤ n → j' ≤ n → j ≤ j' + i →
    CoreArithmeticNs2898.PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((Z γ j).up n) ((Z γ j').up n)
  sum_ne_zero_of_abs_lem : ∀ γ j E, CombinatoricsGraphNs812 p γ → MatrixLinearNs1134 E → MatrixLinearExpansionNs (matrixDerivDef_4 W j E) (Z γ j E) (convexMeasureDef_818 D j (fun _ => γ) E)
  gram : ∀ γ γ' (n j j' : ℕ) E, CombinatoricsGraphNs812 p γ → CombinatoricsGraphNs812 p γ' → j ≤ n → j' ≤ n → MatrixLinearNs1134 E →
    tensorLiouvilleDef_126 ((Z γ j).up n E) ((Z γ' j').up n E) = (min j j' : ℕ) * primeIntegralPrimeDef p γ γ'
  mass : ∀ γ j E, CombinatoricsGraphNs812 p γ → MatrixLinearNs1134 E → tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (Z γ j E) = j * primeIntegralPrimeDef_2 p γ
  link : ∀ η l, MatrixLinearNs370.ConvexMeasureNs1122 p η l → coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p → ∀ (L : WittSubspaceNs138 D η l) j E, MatrixLinearNs1134 E → Z (convexMeasureDef_566 η l) j E = L.G j E

abbrev WittSubspaceNs1120.G {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) (γ : ℝ → ℝ≥0) (n j : ℕ) : ConvexMeasureNs1340 W n := (S.Z γ j).up n

variable [W.IsDense] {D : ConvexMeasureNs90 W}

theorem core_arithmetic_eq_lem_5154 (D : ConvexMeasureNs90 W) (hp : 7 ≤ p) : Nonempty (WittSubspaceNs1120 D) := by
  classical
  let A := fun γ (h : CombinatoricsGraphNs812 p γ) => (ConvexMeasureConeNs16.convex_measure_eq_lem_7686 D hp h).some
  let Z : (ℝ → ℝ≥0) → ∀ j, ConvexMeasureNs1340 W j := fun γ => if h : CombinatoricsGraphNs812 p γ then (A γ h).Z else fun _ _ => 0
  have eq : ∀ {γ} (h : CombinatoricsGraphNs812 p γ), Z γ = (A γ h).Z := fun h => dite_eq_left h
  exact ⟨{
    Z := Z
    val_fld_5902 := hp
    zero γ E h hE := eq h ▸ (A γ h).mvpoly_poly_eq_lem_20 hE
    convex_measure_eq_lem_1910 γ j h := eq h ▸ (A γ h).convex_measure_eq_lem_1910 j
    unit γ j β E h hE := eq h ▸ (A γ h).tensor_liouville_prop_lem_2 β hE
    sh γ n j j' i h := eq h ▸ (A γ h).mvpolyPolyDef_12 i
    sum_ne_zero_of_abs_lem γ j E h hE := eq h ▸ (A γ h).sum_ne_zero_of_abs_lem hE
    gram γ γ' n j j' E h h' hj hj' hE := by
      rw [eq h, eq h']
      exact (A γ h).matrixMatrixDef_4 (A γ' h') hj hj' hE
    mass γ j E h hE := eq h ▸ (A γ h).mass_2 hE
    link η l h hI L j E hE := eq (measurable_subset_lem hI) ▸ (A _ (measurable_subset_lem hI)).convex_measure_eq_of_zmod_lem_602 (ConvexMeasureConeNs16.core_arithmetic_prop_lem_1846 h hI L) hE }⟩

end PlacedTensorLiouville.MatrixLinearNs1650
