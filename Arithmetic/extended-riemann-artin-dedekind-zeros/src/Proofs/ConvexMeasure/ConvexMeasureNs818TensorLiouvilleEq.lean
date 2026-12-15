module

public import Proofs.ConvexMeasure.ConvexMeasureNs818ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart34
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart36
import Proofs.ConvexMeasure.ConvexMeasureNs1874ConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1600MatrixLinearEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs818
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34 ConvexMeasureNs1874
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} {d : ConvexMeasureNs552 a b}
  {X Y : ConvexMeasureNs34 a} {X' : ConvexMeasureNs34 b} (Φ : TensorLiouvilleUltraNs Y 0) {B : ConvexMeasureNs1978 X'} {γ : ConvexMeasureNs884 (p := p)}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem tensor_liouville_eq_lem_366 {x x' z : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 x'))
    (hz : FilteredRingGrading.WittSubspacePointsNs4 x x' z) (t : ℝ≥0) : d.convexMeasureDef_370 (z ⊞₂ t • x) = d.convexMeasureDef_370 z ⊞₂ t • d.convexMeasureDef_370 x := by
  have k := (convex_measure_eq_lem_402 d.toConvexMeasureNs2184 h hz).2.1
  simp only [ConvexMeasureNs552.convexMeasureDef_370] at k ⊢
  rw [convex_measure_eq_lem_5672 _ (le_of_eq (by rw [convex_measure_eq_lem_6384, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, k])), convex_measure_eq_lem_6384]
theorem convex_measure_eq_lem_1858 {Y' : ConvexMeasureNs34 b} (hY : d.CoreArithmeticNs3616 Y Y') :
    d.convexMeasureDef_370 Φ.matrixLinearDef_486 = d.convexMeasureDef_370 Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.h 0 := by
  rw [TensorLiouvilleUltraNs.matrixLinearDef_486, tensor_liouville_eq_lem_366 hY.polynomial_rings_prop_lem_2038.symm
    (convex_measure_eq_lem_5002 Φ (convex_measure_eq_lem_6722 (Φ.abs_le_lem_984 0 (by norm_num)))).symm, hY.2]
theorem convex_measure_eq_lem_3030 {Y' : ConvexMeasureNs34 b} (hY : d.CoreArithmeticNs3616 Y Y') :
    d.convexMeasureDef_370 Φ.sig = d.convexMeasureDef_370 Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.V' := by
  have hV := convex_measure_eq_lem_4500 hY
  rw [TensorLiouvilleUltraNs.sig, tensor_liouville_eq_lem_366 (hV.1 ▸ hV.2 ▸ Y'.matrix_linear_ne_zero_lem_712.symm) Φ.convex_measure_eventually_lem_52.1.symm, hV.2]
variable [IsAlgClosed K] (hM : M.mass_2 = 1) (hN : N.mass_2 = 1)
include hN in
theorem convex_measure_prop_lem_1678 (hX : d.CoreArithmeticNs3616 X X') (hK : Φ.ConvexMeasureNs1696 X 0) (B : ConvexMeasureNs1978 X') (i : ℕ) :
    ConvexMeasureNs724 B (i + 1) (d.convexMeasureDef_370 Φ.b) := by
  intro δ
  have step := fun t => (B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).polynomial_rings_prop_lem_2038 hN ((d.convexMeasureDef_370 Φ.b).step t) (fun v φ hφ core_arithmetic_eq_lem_15176 => by
    have hv' : zmodDef_72 matrixLinearDef_636 v ≠ 0 := fun h => core_arithmetic_eq_lem_15176 (by rw [← inj_eq_lem_268 matrixLinearDef_636, h, map_zero])
    have matrix_linear_eq_lem_3368 := X'.matrix_linear_eq_zero_lem_88 (hφ.matrixLinearDef_1534 matrixLinearDef_636) (d := zmodDef_72 matrixLinearDef_636 v) (by rwa [inj_eq_lem_268])
    change FilteredRingGrading.ConvexMeasureShiftNs2 (X'.F (zmodDef_72 matrixLinearDef_636 v)) (X'.H (matrixLinearDef_1534 matrixLinearDef_636 φ)) _
    rw [hX.F hv', hX.H (hφ.matrixLinearDef_1534 matrixLinearDef_636)] at matrix_linear_eq_lem_3368 ⊢
    exact (convex_measure_eq_lem_402 d.toConvexMeasureNs2184 matrix_linear_eq_lem_3368 ((hK.convex_measure_ne_zero_lem_6 Φ).2 v φ hφ core_arithmetic_eq_lem_15176).1).1 t) δ (e p i) (IsZmodEventuallyPred p i)
    (convex_measure_eq_lem_5268 i) (by simp)
  have hf := ConvexMeasureNs1600.matrix_linear_eq_zero_lem_1260 (fun t => (step t).1) (convex_measure_eq_zero_lem_364 _ (matrix_linear_ne_zero_lem i))
  have hh := ConvexMeasureNs1600.matrix_linear_eq_zero_lem_1260 (fun t => (step t).2) (matrix_linear_eq_zero_lem_978 _ (convex_measure_eq_lem_5268 i))
  rw [B.convex_measure_eq_lem_6600, ← ConvexMeasureNs34.f, convex_measure_eq_lem_6442] at hf
  rw [B.convex_measure_eq_lem_6600, ← ConvexMeasureNs34.h, convex_measure_eq_lem_1110] at hh
  exact ⟨(core_arithmetic_eq_lem_16966 _ (matrixLinearDef_636 i)).matrix_linear_prop_lem_2440 (by rw [hf, hh, add_zero]), hf⟩
include hM in
theorem convex_measure_eq_lem_6190 {P : N.F} (h0 : tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.b) P = 0) (h₁ : norm_integral_eq_of_measurable_lem P ^ 2 ≤ tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) P)
    (h₂ : norm_integral_eq_of_measurable_lem P ^ 2 = (p + 1) ^ 2 * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 = Y.S ^ 2 / 2 ∧ d.convexMeasureDef_370 Φ.H₀ = d.convexMeasureDef_370 Φ.b ⊞₂ P ∧
      tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) (d.convexMeasureDef_370 Φ.b) = tensorLiouvilleDef_126 Φ.H₀ Φ.b := by
  have deriv_norm_integral_le_lem_2 : ∀ z, norm_integral_eq_of_measurable_lem (d.convexMeasureDef_370 z) = norm_integral_eq_of_measurable_lem z := convex_measure_eq_lem_2442 _
  have hQ : norm_integral_eq_of_measurable_lem (d.convexMeasureDef_370 Φ.b ⊞₂ P) ^ 2 = norm_integral_eq_of_measurable_lem Φ.b ^ 2 + norm_integral_eq_of_measurable_lem P ^ 2 := by rw [convex_measure_le_lem_3988, h0, deriv_norm_integral_le_lem_2]; ring
  have hx : norm_integral_eq_of_measurable_lem (d.convexMeasureDef_370 Φ.H₀) ^ 2 = Y.matrixLinearDef_20 := by rw [deriv_norm_integral_le_lem_2, Φ.convex_measure_le_lem_1690]
  have lb : _ ≤ tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) (d.convexMeasureDef_370 Φ.b) := convex_measure_le_lem_2206 _ _ _; have := convex_measure_eq_zero_lem_1040 Φ (matrix_linear_ne_zero_lem 0)
  have := convex_measure_eq_lem_6568 hM Y; have := Φ.convex_measure_eq_lem_5212; have := Φ.convex_measure_le_lem_1856 hM
  have eq := convex_measure_eq_lem_7478 (w := d.convexMeasureDef_370 Φ.H₀) ((pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)
    two_ne_zero).1 (by linarith)) (by linarith)
  have up := convex_measure_le_lem_3684 (d.convexMeasureDef_370 Φ.H₀) (d.convexMeasureDef_370 Φ.b) P
  have n := congrArg (fun z => norm_integral_eq_of_measurable_lem z ^ 2) eq
  rw [← eq, convex_measure_eq_zero_lem_266] at up
  exact ⟨by linarith, eq, by linarith⟩
omit [IsAlgClosed K] in
theorem IsMvpolyPolyEqPred34 {u : N.F} (h₁ : ConvexMeasureNs724 B 1 u) :
    u ⊞₂ (B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2).f 1 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.convex_measure_ne_zero_lem_166 γ).V' =
      u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.convex_measure_ne_zero_lem_166 γ).h 0 ⊞₂ B.core_arithmetic_eq_of_matrix_lem_476 γ.primePrimeDef_36 γ.primeDef_106 1 := by
  rw [← convex_measure_le_lem_1916 B γ 1, V', convex_measure_eq_lem_5054]
  generalize ((p : ℝ≥0) + 1) / 2 = t
  have o := core_arithmetic_eq_lem_16966 (B.convex_measure_ne_zero_lem_166 γ) 1
  have o' := o.symm.smul t
  have k := fun {x} (hx : (B.convex_measure_ne_zero_lem_166 γ).IsMatrixLinearEqPred1266 1 x) => o.symm.convex_measure_eq_lem_2440 hx.symm t
  have c := abs_eq_lem_1456 (B.convex_measure_eq_lem_100 γ.primePrimeDef_2 γ) 1 1
  have l := o.convex_measure_eq_lem_3316 (abs_eq_zero_lem_112 (B.convex_measure_eq_lem_100 γ γ) 1 0) t
  rw [← o'.convex_measure_eq_lem_1594 (k (o.convex_measure_eq_lem_6714 (h₁ γ).1 c)) (k l),
    ← o'.convex_measure_eq_lem_1594 (k (o.convex_measure_eq_lem_6714 (h₁ γ).1 l)) (k c)]
  congr 1
  rw [convex_measure_eq_lem_5090, ← (core_arithmetic_eq_lem_16966 _ 1).convex_measure_eq_lem_1594
    ((core_arithmetic_eq_lem_16966 _ 1).convex_measure_eq_lem_3316 (abs_eq_zero_lem_112 (B.convex_measure_eq_lem_100 γ γ.primePrimeDef_2) 1 0) t) (h₁ γ.primePrimeDef_2).1, convex_measure_eq_lem_5090 _ u]
include hM hN in
theorem convex_measure_prop_lem_290 (hX : d.CoreArithmeticNs3616 X X') (hK : Φ.ConvexMeasureNs1696 X 0) (hγ : d.CoreArithmeticNs3616 Y (B.convex_measure_ne_zero_lem_166 γ))
    (h₁ : norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2).f 1) ^ 2 ≤ tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) ((B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2).f 1))
    (h₂ : norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2).f 1) ^ 2 =
      (p + 1) ^ 2 * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 = Y.S ^ 2 / 2 ∧ d.convexMeasureDef_370 Φ.H₀ = d.convexMeasureDef_370 Φ.b ⊞₂ (B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2).f 1 ∧
      tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) (d.convexMeasureDef_370 Φ.b) = tensorLiouvilleDef_126 Φ.H₀ Φ.b ∧
      d.convexMeasureDef_370 Φ.sig = d.convexMeasureDef_370 Φ.matrixLinearDef_486 ⊞₂ B.core_arithmetic_eq_of_matrix_lem_476 γ.primePrimeDef_36 γ.primeDef_106 1 ∧
      ∀ δ i, 1 ≤ i → (B.convex_measure_ne_zero_lem_166 δ).IsMatrixLinearEqPred1266 i (d.convexMeasureDef_370 Φ.matrixLinearDef_486) ∧ tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.matrixLinearDef_486) ((B.convex_measure_ne_zero_lem_166 δ).f i) = 0 := by
  have hb := convex_measure_prop_lem_1678 Φ hN hX hK B
  obtain ⟨e₁, e₂, e₃⟩ := convex_measure_eq_lem_6190 Φ hM ((hb 0 γ.primePrimeDef_2).2) h₁ h₂
  refine ⟨e₁, e₂, e₃, by rw [convex_measure_eq_lem_3030 Φ hγ, e₂, IsMvpolyPolyEqPred34 (hb 0), ← convex_measure_eq_lem_1858 Φ hγ], fun δ i hi => ?_⟩
  rcases i with _ | j; · omega
  rw [convex_measure_eq_lem_1858 Φ hγ]
  exact ((hb j).box ((convex_measure_ne_lem B γ (Nat.succ_ne_zero j).symm).smul _)) δ
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs818
