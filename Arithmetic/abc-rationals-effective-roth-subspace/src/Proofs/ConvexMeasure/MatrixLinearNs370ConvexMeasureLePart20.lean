module

public import Proofs.ConvexMeasure.MatrixLinearNs370Defect
public import Proofs.ConvexMeasure.MatrixLinearNs370Approx
import Proofs.ConvexMeasure.ConvexMeasureNs1874CoreArithmeticNs226
import Proofs.ConvexMeasure.ConvexMeasureNs1874ConeConvexMeasureLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {a₂ : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
open ConvexMeasureNs34 ConvexMeasureNs1874
namespace TensorLiouvilleUltraNs
variable {X G : ConvexMeasureNs34 a} (Φ : TensorLiouvilleUltraNs X 0)
theorem convex_measure_le_lem_1690 : norm_integral_eq_of_measurable_lem Φ.H₀ ^ 2 = X.matrixLinearDef_20 := by
  rw [matrixLinearDef_20, sub_eq_zero.1 (abs_nonpos_iff.1 Φ.norm)]
private theorem ConvexMeasureNs1696.abs_eq_lem_450 (h : Φ.ConvexMeasureNs1696 G 0) {i : ℕ} (hi : i ≤ 2) : G.IsMatrixLinearEqPred1266 i Φ.H₀ :=
  convex_measure_eq_lem_6722 (h i hi)
private theorem abs_eq_lem_450 {i : ℕ} (hi : i ≤ 2) : X.IsMatrixLinearEqPred1266 i Φ.H₀ := convex_measure_eq_lem_6722 (Φ.abs_le_lem_984 i hi)
theorem ConvexMeasureNs1696.convex_measure_ne_zero_lem_6 (h : Φ.ConvexMeasureNs1696 G 0) :
    G.IsMatrixLinearEqPred1266 0 Φ.b ∧ ∀ v ψ, MatrixLinearNs2146 p ψ → ψ v ≠ 0 → FilteredRingGrading.WittSubspacePointsNs4 (G.F (zmodDef_72 matrixLinearDef_636 v)) (G.H (matrixLinearDef_1534 matrixLinearDef_636 ψ)) Φ.b ∧
      tensorLiouvilleDef_126 Φ.b (G.F (zmodDef_72 matrixLinearDef_636 v)) = 0 ∧ tensorLiouvilleDef_126 Φ.b (G.H (matrixLinearDef_1534 matrixLinearDef_636 ψ)) = 0 :=
  ⟨convex_measure_eq_lem_5002 Φ (h.abs_eq_lem_450 Φ (by norm_num)), fun _ _ hψ core_arithmetic_eq_lem_15176 =>
    ⟨convex_measure_prop_lem_748 Φ (h.abs_eq_lem_450 Φ le_rfl) hψ core_arithmetic_eq_lem_15176, convex_measure_eq_zero_lem_304 Φ (h.abs_eq_lem_450 Φ le_rfl) hψ core_arithmetic_eq_lem_15176⟩⟩
theorem convex_measure_eq_zero_lem_1104 (h : defect (G.f 2) (G.h 2) Φ.H₀ ≤ 0) {v ψ} (hψ : MatrixLinearNs2146 p ψ) (h0 : ψ (e p 0) = 0)
    (core_arithmetic_eq_lem_15176 : ψ v ≠ 0) : FilteredRingGrading.WittSubspacePointsNs4 (G.F (zmodDef_72 matrixLinearDef_636 v)) (G.H (matrixLinearDef_1534 matrixLinearDef_636 ψ)) Φ.H₀ ∧ tensorLiouvilleDef_126 Φ.H₀ (G.H (matrixLinearDef_1534 matrixLinearDef_636 ψ)) = 0 :=
  convex_measure_eq_zero_lem_144 Φ (convex_measure_eq_lem_6722 h) (matrix_linear_ne_zero_lem 0) hψ h0 core_arithmetic_eq_lem_15176
theorem convex_measure_prop_lem_1568 {ε : ℝ} (Φ : TensorLiouvilleUltraNs X ε) (hc : ConvexMeasureNs92 X G) (h : defect (G.f 2) (G.h 2) Φ.H₀ ≤ 0) (i : ℕ) :
    G.IsMatrixLinearEqPred1266 (i + 1) Φ.b ∧ G.IsMatrixLinearEqPred1266 (i + 1) Φ.matrixLinearDef_486 := by
  have hb := convex_measure_eq_lem_3708 Φ (convex_measure_eq_lem_6722 h) i
  have ho := core_arithmetic_eq_lem_16966 G (i + 1)
  exact ⟨hb, ho.convex_measure_eq_lem_6714 hb (ho.convex_measure_eq_lem_3316 (hc.convex_measure_prop_lem_574 G (Nat.succ_ne_zero i).symm) _)⟩
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem zmod_eq_lem_1026 {z : M.F} (h₀ : X.IsMatrixLinearEqPred1266 0 z) (h₁ : X.IsMatrixLinearEqPred1266 1 z) :
    FilteredRingGrading.WittSubspacePointsNs4 X.V X.V' z ∧ tensorLiouvilleDef_126 z X.V = tensorLiouvilleDef_126 z (X.f 0) + tensorLiouvilleDef_126 z (X.f 1) := by
  have hf := convex_measure_ne_lem_20 X (i := 1) (j := 0) one_ne_zero
  have hh := X.matrix_linear_eq_lem_12230.convex_measure_prop_lem_574 X (i := 1) (j := 0) zero_ne_one
  exact ⟨(core_arithmetic_eq_lem_16966 X 1).core_arithmetic_prop_lem_1120 (core_arithmetic_eq_lem_16966 X 0) hf hh h₁ h₀, (core_arithmetic_eq_lem_16966 X 1).convex_measure_le_lem_3684 hf h₁⟩
private theorem convex_measure_eq_lem_6854 : tensorLiouvilleDef_126 Φ.H₀ (X.f 0) + tensorLiouvilleDef_126 Φ.H₀ (X.f 1) = (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 :=
  sub_eq_zero.1 (abs_nonpos_iff.1 Φ.abs_le_fld)
theorem convex_measure_eventually_lem_52 : FilteredRingGrading.WittSubspacePointsNs4 X.V X.V' Φ.H₀ ∧ tensorLiouvilleDef_126 Φ.H₀ X.V = (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 :=
  (zmod_eq_lem_1026 (Φ.abs_eq_lem_450 zero_le_two) (Φ.abs_eq_lem_450 one_le_two)).imp_right fun h => h.trans Φ.convex_measure_eq_lem_6854
theorem convex_measure_eq_lem_3238 : tensorLiouvilleDef_126 Φ.H₀ (X.f 1) = (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 / 2 - Φ.g := by
  rw [g]
  linarith [Φ.convex_measure_eq_lem_6854]
theorem convex_measure_eq_lem_1328 : tensorLiouvilleDef_126 Φ.b (X.f 0) = (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 / 2 + Φ.g := by
  rw [convex_measure_ne_zero_lem_66 Φ (Φ.abs_eq_lem_450 zero_le_two), g]
  ring
private theorem convex_measure_eq_lem_4858 : X.IsMatrixLinearEqPred1266 0 Φ.b := convex_measure_eq_lem_5002 Φ (Φ.abs_eq_lem_450 zero_le_two)
private theorem convex_measure_eq_lem_2170 : tensorLiouvilleDef_126 Φ.b (X.h 0) = -((p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 / 2 + Φ.g) := by
  rw [(core_arithmetic_eq_lem_16966 X 0).core_arithmetic_eq_lem_22350 Φ.convex_measure_eq_lem_4858, convex_measure_eq_lem_1328]
theorem convex_measure_eq_lem_2782 : Φ.matrixLinearDef_486 ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.f 0 = Φ.b :=
  ((core_arithmetic_eq_lem_16966 X 0).symm.smul _).convex_measure_eq_lem_4070 ((core_arithmetic_eq_lem_16966 X 0).symm.convex_measure_eq_lem_2440 Φ.convex_measure_eq_lem_4858.symm _)
theorem convex_measure_eq_lem_5212 : norm_integral_eq_of_measurable_lem Φ.b ^ 2 = (p + 1) ^ 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 / 4 + (p + 1) * Φ.g + norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 := by
  rw [matrixLinearDef_486, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_2170, (core_arithmetic_eq_lem_16966 X 0).witt_subspace_eq_of_matrix_zmod_lem]
  push_cast
  ring
theorem convex_measure_eq_lem_1822 : tensorLiouvilleDef_126 Φ.sig Φ.matrixLinearDef_486 = norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 := by
  have l := core_arithmetic_eq_lem_16966 X 0
  have V := X.matrix_linear_ne_zero_lem_712
  have hh := X.matrix_linear_eq_lem_12230.convex_measure_prop_lem_574 X (i := 1) (j := 0) zero_ne_one
  obtain ⟨coreArithmeticDef_778, h_step_hyp_37084⟩ := zmod_eq_lem_1026 Φ.convex_measure_eq_lem_4858 (convex_measure_eq_lem_3708 Φ (Φ.abs_eq_lem_450 le_rfl) 0)
  obtain ⟨MatrixLinearNs1510, h_step_hyp_47288⟩ := zmod_eq_lem_1026 l.convex_measure_eq_lem_1652 hh
  have h_step_hyp_14250 : X.IsMatrixLinearEqPred1266 0 X.V' := l.convex_measure_eq_lem_6714 l.convex_measure_eq_lem_1652 (X.matrix_linear_eq_lem_12230.convex_measure_prop_lem_574 X one_ne_zero)
  have h_step_hyp_3182 : X.IsMatrixLinearEqPred1266 0 Φ.sig := l.convex_measure_eq_lem_6714 (Φ.abs_eq_lem_450 zero_le_two) (l.convex_measure_eq_lem_3316 h_step_hyp_14250 _)
  have h₁ : tensorLiouvilleDef_126 (X.h 0) (X.f 1) = 0 := by
    rw [convex_measure_eq_lem_500, X.matrix_linear_eq_lem_12230.integral_eq_lem_466 (convex_measure_eq_lem_5268 0) (matrix_linear_ne_zero_lem 1)]
    simp
  have h₂ : tensorLiouvilleDef_126 (X.h 0) (X.f 0) = -norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 := (convex_measure_eq_lem_500 _ _).trans (convex_measure_eq_lem_916 l).2.1
  have h₃ : tensorLiouvilleDef_126 (X.h 0) Φ.H₀ = tensorLiouvilleDef_126 Φ.b (X.h 0) := by
    rw [convex_measure_eq_lem_500, l.core_arithmetic_eq_lem_22350 (Φ.abs_eq_lem_450 zero_le_two), l.core_arithmetic_eq_lem_22350 Φ.convex_measure_eq_lem_4858, convex_measure_ne_zero_lem_66 Φ (Φ.abs_eq_lem_450 zero_le_two)]
  have h_step_hyp_10762 : tensorLiouvilleDef_126 Φ.b Φ.sig = norm_integral_eq_of_measurable_lem Φ.b ^ 2 + ((p : ℝ) + 1) / 2 * tensorLiouvilleDef_126 Φ.b (X.h 0) := by
    rw [sig, V.symm.core_arithmetic_eq_lem_10374 Φ.convex_measure_eventually_lem_52.1.symm coreArithmeticDef_778.symm, V.core_arithmetic_eq_lem_22350 coreArithmeticDef_778, h_step_hyp_37084, (convex_measure_eq_zero_lem_776 Φ (Φ.abs_eq_lem_450 le_rfl) 0).1,
      convex_measure_eq_lem_500, convex_measure_eq_zero_lem_1040 Φ (matrix_linear_ne_zero_lem 0), l.core_arithmetic_eq_lem_22350 Φ.convex_measure_eq_lem_4858]
    push_cast
    ring
  have h_step_hyp_48094 : tensorLiouvilleDef_126 (X.h 0) Φ.sig = tensorLiouvilleDef_126 Φ.b (X.h 0) + ((p : ℝ) + 1) / 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 := by
    rw [sig, V.symm.core_arithmetic_eq_lem_10374 Φ.convex_measure_eventually_lem_52.1.symm MatrixLinearNs1510.symm, V.core_arithmetic_eq_lem_22350 MatrixLinearNs1510, h_step_hyp_47288, h₁, h₂, h₃]
    push_cast
    ring
  have h_eq_hyp_2722 := Φ.convex_measure_eq_lem_5212
  rw [matrixLinearDef_486, l.symm.core_arithmetic_eq_lem_10374 Φ.convex_measure_eq_lem_4858.symm h_step_hyp_3182.symm, convex_measure_eq_lem_500, h_step_hyp_10762, convex_measure_eq_lem_500 Φ.sig, h_step_hyp_48094, convex_measure_eq_lem_2170, ← matrixLinearDef_486]
  push_cast
  linarith
variable [IsAlgClosed K] (hM : M.mass_2 = 1)
include hM
theorem convex_measure_eq_lem_5082 : norm_integral_eq_of_measurable_lem Φ.sig ^ 2 = X.S ^ 2 := by
  have hV : norm_integral_eq_of_measurable_lem X.V' ^ 2 = 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 := by
    rw [X.matrix_linear_ne_zero_lem_712.witt_subspace_eq_of_matrix_zmod_lem, ConvexMeasureNs34.V, convex_measure_le_lem_3988, X.prop_fld_870, X.matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_lem 1)]
    ring
  rw [sig, convex_measure_le_lem_3988, convex_measure_le_lem_1690, convex_measure_eq_lem_6568 hM, convex_measure_eq_lem_6884, mul_pow, hV, convex_measure_eq_lem_5064, X.matrix_linear_ne_zero_lem_712.core_arithmetic_eq_lem_22350 Φ.convex_measure_eventually_lem_52.1,
    Φ.convex_measure_eventually_lem_52.2]
  push_cast
  ring
section PolynomialRingsNs712
variable {a' : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} {c : ConvexMeasureNs552 (a.comp (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) a'} {b' : N.F}
  (hc : ConvexMeasureNs826.TensorLiouvilleNs98 c.toConvexMeasureNs2184 Φ.b b')
include hc
private theorem convex_measure_le_lem_714 : (p ^ 2 + 1) * norm_integral_eq_of_measurable_lem (CoreArithmeticNs226 Φ c b' (e p 0)) ^ 2 + p * (X.S ^ 2 - 2 * norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2) ≤
    zmodDef_400 (fun s => CoreArithmeticNs226 Φ c b' (absZmodDef_34 s)) ^ 2 := by
  have h₁ := Φ.CombinatoricsGraphNs350.trans_eq (add_zero _)
  have h₂ := convex_measure_le_lem_1816 Φ hc hM (Φ.abs_eq_lem_450 zero_le_two) ((p : ℝ≥0) / (p + 1))
  have hk : (p : ℝ) + 1 ≠ 0 := by positivity
  have h₃ : ((p : ℝ) + 1) ^ 2 * (norm_integral_eq_of_measurable_lem Φ.b ^ 2 + (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 -
      2 * (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) * tensorLiouvilleDef_126 Φ.b (X.f 0)) =
      (p + 1) ^ 2 * norm_integral_eq_of_measurable_lem Φ.b ^ 2 + p ^ 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 - 2 * p * (p + 1) * tensorLiouvilleDef_126 Φ.b (X.f 0) := by
    push_cast
    field_simp
  rw [h₃, convex_measure_eq_lem_1328, convex_measure_eq_lem_5212] at h₂
  rw [convex_measure_eq_lem_6568 hM] at h₁
  rw [convex_measure_eq_lem_3880 Φ hc (matrix_linear_ne_zero_lem 0), convex_measure_le_lem_1690, convex_measure_eq_lem_6568 hM, convex_measure_eq_lem_5212]
  linarith
private theorem convex_measure_le_lem_1398 (hb' : ∀ g, a'.convexMeasureDef_370 g b' = b') :
    X.S ^ 2 / 2 ≤ norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 + tensorLiouvilleDef_126 (CoreArithmeticNs226 Φ c b' (e p 0)) (CoreArithmeticNs226 Φ c b' (e p 1)) := by
  have h₁ := Φ.convex_measure_le_lem_714 hM hc
  have h₂ := convex_measure_le_of_zmod_lem_10 ((convex_measure_eq_lem_6134 c.toConvexMeasureNs2184).trans hM) (fun s => CoreArithmeticNs226 Φ c b' (absZmodDef_34 s))
    (fun s => convex_measure_eq_lem_3880 Φ hc (matrix_linear_ne_zero_of_zmod_lem_20 s)) fun _ _ h => convex_measure_eq_of_zmod_lem_42 Φ hb' h
  rw [convex_measure_eq_lem_3880 Φ hc (matrix_linear_ne_zero_lem 0)] at h₁
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine le_of_mul_le_mul_left ?_ hp
  linarith
end PolynomialRingsNs712
theorem convex_measure_le_lem_1856 : X.S ^ 2 / 2 ≤ norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 := by
  obtain ⟨O', c, b', hc, hb'⟩ := convex_measure_exists_lem_358 ⟨M, a.comp (polynomial_rings_eq_lem_944 p matrixLinearDef_636), hM⟩ Φ.b Φ.convex_measure_eq_lem_6812
  linarith [Φ.convex_measure_le_lem_1398 hM hc hb', convex_measure_le_lem_3096 Φ hc hb']
theorem convex_measure_exists_lem_126 (hb : norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 ≤ X.S ^ 2 / 2) {a' : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} (c : ConvexMeasureNs552 (a.comp (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) a')
    {b' : N.F} (hc : ConvexMeasureNs826.TensorLiouvilleNs98 c.toConvexMeasureNs2184 Φ.b b') (hb' : ∀ g, a'.convexMeasureDef_370 g b' = b') :
    ∃ Q : MatrixLinearNs2836 a', (∀ v, Q.F v = c.convexMeasureDef_370 (Φ.H v) ⊞₂ b') ∧ Q.CoreArithmeticNs2236 ∧
      (p ^ 2 + 1) * norm_integral_eq_of_measurable_lem (Q.F (e p 0)) ^ 2 ≤ zmodDef_400 (fun s => Q.F (absZmodDef_34 s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.convexMeasureDef_370 (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : ConvexMeasureNs34 a, Φ.ConvexMeasureNs1696 G 0 → ∃ G' : ConvexMeasureNs34 a', c.CoreArithmeticNs3616 (G.tensor_liouville_le_lem_2 matrixLinearDef_636) G' ∧ Q.ConvexMeasureNs1696 G' := by
  have hbl : norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 = X.S ^ 2 / 2 := le_antisymm hb (Φ.convex_measure_le_lem_1856 hM)
  have matrix_linear_eq_zero_lem_1342 : tensorLiouvilleDef_126 (CoreArithmeticNs226 Φ c b' (e p 0)) (CoreArithmeticNs226 Φ c b' (e p 1)) = 0 :=
    le_antisymm (convex_measure_le_lem_3096 Φ hc hb') (by linarith [Φ.convex_measure_le_lem_1398 hM hc hb'])
  have star : (p ^ 2 + 1) * norm_integral_eq_of_measurable_lem (CoreArithmeticNs226 Φ c b' (e p 0)) ^ 2 ≤ zmodDef_400 (fun s => CoreArithmeticNs226 Φ c b' (absZmodDef_34 s)) ^ 2 := by
    have := Φ.convex_measure_le_lem_714 hM hc
    rw [hbl] at this
    linarith
  have flat : CoreArithmeticNs226 Φ c b' (e p 0 + e p 1) ⊞₂ CoreArithmeticNs226 Φ c b' (e p 1) = CoreArithmeticNs226 Φ c b' (e p 0) ⊞₂ CoreArithmeticNs226 Φ c b' (e p 1) := by
    have := convex_measure_eq_of_zmod_lem_470 (fun s => CoreArithmeticNs226 Φ c b' (absZmodDef_34 s))
      (fun s => (convex_measure_eq_lem_3880 Φ hc (matrix_linear_ne_zero_of_zmod_lem_20 s)).trans (convex_measure_eq_lem_3880 Φ hc (matrix_linear_ne_zero_lem 0)).symm)
      (fun _ _ h => (convex_measure_eq_of_zmod_lem_42 Φ hb' h).trans matrix_linear_eq_zero_lem_1342) star (a := OnePoint.infty) (b := (1 : ZMod p))
      (s := (0 : ZMod p)) (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
    simp only [absZmodDef_34, _root_.one_smul, _root_.zero_smul, add_zero] at this
    rw [convex_measure_eq_lem_5090, this, convex_measure_eq_lem_5090]
  refine ⟨⟨CoreArithmeticNs226 Φ c b', fun g _ => convex_measure_eq_lem_4346 Φ hb' g, fun r v hr => by rw [CoreArithmeticNs226, Φ.convex_measure_ne_zero_lem_106 r v hr, CoreArithmeticNs226], convex_measure_eq_zero_lem_880 Φ hc, matrix_linear_eq_zero_lem_1342,
    flat⟩, fun _ => rfl, fun _ => convex_measure_le_lem_1874 Φ hc hb', star, ?_, fun G hG => ?_⟩
  ·
    have log_eventually_lem_8 : X.IsMatrixLinearEqPred1266 2 Φ.H₀ := Φ.abs_eq_lem_450 le_rfl
    have h₁ := (convex_measure_eq_lem_1446 Φ hc (core_arithmetic_eq_lem_16966 X 1) (convex_measure_eq_lem_3708 Φ log_eventually_lem_8 0) (Φ.abs_eq_lem_450 one_le_two)).2
    rw [(convex_measure_eq_zero_lem_776 Φ log_eventually_lem_8 0).1, convex_measure_eq_lem_3238] at h₁
    change dist (CoreArithmeticNs226 Φ c b' (e p 0)) _ ^ 2 = _
    rw [ConvexMeasureNs552.convexMeasureDef_370, abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, h₁, convex_measure_eq_lem_3880 Φ hc (matrix_linear_ne_zero_lem 0), convex_measure_le_lem_1690, convex_measure_eq_lem_6568 hM,
      convex_measure_eq_lem_5212, hbl, convex_measure_eq_lem_2442, X.matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_lem 1)]
    push_cast
    ring
  ·
    have log_eventually_lem_8 : G.IsMatrixLinearEqPred1266 2 Φ.H₀ := hG.abs_eq_lem_450 Φ le_rfl
    have coreArithmeticDef_352 := convex_measure_eq_lem_3708 Φ log_eventually_lem_8 0
    have polynomialRingsDef_150 : G.IsMatrixLinearEqPred1266 1 (Φ.H (e p 1)) := by
      simpa using (convex_measure_eq_zero_lem_144 Φ log_eventually_lem_8 (v := e p 0) (matrix_linear_ne_zero_lem 1) (convex_measure_eq_lem_5268 0) (by simp) (by simp)).1
    have hk : c.WittSubspacePointsNs4 (G.tensor_liouville_le_lem_2 matrixLinearDef_636) := by
      rw [ConvexMeasureNs552.WittSubspacePointsNs4, convex_measure_eq_lem_6442, convex_measure_eq_lem_1110]
      exact (convex_measure_prop_lem_1612 hc (core_arithmetic_eq_lem_16966 G 1) coreArithmeticDef_352).1
    have matrix_linear_le_lem_378 := convex_measure_eq_lem_5780 c hk
    refine ⟨_, matrix_linear_le_lem_378, ?_⟩
    rw [MatrixLinearNs2836.ConvexMeasureNs1696, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, matrix_linear_le_lem_378.1, matrix_linear_le_lem_378.2, convex_measure_eq_lem_6442, convex_measure_eq_lem_1110]
    exact ⟨(convex_measure_eq_lem_1446 Φ hc (core_arithmetic_eq_lem_16966 G 1) coreArithmeticDef_352 (hG.abs_eq_lem_450 Φ one_le_two)).1, (convex_measure_eq_lem_1446 Φ hc (core_arithmetic_eq_lem_16966 G 1) coreArithmeticDef_352 polynomialRingsDef_150).1⟩
end TensorLiouvilleUltraNs
theorem convex_measure_prop_lem_1646 [IsAlgClosed K] (hM : M.mass_2 = 1) {X P : ConvexMeasureNs34 a} (hc : ConvexMeasureNs92 X P) {x : ℝ}
    (hx : x ≤ X.S ^ 2) (hs : (p ^ 2 + 1) * norm_integral_eq_of_measurable_lem (P.f 0) ^ 2 ≤ P.matrixLinearDef_20)
    (hd : dist (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0) ^ 2 ≤ x / 2) : ConvexMeasureNs2172 X P := by
  have hu := convex_measure_eq_lem_3484 hM hs
  refine ⟨hc, hu, le_antisymm (convex_measure_le_lem_3124 hM X hu) ((sq_le_sq₀ dist_nonneg (convex_measure_eq_zero_lem_728 _)).1 ?_)⟩
  rw [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500] at hd
  push_cast at hd
  change abelian_heights_eq_lem_3072 X P ^ 2 ≤ X.S ^ 2
  rw [convex_measure_eq_lem_4760 hc]
  linarith

end PlacedTensorLiouville.MatrixLinearNs370
