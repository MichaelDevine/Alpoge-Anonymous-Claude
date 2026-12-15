module

public import Proofs.ConvexMeasure.MatrixLinearNs370DefectPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ApproxPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1874CoreArithmeticNs226Part2
import Proofs.ConvexMeasure.ConvexMeasureNs1874ConeConvexMeasureLePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {a₂ : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
open ConvexMeasureNs34 ConvexMeasureNs1874
namespace TensorLiouvilleUltraNs
variable {X G : ConvexMeasureNs34 a} (Φ : TensorLiouvilleUltraNs X 0)
theorem convex_measure_le_lem_1690 : norm_integral_eq_of_measurable_lem Φ.H₀ ^ 2 = X.matrixLinearDef_20 := by
  have h := Φ.norm
  rw [abs_nonpos_iff, sub_eq_zero] at h
  rw [h, matrixLinearDef_20]

private theorem ConvexMeasureNs1696.abs_eq_lem_450 (h : Φ.ConvexMeasureNs1696 G 0) {i : ℕ} (hi : i ≤ 2) : G.IsMatrixLinearEqPred1266 i Φ.H₀ :=
  convex_measure_eq_lem_6722 (h i hi)

private theorem abs_eq_lem_450 {i : ℕ} (hi : i ≤ 2) : X.IsMatrixLinearEqPred1266 i Φ.H₀ :=
  convex_measure_eq_lem_6722 (Φ.abs_le_lem_984 i hi)

theorem ConvexMeasureNs1696.convex_measure_ne_zero_lem_6 (h : Φ.ConvexMeasureNs1696 G 0) :
    G.IsMatrixLinearEqPred1266 0 Φ.b ∧ ∀ v ψ, MatrixLinearNs2146 p ψ → ψ v ≠ 0 →
      FilteredRingGrading.WittSubspacePointsNs4 (G.F (zmodDef_72 matrixLinearDef_636 v)) (G.H (matrixLinearDef_1534 matrixLinearDef_636 ψ)) Φ.b ∧
      tensorLiouvilleDef_126 Φ.b (G.F (zmodDef_72 matrixLinearDef_636 v)) = 0 ∧ tensorLiouvilleDef_126 Φ.b (G.H (matrixLinearDef_1534 matrixLinearDef_636 ψ)) = 0 :=
  ⟨convex_measure_eq_lem_5002 Φ (ConvexMeasureNs1696.abs_eq_lem_450 Φ h (by norm_num)), fun _ _ hψ core_arithmetic_eq_lem_15176 =>
    ⟨convex_measure_prop_lem_748 Φ (ConvexMeasureNs1696.abs_eq_lem_450 Φ h le_rfl) hψ core_arithmetic_eq_lem_15176, convex_measure_eq_zero_lem_304 Φ (ConvexMeasureNs1696.abs_eq_lem_450 Φ h le_rfl) hψ core_arithmetic_eq_lem_15176⟩⟩

theorem convex_measure_eq_zero_lem_1104 (h : defect (G.f 2) (G.h 2) Φ.H₀ ≤ 0) {v ψ} (hψ : MatrixLinearNs2146 p ψ) (h0 : ψ (e p 0) = 0)
    (core_arithmetic_eq_lem_15176 : ψ v ≠ 0) :
    FilteredRingGrading.WittSubspacePointsNs4 (G.F (zmodDef_72 matrixLinearDef_636 v)) (G.H (matrixLinearDef_1534 matrixLinearDef_636 ψ)) Φ.H₀ ∧ tensorLiouvilleDef_126 Φ.H₀ (G.H (matrixLinearDef_1534 matrixLinearDef_636 ψ)) = 0 :=
  convex_measure_eq_zero_lem_144 Φ (convex_measure_eq_lem_6722 h) (matrix_linear_ne_zero_lem 0) hψ h0 core_arithmetic_eq_lem_15176

theorem convex_measure_prop_lem_1568 {ε : ℝ} (Φ : TensorLiouvilleUltraNs X ε) (hc : ConvexMeasureNs92 X G) (h : defect (G.f 2) (G.h 2) Φ.H₀ ≤ 0)
    (i : ℕ) :
    G.IsMatrixLinearEqPred1266 (i + 1) Φ.b ∧ G.IsMatrixLinearEqPred1266 (i + 1) Φ.matrixLinearDef_486 := by
  have hb : G.IsMatrixLinearEqPred1266 (i + 1) Φ.b := convex_measure_eq_lem_3708 Φ (convex_measure_eq_lem_6722 (G := G) (i := 2) h) i
  have hl : G.IsMatrixLinearEqPred1266 (i + 1) (X.h 0) := hc.convex_measure_prop_lem_574 G (i := i + 1) (j := 0) (by omega)
  refine ⟨hb, ?_⟩
  rw [TensorLiouvilleUltraNs.matrixLinearDef_486]
  exact (core_arithmetic_eq_lem_16966 G (i + 1)).convex_measure_eq_lem_6714 hb ((core_arithmetic_eq_lem_16966 G (i + 1)).convex_measure_eq_lem_3316 hl _)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem zmod_eq_lem_1026 {z : M.F} (h₀ : X.IsMatrixLinearEqPred1266 0 z) (h₁ : X.IsMatrixLinearEqPred1266 1 z) :
    FilteredRingGrading.WittSubspacePointsNs4 X.V X.V' z ∧ tensorLiouvilleDef_126 z X.V = tensorLiouvilleDef_126 z (X.f 0) + tensorLiouvilleDef_126 z (X.f 1) := by
  have o₁ : FilteredRingGrading.ConvexMeasureShiftNs (X.f 1) (X.h 1) := core_arithmetic_eq_lem_16966 X 1
  have k₀ : X.IsMatrixLinearEqPred1266 1 (X.f 0) := convex_measure_ne_lem_20 X (i := 1) (j := 0) (by norm_num)
  have k₀' : X.IsMatrixLinearEqPred1266 1 (X.h 0) := X.matrix_linear_eq_lem_12230.convex_measure_prop_lem_574 X (i := 1) (j := 0) (by norm_num)
  have e := o₁.core_arithmetic_eq_lem_10374 k₀ h₁ 1
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [ConvexMeasureNs34.V, ConvexMeasureNs34.V']
  exact ⟨o₁.core_arithmetic_prop_lem_1120 (core_arithmetic_eq_lem_16966 X 0) k₀ k₀' h₁ h₀, e⟩

private theorem convex_measure_eq_lem_6854 : tensorLiouvilleDef_126 Φ.H₀ (X.f 0) + tensorLiouvilleDef_126 Φ.H₀ (X.f 1) = (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 := by
  have h := Φ.abs_le_fld
  rw [abs_nonpos_iff, sub_eq_zero] at h
  exact h

theorem convex_measure_eventually_lem_52 : FilteredRingGrading.WittSubspacePointsNs4 X.V X.V' Φ.H₀ ∧ tensorLiouvilleDef_126 Φ.H₀ X.V = (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 := by
  obtain ⟨k, e⟩ := zmod_eq_lem_1026 (abs_eq_lem_450 Φ (by norm_num)) (abs_eq_lem_450 Φ (by norm_num))
  exact ⟨k, e.trans (convex_measure_eq_lem_6854 Φ)⟩

theorem convex_measure_eq_lem_3238 : tensorLiouvilleDef_126 Φ.H₀ (X.f 1) = (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 / 2 - Φ.g := by
  have := convex_measure_eq_lem_6854 Φ
  rw [g]
  linarith

theorem convex_measure_eq_lem_1328 : tensorLiouvilleDef_126 Φ.b (X.f 0) = (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 / 2 + Φ.g := by
  rw [convex_measure_ne_zero_lem_66 Φ (abs_eq_lem_450 Φ (by norm_num)), g]
  ring

private theorem convex_measure_eq_lem_4858 : X.IsMatrixLinearEqPred1266 0 Φ.b := convex_measure_eq_lem_5002 Φ (abs_eq_lem_450 Φ (by norm_num))

private theorem convex_measure_eq_lem_2170 : tensorLiouvilleDef_126 Φ.b (X.h 0) = -((p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 / 2 + Φ.g) := by
  rw [(core_arithmetic_eq_lem_16966 X 0).core_arithmetic_eq_lem_22350 (convex_measure_eq_lem_4858 Φ), convex_measure_eq_lem_1328]

theorem convex_measure_eq_lem_2782 : Φ.matrixLinearDef_486 ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.f 0 = Φ.b :=
  ((core_arithmetic_eq_lem_16966 X 0).symm.smul _).convex_measure_eq_lem_4070 ((core_arithmetic_eq_lem_16966 X 0).symm.convex_measure_eq_lem_2440 (convex_measure_eq_lem_4858 Φ).symm _)

theorem convex_measure_eq_lem_5212 :
    norm_integral_eq_of_measurable_lem Φ.b ^ 2 = (p + 1) ^ 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 / 4 + (p + 1) * Φ.g + norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 := by
  rw [matrixLinearDef_486, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_2170, (core_arithmetic_eq_lem_16966 X 0).witt_subspace_eq_of_matrix_zmod_lem]
  push_cast
  ring

theorem convex_measure_eq_lem_1822 : tensorLiouvilleDef_126 Φ.sig Φ.matrixLinearDef_486 = norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 := by
  set T : ℝ≥0 := ((p : ℝ≥0) + 1) / 2
  have o := core_arithmetic_eq_lem_16966 X 0
  have linear_recurrence_eq_lem_476 : X.IsMatrixLinearEqPred1266 0 Φ.H₀ := abs_eq_lem_450 Φ (by norm_num)
  have matrix_linear_le_lem_662 : X.IsMatrixLinearEqPred1266 1 (X.h 0) := X.matrix_linear_eq_lem_12230.convex_measure_prop_lem_574 X (i := 1) (j := 0) (by norm_num)
  have coreArithmeticDef_352 := zmod_eq_lem_1026 (convex_measure_eq_lem_4858 Φ) (convex_measure_eq_lem_3708 Φ (abs_eq_lem_450 Φ le_rfl) 0)
  have val_fld_1420 := zmod_eq_lem_1026 o.convex_measure_eq_lem_1652 matrix_linear_le_lem_662
  have sumDef_80 : X.IsMatrixLinearEqPred1266 0 Φ.sig := o.convex_measure_eq_lem_6714 linear_recurrence_eq_lem_476 (o.convex_measure_eq_lem_3316
    (o.convex_measure_eq_lem_6714 o.convex_measure_eq_lem_1652 (X.matrix_linear_eq_lem_12230.convex_measure_prop_lem_574 X (i := 0) (j := 1) (by norm_num))) T)
  have A : tensorLiouvilleDef_126 Φ.sig Φ.matrixLinearDef_486 = _ := o.symm.core_arithmetic_eq_lem_10374 (convex_measure_eq_lem_4858 Φ).symm sumDef_80.symm T
  have B : tensorLiouvilleDef_126 Φ.b Φ.sig = _ := X.matrix_linear_ne_zero_lem_712.symm.core_arithmetic_eq_lem_10374 (convex_measure_eventually_lem_52 Φ).1.symm coreArithmeticDef_352.1.symm T
  have C : tensorLiouvilleDef_126 (X.h 0) Φ.sig = _ := X.matrix_linear_ne_zero_lem_712.symm.core_arithmetic_eq_lem_10374 (convex_measure_eventually_lem_52 Φ).1.symm val_fld_1420.1.symm T
  have D := (core_arithmetic_eq_lem_16966 X 1).core_arithmetic_eq_lem_22350 matrix_linear_le_lem_662
  have E := o.core_arithmetic_eq_lem_22350 o.convex_measure_eq_lem_1652
  rw [X.prop_fld_784] at D
  rw [convex_measure_eq_zero_lem_266, o.witt_subspace_eq_of_matrix_zmod_lem] at E
  have hg : tensorLiouvilleDef_126 Φ.H₀ (X.f 0) = Φ.g + (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 / 2 := by unfold TensorLiouvilleUltraNs.g; ring
  rw [A, convex_measure_eq_lem_500 Φ.sig, B, convex_measure_eq_lem_500 Φ.sig, C, convex_measure_eq_lem_500 Φ.b, convex_measure_eq_zero_lem_1040 Φ (matrix_linear_ne_zero_lem 0),
    X.matrix_linear_ne_zero_lem_712.core_arithmetic_eq_lem_22350 coreArithmeticDef_352.1, coreArithmeticDef_352.2, X.matrix_linear_ne_zero_lem_712.core_arithmetic_eq_lem_22350 val_fld_1420.1, val_fld_1420.2, convex_measure_eq_lem_500 (X.h 0), o.core_arithmetic_eq_lem_22350 linear_recurrence_eq_lem_476,
    (convex_measure_eq_zero_lem_776 Φ (abs_eq_lem_450 Φ le_rfl) 0).1,
    convex_measure_eq_lem_1328 Φ, hg, convex_measure_eq_lem_5212 Φ]
  simp only [T]
  push_cast
  linear_combination -((↑p + 1) ^ 2 / 4) * E - (↑p + 1) ^ 2 / 4 * D

variable [IsAlgClosed K] (hM : M.mass_2 = 1)
include hM
theorem convex_measure_eq_lem_5082 : norm_integral_eq_of_measurable_lem Φ.sig ^ 2 = X.S ^ 2 := by
  have e := (convex_measure_eventually_lem_52 Φ).2
  rw [TensorLiouvilleUltraNs.sig, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, X.matrix_linear_ne_zero_lem_712.core_arithmetic_eq_lem_22350 (convex_measure_eventually_lem_52 Φ).1, e, convex_measure_le_lem_1690,
    ConvexMeasureNs34.convex_measure_eq_lem_6568 hM X, X.matrix_linear_ne_zero_lem_712.witt_subspace_eq_of_matrix_zmod_lem]
  have hV : norm_integral_eq_of_measurable_lem X.V ^ 2 = 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 := by
    rw [ConvexMeasureNs34.V, convex_measure_le_lem_3988, X.prop_fld_870, X.matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_lem 1)]
    ring
  push_cast
  nlinarith [hV]

section PolynomialRingsNs712
variable {a' : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} {c : ConvexMeasureNs552 (a.comp (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) a'} {b' : N.F}
  (hc : ConvexMeasureNs826.TensorLiouvilleNs98 c.toConvexMeasureNs2184 Φ.b b')
include hc
private theorem convex_measure_le_lem_714 :
    (p ^ 2 + 1) * norm_integral_eq_of_measurable_lem (CoreArithmeticNs226 Φ c b' (e p 0)) ^ 2 + p * (X.S ^ 2 - 2 * norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2) ≤
    zmodDef_400 (fun s => CoreArithmeticNs226 Φ c b' (absZmodDef_34 s)) ^ 2 := by
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have pl := Φ.CombinatoricsGraphNs350
  have convexMeasureDef_462 := convex_measure_le_lem_1816 Φ hc hM (abs_eq_lem_450 Φ (by norm_num)) t
  have key : ((p : ℝ) + 1) ^ 2 * ((t : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 - 2 * t * tensorLiouvilleDef_126 Φ.b (X.f 0)) =
      p ^ 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 - 2 * p * (p + 1) * tensorLiouvilleDef_126 Φ.b (X.f 0) := by
    have : (p : ℝ) + 1 ≠ 0 := by positivity
    simp only [t]
    push_cast
    field_simp
  rw [convex_measure_eq_lem_3880 Φ hc (matrix_linear_ne_zero_lem 0), convex_measure_le_lem_1690, convex_measure_eq_lem_6568 hM X, convex_measure_eq_lem_5212 Φ]
  rw [convex_measure_eq_lem_6568 hM X, add_zero] at pl
  rw [convex_measure_eq_lem_5212 Φ] at convexMeasureDef_462
  rw [convex_measure_eq_lem_1328 Φ] at key convexMeasureDef_462
  linear_combination pl + convexMeasureDef_462 + key

private theorem convex_measure_le_lem_1398 (hb' : ∀ g, a'.convexMeasureDef_370 g b' = b') :
    X.S ^ 2 / 2 ≤ norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 + tensorLiouvilleDef_126 (CoreArithmeticNs226 Φ c b' (e p 0)) (CoreArithmeticNs226 Φ c b' (e p 1)) := by
  have st := convex_measure_le_lem_714 Φ hM hc
  have up := convex_measure_le_of_zmod_lem_10 ((convex_measure_eq_lem_6134 c.toConvexMeasureNs2184).trans hM) (fun s => CoreArithmeticNs226 Φ c b' (absZmodDef_34 s))
    (n := norm_integral_eq_of_measurable_lem (CoreArithmeticNs226 Φ c b' (e p 0)) ^ 2) (t := tensorLiouvilleDef_126 (CoreArithmeticNs226 Φ c b' (e p 0)) (CoreArithmeticNs226 Φ c b' (e p 1)))
    (fun s => by rw [convex_measure_eq_lem_3880 Φ hc (matrix_linear_ne_zero_of_zmod_lem_20 s), convex_measure_eq_lem_3880 Φ hc (matrix_linear_ne_zero_lem 0)])
    (fun s s' h => convex_measure_eq_of_zmod_lem_42 Φ hb' h)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  nlinarith

end PolynomialRingsNs712
theorem convex_measure_le_lem_1856 : X.S ^ 2 / 2 ≤ norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 := by
  obtain ⟨O', c, b', hc, hb'⟩ :=
    convex_measure_exists_lem_358 (⟨M, a.comp (polynomial_rings_eq_lem_944 p matrixLinearDef_636), hM⟩ : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) Φ.b fun g => Φ.convex_measure_eq_lem_6812 g
  have h₁ := convex_measure_le_lem_1398 Φ hM hc hb'
  have h₂ := convex_measure_le_lem_3096 Φ hc hb'
  linarith

theorem convex_measure_exists_lem_126 (hb : norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 ≤ X.S ^ 2 / 2) {a' : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
    (c : ConvexMeasureNs552 (a.comp (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) a')
    {b' : N.F} (hc : ConvexMeasureNs826.TensorLiouvilleNs98 c.toConvexMeasureNs2184 Φ.b b') (hb' : ∀ g, a'.convexMeasureDef_370 g b' = b') :
    ∃ Q : MatrixLinearNs2836 a', (∀ v, Q.F v = c.convexMeasureDef_370 (Φ.H v) ⊞₂ b') ∧ Q.CoreArithmeticNs2236 ∧
      (p ^ 2 + 1) * norm_integral_eq_of_measurable_lem (Q.F (e p 0)) ^ 2 ≤ zmodDef_400 (fun s => Q.F (absZmodDef_34 s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.convexMeasureDef_370 (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : ConvexMeasureNs34 a, Φ.ConvexMeasureNs1696 G 0 →
        ∃ G' : ConvexMeasureNs34 a', c.CoreArithmeticNs3616 (G.tensor_liouville_le_lem_2 matrixLinearDef_636) G' ∧ Q.ConvexMeasureNs1696 G' := by
  have hbl : norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 = X.S ^ 2 / 2 := le_antisymm hb (convex_measure_le_lem_1856 Φ hM)
  have matrix_linear_le_lem_662 : tensorLiouvilleDef_126 (CoreArithmeticNs226 Φ c b' (e p 0)) (CoreArithmeticNs226 Φ c b' (e p 1)) = 0 :=
    le_antisymm (convex_measure_le_lem_3096 Φ hc hb') (by linarith [convex_measure_le_lem_1398 Φ hM hc hb'])
  have star := convex_measure_le_lem_714 Φ hM hc
  rw [hbl, show X.S ^ 2 - 2 * (X.S ^ 2 / 2) = 0 by ring, mul_zero, add_zero] at star
  have hn : ∀ s, norm_integral_eq_of_measurable_lem (CoreArithmeticNs226 Φ c b' (absZmodDef_34 s)) ^ 2 = norm_integral_eq_of_measurable_lem (CoreArithmeticNs226 Φ c b' (e p 0)) ^ 2 := fun s => by
    rw [convex_measure_eq_lem_3880 Φ hc (matrix_linear_ne_zero_of_zmod_lem_20 s), convex_measure_eq_lem_3880 Φ hc (matrix_linear_ne_zero_lem 0)]
  have flat := convex_measure_eq_of_zmod_lem_470 (fun s => CoreArithmeticNs226 Φ c b' (absZmodDef_34 s)) hn
    (fun s s' h => (convex_measure_eq_of_zmod_lem_42 Φ hb' h).trans matrix_linear_le_lem_662) star (a := OnePoint.infty)
    (b := ((1 : ZMod p) : OnePoint (ZMod p))) (s := ((0 : ZMod p) : OnePoint (ZMod p)))
    (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
  simp only [absZmodDef_34, one_smul, zero_smul, add_zero] at flat
  let Q : MatrixLinearNs2836 a' :=
    { F := CoreArithmeticNs226 Φ c b'
      prop_fld_178 := fun g d hd => convex_measure_eq_lem_4346 Φ hb' g hd
      convex_measure_eq_lem_2454 := fun r d hr => by simp only [CoreArithmeticNs226, Φ.convex_measure_ne_zero_lem_106 r d hr]
      mean := convex_measure_eq_zero_lem_880 Φ hc
      prop_fld_870 := matrix_linear_le_lem_662
      convex_measure_eq_of_lin_indep_zmod_lem_2 := by rw [convex_measure_eq_lem_5090, flat, convex_measure_eq_lem_5090] }
  refine ⟨Q, fun v => rfl, fun ξ hξ => convex_measure_le_lem_1874 Φ hc hb' hξ, star, ?_, ?_⟩
  · have linear_recurrence_eq_lem_486 : X.IsMatrixLinearEqPred1266 1 Φ.b := convex_measure_eq_lem_3708 Φ (abs_eq_lem_450 Φ le_rfl) 0
    have e1 := (convex_measure_eq_lem_1446 Φ hc (core_arithmetic_eq_lem_16966 X 1) linear_recurrence_eq_lem_486 (abs_eq_lem_450 Φ (i := 1) (by norm_num))).2
    have mvpoly_poly_eq_lem_1986 : tensorLiouvilleDef_126 Φ.b (X.f 1) = 0 := (convex_measure_eq_zero_lem_776 Φ (abs_eq_lem_450 Φ le_rfl) 0).1
    change dist (CoreArithmeticNs226 Φ c b' (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.toConvexMeasureNs2184.convexMeasureDef_370 (X.f 1)) ^ 2 = _
    rw [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_2442, X.matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_lem 1), e1, mvpoly_poly_eq_lem_1986, convex_measure_eq_lem_3238,
      convex_measure_eq_lem_3880 Φ hc (matrix_linear_ne_zero_lem 0), convex_measure_le_lem_1690, convex_measure_eq_lem_6568 hM X, convex_measure_eq_lem_5212 Φ, hbl]
    push_cast
    ring
  · intro G hG
    have ho : FilteredRingGrading.ConvexMeasureShiftNs ((G.tensor_liouville_le_lem_2 matrixLinearDef_636).f 0) ((G.tensor_liouville_le_lem_2 matrixLinearDef_636).h 0) := core_arithmetic_eq_lem_16966 _ 0
    have abs_eq_lem_1206 : (G.tensor_liouville_le_lem_2 matrixLinearDef_636).IsMatrixLinearEqPred1266 0 Φ.b := by
      simpa [ConvexMeasureNs34.IsMatrixLinearEqPred1266] using
        ((ConvexMeasureNs1696.convex_measure_ne_zero_lem_6 Φ hG).2 (e p 0) (IsZmodEventuallyPred p 0) (convex_measure_eq_lem_5268 0) (by simp)).1
    have hH : ∀ i ≤ 1, (G.tensor_liouville_le_lem_2 matrixLinearDef_636).IsMatrixLinearEqPred1266 0 (Φ.H (e p i)) := fun i hi => by
      interval_cases i
      · simpa [ConvexMeasureNs34.IsMatrixLinearEqPred1266] using ConvexMeasureNs1696.abs_eq_lem_450 Φ hG (i := 1) (by norm_num)
      · simpa [ConvexMeasureNs34.IsMatrixLinearEqPred1266] using (convex_measure_eq_zero_lem_144 Φ (ConvexMeasureNs1696.abs_eq_lem_450 Φ hG le_rfl) (matrix_linear_ne_zero_lem 1)
          (convex_measure_eq_lem_5268 0) (v := e p 0) (by simp) (by simp)).1
    obtain ⟨o, -, -⟩ := convex_measure_prop_lem_1612 hc ho abs_eq_lem_1206
    exact ⟨_, convex_measure_eq_lem_5780 c o, (convex_measure_eq_lem_1446 Φ hc ho abs_eq_lem_1206 (hH 0 (by norm_num))).1,
      (convex_measure_eq_lem_1446 Φ hc ho abs_eq_lem_1206 (hH 1 le_rfl)).1⟩
end TensorLiouvilleUltraNs
theorem convex_measure_prop_lem_1646 [IsAlgClosed K] (hM : M.mass_2 = 1) {X P : ConvexMeasureNs34 a} (hc : ConvexMeasureNs92 X P) {x : ℝ}
    (hx : x ≤ X.S ^ 2) (hs : (p ^ 2 + 1) * norm_integral_eq_of_measurable_lem (P.f 0) ^ 2 ≤ P.matrixLinearDef_20)
    (hd : dist (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0) ^ 2 ≤ x / 2) : ConvexMeasureNs2172 X P := by
  classical
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have convex_measure_eq_lem_6218 : norm_integral_eq_of_measurable_lem (P.convex_measure_eq_lem_6218 OnePoint.infty) ^ 2 = norm_integral_eq_of_measurable_lem (P.f 0) ^ 2 / 2 := by
    rw [← convex_measure_eq_zero_lem_266, P.matrix_linear_eq_lem_12230.matrix_linear_eq_lem_4708, ite_eq_left rfl, convex_measure_eq_lem_828, convex_measure_eq_zero_lem_266]
  have injDef_56 : P.ConvexMeasureNs1760 := by
    apply card_zmod_eq_lem_22 hM
    rw [convex_measure_eq_lem_6218]
    rw [convex_measure_eq_lem_6568 hM P] at hs
    nlinarith
  refine ⟨hc, injDef_56, le_antisymm (convex_measure_le_lem_3124 hM X injDef_56) ?_⟩
  have g2 := convex_measure_eq_lem_4760 hc
  have mvpoly_poly_det_exists_lem_2 := abs_le_lem_16 (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0)
  rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500] at mvpoly_poly_det_exists_lem_2
  rw [convex_measure_eq_lem_828] at g2
  push_cast at mvpoly_poly_det_exists_lem_2
  have matrixLinearDef_936 : 0 ≤ abelian_heights_eq_lem_3072 X P := dist_nonneg
  have s0 : 0 ≤ X.S := convex_measure_eq_zero_lem_728 _
  nlinarith

end PlacedTensorLiouville.MatrixLinearNs370
