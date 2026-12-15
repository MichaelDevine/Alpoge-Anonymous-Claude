module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618AbsEq1154
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod324
public import Proofs.ConvexMeasure.LiftConeConvexMeasure714Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense]

def zmodDef_260 (G : Subgroup convexMeasureDef_312) [Fintype G] (s : OnePoint (ZMod p)) (t : ℝ≥0) (w : CurveReduction p W.M) (z : W.M.F) : ℝ :=
  𝔼 g : G, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (t • ((g : convexMeasureDef_312) • z)) w

def zmodDef_384 (I₀ : Finset CombinatoricsGraphNs16) (G : Subgroup convexMeasureDef_312) [Fintype G] (s : OnePoint (ZMod p)) (t : ℝ≥0) (w : CurveReduction p W.M)
    (θ : ℝ≥0) (u : W.M.F) : ℝ :=
  𝔼 g : G, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (t • (u ⊞₂ θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀))) w

variable {I₀ : Finset CombinatoricsGraphNs16} {G : Subgroup convexMeasureDef_312} [Fintype G] {s : OnePoint (ZMod p)} {t : ℝ≥0} {w : CurveReduction p W.M}

theorem convex_measure_eq_lem_4432 : IsConvexMeasureLePred68 (zmodDef_260 G s t w) := by
  intro x y τ hτ
  unfold zmodDef_260
  rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun g _ => ?_
  have hc := ConvexMeasureNs1422.matrix_linear_eq_lem_7412 w (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (t • ((g : convexMeasureDef_312) • x)) (t • ((g : convexMeasureDef_312) • y)) τ hτ
  rw [CoreArithmeticNs176.convex_measure_eq_lem_5964 (g : convexMeasureDef_312) x y hτ, CoreArithmeticNs3666.convex_measure_eq_lem_5964 t _ _ hτ]
  exact hc

theorem convex_measure_le_lem_2482 {g : convexMeasureDef_312} (hg : g ∈ G) (z : W.M.F) : zmodDef_260 G s t w (g • z) = zmodDef_260 G s t w z := by
  unfold zmodDef_260
  simp_rw [smul_smul]
  refine Fintype.expect_equiv (Equiv.mulRight ⟨g, hg⟩) _ _ fun h => ?_
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul]

theorem convex_measure_le_lem_2678 (z z' : W.M.F) :
    zmodDef_260 G s t w z - zmodDef_260 G s t w z' ≤ t * norm_integral_eq_of_measurable_lem w * dist z z' := by
  unfold zmodDef_260
  rw [← Finset.expect_sub_distrib]
  calc _ ≤ 𝔼 _g : G, (t * norm_integral_eq_of_measurable_lem w * dist z z' : ℝ) := Finset.expect_le_expect fun g _ => by
        have h := ConvexMeasureNs1422.matrix_linear_le_lem_2242 w (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (t • ((g : convexMeasureDef_312) • z)) (t • ((g : convexMeasureDef_312) • z'))
        rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, _root_.dist_smul] at h
        calc _ ≤ (t : ℝ) * dist z z' * norm_integral_eq_of_measurable_lem w := h
          _ = _ := by ring
    _ = _ := Finset.expect_const Finset.univ_nonempty _

theorem convex_measure_le_lem_330 (z : W.M.F) : zmodDef_260 G s t w z ≤ zmodDef_260 G s t w (Lift.IsAbsMemPred4 G z) := by
  haveI : Nonempty W.M.F := ⟨0⟩
  haveI : IsIsometricSMul G W.M.F := ⟨fun g => isometry_smul W.M.F (g : convexMeasureDef_312)⟩
  have hlip : LipschitzWith (t * (norm_integral_eq_of_measurable_lem w).toNNReal) (zmodDef_260 G s t w) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have h1 := convex_measure_le_lem_2678 (G := G) (s := s) (t := t) (w := w) a b
    have h2 := convex_measure_le_lem_2678 (G := G) (s := s) (t := t) (w := w) b a
    rw [dist_comm b a] at h2
    rw [Real.dist_eq, abs_sub_le_iff]
    push_cast
    rw [Real.coe_toNNReal _ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 w)]
    exact ⟨h1, h2⟩
  have hK : ConvexMeasureNs650 {y : W.M.F | zmodDef_260 G s t w z ≤ zmodDef_260 G s t w y} := by
    refine ⟨isClosed_le continuous_const hlip.continuous, fun x hx y hy τ hτ => ?_,
      ⟨z, show zmodDef_260 G s t w z ≤ zmodDef_260 G s t w z from le_rfl⟩⟩
    have hc := convex_measure_eq_lem_4432 (G := G) (s := s) (t := t) (w := w) x y τ hτ
    have ha := mul_le_mul_of_nonneg_left (Set.mem_setOf_eq ▸ hx) (sub_nonneg.2 hτ.2)
    have hb := mul_le_mul_of_nonneg_left (Set.mem_setOf_eq ▸ hy) hτ.1
    show zmodDef_260 G s t w z ≤ _
    nlinarith
  have h0 : ∀ i ∈ (Finset.univ : Finset G), (0 : ℝ) ≤ 1 / Fintype.card G := fun _ _ => by positivity
  have h1 : ∑ _i ∈ (Finset.univ : Finset G), (1 / Fintype.card G : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hm := CoreArithmeticNs176.core_arithmetic_mem_lem_402 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g : G => g • z) h0 h1 hK
    fun g _ => by
      show zmodDef_260 G s t w z ≤ zmodDef_260 G s t w ((g : convexMeasureDef_312) • z)
      rw [convex_measure_le_lem_2482 g.2]
  rw [CoreArithmeticNs176.card_eq_lem_222] at hm
  have hfix : MulAction.fixedPoints G W.M.F = {y | ∀ g ∈ G, g • y = y} := by
    ext y
    simp [MulAction.mem_fixedPoints, Subgroup.smul_def]
  rw [hfix] at hm
  exact hm

theorem convex_measure_le_lem_1572 (θ : ℝ≥0) (u u' : W.M.F) :
    zmodDef_384 I₀ G s t w θ u - zmodDef_384 I₀ G s t w θ u' ≤ t * norm_integral_eq_of_measurable_lem w * dist u u' := by
  unfold zmodDef_384
  rw [← Finset.expect_sub_distrib]
  calc _ ≤ 𝔼 _g : G, (t * norm_integral_eq_of_measurable_lem w * dist u u' : ℝ) := Finset.expect_le_expect fun g _ => by
        set a := θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀)
        have h := ConvexMeasureNs1422.matrix_linear_le_lem_2242 w (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (t • (u ⊞₂ a)) (t • (u' ⊞₂ a))
        rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem] at h
        have h2 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 u a u' a
        rw [dist_self, add_zero] at h2
        calc _ ≤ (t : ℝ) * dist (u ⊞₂ a) (u' ⊞₂ a) * norm_integral_eq_of_measurable_lem w := h
          _ ≤ (t : ℝ) * dist u u' * norm_integral_eq_of_measurable_lem w :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 t.2) (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 w)
          _ = _ := by ring
    _ = _ := Finset.expect_const Finset.univ_nonempty _

theorem convex_measure_eq_lem_5088 (hG : ∀ g ∈ G, convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀) {u : W.M.F} (hu : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) u) (θ : ℝ≥0) :
    zmodDef_384 I₀ G s t w θ u = zmodDef_260 G s t w (u ⊞₂ θ • convexMeasureDef_424 W I₀) := by
  unfold zmodDef_384 zmodDef_260
  refine Finset.expect_congr rfl fun g _ => ?_
  rw [convex_measure_eq_lem_6436 (hG g g.2) hu θ]

end AnalyticZeroFree
