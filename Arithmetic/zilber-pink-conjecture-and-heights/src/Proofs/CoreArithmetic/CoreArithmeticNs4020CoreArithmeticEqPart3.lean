import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart43
import Proofs.CombinatoricsGraph.CoreArithmeticNs2200CombinatoricsGraphNs282Part2
import Proofs.ConvexMeasure.ConvexMeasureNs1282SurjZmodLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1282 CoreArithmeticNs3666

theorem core_arithmetic_eq_lem_5600 : IsPrimeInjZmodLePred2 := by
  intro p _ _ W _ n j k l η Δ D L c E₁ E₂ Z y x h hj hk hc hE hi hy hx s
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hj' : j + 1 ≤ n := hj
  have h_eq_hyp_3944 : ((L.G j).up (j + 1)).up n = (L.G j).up n := core_arithmetic_eq_lem_5634 j.le_succ hj' _
  have shift : CombinatoricsGraphNs282 (ConvexMeasureNs1340.mul (zmodDef_76 η l) ((L.G (j + 1)).up n)) (ConvexMeasureNs1340.mul (zmodDef_76 η l) ((L.G j).up n)) := by
    refine CombinatoricsGraphNs282.smul (fun L₁ L₂ hL => ?_) _
    rw [← h_eq_hyp_3944]
    exact convex_measure_eq_lem_2878 hj' (fun _ _ hL' => by simpa only [one_smul] using hG'.shift h hG le_rfl hL') hL
  have label : ∀ t : ℤ, convexMeasureDef_462 (ConvexMeasureNs1340.mul (zmodDef_76 η l) ((L.G (j + 1)).up n)) (ConvexMeasureNs1340.mul (zmodDef_76 η l) ((L.G j).up n)) E₁ E₂
      (coreArithmeticDef_22 p t) = x t := fun t => (shift.core_arithmetic_eq_of_zmod_lem_110 hE t).trans (hx t).symm
  have core_arithmetic_eq_of_matrix_lem_476 : convexMeasureDef_462 (ConvexMeasureNs1340.mul (zmodDef_76 η l) ((L.G (j + 1)).up n)) (ConvexMeasureNs1340.mul (zmodDef_76 η l) ((L.G j).up n)) E₁ E₂ =
      convexMeasureDef_462 (ConvexMeasureNs1340.mul (zmodDef_76 η l) (L.G (j + 1))) (ConvexMeasureNs1340.mul (zmodDef_76 η l) ((L.G j).up (j + 1)))
        (zmodZmodDef p (j + 1) ∘ E₁) (zmodZmodDef p (j + 1) ∘ E₂) := by
    rw [← convex_measure_eq_of_zmod_lem_440 hj', ← h_eq_hyp_3944]
  have u := zmod_le_lem_34 hj' hj' hE
  have low : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (zmodZmodDef p (j + 1) ∘ E₁) (zmodZmodDef p (j + 1) ∘ E₂)) (mvpoly_poly_eq_lem_28 E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (zmodZmodDef p (j + 1) a.1, zmodZmodDef p (j + 1) a.2)) e
  have ext := (inj_eq_lem_146 hc).extend_apply y fun _ => 0
  have hq := hG'.smul h hG (zmodDef_76 η l)
  rw [mul_one] at hq
  refine ⟨?_, ?_⟩
  · rw [combinatorics_graph_eq_of_zmod_lem_4 (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label (c v)) (ext v),
      combinatorics_graph_eq_of_zmod_lem_4 fun v => label (c v), combinatorics_graph_eq_of_zmod_lem_4 ext, core_arithmetic_eq_of_matrix_lem_476]
    refine hq.convex_measure_eq_of_zmod_lem_328 h hG u _ (hi.mono low fun _ _ e => e) _ (fun v core_arithmetic_eq_lem_15176 => ?_) _
    obtain ⟨i, rfl⟩ : ∃ i, coreArithmeticDef_22 p (c i) = v := by simpa [convexMeasureDef_14] using core_arithmetic_eq_lem_15176
    exact (ext i).symm ▸ hy i
  · have hk' : 2 * Real.exp (absDef_16 η) ≤ ((convexMeasureDef_14 p c).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
      have e := h.core_arithmetic_le_lem_3084.2.2
      have matrix_linear_eq_lem_662 := h.val_fld_1200
      have linear_recurrence_eq_lem_320 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      rw [card_zmod_eq_lem_24 hc, NNReal.coe_one, mul_one]
      linarith
    have coreArithmeticDef_1216 := (hG'.convex_measure_prop_of_exp_card_lem_14 h hG u (convexMeasureDef_14 p c) le_rfl hk' (coreArithmeticDef_22 p s)).2.1
    have statement_type_bridge : (fun v => (lo η l).toNNReal • convexMeasureDef_462 (fun E => (1 - 1 : ℝ≥0) • (L.G j).up (j + 1) E ⊞₂
        (1 : ℝ≥0) • L.G (j + 1) E) ((L.G j).up (j + 1)) (zmodZmodDef p (j + 1) ∘ E₁) (zmodZmodDef p (j + 1) ∘ E₂) v) =
        convexMeasureDef_462 (ConvexMeasureNs1340.mul (zmodDef_76 η l) (L.G (j + 1))) (ConvexMeasureNs1340.mul (zmodDef_76 η l) ((L.G j).up (j + 1)))
          (zmodZmodDef p (j + 1) ∘ E₁) (zmodZmodDef p (j + 1) ∘ E₂) := funext fun v => by
      simp only [convexMeasureDef_462, tsub_self, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2438, one_smul, convex_measure_eq_lem_5054, zmodDef_76]
    rw [combinatorics_graph_eq_of_zmod_lem_4 fun v => label (c v), ← label s, core_arithmetic_eq_of_matrix_lem_476, ← statement_type_bridge]
    rw [card_zmod_eq_lem_24 hc] at coreArithmeticDef_1216
    exact coreArithmeticDef_1216

end Arithmetic2.E.CoreArithmeticNs4020
