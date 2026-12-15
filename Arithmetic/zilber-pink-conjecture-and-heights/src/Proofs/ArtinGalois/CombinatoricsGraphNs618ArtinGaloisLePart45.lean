module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart97
public import Proofs.MatrixLinear.FieldMatrixLinearInj
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart47
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart45
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs248
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_of_log_exp_lem (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {T : ℝ} {N : ℕ} [NeZero N] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426]
    [Fintype h_step_hyp_44734] (X : towerBound → convexMeasureDef_696 w.D N) (T₀ : towerBound → h_step_hyp_47426) (T₁ : towerBound → h_step_hyp_44734) (h_le_hyp_470 : MatrixLinearNs1134 fun o => (X o, T₀ o, T₁ o))
    (hN : (Fintype.card w.D : ℝ) * Real.log N ≤ T) (h_mem_hyp_3464 : (Fintype.card h_step_hyp_47426 : ℝ) ≤ Real.exp T)
    (h_exp_card_le_hyp_4 : (Fintype.card h_step_hyp_44734 : ℝ) ≤ Real.exp T) (U : towerBound → 𝓞 L) (hU : IsConvexMeasureEqPred184 U T₁) :
    ∃ MatrixLinearNs2220 : WittSubspaceNs122, norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top w.W) ^ 2 ≤ 3 * T ∧
      (w.res p).primeDef_126 (MatrixLinearNs2220.top w.W) ⊞₂ (w.res p).primeDef_126 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) = 0 ∧
      ∀ u : 𝓞 L, MatrixLinearNs1134 (fun o => (w.zmodDef_188 1 X (fun o => u * U o) o, T₀ o)) ∧
        (w.res p).primeDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W T₁) ⊞₂ (w.res p).primeDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => (w.zmodDef_188 1 X (fun o => u * U o) o, T₀ o)) =
          (w.res p).primeDef_126 (MatrixLinearNs2220.top w.W) := by
  classical
  obtain ⟨MatrixLinearNs2220, h_sum_hyp_130, -⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 h_le_hyp_470 (ConvexMeasureNs72.convex_measure_eq_lem_6748 h_le_hyp_470.1)
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have val_fld_2864 : 0 ≤ T := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN1)) hN
  refine ⟨MatrixLinearNs2220, ?_, ?_, ?_⟩
  · rw [WittSubspaceNs122.Is.top h_sum_hyp_130, convex_measure_eq_lem_5852 h_le_hyp_470.1]
    refine (AnalyticZeroFree.log_card_sum_le_lem_20 h_le_hyp_470.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card (convexMeasureDef_696 w.D N × h_step_hyp_47426 × h_step_hyp_44734)) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith only [val_fld_2864]
    · have h_tot_deg_le_hyp_6 : ((N : ℝ) ^ Fintype.card w.D) ≤ Real.exp T := by
        rw [← Real.exp_log (pow_pos h_le_hyp_1950 _), Real.log_pow]
        exact Real.exp_le_exp.2 hN
      have hc : (Fintype.card (convexMeasureDef_696 w.D N × h_step_hyp_47426 × h_step_hyp_44734) : ℝ) ≤ Real.exp (3 * T) := by
        rw [Fintype.card_prod, Fintype.card_prod, w.card_le_lem_32]
        push_cast
        have matrix_linear_eq_lem_9940 : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [matrix_linear_eq_lem_9940]
        have h_eq_hyp_8490 : (0 : ℝ) ≤ (Fintype.card h_step_hyp_44734 : ℝ) := by positivity
        exact mul_le_mul h_tot_deg_le_hyp_6 (mul_le_mul h_mem_hyp_3464 h_exp_card_le_hyp_4 h_eq_hyp_8490 (Real.exp_pos T).le) (by positivity) (Real.exp_pos T).le
      calc Real.log (Fintype.card (convexMeasureDef_696 w.D N × h_step_hyp_47426 × h_step_hyp_44734)) ≤ Real.log (Real.exp (3 * T)) :=
            Real.log_le_log (by exact_mod_cast h0) hc
        _ = 3 * T := Real.log_exp _
  · show w.toConvexMeasureReductionNs.primeDef_126 p (MatrixLinearNs2220.top w.W) ⊞₂ w.toConvexMeasureReductionNs.primeDef_126 p (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) = 0
    rw [PolynomialRingsNs2332.artin_galois_eq_lem_4882, PolynomialRingsNs2332.artin_galois_eq_lem_5518, CoreArithmeticNs3666.convex_measure_eq_lem_5090]
    exact ConvexMeasureNs878.convex_measure_eq_zero_lem_12 MatrixLinearNs2220
  · intro u
    have hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (X o, T₀ o)) T₁) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_le_hyp_470 (Equiv.prodAssoc (convexMeasureDef_696 w.D N) h_step_hyp_47426 h_step_hyp_44734).symm
    obtain ⟨h_step_hyp_4904, val_fld_5822, hind⟩ := convex_measure_iff_lem_102.1 hE
    let f : h_step_hyp_44734 → 𝓞 L := fun t => if h : ∃ o, T₁ o = t then U h.choose else 0
    have hf : ∀ o, U o = f (T₁ o) := by
      intro o
      have h : ∃ o', T₁ o' = T₁ o := ⟨o, rfl⟩
      simp only [f, h, dite_true]
      exact hU o h.choose h.choose_spec.symm
    let e : h_step_hyp_44734 → (convexMeasureDef_696 w.D N × h_step_hyp_47426) ≃ (convexMeasureDef_696 w.D N × h_step_hyp_47426) := fun t =>
      (Equiv.addRight (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N (u * f t))).prodCongr (Equiv.refl h_step_hyp_47426)
    obtain ⟨h_mem_hyp_1758, h_le_hyp_6506⟩ := Indep.wittSubspaceDef_454 h_step_hyp_4904 hind e
    have hY : (fun o => (e (T₁ o)) (X o, T₀ o)) = fun o => (w.zmodDef_188 1 X (fun o => u * U o) o, T₀ o) := by
      funext o
      simp [e, CombinatoricsGraphNs232.zmodDef_188, coreArithmeticDef_818, hf o]
    rw [hY] at h_mem_hyp_1758 h_le_hyp_6506
    refine ⟨h_mem_hyp_1758, ?_⟩
    show w.toConvexMeasureReductionNs.primeDef_126 p (IsMvpolyPolyIdealEqZeroPred12 w.W T₁) ⊞₂ w.toConvexMeasureReductionNs.primeDef_126 p (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => (w.zmodDef_188 1 X (fun o => u * U o) o, T₀ o)) =
      w.toConvexMeasureReductionNs.primeDef_126 p (MatrixLinearNs2220.top w.W)
    rw [PolynomialRingsNs2332.convex_measure_eq_lem_3152 _ p val_fld_5822.1, PolynomialRingsNs2332.convex_measure_eq_lem_3152 _ p h_mem_hyp_1758.1, WittSubspaceNs122.Is.top h_sum_hyp_130, PolynomialRingsNs2332.convex_measure_eq_lem_3152 _ p h_le_hyp_470.1,
      ← (convex_measure_eq_zero_lem_1022 (W := w.A.res p.1.P) h_le_hyp_6506.symm).1]
    apply convex_measure_eq_lem_5488
    · intro o o' h
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
      obtain ⟨hX, h0, h1⟩ := h
      refine ⟨h1, ?_, h0⟩
      simp only [CombinatoricsGraphNs232.zmodDef_188, coreArithmeticDef_818, hf o, hf o', hX, h1]
    · intro o o' h
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
      obtain ⟨h1, hX, h0⟩ := h
      refine ⟨?_, h0, h1⟩
      simp only [CombinatoricsGraphNs232.zmodDef_188, coreArithmeticDef_818, hf o, hf o', h1] at hX
      exact add_right_cancel hX

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs248
