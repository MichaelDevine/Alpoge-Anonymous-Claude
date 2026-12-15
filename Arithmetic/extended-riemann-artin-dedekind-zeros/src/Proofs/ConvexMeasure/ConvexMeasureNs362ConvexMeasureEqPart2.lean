module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConvexMeasureNs362ConvexMeasureEqPart3
import Proofs.ConvexMeasure.ConvexMeasureNs1118ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs362

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open PolynomialRingsNs52 ConvexMeasureNs1118

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_eq_of_inj_card_lem {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]
    {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_eq_hyp_1778 : Fintype.card σ * R' ≤ R)
    (z : Fin k → ∀ α, ConvexMeasureNs1988 w (Γ' α)) {o : ℝ} (hz : ∀ v α, WittSubspaceNs982 (z v α) (R' / t) o) :
    MatrixLinearExpansionNs (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R fun v => ConvexMeasureNs1988.coreArithmeticDef_34 (z v)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R' fun v => z v α)
      ((2 * o + 22 / t) * Fintype.card σ) := by
  intro X hX
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  have polynomial_rings_eq_lem_1442 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have hg := matrix_linear_exists_lem_288.1
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 fun o => X o α := fun α =>
    convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9628 _ (convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.piSplitAt α Γ')) X hX)
  choose u hu hud using fun v α => hz v α (fun o => X o α) (h_step_hyp_7040 α)
  set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with hq
  set n : ℕ := Fintype.card σ with hn
  set a : Fin k → σ → w.A.M.F := fun v α => (z v α).Y fun o => X o α with ha
  set convexMeasureDef_462 : Fin k → σ → w.A.M.F := fun v α => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • a v α) with h_step_hyp_18
  have val_fld_5684 : ∀ v α, ConvexMeasureNs2026.ConvexMeasureNs836 (convexMeasureDef_462 v α) R' := fun v α => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R' _
  have hfix : ∀ v α, ConvexMeasureConeNs2 (fun o => X o α) (convexMeasureDef_462 v α) := fun v α =>
    convex_measure_eq_lem_5608 (convex_measure_eq_lem_1416 ((z v α).fix _ (h_step_hyp_7040 α)) t) R'
  set F : σ → w.A.M.F := fun α => (matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v))
    (convex_measure_ne_of_inj_lem hν) (fun v => convexMeasureDef_462 v α) R' (fun v => val_fld_5684 v α)).matrixLinearDef_38.convex_measure_eq_lem_120 q with hF
  set absDef_460 := injDef_34 hν t R (fun v => ConvexMeasureNs1988.coreArithmeticDef_34 (z v)) X with hDL
  have hlen : (Finset.univ : Finset σ).toList.length = n := by rw [Finset.length_toList, Finset.card_univ]
  have hS : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (((Finset.univ : Finset σ).toList.map (convexMeasureDef_462 v)).foldr (· ⊞₂ ·) 0)
      ((Finset.univ : Finset σ).toList.length * R') := fun v => convex_measure_prop_lem_266 _ (val_fld_5684 v)
  set IsMvpolyPolyExistsPred176 := matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν)
    (fun v => ((Finset.univ : Finset σ).toList.map (convexMeasureDef_462 v)).foldr (· ⊞₂ ·) 0)
    ((Finset.univ : Finset σ).toList.length * R') hS with h_mem_hyp_3828
  have h_step_hyp_62566 : absDef_460.g = IsMvpolyPolyExistsPred176.g := by rw [hDL, h_mem_hyp_3828]; rfl
  have h_mem_hyp_3538 : ∀ v, absDef_460.z v = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • core_arithmetic_prop_lem_1546 Finset.univ (a v)) := fun v => by rw [hDL]; rfl
  have h_step_hyp_3496 : ∀ v, IsMvpolyPolyExistsPred176.z v = core_arithmetic_prop_lem_1546 Finset.univ (convexMeasureDef_462 v) := fun v => by rw [h_mem_hyp_3828]; rfl
  have c1 : dist (absDef_460.matrixLinearDef_38.convex_measure_eq_lem_120 q) (IsMvpolyPolyExistsPred176.matrixLinearDef_38.convex_measure_eq_lem_120 q) ≤ k * (n * (2 * (t * o) + 3)) := by
    refine (ConvexMeasureNs2026.sum_le_lem_754 absDef_460 IsMvpolyPolyExistsPred176 h_step_hyp_62566 q polynomial_rings_eq_lem_1442).trans ?_
    calc _ ≤ ∑ _v : Fin k, ((n : ℝ) * (2 * (t * o) + 3)) := Finset.sum_le_sum fun v _ => by
          rw [h_mem_hyp_3538, h_step_hyp_3496]
          have h_eq_hyp_2588 : (Finset.univ : Finset σ).card * R' ≤ R := by rw [Finset.card_univ]; exact h_eq_hyp_1778
          have := card_le_lem_896 (R := R) (R' := R') (Finset.univ : Finset σ) ht h_eq_hyp_2588
            (u := u v) (a := a v) (fun α => hu v α) (fun α => hud v α)
          rw [Finset.card_univ] at this
          exact this
      _ = k * (n * (2 * (t * o) + 3)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have c2 : dist (IsMvpolyPolyExistsPred176.matrixLinearDef_38.convex_measure_eq_lem_120 q) (core_arithmetic_prop_lem_1546 Finset.univ F) ≤ 10 * k * n := by
    have := convex_measure_prop_of_inj_lem_34 hν matrix_linear_exists_lem_288 hX val_fld_5684 hfix (Finset.univ : Finset σ).toList (Finset.nodup_toList _)
      ((Finset.univ : Finset σ).toList.length * R') hS
    refine this.trans (le_of_eq ?_)
    rw [hlen]
  have hY : (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R fun v => ConvexMeasureNs1988.coreArithmeticDef_34 (z v)).Y X = ((k : ℝ≥0) * t)⁻¹ • (absDef_460.matrixLinearDef_38.convex_measure_eq_lem_120 q).matrix_linear_eq_lem_3254 := rfl
  have hY' : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R' fun v => z v α).Y X =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => ((k : ℝ≥0) * t)⁻¹ • (F α).matrix_linear_eq_lem_3254 := rfl
  rw [hY, hY', ← convex_measure_eq_lem_336, ← convex_measure_eq_lem_4890, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have matrix_linear_eq_lem_12938 := FilteredRingGrading.abs_le_lem_1176 hm (absDef_460.matrixLinearDef_38.convex_measure_eq_lem_120 q) (core_arithmetic_prop_lem_1546 Finset.univ F)
  have h_mem_hyp_2520 : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  rw [h_mem_hyp_2520]
  have core_arithmetic_eq_lem_17526 : (0 : ℝ) < k * t := mul_pos core_arithmetic_exists_lem_758 matrix_linear_exists_lem_1318
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (n * (2 * (t * o) + 3)) + 10 * k * n) :=
        mul_le_mul_of_nonneg_left (matrix_linear_eq_lem_12938.trans ((dist_triangle _ _ _).trans (add_le_add c1 c2)))
          (inv_nonneg.mpr core_arithmetic_eq_lem_17526.le)
    _ = (2 * o + 13 / t) * n := by field_simp; ring
    _ ≤ (2 * o + 22 / t) * n := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
        have : (13 : ℝ) / t ≤ 22 / t := div_le_div_of_nonneg_right (by norm_num) matrix_linear_exists_lem_1318.le
        linarith

end ArtinDedekindLSeries.ConvexMeasureNs362
