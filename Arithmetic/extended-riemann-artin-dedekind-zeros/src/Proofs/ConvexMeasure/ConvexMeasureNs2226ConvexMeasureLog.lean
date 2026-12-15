module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodZmodEq
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_prop_of_log_zmod_lem_12 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : ℕ} [NeZero Q]
    [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T / 2)
    (J : σ → w.ConvexMeasureNs1206 sc Q a) (ζ : ZmodLogZmodStruct w sc q a) {B : towerBound → σ → ZMod Q} {Z : towerBound → σ → ZMod q}
    (h_step_hyp_11636 : MatrixLinearNs1134 fun o => (B o, Z o)) :
    tensorLiouvilleDef_126 (w.IsZmodEqPred2 (q := fun _ => Q) (a := fun _ => a) J (fun α o => B o α + ((Z o α).val : ZMod Q)))
             (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤
      Real.sqrt (Fintype.card σ) / sc.T * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) := by
  classical
  set F := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B with hF
  have hpi : MatrixLinearNs1134 (fun o α => (B o α, Z o α)) := by
    exact PolynomialRingsNs52.convex_measure_eq_lem_5558
      (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.arrowProdEquivProdArrow σ (fun _ => ZMod Q) (fun _ => ZMod q)).symm) _ h_step_hyp_11636
  obtain ⟨h_nat_deg_hyp_74, hind⟩ := (convex_measure_iff_lem_316 (E := fun α o => (B o α, Z o α))).1 hpi
  obtain ⟨hB, IsConvexMeasureExistsPred82, h_step_hyp_17764⟩ := convex_measure_iff_lem_102.1 h_step_hyp_11636
  obtain ⟨h_step_hyp_30050, h_step_hyp_39024⟩ := (convex_measure_iff_lem_316 (E := fun α o => B o α)).1 hB
  have hX : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (B o) (Z o) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs34.convex_measure_eq_lem_6780 _ h_step_hyp_11636
  obtain ⟨h_step_hyp_28166, -⟩ := (convex_measure_iff_lem_316 (E := fun α o => IsZmodZmodEqPred20 (B o) (Z o) α)).1 hX
  set a : σ → w.A.M.F := fun α => (J α).Y (fun o => B o α + ((Z o α).val : ZMod Q)) with ha
  set b : σ → w.A.M.F := fun α => ζ.Y (fun o => Z o α) with hb
  set f : σ → w.A.M.F := fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => B o α) with hf
  have matrix_eq_lem_2288 : ∀ α, ConvexMeasureConeNs2 (fun o => (B o α, Z o α)) (a α) ∧ (a α).integrable_integral_eq_of_tendsto_lem = 0 := fun α =>
    ⟨((J α).fix _ (h_step_hyp_28166 α)).mono (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (fun o => (B o α, Z o α)) fun p => p.1 + (p.2.val : ZMod Q)),
      (J α).mean _ (h_step_hyp_28166 α)⟩
  have hfb : ∀ α, ConvexMeasureConeNs2 (fun o => (B o α, Z o α)) (b α) ∧ (b α).integrable_integral_eq_of_tendsto_lem = 0 := fun α =>
    ⟨(ζ.fix _ (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (h_nat_deg_hyp_74 α))).mono (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (fun o => (B o α, Z o α)) Prod.snd),
      ζ.mean _ (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (h_nat_deg_hyp_74 α))⟩
  have hff : ∀ α, ConvexMeasureConeNs2 (fun o => (B o α, Z o α)) (f α) ∧ (f α).integrable_integral_eq_of_tendsto_lem = 0 := fun α =>
    ⟨(convex_measure_eq_lem_6708 (h_step_hyp_30050 α).1).mono (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (fun o => (B o α, Z o α)) Prod.fst),
      PolynomialRingsNs52.convex_measure_eq_zero_lem_636 _ (h_step_hyp_30050 α).1⟩
  have hFf : core_arithmetic_prop_lem_1546 Finset.univ f = F := AnalyticZeroFree.artin_galois_eq_lem_10080 w.A h_step_hyp_39024 fun α => (h_step_hyp_30050 α).1
  have h1 : (2 * (1 / 2 : ℝ≥0)) = 1 := by norm_num
  have hL := AnalyticZeroFree.core_arithmetic_eq_lem_5942 w.A hind a f matrix_eq_lem_2288 hff (1 / 2)
  have hR := AnalyticZeroFree.core_arithmetic_eq_lem_5942 w.A hind b f hfb hff (1 / 2)
  rw [h1, one_smul, hFf] at hL hR
  simp only [one_smul] at hL hR
  have hcell : ∀ α, dist (a α ⊞₂ f α) (b α ⊞₂ f α) ≤ 1 / sc.T := by
    intro α
    have h := ζ.cell Q hq hQ (J α) (fun o => B o α) (fun o => Z o α) (h_nat_deg_hyp_74 α)
    have he : mvpolyPolyDef_12 (fun o => B o α) (core_arithmetic_iff_lem_206 fun o => Z o α) = fun o => B o α + ((Z o α).val : ZMod Q) := by
      funext o
      simp [mvpolyPolyDef_12, core_arithmetic_iff_lem_206]
    rw [he] at h
    exact h
  have hfix : ∀ k, ConvexMeasureConeNs2 (fun o => (B o k, Z o k)) (a k ⊞₂ f k) ∧ (a k ⊞₂ f k).integrable_integral_eq_of_tendsto_lem = 0 := fun k =>
    ⟨ConvexMeasureNs506.convex_measure_eq_lem_178 (matrix_eq_lem_2288 k).1 (hff k).1, by rw [FilteredRingGrading.convex_measure_eq_lem_1062, (matrix_eq_lem_2288 k).2, (hff k).2, add_zero]⟩
  have h_val_hyp_268 : ∀ k, ConvexMeasureConeNs2 (fun o => (B o k, Z o k)) (b k ⊞₂ f k) ∧ (b k ⊞₂ f k).integrable_integral_eq_of_tendsto_lem = 0 := fun k =>
    ⟨ConvexMeasureNs506.convex_measure_eq_lem_178 (hfb k).1 (hff k).1, by rw [FilteredRingGrading.convex_measure_eq_lem_1062, (hfb k).2, (hff k).2, add_zero]⟩
  have has_deriv_eq_lem_62 := AnalyticZeroFree.sum_eq_lem_2044 w.A hind _ _ hfix h_val_hyp_268
  have hT : (0 : ℝ) < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_finrank_le_hyp_120 : dist (core_arithmetic_prop_lem_1546 Finset.univ fun k => a k ⊞₂ f k) (core_arithmetic_prop_lem_1546 Finset.univ fun k => b k ⊞₂ f k) ≤
      Real.sqrt (Fintype.card σ) / sc.T := by
    have hs : dist (core_arithmetic_prop_lem_1546 Finset.univ fun k => a k ⊞₂ f k) (core_arithmetic_prop_lem_1546 Finset.univ fun k => b k ⊞₂ f k) ^ 2 ≤
        (Real.sqrt (Fintype.card σ) / sc.T) ^ 2 := by
      rw [has_deriv_eq_lem_62, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ k, dist (a k ⊞₂ f k) (b k ⊞₂ f k) ^ 2 ≤ ∑ _k : σ, (1 / sc.T) ^ 2 :=
            Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hcell k) 2
        _ = (Fintype.card σ : ℝ) / sc.T ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, one_pow]; ring
    exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hs
  have hpz : ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 Finset.univ b) ∧ (core_arithmetic_prop_lem_1546 Finset.univ b).integrable_integral_eq_of_tendsto_lem = 0 :=
    ⟨(ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : σ => ζ.toConvexMeasureNs1988).fix Z IsConvexMeasureExistsPred82, (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : σ => ζ.toConvexMeasureNs1988).mean Z IsConvexMeasureExistsPred82⟩
  have h_ne_zero_hyp_1312 : tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ b) F = 0 := by
    have h := ConvexMeasureNs878.convex_measure_eq_lem_3396 h_step_hyp_17764.symm (convex_measure_eq_lem_3976 hpz.2) hpz.1 ((closed_abs_eq_lem_2 B).1.zero) (convex_measure_eq_lem_6708 hB.1)
    rwa [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578] at h
  have e1 := CoreArithmeticNs2318.abs_eq_lem_472 F (core_arithmetic_prop_lem_1546 Finset.univ a) 1
  have e2 := CoreArithmeticNs2318.abs_eq_lem_472 F (core_arithmetic_prop_lem_1546 Finset.univ b) 1
  rw [one_smul, hL] at e1
  rw [one_smul, hR] at e2
  have hq4 := convex_measure_le_lem_486 (core_arithmetic_prop_lem_1546 Finset.univ fun k => a k ⊞₂ f k) (core_arithmetic_prop_lem_1546 Finset.univ fun k => b k ⊞₂ f k) F 0
  rw [convex_measure_eq_zero_lem_128, convex_measure_eq_zero_lem_128] at hq4
  have hn : dist F 0 = norm_integral_eq_of_measurable_lem F := rfl
  rw [hn] at hq4
  have h_ne_zero_hyp_980 : 0 ≤ norm_integral_eq_of_measurable_lem F := dist_nonneg
  change tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ a) F ≤ _
  rw [convex_measure_eq_lem_500] at h_ne_zero_hyp_1312
  rw [convex_measure_eq_lem_500 (core_arithmetic_prop_lem_1546 Finset.univ fun k => a k ⊞₂ f k) F,
    convex_measure_eq_lem_500 (core_arithmetic_prop_lem_1546 Finset.univ fun k => b k ⊞₂ f k) F] at hq4
  have hm := mul_le_mul_of_nonneg_right h_finrank_le_hyp_120 h_ne_zero_hyp_980
  rw [convex_measure_eq_lem_500]
  linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226
