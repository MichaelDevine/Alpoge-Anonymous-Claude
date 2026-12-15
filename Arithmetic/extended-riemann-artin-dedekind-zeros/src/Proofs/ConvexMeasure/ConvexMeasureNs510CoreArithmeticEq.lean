module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart2
import Proofs.ConvexMeasure.ArtinDedekindLSeriesSplitConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodLeLog
import Proofs.ConvexMeasure.ConvexMeasureNs1564ConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureConeNs20ConeConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureNs1096CombinatoricsGraphEq
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart22

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs510

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem core_arithmetic_eq_lem_11714 {V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : MatrixLinearNs1134 V) :
    MatrixLinearNs1134 fun o => (IsZmodZmodEqPred20 (V o).1 (V o).2, (V o).2) := by
  let e : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ≃ ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
    { toFun := fun a => (IsZmodZmodEqPred20 a.1 a.2, a.2)
      invFun := fun a => (fun α => a.1 α - ((a.2 α).val : ZMod (q α)), a.2)
      left_inv := fun a => by
        refine Prod.ext ?_ rfl
        funext α
        simp [IsZmodZmodEqPred20]
      right_inv := fun a => by
        refine Prod.ext ?_ rfl
        funext α
        simp [IsZmodZmodEqPred20] }
  exact convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 e) V hV

omit [Fintype σ] [DecidableEq σ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] in
theorem convex_measure_eq_of_zmod_lem_548 (V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (IsZmodZmodEqPred20 (V o).1 (V o).2, (V o).2)) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V := by
  refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · rw [h]
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext ?_ h2
    funext α
    have := congrFun h1 α
    simp only [IsZmodZmodEqPred20] at this
    rw [h2] at this
    exact add_right_cancel this

theorem convex_measure_prop_of_log_zmod_lem_2 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} (hT : IsTendstoEqPred20 sc)
    (ζ : ∀ α, ZmodLogZmodStruct w sc (q α) (a α)) (ζ' : ∀ α, ZmodLogZmodStruct w sc (q' α) (a α)) (hζ : ∀ α, AbsZmodStruct2 (ζ α))
    (hζ' : ∀ α, AbsZmodStruct2 (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (a α))
    {V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : MatrixLinearNs1134 V) :
    dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1))
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y (fun o => (V o).2) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1)) ≤
      √(Fintype.card σ) * tendstoDef sc 2 := by
  classical
  have h_step_hyp_21332 : MatrixLinearNs1134 fun o => (V o).1 := (ConvexMeasureNs878.convex_measure_prop_lem_866 hV).1
  have h_step_hyp_36800 : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (V o).1 (V o).2 := (ConvexMeasureNs878.convex_measure_prop_lem_866 (core_arithmetic_eq_lem_11714 hV)).1
  have hW : MatrixLinearNs1134 fun o α => ((V o).1 α, (V o).2 α) := by
    have h := convex_measure_eq_lem_5558
      (PolynomialRingsNs52.convex_measure_eq_lem_4216 (PolynomialRingsNs52.IsConvexMeasureEqPred198 (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α)))) V hV
    exact h
  obtain ⟨h_step_hyp_27334, h_step_hyp_46278⟩ := convex_measure_iff_lem_316.mp hW
  obtain ⟨h_step_hyp_12422, h_step_hyp_42572⟩ := convex_measure_iff_lem_316.mp h_step_hyp_21332
  obtain ⟨h_step_hyp_19596, -⟩ := convex_measure_iff_lem_316.mp h_step_hyp_36800
  have h_step_hyp_45158 := AnalyticZeroFree.artin_galois_eq_lem_10080 w.A h_step_hyp_42572 fun k => (h_step_hyp_12422 k).1
  have hA : ∀ k, ConvexMeasureConeNs2 (fun o => ((V o).1 k, (V o).2 k)) ((ζ k).Y fun o => IsZmodZmodEqPred20 (V o).1 (V o).2 k) ∧
      ((ζ k).Y fun o => IsZmodZmodEqPred20 (V o).1 (V o).2 k).integrable_integral_eq_of_tendsto_lem = 0 := fun k =>
    ⟨ConvexMeasureConeNs2.mono ((ζ k).fix _ (h_step_hyp_19596 k)) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [IsZmodZmodEqPred20, h.1, h.2],
      (ζ k).mean _ (h_step_hyp_19596 k)⟩
  have hB : ∀ k, ConvexMeasureConeNs2 (fun o => ((V o).1 k, (V o).2 k)) ((ζ' k).Y fun o => (V o).2 k) ∧
      ((ζ' k).Y fun o => (V o).2 k).integrable_integral_eq_of_tendsto_lem = 0 := fun k =>
    ⟨ConvexMeasureConeNs2.mono ((ζ' k).fix _ (ConvexMeasureNs878.convex_measure_prop_lem_866 (h_step_hyp_27334 k)).2.1) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [h.2],
      (ζ' k).mean _ (ConvexMeasureNs878.convex_measure_prop_lem_866 (h_step_hyp_27334 k)).2.1⟩
  have hF : ∀ k, ConvexMeasureConeNs2 (fun o => ((V o).1 k, (V o).2 k)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).1 k) ∧
      (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).1 k).integrable_integral_eq_of_tendsto_lem = 0 := fun k =>
    ⟨ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (h_step_hyp_12422 k).1) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [h.1],
      by simpa [ConvexMeasureNs1988.coreArithmeticDef_2316] using (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (1 : ℝ≥0)).mean _ (h_step_hyp_12422 k)⟩
  have e1 : (2 * (1 / 2 : ℝ≥0)) = 1 := by norm_num
  have submoduleDef_132 := AnalyticZeroFree.core_arithmetic_eq_lem_5942 w.A h_step_hyp_46278 _ _ hA hF (1 / 2)
  have polynomialRingsDef_984 := AnalyticZeroFree.core_arithmetic_eq_lem_5942 w.A h_step_hyp_46278 _ _ hB hF (1 / 2)
  rw [e1, one_smul] at submoduleDef_132 polynomialRingsDef_984
  simp only [one_smul] at submoduleDef_132 polynomialRingsDef_984
  have hsq := AnalyticZeroFree.sum_eq_lem_2044 w.A h_step_hyp_46278 _ _
    (fun k => ⟨ConvexMeasureNs1908.convex_measure_eq_lem_178 (hA k).1 (hF k).1, by rw [FilteredRingGrading.convex_measure_eq_lem_1062, (hA k).2, (hF k).2, add_zero]⟩)
    (fun k => ⟨ConvexMeasureNs1908.convex_measure_eq_lem_178 (hB k).1 (hF k).1, by rw [FilteredRingGrading.convex_measure_eq_lem_1062, (hB k).2, (hF k).2, add_zero]⟩)
  have hk : ∀ k, dist ((ζ k).Y (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2 k) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).1 k)
      ((ζ' k).Y (fun o => (V o).2 k) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).1 k) ≤ tendstoDef sc 2 := fun k =>
    ArtinDedekindLSeries.ConvexMeasureNs1482.zmod_le_of_log_lem_4 (hq k) (hQ k) (h_step_hyp_55370 k) hT (J k) (hζ k) (hζ' k) (h_step_hyp_27334 k)
  have hP : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2) ⊞₂
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1) = core_arithmetic_prop_lem_1546 Finset.univ fun k =>
        (ζ k).Y (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2 k) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).1 k := by
    rw [← submoduleDef_132, h_step_hyp_45158]
    rfl
  have hP' : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y (fun o => (V o).2) ⊞₂
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1) = core_arithmetic_prop_lem_1546 Finset.univ fun k =>
        (ζ' k).Y (fun o => (V o).2 k) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).1 k := by
    rw [← polynomialRingsDef_984, h_step_hyp_45158]
    rfl
  rw [hP, hP']
  have e2 : 0 ≤ tendstoDef sc 2 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hs : dist (core_arithmetic_prop_lem_1546 Finset.univ fun k =>
        (ζ k).Y (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2 k) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).1 k)
      (core_arithmetic_prop_lem_1546 Finset.univ fun k => (ζ' k).Y (fun o => (V o).2 k) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).1 k) ^ 2 ≤
      (√(Fintype.card σ) * tendstoDef sc 2) ^ 2 := by
    rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc _ ≤ ∑ _k : σ, tendstoDef sc 2 ^ 2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2
      _ = _ := by simp [Finset.card_univ]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) e2) two_ne_zero).mp hs

theorem convex_measure_eq_of_zmod_lem_586 {V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : MatrixLinearNs1134 V) :
    (∀ α, MatrixLinearNs1134 fun o => ((V o).1 α, (V o).2 α)) ∧ CombinatoricsGraphNs454 fun α o => ((V o).1 α, (V o).2 α) := by
  have hW : MatrixLinearNs1134 fun o => (PolynomialRingsNs52.IsConvexMeasureEqPred198 (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α))) (V o) :=
    convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 PolynomialRingsNs52.IsConvexMeasureEqPred198) V hV
  exact (convex_measure_iff_lem_316 (E := fun α o => ((V o).1 α, (V o).2 α))).mp hW

theorem zmod_le_lem {q₀ h_step_hyp_31242 : ℕ} [NeZero q₀] [NeZero h_step_hyp_31242] {a₀ : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : θ ≤ 1)
    {h_step_hyp_11688 : ZmodLogZmodStruct w sc q₀ a₀} {h_step_hyp_25498 : ZmodLogZmodStruct w sc h_step_hyp_31242 a₀} (h_norm_hyp_150 : AbsZmodStruct2 h_step_hyp_11688) (h_step_hyp_62874 : AbsZmodStruct2 h_step_hyp_25498)
    {Z : towerBound → ZMod q₀} {X : towerBound → ZMod h_step_hyp_31242} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X o))
    (hDX : MatrixLinearNs1134 fun o => (Z o + ((X o).val : ZMod q₀), X o)) :
    dist (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (Z o, X o))) (h_step_hyp_11688.Y fun o => Z o + ((X o).val : ZMod q₀)) ^ 2 ≤
      dist (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (Z o, X o))) (h_step_hyp_25498.Y X) ^ 2 + 6 / sc.T := by
  obtain ⟨h_step_hyp_36800, h_det_hyp_82, h_step_hyp_7218⟩ := ConvexMeasureNs878.convex_measure_prop_lem_866 hDX
  obtain ⟨-, -, h_step_hyp_24472⟩ := ConvexMeasureNs878.convex_measure_prop_lem_866 h_eq_hyp_4346
  have h_step_hyp_59710 : MatrixLinearNs1134 fun o => Z o + ((X o).val : ZMod q₀) := h_step_hyp_36800
  have h_step_hyp_16320 : MatrixLinearNs1134 X := h_det_hyp_82
  have h_step_hyp_13260 : Indep (fun o => Z o + ((X o).val : ZMod q₀)) X := h_step_hyp_7218
  have h_step_hyp_41826 : Indep X Z := Indep.symm h_step_hyp_24472
  have coreArithmeticDef_1330 : ConvexMeasureConeNs2 (fun o => Z o + ((X o).val : ZMod q₀)) (h_step_hyp_11688.Y fun o => Z o + ((X o).val : ZMod q₀)) :=
    h_step_hyp_11688.fix _ h_step_hyp_59710
  have schemesCurvesDef_832 : ConvexMeasureConeNs2 X (h_step_hyp_25498.Y X) := h_step_hyp_25498.fix _ h_step_hyp_16320
  have e1 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (Z o, X o)) =
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (fun o => Z o + ((X o).val : ZMod q₀)) X) := by
    refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      simp only [Prod.mk.injEq]
      exact ⟨add_right_cancel h1, h2⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      simp only [mvpoly_poly_eq_lem_28, h1, h2]
  have e2 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (Z o, X o)) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 X Z) := by
    refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · simp only [Prod.mk.injEq] at h
      simp only [mvpoly_poly_eq_lem_28, h.1, h.2]
  have iA := (convex_measure_eq_zero_lem_106 (W := w.A.toConvexMeasureNs210) h_step_hyp_13260 coreArithmeticDef_1330).1
  have abs_mem_lem_250 := (convex_measure_eq_zero_lem_106 (W := w.A.toConvexMeasureNs210) h_step_hyp_41826 schemesCurvesDef_832).1
  rw [← e1] at iA
  rw [← e2] at abs_mem_lem_250
  have norm_le_lem := h_norm_hyp_150.finrank_abs_zmod_eq_lem _ h_step_hyp_59710
  have polynomial_rings_eq_lem_1446 := h_norm_hyp_150.zmod_fld_8 _ h_step_hyp_59710
  have matrix_linear_le_lem_1332 := h_step_hyp_62874.finrank_abs_zmod_eq_lem _ h_step_hyp_16320
  have pB := h_step_hyp_62874.zmod_fld_8 _ h_step_hyp_16320
  rw [abs_le_lem_16, abs_le_lem_16, convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 _ _) (h_step_hyp_11688.Y _),
    convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 _ _) (h_step_hyp_25498.Y X), iA, abs_mem_lem_250]
  have hT : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ θ := θ.2
  have h_le_hyp_10488 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  rw [abs_le] at norm_le_lem polynomial_rings_eq_lem_1446 matrix_linear_le_lem_1332 pB
  have h_ideal_le_hyp_20 : 0 < 1 / sc.T := by positivity
  have core_arithmetic_eq_lem_23628 : 6 / sc.T = 6 * (1 / sc.T) := by ring
  rw [core_arithmetic_eq_lem_23628]
  nlinarith [mul_le_mul_of_nonneg_left (show tensorLiouvilleDef_126 (h_step_hyp_25498.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) -
    tensorLiouvilleDef_126 (h_step_hyp_11688.Y fun o => Z o + ((X o).val : ZMod q₀)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => Z o + ((X o).val : ZMod q₀)) ≤
      2 * (1 / sc.T) by linarith) h_ne_zero_hyp_2022]

theorem convex_measure_eq_of_log_zmod_lem {q₀ h_step_hyp_31242 Q₀ : ℕ} [NeZero q₀] [NeZero h_step_hyp_31242] [NeZero Q₀] {a₀ : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : θ ≤ 1) (hT : IsTendstoEqPred20 sc) {h_step_hyp_25498 : ZmodLogZmodStruct w sc h_step_hyp_31242 a₀} (h_step_hyp_62874 : AbsZmodStruct2 h_step_hyp_25498)
    (hq : (h_step_hyp_31242 : ℝ) * sc.T ^ 4 ≤ q₀) (hQ : (q₀ : ℝ) * sc.T ^ 10 ≤ Q₀)
    (h_step_hyp_55370 : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) (J : w.ConvexMeasureNs1206 sc Q₀ a₀)
    {Z : towerBound → ZMod q₀} {X : towerBound → ZMod h_step_hyp_31242} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X o)) :
    dist (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (Z o, X o))) (h_step_hyp_25498.Y X) ^ 2 ≤ 6 * (sc.T ^ (1 / 1000 : ℝ) + 1) := by
  have h_det_hyp_82 : MatrixLinearNs1134 X := (ConvexMeasureNs878.convex_measure_prop_lem_866 h_eq_hyp_4346).2.1
  have matrix_linear_le_lem_1332 := h_step_hyp_62874.finrank_abs_zmod_eq_lem X h_det_hyp_82
  obtain ⟨E, hE, -⟩ := sum_eq_zero_of_submodule_card_lem (ZMod Q₀) h_eq_hyp_4346.1
  have hG := ConvexMeasureConeNs20.log_le_of_zmod_lem_12 J hE
  have h_step_hyp_56632 := hT.2.1
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_step_hyp_52440 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (Z o, X o))) ^ 2 = Real.log ((q₀ : ℝ) * h_step_hyp_31242) := by
    rw [convex_measure_eq_lem_5852 h_eq_hyp_4346.1, MatrixLinearNs1134.H h_eq_hyp_4346, Fintype.card_prod, ZMod.card, ZMod.card]
    push_cast
    rfl
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
  have h_step_hyp_23164 : (0 : ℝ) < h_step_hyp_31242 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h_step_hyp_31242)
  have val_fld_1524 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ (by linarith)
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
  have h_step_hyp_62604 : (h_step_hyp_31242 : ℝ) ≤ q₀ := le_trans (le_mul_of_one_le_right h_step_hyp_23164.le val_fld_1524) hq
  have h_step_hyp_4534 : (q₀ : ℝ) ≤ Q₀ := le_trans (le_mul_of_one_le_right polynomial_rings_eq_lem_1442.le h_ne_zero_hyp_2010) hQ
  have l1 : Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := (Real.log_le_log polynomial_rings_eq_lem_1442 h_step_hyp_4534).trans h_step_hyp_55370
  have sqrtNormIntegralDef : Real.log h_step_hyp_31242 ≤ Real.log q₀ := Real.log_le_log h_step_hyp_23164 h_step_hyp_62604
  rw [Real.log_mul polynomial_rings_eq_lem_1442.ne' h_step_hyp_23164.ne'] at h_step_hyp_52440
  have hd : dist (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (Z o, X o))) (h_step_hyp_25498.Y X) ≤
      norm_integral_eq_of_measurable_lem (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (Z o, X o))) + norm_integral_eq_of_measurable_lem (h_step_hyp_25498.Y X) := by
    have := dist_triangle (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (Z o, X o))) 0 (h_step_hyp_25498.Y X)
    rwa [dist_comm _ (0 : w.A.M.F), ConvexMeasureNs1564.convex_measure_eq_lem_16, ConvexMeasureNs1564.convex_measure_eq_lem_16] at this
  rw [convex_measure_eq_lem_6884] at hd
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ θ := θ.2
  have h_le_hyp_10488 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  rw [abs_le] at matrix_linear_le_lem_1332
  have h_ideal_le_hyp_20 : 1 / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; linarith
  have n0 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (Z o, X o))) := by
    rw [← ConvexMeasureNs1564.convex_measure_eq_lem_16]; exact dist_nonneg
  have n1 : 0 ≤ norm_integral_eq_of_measurable_lem (h_step_hyp_25498.Y X) := by
    rw [← ConvexMeasureNs1564.convex_measure_eq_lem_16]; exact dist_nonneg
  have d0 := dist_nonneg (x := θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (Z o, X o))) (y := h_step_hyp_25498.Y X)
  have h_step_hyp_52620 : ((θ : ℝ) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (Z o, X o)))) ^ 2 ≤
      2 * sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_pow]
    have : (θ : ℝ) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (Z o, X o))))]
  nlinarith [sq_nonneg ((θ : ℝ) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (Z o, X o))) - norm_integral_eq_of_measurable_lem (h_step_hyp_25498.Y X))]

theorem convex_measure_le_of_zmod_lem_88 {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : θ ≤ 1)
    (ζ : ∀ α, ZmodLogZmodStruct w sc (q α) (a α)) (ζ' : ∀ α, ZmodLogZmodStruct w sc (q' α) (a α)) (hζ : ∀ α, AbsZmodStruct2 (ζ α))
    (hζ' : ∀ α, AbsZmodStruct2 (ζ' α)) {V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : MatrixLinearNs1134 V) :
    dist (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2)) ≤
      dist (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y (fun o => (V o).2)) +
        √(6 * Fintype.card σ / sc.T) := by
  classical
  obtain ⟨h_step_hyp_7792, h_step_hyp_26658⟩ := convex_measure_eq_of_zmod_lem_586 hV
  obtain ⟨h_mem_hyp_4330, -⟩ := convex_measure_eq_of_zmod_lem_586 (core_arithmetic_eq_lem_11714 hV)
  have h_step_hyp_47076 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [AnalyticZeroFree.artin_galois_eq_lem_10080 w.A h_step_hyp_26658 (fun α => (h_step_hyp_7792 α).1)]
    refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h1 : (V ω).1 = (V ω').1 := funext fun α => (Prod.mk.inj (congrFun h α)).1
      have h2 : (V ω).2 = (V ω').2 := funext fun α => (Prod.mk.inj (congrFun h α)).2
      exact Prod.ext h1 h2
    · funext α
      simp only [h]
  have h_step_hyp_61118 : θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [h_step_hyp_47076, AnalyticZeroFree.convex_measure_eq_lem_336]
  have hx : ∀ α, ConvexMeasureConeNs2 (fun o => ((V o).1 α, (V o).2 α))
      (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => ((V o).1 α, (V o).2 α))) ∧
      (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => ((V o).1 α, (V o).2 α))).integrable_integral_eq_of_tendsto_lem = 0 :=
    fun α => ⟨(ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) θ).fix _ (h_step_hyp_7792 α), (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) θ).mean _ (h_step_hyp_7792 α)⟩
  have hB : ∀ α, ConvexMeasureConeNs2 (fun o => ((V o).1 α, (V o).2 α)) ((ζ' α).Y fun o => (V o).2 α) ∧
      ((ζ' α).Y fun o => (V o).2 α).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro α
    have hX' : MatrixLinearNs1134 fun o => (V o).2 α := (ConvexMeasureNs878.convex_measure_prop_lem_866 (h_step_hyp_7792 α)).2.1
    refine ⟨ConvexMeasureConeNs2.mono ((ζ' α).fix _ hX') (fun ω ω' h => ?_), (ζ' α).mean _ hX'⟩
    simp only [Prod.mk.injEq] at h
    simp only [h.2]
  have h_le_hyp_2858 := AnalyticZeroFree.sum_eq_lem_2044 w.A h_step_hyp_26658 _ _ hx hB
  have h_le_hyp_15198 : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y (fun o => (V o).2) =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α := rfl
  have hA : ∀ α, ConvexMeasureConeNs2 (fun o => ((V o).1 α, (V o).2 α)) ((ζ α).Y fun o => IsZmodZmodEqPred20 (V o).1 (V o).2 α) ∧
      ((ζ α).Y fun o => IsZmodZmodEqPred20 (V o).1 (V o).2 α).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro α
    have hD' : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (V o).1 (V o).2 α := (ConvexMeasureNs878.convex_measure_prop_lem_866 (h_mem_hyp_4330 α)).1
    refine ⟨ConvexMeasureConeNs2.mono ((ζ α).fix _ hD') (fun ω ω' h => ?_), (ζ α).mean _ hD'⟩
    simp only [Prod.mk.injEq] at h
    simp only [IsZmodZmodEqPred20, h.1, h.2]
  have dA := AnalyticZeroFree.sum_eq_lem_2044 w.A h_step_hyp_26658 _ _ hx hA
  have h_step_hyp_15192 : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2) =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => (ζ α).Y fun o => IsZmodZmodEqPred20 (V o).1 (V o).2 α := rfl
  rw [h_step_hyp_15192, h_le_hyp_15198, h_step_hyp_61118]
  have hsum : (∑ α, dist (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => ((V o).1 α, (V o).2 α)))
      ((ζ α).Y fun o => IsZmodZmodEqPred20 (V o).1 (V o).2 α) ^ 2) ≤
      (∑ α, dist (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => ((V o).1 α, (V o).2 α))) ((ζ' α).Y fun o => (V o).2 α) ^ 2) +
        Fintype.card σ * (6 / sc.T) := by
    calc _ ≤ ∑ α, (dist (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => ((V o).1 α, (V o).2 α)))
          ((ζ' α).Y fun o => (V o).2 α) ^ 2 + 6 / sc.T) :=
          Finset.sum_le_sum fun α _ => zmod_le_lem hθ (hζ α) (hζ' α) (h_step_hyp_7792 α) (h_mem_hyp_4330 α)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← dA, ← h_le_hyp_2858] at hsum
  have val_fld_2864 : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hs0 : 0 ≤ 6 * (Fintype.card σ : ℝ) / sc.T := by positivity
  have hs := Real.sq_sqrt hs0
  have hsn := Real.sqrt_nonneg (6 * (Fintype.card σ : ℝ) / sc.T)
  have e : (Fintype.card σ : ℝ) * (6 / sc.T) = 6 * (Fintype.card σ : ℝ) / sc.T := by ring
  rw [e] at hsum
  nlinarith [dist_nonneg (x := core_arithmetic_prop_lem_1546 Finset.univ fun α => θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => ((V o).1 α, (V o).2 α)))
      (y := core_arithmetic_prop_lem_1546 Finset.univ fun α => (ζ α).Y fun o => IsZmodZmodEqPred20 (V o).1 (V o).2 α),
    dist_nonneg (x := core_arithmetic_prop_lem_1546 Finset.univ fun α => θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => ((V o).1 α, (V o).2 α)))
      (y := core_arithmetic_prop_lem_1546 Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α)]

theorem convex_measure_prop_of_log_zmod_lem_8 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : θ ≤ 1) (hT : IsTendstoEqPred20 sc) (ζ' : ∀ α, ZmodLogZmodStruct w sc (q' α) (a α)) (hζ' : ∀ α, AbsZmodStruct2 (ζ' α))
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (a α))
    {V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : MatrixLinearNs1134 V) :
    dist (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y (fun o => (V o).2)) ≤
      √(6 * Fintype.card σ * (sc.T ^ (1 / 1000 : ℝ) + 1)) := by
  classical
  obtain ⟨h_step_hyp_7792, h_step_hyp_26658⟩ := convex_measure_eq_of_zmod_lem_586 hV
  obtain ⟨h_mem_hyp_4330, -⟩ := convex_measure_eq_of_zmod_lem_586 (core_arithmetic_eq_lem_11714 hV)
  have h_step_hyp_47076 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [AnalyticZeroFree.artin_galois_eq_lem_10080 w.A h_step_hyp_26658 (fun α => (h_step_hyp_7792 α).1)]
    refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h1 : (V ω).1 = (V ω').1 := funext fun α => (Prod.mk.inj (congrFun h α)).1
      have h2 : (V ω).2 = (V ω').2 := funext fun α => (Prod.mk.inj (congrFun h α)).2
      exact Prod.ext h1 h2
    · funext α
      simp only [h]
  have h_step_hyp_61118 : θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [h_step_hyp_47076, AnalyticZeroFree.convex_measure_eq_lem_336]
  have hx : ∀ α, ConvexMeasureConeNs2 (fun o => ((V o).1 α, (V o).2 α))
      (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => ((V o).1 α, (V o).2 α))) ∧
      (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => ((V o).1 α, (V o).2 α))).integrable_integral_eq_of_tendsto_lem = 0 :=
    fun α => ⟨(ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) θ).fix _ (h_step_hyp_7792 α), (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) θ).mean _ (h_step_hyp_7792 α)⟩
  have hB : ∀ α, ConvexMeasureConeNs2 (fun o => ((V o).1 α, (V o).2 α)) ((ζ' α).Y fun o => (V o).2 α) ∧
      ((ζ' α).Y fun o => (V o).2 α).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro α
    have hX' : MatrixLinearNs1134 fun o => (V o).2 α := (ConvexMeasureNs878.convex_measure_prop_lem_866 (h_step_hyp_7792 α)).2.1
    refine ⟨ConvexMeasureConeNs2.mono ((ζ' α).fix _ hX') (fun ω ω' h => ?_), (ζ' α).mean _ hX'⟩
    simp only [Prod.mk.injEq] at h
    simp only [h.2]
  have h_le_hyp_2858 := AnalyticZeroFree.sum_eq_lem_2044 w.A h_step_hyp_26658 _ _ hx hB
  have h_le_hyp_15198 : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y (fun o => (V o).2) =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α := rfl
  rw [h_le_hyp_15198, h_step_hyp_61118, ← Real.sqrt_sq dist_nonneg, h_le_hyp_2858]
  apply Real.sqrt_le_sqrt
  calc _ ≤ ∑ _α : σ, 6 * (sc.T ^ (1 / 1000 : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => convex_measure_eq_of_log_zmod_lem hθ hT (hζ' α) (hq α) (hQ α) (h_step_hyp_55370 α) (J α) (h_step_hyp_7792 α)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ArtinDedekindLSeries.ConvexMeasureNs510
