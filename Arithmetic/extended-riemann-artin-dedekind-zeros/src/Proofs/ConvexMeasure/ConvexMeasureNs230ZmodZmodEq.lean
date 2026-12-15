module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart2
import Proofs.ConvexMeasure.ArtinDedekindLSeriesSplitConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodLeLog
import Proofs.ConvexMeasure.ConvexMeasureNs1564ConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureNs1096CombinatoricsGraphEq
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart22
import Proofs.ConvexMeasure.ConvexMeasureNs510CoreArithmeticEq
import Proofs.ConvexMeasure.ConvexMeasureNs510ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs230

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs510

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private def IsZmodZmodEqPred4 (V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (x : w.A.M.F) : w.A.M.F :=
  core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 2 ((x ⊞₂ (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1)) ⊞₂
    (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2))

private theorem convex_measure_eq_of_zmod_lem_562 {V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : MatrixLinearNs1134 V) (c : ℝ≥0) :
    ConvexMeasureConeNs2 V (c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1)) := by
  have hu := (ConvexMeasureNs878.convex_measure_prop_lem_866 hV).1
  exact ConvexMeasureConeNs2.mono ((ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) c).fix _ hu) fun ω ω' h => by simp only [h]

private theorem convex_measure_eq_of_zmod_lem_144 {V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : MatrixLinearNs1134 V) (c : ℝ≥0) :
    ConvexMeasureConeNs2 V (c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2)) := by
  have hu := (ConvexMeasureNs878.convex_measure_prop_lem_866 hV).2.1
  exact ConvexMeasureConeNs2.mono ((ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) c).fix _ hu) fun ω ω' h => by simp only [h]

private theorem convex_measure_le_of_zmod_lem_42 {V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : MatrixLinearNs1134 V) {x y : w.A.M.F}
    (hx : ConvexMeasureConeNs2 V x) (hy : ConvexMeasureConeNs2 V y) : dist (IsZmodZmodEqPred4 V x) (IsZmodZmodEqPred4 V y) ≤ dist x y := by
  have h1 := convex_measure_eq_of_zmod_lem_562 (w := w) hV 2
  have h2 := convex_measure_eq_of_zmod_lem_144 (w := w) hV 2
  have fx := ConvexMeasureNs1908.convex_measure_eq_lem_178 (ConvexMeasureNs1908.convex_measure_eq_lem_178 hx h1) h2
  have polynomial_rings_eq_lem_7266 := ConvexMeasureNs1908.convex_measure_eq_lem_178 (ConvexMeasureNs1908.convex_measure_eq_lem_178 hy h1) h2
  refine (convex_measure_le_lem_2350 (fx.convex_measure_eq_lem_7594 hV.1) (polynomial_rings_eq_lem_7266.convex_measure_eq_lem_7594 hV.1) 2).trans ?_
  refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  rw [dist_self, add_zero]

private theorem convex_measure_le_of_zmod_lem_20 {V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : MatrixLinearNs1134 V) {x y : w.A.M.F}
    (hx : ConvexMeasureConeNs2 V x) (hy : ConvexMeasureConeNs2 V y) :
    dist (IsZmodZmodEqPred4 V x) (IsZmodZmodEqPred4 V y) ≤
      dist (x ⊞₂ (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1))
        (y ⊞₂ (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1)) := by
  have h1 := convex_measure_eq_of_zmod_lem_562 (w := w) hV 2
  have h2 := convex_measure_eq_of_zmod_lem_144 (w := w) hV 2
  have fx := ConvexMeasureNs1908.convex_measure_eq_lem_178 (ConvexMeasureNs1908.convex_measure_eq_lem_178 hx h1) h2
  have polynomial_rings_eq_lem_7266 := ConvexMeasureNs1908.convex_measure_eq_lem_178 (ConvexMeasureNs1908.convex_measure_eq_lem_178 hy h1) h2
  refine (convex_measure_le_lem_2350 (fx.convex_measure_eq_lem_7594 hV.1) (polynomial_rings_eq_lem_7266.convex_measure_eq_lem_7594 hV.1) 2).trans ?_
  refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  rw [dist_self, add_zero]

private theorem convex_measure_prop_of_zmod_lem_222 {V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : MatrixLinearNs1134 V) {x : w.A.M.F}
    (hx : ConvexMeasureConeNs2 V x) : ConvexMeasureConeNs2 V (IsZmodZmodEqPred4 V x) :=
  convex_measure_le_lem_1146 hV.1 (ConvexMeasureNs1908.convex_measure_eq_lem_178 (ConvexMeasureNs1908.convex_measure_eq_lem_178 hx (convex_measure_eq_of_zmod_lem_562 (w := w) hV 2)) (convex_measure_eq_of_zmod_lem_144 (w := w) hV 2)) 2

private theorem convex_measure_eq_of_zmod_lem_436 {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (h_ne_zero_hyp_2022 : 0 < θ)
    (ζ' : ∀ α, ZmodLogZmodStruct w sc (q' α) (a α)) {V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : MatrixLinearNs1134 V) :
    core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ ((θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V ⊞₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y (fun o => (V o).2)) ⊞₂
      θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1)) =
      θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1) ⊞₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y (fun o => (V o).2) := by
  have h_eq_hyp_4346 : Indep (fun o => (V o).1) (fun o => (V o).2) := (ConvexMeasureNs878.convex_measure_prop_lem_866 hV).2.2
  have h_step_hyp_21332 : MatrixLinearNs1134 fun o => (V o).1 := (ConvexMeasureNs878.convex_measure_prop_lem_866 hV).1
  have h_det_hyp_82 : MatrixLinearNs1134 fun o => (V o).2 := (ConvexMeasureNs878.convex_measure_prop_lem_866 hV).2.1
  have h_step_hyp_47076 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2) :=
    (convex_measure_eq_zero_lem_1022 h_eq_hyp_4346).1
  have h_step_hyp_23496 : ConvexMeasureConeNs2 (fun o => (V o).2) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y (fun o => (V o).2)) :=
    (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).fix _ h_det_hyp_82
  have h_step_hyp_6278 : ConvexMeasureConeNs2 (fun o => (V o).2) (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2)) :=
    (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) θ).fix _ h_det_hyp_82
  have h_step_hyp_2858 := ConvexMeasureNs1908.convex_measure_eq_lem_178 h_step_hyp_6278 h_step_hyp_23496
  have core_arithmetic_le_lem_4728 := (convex_measure_eq_zero_lem_106 h_eq_hyp_4346.symm h_step_hyp_2858).2
  have core_arithmetic_le_lem_2850 := (convex_measure_eq_zero_lem_106 h_eq_hyp_4346.symm h_step_hyp_23496).2
  have core_arithmetic_le_lem_3670 := (convex_measure_eq_zero_lem_1022 (W := w.A.toConvexMeasureNs210) h_eq_hyp_4346).2
  have e1 : θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V ⊞₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y (fun o => (V o).2) =
      θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1) ⊞₂ (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2) ⊞₂
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y (fun o => (V o).2)) := by
    rw [h_step_hyp_47076, convex_measure_eq_lem_5054]
    refine convex_measure_eq_lem_2684 ?_
    rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 _ (_ ⊞₂ _), core_arithmetic_le_lem_4728, core_arithmetic_le_lem_3670, convex_measure_eq_lem_500, core_arithmetic_le_lem_2850]
    simp
  have e2 : (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1) ⊞₂ (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2) ⊞₂
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y (fun o => (V o).2))) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1) =
      (θ + θ) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1) ⊞₂ (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2) ⊞₂
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y (fun o => (V o).2)) := by
    rw [convex_measure_eq_lem_5090 (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1)), convex_measure_eq_lem_2684, convex_measure_mem_lem_142, convex_measure_eq_lem_5090]
    rw [convex_measure_mem_lem_142, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, core_arithmetic_le_lem_4728]
    simp
  rw [e1, e2, convex_measure_eq_lem_570 h_step_hyp_21332 h_eq_hyp_4346 h_step_hyp_2858 le_add_self, add_tsub_cancel_right]
  congr 1
  have hN := MatrixLinearNs28.ConvexMeasureNs1096.convex_measure_prop_lem_286 θ θ h_ne_zero_hyp_2022 le_rfl (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988) _ h_det_hyp_82
  rw [tsub_self] at hN
  have hN' := dist_le_zero.1 hN
  rw [convex_measure_eq_lem_5090]
  refine hN'.trans ?_
  show (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y (fun o => (V o).2) ⊞₂ (0 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => id ((V o).2)) = _
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852]

theorem convex_measure_prop_of_log_card_lem_6 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ₀ : (sc.T)⁻¹ ≤ θ) (hθ : θ ≤ 1) (hT : IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, ZmodLogZmodStruct w sc (q α) (a α)) (ζ' : ∀ α, ZmodLogZmodStruct w sc (q' α) (a α)) (hζ : ∀ α, AbsZmodStruct2 (ζ α))
    (hζ' : ∀ α, AbsZmodStruct2 (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (a α)) :
    MatrixLinearExpansionNs (IsZmodZmodPropPred24 θ q' (convex_measure_prop_lem_130 θ id (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)))
      (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_2316 θ) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988)) (tendstoDef sc 3 * √(Fintype.card σ)) := by
  intro V hV
  obtain ⟨h_step_hyp_21332, h_det_hyp_82, h_eq_hyp_4346⟩ := ConvexMeasureNs878.convex_measure_prop_lem_866 hV
  have h_step_hyp_39400 : MatrixLinearNs1134 fun o => (V o).1 := h_step_hyp_21332
  have h_step_hyp_16320 : MatrixLinearNs1134 fun o => (V o).2 := h_det_hyp_82
  have h_step_hyp_8460 : Indep (fun o => (V o).1) (fun o => (V o).2) := h_eq_hyp_4346
  obtain ⟨h_step_hyp_36800, -, hDX⟩ := ConvexMeasureNs878.convex_measure_prop_lem_866 (core_arithmetic_eq_lem_11714 hV)
  have h_step_hyp_59710 : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (V o).1 (V o).2 := h_step_hyp_36800
  have h_step_hyp_14106 : Indep (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2) (fun o => (V o).2) := hDX
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have h_ne_zero_hyp_2022 : 0 < θ := by
    have : (0 : ℝ) < θ := lt_of_lt_of_le (inv_pos.2 val_fld_2864) hθ₀
    exact_mod_cast this
  set P := (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2) with h_step_hyp_50862
  set P' := (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y (fun o => (V o).2) with h_step_hyp_4686
  set u := θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V with h_step_hyp_42056
  have h_step_hyp_35774 : ConvexMeasureConeNs2 (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2) P := (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).fix _ h_step_hyp_59710
  have h_step_hyp_62740 : ConvexMeasureConeNs2 V P := ConvexMeasureConeNs2.mono h_step_hyp_35774 fun ω ω' h => by rw [h]
  have h_step_hyp_54906 : ConvexMeasureConeNs2 (fun o => (V o).2) P' := (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).fix _ h_step_hyp_16320
  have h_step_hyp_63178 : ConvexMeasureConeNs2 V P' := ConvexMeasureConeNs2.mono h_step_hyp_54906 fun ω ω' h => by rw [h]
  have h_step_hyp_46614 : ConvexMeasureConeNs2 V u := (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) θ).fix V hV
  have h_step_hyp_17236 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2) (fun o => (V o).2)) =
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2) :=
    (convex_measure_eq_zero_lem_1022 h_step_hyp_14106).1
  have h_coeff_eq_hyp_48 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2) (fun o => (V o).2)) =
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V := convex_measure_eq_of_zmod_lem_548 V
  have hip := convex_measure_eq_zero_lem_106 (W := w.A.toConvexMeasureNs210) h_step_hyp_14106 h_step_hyp_35774
  have h_step_hyp_47076 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V =
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2) := (convex_measure_eq_zero_lem_1022 h_step_hyp_8460).1
  have hM : (P ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => id (IsZmodZmodEqPred20 (V o).1 (V o).2))) ⊞₂
      θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2) = u ⊞₂ P := by
    have e : (fun o => id (IsZmodZmodEqPred20 (V o).1 (V o).2)) = fun o => IsZmodZmodEqPred20 (V o).1 (V o).2 := rfl
    rw [e, convex_measure_eq_lem_2684, ← convex_measure_eq_lem_5054, ← h_step_hyp_17236, h_coeff_eq_hyp_48, convex_measure_eq_lem_5090]
    rw [← convex_measure_eq_lem_5054, ← h_step_hyp_17236, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, hip.1, hip.2]
    simp
  show dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (IsZmodZmodEqPred4 V ((P ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
      (fun o => id (IsZmodZmodEqPred20 (V o).1 (V o).2))) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2)) ⊞₂
      θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1))) (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1) ⊞₂ P') ≤ _
  rw [hM]
  have hinj : Function.Injective fun x : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (x.1, x.2) :=
    fun x y h => by simpa using h
  have h_le_hyp_4510 : IsZmodZmodEqPred4 V ((2 : ℝ≥0) • u) = (2 : ℝ≥0) • u := by
    have e : (2 : ℝ≥0) • u = (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (2 * θ)) (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (2 * θ))).Y V := by
      show _ = (2 * θ) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1) ⊞₂ (2 * θ) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2)
      rw [h_step_hyp_42056, smul_smul, h_step_hyp_47076, convex_measure_eq_lem_5054]
    rw [e]
    exact convex_measure_eq_of_inj_lem_46 2 hinj _ V hV h_step_hyp_8460 ((ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (2 * θ)).fix _ h_step_hyp_39400)
      ((ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (2 * θ)).fix _ h_step_hyp_16320) ((ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (2 * θ)).mean _ h_step_hyp_39400)
      ((ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (2 * θ)).mean _ h_step_hyp_16320) rfl
  have h_step_hyp_47728 : IsZmodZmodEqPred4 V ((2 : ℝ≥0) • P') = (2 : ℝ≥0) • P' := by
    have e : (2 : ℝ≥0) • P' = (PolynomialRingsNs52.tensorLiouvilleDef_10 Prod.snd PolynomialRingsNs52.matrix_linear_eq_lem_9380
        (ConvexMeasureNs1988.smul (2 : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988))).Y V := rfl
    rw [e]
    exact convex_measure_eq_of_inj_lem_46 2 hinj _ V hV h_step_hyp_8460 (Chain2.zmod_eventually_lem_12 _)
      ((ConvexMeasureNs1988.smul (2 : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988)).fix _ h_step_hyp_16320) FilteredRingGrading.convex_measure_eq_zero_lem_854
      ((ConvexMeasureNs1988.smul (2 : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988)).mean _ h_step_hyp_16320) (convex_measure_eq_lem_2438 _).symm
  have h2u : ConvexMeasureConeNs2 V ((2 : ℝ≥0) • u) := (closed_abs_eq_lem_2 V).1.smul 2 u h_step_hyp_46614
  have h_ne_zero_hyp_630 : ConvexMeasureConeNs2 V ((2 : ℝ≥0) • P) := (closed_abs_eq_lem_2 V).1.smul 2 P h_step_hyp_62740
  have h_log_norm_eq_hyp : ConvexMeasureConeNs2 V ((2 : ℝ≥0) • P') := (closed_abs_eq_lem_2 V).1.smul 2 P' h_step_hyp_63178
  have polynomial_rings_exists_lem_126 : ConvexMeasureConeNs2 V (u ⊞₂ P) := ConvexMeasureNs1908.convex_measure_eq_lem_178 h_step_hyp_46614 h_step_hyp_62740
  have hmid := core_arithmetic_le_lem_3132 u P
  have ha : dist (IsZmodZmodEqPred4 V (u ⊞₂ P)) ((2 : ℝ≥0) • u) ≤
      dist (CoreArithmeticNs176.mid ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • u) := by
    rw [← hmid]
    conv_lhs => rw [← h_le_hyp_4510]
    exact convex_measure_le_of_zmod_lem_42 hV polynomial_rings_exists_lem_126 h2u
  have hb : dist (IsZmodZmodEqPred4 V (u ⊞₂ P)) (IsZmodZmodEqPred4 V ((2 : ℝ≥0) • P)) ≤
      dist (CoreArithmeticNs176.mid ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P) := by
    rw [← hmid]
    exact convex_measure_le_of_zmod_lem_42 hV polynomial_rings_exists_lem_126 h_ne_zero_hyp_630
  have core_arithmetic_mem_lem_832 := convex_measure_prop_of_log_zmod_lem_2 hT ζ ζ' hζ hζ' hq hQ h_step_hyp_55370 _J hV
  have h_eq_hyp_696 : dist (IsZmodZmodEqPred4 V ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P') ≤ 2 * (√(Fintype.card σ) * tendstoDef sc 2) := by
    have matrix_linear_eq_lem_9940 : dist ((2 : ℝ≥0) • P ⊞₂ (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1))
        ((2 : ℝ≥0) • P' ⊞₂ (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1)) =
        2 * dist (P ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1)) (P' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1)) := by
      rw [← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      norm_num
    calc dist (IsZmodZmodEqPred4 V ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P')
        = dist (IsZmodZmodEqPred4 V ((2 : ℝ≥0) • P)) (IsZmodZmodEqPred4 V ((2 : ℝ≥0) • P')) := by rw [h_step_hyp_47728]
      _ ≤ _ := convex_measure_le_of_zmod_lem_20 hV h_ne_zero_hyp_630 h_log_norm_eq_hyp
      _ = _ := matrix_linear_eq_lem_9940
      _ ≤ _ := by linarith
  have hdc := convex_measure_le_of_zmod_lem_88 hθ ζ ζ' hζ hζ' hV
  have hd : dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P) ≤ dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P') +
      2 * √(6 * Fintype.card σ / sc.T) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    push_cast
    linarith
  have hε₁ : 0 ≤ 2 * (√(Fintype.card σ) * tendstoDef sc 2) :=
    mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg val_fld_2864.le _))
  have hε₂ : 0 ≤ 2 * √(6 * Fintype.card σ / sc.T) := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hsq := convex_measure_le_lem_3952 hε₁ hε₂ ha hb h_eq_hyp_696 hd
  rw [← core_arithmetic_le_lem_3132 u P'] at hsq
  rw [← convex_measure_eq_of_zmod_lem_436 h_ne_zero_hyp_2022 ζ' hV]
  have h_step_hyp_30166 : ConvexMeasureConeNs2 V (IsZmodZmodEqPred4 V (u ⊞₂ P) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1)) :=
    ConvexMeasureNs1908.convex_measure_eq_lem_178 (convex_measure_prop_of_zmod_lem_222 hV polynomial_rings_exists_lem_126) (convex_measure_eq_of_zmod_lem_562 (w := w) hV θ)
  have huF : ConvexMeasureConeNs2 V ((u ⊞₂ P') ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1)) :=
    ConvexMeasureNs1908.convex_measure_eq_lem_178 (ConvexMeasureNs1908.convex_measure_eq_lem_178 h_step_hyp_46614 h_step_hyp_63178) (convex_measure_eq_of_zmod_lem_562 (w := w) hV θ)
  refine (convex_measure_le_lem_2350 (h_step_hyp_30166.convex_measure_eq_lem_7594 hV.1) (huF.convex_measure_eq_lem_7594 hV.1) θ).trans ?_
  refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  have log_height_finrank_log_le_lem_8 := convex_measure_prop_of_log_zmod_lem_8 hθ hT ζ' hζ' hq hQ h_step_hyp_55370 _J hV
  have has_deriv_eq_lem_62 : dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P') ≤ 2 * √(6 * Fintype.card σ * (sc.T ^ (1 / 1000 : ℝ) + 1)) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    push_cast
    linarith
  refine le_trans ?_ (abelian_heights_le_lem_264 hT (Nat.cast_nonneg _) has_deriv_eq_lem_62 dist_nonneg)
  exact Real.le_sqrt_of_sq_le hsq

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs230
