module

public import Proofs.CoreArithmetic.CoreArithmeticNs436MatrixLinearNs104
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ConvexMeasure.ConvexMeasureNs642ConvexMeasureLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1030CoreArithmeticEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs436

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical

theorem log_sqrt_card_le_lem_8 : ∀ (ce c : ℕ)  (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ → AbelianHeightsNs136) (D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ) (ν : ℝ),
    MatrixLinearNs104 ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em →
    ∀ s : CoreArithmeticStruct398 w sc h η σ (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ CoreArithmeticNs3798
      h_step_hyp_51048 em, coreArithmeticDef_414 s.y ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) := by
  intro ce c Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ _ k₀ a b D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em ν H s
  have val_fld_5822 : 1 ≤ sc.T := (one_le_pow₀ (by linarith [H.step.ge] : (1 : ℝ) ≤ Θ)).trans H.step.pow_le
  have hh : 0 < h := lt_of_lt_of_le (pow_pos (by linarith) c) H.prime_val_lt_lem_2.prop_fld_1688
  have hmn : m ≤ sc.n := by
    have hm := H.combinatorics_graph_le_lem_680
    rw [← H.n_eq] at hm
    exact_mod_cast hm
  have h_le_hyp_6070 : η ≤ 1 / 50 := H.prop_fld_1322.trans (by norm_num)
  have hpos : (0 : ℝ) ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) := by positivity
  unfold coreArithmeticDef_414
  split_ifs with hX
  · set X := hX.choose with h_step_hyp_53260
    have h_det_hyp_82 : MatrixLinearNs1134 X := hX.choose_spec
    obtain ⟨h_step_hyp_55514, h_step_hyp_50368, hgm, hgr, h_step_hyp_47996⟩ := s.sum_ne_zero_of_abs_lem
    have hd := h_step_hyp_47996 X h_det_hyp_82
    have h1 : MatrixLinearNs1134 fun o => (X o).1 :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun o => (X o).1) (E' := fun o => (X o).2) h_det_hyp_82
    have h2 : MatrixLinearNs1134 fun o => (X o).2 :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := fun o => (X o).1) (E' := fun o => (X o).2) h_det_hyp_82
    have nm := ConvexMeasureNs642.card_le_of_zmod_lem_30 val_fld_5822 hh H.val_fld_6058 h_le_hyp_6070 hmn
      (fun α => ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1030.core_arithmetic_eq_lem_20344 (H.core_arithmetic_le_lem_1480 α) _) h_step_hyp_55514 hgm _ h1
    have norm_sum_eq_lem_28 := ConvexMeasureNs642.card_le_of_zmod_lem_30 val_fld_5822 hh H.val_fld_6058 h_le_hyp_6070 hmn
      (fun α => ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1030.core_arithmetic_eq_lem_9228 (H.core_arithmetic_le_lem_1480 α) _) h_step_hyp_50368 hgr _ h2
    have prod_prop_lem : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50368 α).toConvexMeasureNs1988)).Y X) ≤
        Real.sqrt ((m + 1) * Fintype.card σ) + Real.sqrt ((m + 1) * Fintype.card σ) := by
      have hb := CoreArithmeticNs3666.convex_measure_eq_lem_7224 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988).Y fun o => (X o).1)
        ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50368 α).toConvexMeasureNs1988).Y fun o => (X o).2) 0 0
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_2852] at hb
      exact hb.trans (add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt nm))
        ((le_abs_self _).trans (Real.abs_le_sqrt norm_sum_eq_lem_28)))
    have hsq : Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
    have he : e * Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
      have h0 := H.tot_deg_le_lem_36
      have h_deriv_hyp_28 := H.convex_measure_le_lem_1218
      calc e * Real.sqrt (Fintype.card σ) ≤ 1 * Real.sqrt (Fintype.card σ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hsq
    have h_eq_hyp_6180 := dist_triangle (s.y.Y X)
      ((ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50368 α).toConvexMeasureNs1988)).Y X) 0
    change norm_integral_eq_of_measurable_lem (s.y.Y X) ≤ _
    have hn : norm_integral_eq_of_measurable_lem (s.y.Y X) = dist (s.y.Y X) 0 := rfl
    have hn' : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50368 α).toConvexMeasureNs1988)).Y X) =
        dist ((ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50368 α).toConvexMeasureNs1988)).Y X) 0 := rfl
    linarith
  · exact hpos

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs436
