module

public import Proofs.CoreArithmetic.CoreArithmeticNs3632GenCoreArithmetic936
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3632CarryCombinatoricsGraphEq
public import Proofs.CoreArithmetic.CoreArithmeticNs3632CoreArithmeticLe

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810

private theorem combinatorics_graph_le_lem_1124 {σ Pl h_step_hyp_49496 : Type} (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {a : ℕ} (ha : a ≤ 2) (Q : σ → ℕ) (α : σ) :
    e.matrix_linear_prop_lem_860 a Q α ≤ 2 * Q α := by
  unfold CombinatoricsGraphPairNs.matrix_linear_prop_lem_860
  rcases e.symm α with ⟨π, i⟩ | i
  · simp only
    split_ifs
    · exact Nat.mul_le_mul_right _ ha
    · exact (Nat.div_le_self _ _).trans (by omega)
  · simp only
    omega

private theorem log_card_le_lem_104 {σ : Type} [Fintype σ] [DecidableEq σ] (M : σ → ℕ) [∀ α, NeZero (M α)] (C : ℝ)
    (hC : ∀ α, Real.log (M α) ≤ C) : Real.log (Fintype.card (Box M)) ≤ Fintype.card σ * C := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod]
  · calc ∑ α, Real.log (Fintype.card (ZMod (M α)) : ℕ) = ∑ α, Real.log (M α) := by simp [ZMod.card]
      _ ≤ ∑ _α : σ, C := Finset.sum_le_sum fun α _ => hC α
      _ = Fintype.card σ * C := by simp
  · intro α _
    simp [ZMod.card, NeZero.ne]

private theorem combinatorics_graph_le_lem_1064 {x x' T : ℝ} (h0 : 0 ≤ x) (h : x ≤ x') (h' : x' ≤ 1 / 2) (hT : 0 ≤ T) :
    coreArithmeticDef_620 x T ≤ coreArithmeticDef_620 x' T := by
  unfold coreArithmeticDef_620
  apply Real.sqrt_le_sqrt
  have hb := Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h
  nlinarith


theorem combinatorics_graph_prop_of_card_lem_38 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_step_hyp_49496] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (ha : e.MatrixLinearNs364 a q) (h_le_hyp_7376 : e.MatrixLinearNs364 a Q) (matrix_linear_eq_lem_2406 : a ≤ 2)
    (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (h_le_hyp_10888 : 1 ≤ Hn) (val_fld_2332 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (matrix_eq_zero_lem_168 : 4 ≤ J)
    (h_step_hyp_30378 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.ConvexMeasureNs1206 sc (e.matrix_linear_prop_lem_860 a Q α) (st' α)) (h_step_hyp_48312 : ∀ π, w.ConvexMeasureNs1206 sc (Q (e.lo π)) (st' (e.lo π))) (Z : ConvexMeasureNs1988 w (Box q)) :
    Le (fun b c => mvpolyPolyDef_248 e 1 (fun π => -coreArithmeticDef_1734 e a b c π) b)
      (convex_measure_prop_lem_130 1 e.convexMeasureDef_64 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988))
      (convex_measure_prop_lem_130 1 e.convexMeasureDef_64 (convex_measure_prop_lem_130 1 (e.convexMeasureDef_816 a wi) (tensorLiouvilleDef_10 (e.ex a wi) (e.convex_measure_prop_lem_310 ha wi) Z)))
      (ConvexMeasureNs1482.tendstoDef sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  have polynomial_rings_lt_lem_106 : 1 ≤ a := ha.1
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have h_le_hyp_308 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ val_fld_5822 (by norm_num)
  refine ⟨fun d => ?_, fun A X h_log_hyp_334 => ?_⟩
  · refine Function.bijective_iff_has_inverse.mpr
      ⟨fun b => mvpolyPolyDef_248 e 1 (fun π => coreArithmeticDef_1734 e a b d π) b, fun b => ?_, fun b => ?_⟩
    · simp only [combinatorics_graph_eq_lem_476, CoreArithmeticStepNs4.core_arithmetic_eq_lem_11986]
      convert CoreArithmeticStepNs4.bij_lt_lem e b using 2
      funext π
      simp
    · simp only [combinatorics_graph_eq_lem_476, CoreArithmeticStepNs4.core_arithmetic_eq_lem_11986]
      convert CoreArithmeticStepNs4.bij_lt_lem e b using 2
      funext π
      simp
  ·
    have h_step_hyp_29554 : ∀ π, sc.T ^ 10 ≤ (e.matrix_linear_prop_lem_860 a Q (e.lo π) : ℝ) := by
      intro π
      have hq : e.matrix_linear_prop_lem_860 a Q (e.lo π) = Q (e.lo π) / a := by simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, CoreArithmeticStepNs4.core_arithmetic_eq_lem_4142]
      have haq : a ≤ q (e.lo π) := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (ha.2 π)
      have ha0 : (0 : ℝ) < a := by exact_mod_cast polynomial_rings_lt_lem_106
      rw [hq, Nat.cast_div (h_le_hyp_7376.2 π) ha0.ne', le_div_iff₀ ha0]
      have h1 := hQ (e.lo π)
      have h2 : (a : ℝ) ≤ q (e.lo π) := by exact_mod_cast haq
      nlinarith
    have h_le_hyp_9894 : ∀ π, 4 ≤ e.matrix_linear_prop_lem_860 a Q (e.lo π) := by
      intro π
      have : (4 : ℝ) ≤ e.matrix_linear_prop_lem_860 a Q (e.lo π) := by linarith [h_step_hyp_29554 π]
      exact_mod_cast this
    have he0 : 0 ≤ sc.e := sc.polynomial_rings_lt_lem_40.le
    have h_le_hyp_8702 : 0 ≤ sc.τ := sc.core_arithmetic_lt_lem_244.le
    have hx' : 2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ ≤ 1 / 2 := by
      have hi : (sc.T ^ 10)⁻¹ ≤ 1 / 100 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h_ideal_eq_hyp_18 : sc.e / sc.T ≤ 1 / 100 := by
        have h1 : sc.e ≤ 1 / sc.T := sc.tot_deg_le_lem_36
        have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_le_hyp_13692
        exact (div_le_self he0 val_fld_5822).trans (h1.trans h2)
      have hτ : sc.τ ≤ 1 / 100 :=
        sc.prop_fld_2020.trans ((pow_le_of_le_one (by positivity) (h_ideal_eq_hyp_18.trans (by norm_num)) (by norm_num)).trans h_ideal_eq_hyp_18)
      linarith
    have hδ : ∀ π, 50 * sc.e + 20 * coreArithmeticDef_620 (2 * (1 / (e.matrix_linear_prop_lem_860 a Q (e.lo π) : ℝ)) + 2 * sc.τ) sc.T ≤
        50 * sc.e + 20 * coreArithmeticDef_620 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := by
      intro π
      have prop_fld_1538 : (0 : ℝ) < sc.T ^ 10 := by positivity
      have hinv : 1 / (e.matrix_linear_prop_lem_860 a Q (e.lo π) : ℝ) ≤ (sc.T ^ 10)⁻¹ := by
        rw [one_div]; exact inv_anti₀ prop_fld_1538 (h_step_hyp_29554 π)
      have := combinatorics_graph_le_lem_1064 (x := 2 * (1 / (e.matrix_linear_prop_lem_860 a Q (e.lo π) : ℝ)) + 2 * sc.τ) (by positivity)
        (by linarith) hx' val_fld_2864.le (T := sc.T)
      linarith
    obtain ⟨y, hy0, h_step_hyp_41520, h_le_hyp_13756, h_step_hyp_56996, -⟩ := core_arithmetic_le_lem_2720 sc hT
    have h_step_hyp_11542 : (Fintype.card σ : ℝ) ≤ y := hσ.trans h_step_hyp_56996
    have h_log_hyp_64 : ∀ α, Real.log (2 * Q α : ℕ) ≤ 1 + y := by
      intro α
      have h_ne_zero_hyp_604 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      push_cast
      rw [Real.log_mul (by norm_num) h_ne_zero_hyp_604.ne']
      have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith [h_step_hyp_55370 α]
    have h_step_hyp_4534 : ∀ α, q α ≤ Q α := by
      intro α
      have h1 := hQ α
      have h2 : (q α : ℝ) ≤ Q α := by nlinarith [(Nat.cast_nonneg (q α) : (0 : ℝ) ≤ q α)]
      exact_mod_cast h2
    have h_le_hyp_3986 : ∀ (P : σ → ℕ) [∀ α, NeZero (P α)], (∀ α, P α ≤ 2 * Q α) → ∀ α, Real.log (P α) ≤ 1 + y := by
      intro P _ hP α
      refine le_trans (Real.log_le_log ?_ ?_) (h_log_hyp_64 α)
      · exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      · exact_mod_cast hP α
    have hH : H (mvpoly_poly_eq_lem_28 (fun o => e.convexMeasureDef_64 (A o)) (fun o => e.convexMeasureDef_64 (X o))) ≤ sc.G := by
      have hloc : Loc (mvpoly_poly_eq_lem_28 (fun o => e.convexMeasureDef_64 (A o)) (fun o => e.convexMeasureDef_64 (X o))) :=
        ConvexMeasureNs72.convex_measure_eq_lem_6678 h_log_hyp_334.1 h_log_hyp_334.1 (fun c _ => (e.convexMeasureDef_64 c.1, e.convexMeasureDef_64 c.2))
      refine (log_card_sum_le_lem_20 hloc).trans ?_
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have h1 := log_card_le_lem_104 (e.matrix_linear_prop_lem_860 a Q) (1 + y) (h_le_hyp_3986 _ (fun α => combinatorics_graph_le_lem_1124 e matrix_linear_eq_lem_2406 Q α))
      have h2 := log_card_le_lem_104 (e.matrix_linear_prop_lem_860 a q) (1 + y)
        (h_le_hyp_3986 _ (fun α => (combinatorics_graph_le_lem_1124 e matrix_linear_eq_lem_2406 q α).trans (by have := h_step_hyp_4534 α; omega)))
      have hyT : 4 * y ^ 2 ≤ sc.T := by
        have hy1 : (1 : ℝ) ≤ y := by linarith
        have h_le_hyp_7354 : y ≤ y ^ 7 := le_self_pow₀ hy1 (by norm_num)
        have h_step_hyp_19026 : y ^ 9 = y ^ 2 * y ^ 7 := by ring
        rw [← h_le_hyp_13756, h_step_hyp_19026]
        have hy2 : (0 : ℝ) ≤ y ^ 2 := by positivity
        nlinarith
      have hc0 : (0 : ℝ) ≤ Fintype.card σ := by positivity
      nlinarith [sc.polynomial_rings_le_lem_1844]
    obtain ⟨-, hd⟩ := combinatorics_graph_eq_lem_2882 e J' (convex_measure_prop_lem_130 1 (e.convexMeasureDef_816 a wi) (tensorLiouvilleDef_10 (e.ex a wi) (e.convex_measure_prop_lem_310 ha wi) Z)) polynomial_rings_lt_lem_106
      (A := A) (X := X) h_log_hyp_334 h_le_hyp_9894 hδ hH Finset.univ
    have h_eq_hyp_9734 : (fun o => combinatoricsGraphDef_388 e a Finset.univ (A o) (X o)) =
        fun o => mvpolyPolyDef_248 e 1 (fun π => -coreArithmeticDef_1734 e a (A o) (X o) π) (A o) :=
      funext fun o => combinatorics_graph_eq_lem_5370 e a (A o) (X o)
    rw [h_eq_hyp_9734, Finset.card_univ] at hd
    have hPl : Fintype.card Pl ≤ Fintype.card σ :=
      Fintype.card_le_of_injective (fun π => e.lo π) (fun _ _ h => CoreArithmeticStepNs4.core_arithmetic_eq_lem_1708 e h)
    exact hd.trans (core_arithmetic_le_lem_3220 sc hT hPl Fintype.card_pos hσ)

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632
