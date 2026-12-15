module
public import Proofs.ConvexMeasure.ConvexMeasureNs508Log
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs508

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}
variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q : σ' → ℕ} [∀ α, NeZero (q α)]

theorem zmod_eq_lem_38 (q' : σ' → ℕ) [∀ α, NeZero (q' α)] :
    CoreArithmeticNs118 fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => IsZmodZmodEqPred20 a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // IsZmodZmodEqPred20 a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [IsZmodZmodEqPred20]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [IsZmodZmodEqPred20] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem zmod_eq_lem_404 (q' : σ' → ℕ) [∀ α, NeZero (q' α)] :
    CoreArithmeticNs118 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => IsZmodZmodEqPred20 a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // IsZmodZmodEqPred20 a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [IsZmodZmodEqPred20]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [IsZmodZmodEqPred20] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem card_prod_zmod_eq_lem (q : σ' → ℕ) [∀ α, NeZero (q α)] :
    (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
  rw [Fintype.card_pi]
  push_cast
  simp [ZMod.card]

omit [DecidableEq σ'] in
theorem prod_le_lem_100 (q : σ' → ℕ) [∀ α, NeZero (q α)] : (1 : ℝ) ≤ ∏ α, (q α : ℝ) := by
  have h : 0 < ∏ α, q α := Finset.prod_pos fun α _ => Nat.pos_of_ne_zero (NeZero.ne (q α))
  have : (1 : ℝ) ≤ ((∏ α, q α : ℕ) : ℝ) := by exact_mod_cast h
  simpa using this

namespace ConvexMeasureNs326

variable {S S₁ δ : ℝ}

theorem log_le_lem_588 (hr : ConvexMeasureNs326 S S₁ δ) : 2 * 10 ^ 9 * (2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) ≤ S₁ ^ 6 * Real.log S := by
  obtain ⟨h1, -, -, -, -, val_fld_1682, -⟩ := hr.core_arithmetic_exists_lem_20
  have hS₁ := hr.prop_fld_2148
  have h2 : 2 * 10 ^ 9 * (2 * 10 ^ 6) * S₁ ^ 4 ≤ S₁ ^ 6 := by
    have : (2 * 10 ^ 9 * (2 * 10 ^ 6) : ℝ) ≤ S₁ ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 2 * 10 ^ 9 * (2 * 10 ^ 6) * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := this
      _ = S₁ ^ 6 := by ring
  have := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ Real.log S by linarith)
  linarith

theorem log_le_lem_44 (hr : ConvexMeasureNs326 S S₁ δ) : 2 * 10 ^ 8 * S₁ ^ 5 * Real.log S ≤ S₁ ^ 6 * Real.log S := by
  obtain ⟨h1, -, -, -, -, val_fld_1682, -⟩ := hr.core_arithmetic_exists_lem_20
  have hS₁ := hr.prop_fld_2148
  have h2 : 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ ^ 6 := by
    have := mul_le_mul_of_nonneg_right (show (2 * 10 ^ 8 : ℝ) ≤ S₁ by linarith)
      (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 5)
    calc 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ * S₁ ^ 5 := this
      _ = S₁ ^ 6 := by ring
  exact mul_le_mul_of_nonneg_right h2 (by linarith)

end ConvexMeasureNs326

theorem log_prop_of_prod_lem_8 {S S₁ δ : ℝ} (hr : ConvexMeasureNs326 S S₁ δ) (hδ : 1 / S₁ ≤ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁)
    (q' : σ' → ℕ) [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (h_step_hyp_15786 : σ ≤ S₁)
    (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2) {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : WittSubspaceNs42 y R D o) :
    WittSubspaceNs42 (core_arithmetic_prop_of_inj_lem ρ q' y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2) (D + 2 * S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 3) * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, ZMod (q α)) hX.1
  have h_le_hyp_10292 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U) := convex_measure_iff_lem_102.2 ⟨hX, hU, hind.symm⟩
  rw [show core_arithmetic_prop_of_inj_lem ρ q' y = push (IsZmodZmodPropPred32 ρ q' y) from rfl, matrix_linear_eq_lem_12342 _ X U h_le_hyp_10292]
  obtain ⟨h1, h_step_hyp_1134, hS, prop_fld_1244, hinv, val_fld_1682, -⟩ := hr.core_arithmetic_exists_lem_20
  have hδ1 := hr.prop_fld_2226
  have diff_on_diff_exists_lem_8 := hr.log_le_lem_222
  have h4 := hr.log_le_lem_588
  have h5 := hr.log_le_lem_44
  have hS₁ := hr.prop_fld_2148
  have h_coeff_eq_hyp_48 := convex_measure_eq_lem_5558 (zmod_eq_lem_404 (q := q) q') (mvpoly_poly_eq_lem_28 X U) h_le_hyp_10292
  have IsConvexMeasureExistsPred82 : Loc fun o => (mvpoly_poly_eq_lem_28 X U o).2 := h_le_hyp_10292.1.comp Prod.snd
  have h_le_hyp_1604 : H (fun o => (mvpoly_poly_eq_lem_28 X U o).2) ≤ σ ^ 2 := by
    show H U ≤ σ ^ 2
    rw [MatrixLinearNs1134.H hU, card_prod_zmod_eq_lem]
    exact hH
  have hη : 1 / (8 * S₁) ≤ δ := le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hδ
  have hA := log_prop_lem_16 hr (h _ h_coeff_eq_hyp_48) hR (by linarith) ρ hρ IsConvexMeasureExistsPred82 hσ h_step_hyp_15786 h_le_hyp_1604 hinv hδ1
  have h_step_hyp_22640 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ prop_fld_1244]; linarith)
  have h_lt_hyp_894 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have h_step_hyp_21528 : 0 ≤ (ρ : ℝ) * σ := mul_nonneg h_lt_hyp_894 (by linarith)
  have h_le_hyp_10934 : 0 ≤ (ρ : ℝ) * σ * Real.log (σ / δ) := mul_nonneg h_step_hyp_21528 h_step_hyp_22640
  have h_le_hyp_186 : 0 ≤ (ρ : ℝ) * δ := mul_nonneg h_lt_hyp_894 prop_fld_1244.le
  have core_arithmetic_eq_lem_23628 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have hP := log_prop_lem_46 hr hA (by linarith) (by linarith) hX.1 hη hδ1
  exact CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ hP (by linarith) (by linarith) (by linarith)

theorem log_prop_of_prod_lem {S S₁ δ : ℝ} (hr : ConvexMeasureNs326 S S₁ δ) (hδ : 1 / S₁ ≤ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁)
    (q' : σ' → ℕ) [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (h_step_hyp_15786 : σ ≤ S₁)
    (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ σ ^ 2) {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : WittSubspaceNs42 y R D o) :
    WittSubspaceNs42 (IsZmodZmodPropPred38 θ q' y) (R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10)
      (D + 10 * S₁ ^ 6 * Real.log S) (o + (10 + 2 * θ) * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, ZMod (q' α)) hX.1
  have h_le_hyp_10292 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U) := convex_measure_iff_lem_102.2 ⟨hX, hU, hind.symm⟩
  rw [show IsZmodZmodPropPred38 θ q' y = push (ideal_exists_lem 2 Prod.fst Prod.snd (IsZmodZmodPropPred26 θ q' y)) from rfl, matrix_linear_eq_lem_12342 _ X U h_le_hyp_10292]
  obtain ⟨h1, h_step_hyp_1134, hS, prop_fld_1244, hinv, val_fld_1682, -⟩ := hr.core_arithmetic_exists_lem_20
  have hδ1 := hr.prop_fld_2226
  have diff_on_diff_exists_lem_8 := hr.log_le_lem_222
  have h4 := hr.log_le_lem_588
  have h5 := hr.log_le_lem_44
  have hS₁ := hr.prop_fld_2148
  have h_coeff_eq_hyp_48 := convex_measure_eq_lem_5558 (zmod_eq_lem_38 (q := q) q') (mvpoly_poly_eq_lem_28 X U) h_le_hyp_10292
  have polynomial_rings_eq_lem_774 := prod_le_lem_100 q
  have h_step_hyp_41626 := prod_le_lem_100 q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have h_le_hyp_9356 : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg polynomial_rings_eq_lem_774
  have h_log_eq_hyp_10 : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg h_step_hyp_41626
  have val_fld_588 : Loc fun o => (mvpoly_poly_eq_lem_28 X U o).1 := h_le_hyp_10292.1.comp Prod.fst
  have hZ2 : Loc fun o => (mvpoly_poly_eq_lem_28 X U o).2 := h_le_hyp_10292.1.comp Prod.snd
  have h_cont_hyp_184 : H (fun o => (mvpoly_poly_eq_lem_28 X U o).1) ≤ σ ^ 2 := by
    show H X ≤ σ ^ 2
    rw [MatrixLinearNs1134.H hX, card_prod_zmod_eq_lem]
    linarith
  have h_le_hyp_1604 : H (fun o => (mvpoly_poly_eq_lem_28 X U o).2) ≤ σ ^ 2 := by
    show H U ≤ σ ^ 2
    rw [MatrixLinearNs1134.H hU, card_prod_zmod_eq_lem]
    linarith
  have val_fld_5230 : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ σ ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, card_prod_zmod_eq_lem, card_prod_zmod_eq_lem]
    exact hH
  have h_step_hyp_22640 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ prop_fld_1244]; linarith)
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have h_le_hyp_14838 : 0 ≤ (θ : ℝ) * σ := mul_nonneg h_ne_zero_hyp_2022 (by linarith)
  have h_le_hyp_3470 : 0 ≤ (θ : ℝ) * σ * Real.log (σ / δ) := mul_nonneg h_le_hyp_14838 h_step_hyp_22640
  have h_step_hyp_41104 : 0 ≤ σ * Real.log (σ / δ) := mul_nonneg (by linarith) h_step_hyp_22640
  have h_step_hyp_50992 : 0 ≤ (θ : ℝ) * δ := mul_nonneg h_ne_zero_hyp_2022 prop_fld_1244.le
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hη : 1 / (8 * S₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hδ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h_le_hyp_6070 : δ / 8 ≤ 1 := by linarith
  have h_mem_hyp_4296 : 1 / S ≤ δ / 8 := le_trans (one_div_le_one_div_of_le (by positivity) h_step_hyp_1134) hη
  have core_arithmetic_eq_lem_23628 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h_step_hyp_6958 : ((2 : ℝ≥0) : ℝ) ≤ S₁ := by rw [h2]; linarith
  have hA1 := log_prop_lem_16 hr (h _ h_coeff_eq_hyp_48) hR (by linarith) θ hθ hZ2 hσ h_step_hyp_15786 h_le_hyp_1604 h_mem_hyp_4296 h_le_hyp_6070
  have hA2 := log_prop_lem_16 hr hA1 (by linarith) (by linarith) 2 h_step_hyp_6958 val_fld_588 hσ h_step_hyp_15786 h_cont_hyp_184 h_mem_hyp_4296 h_le_hyp_6070
  rw [h2] at hA2
  have val_fld_2980 := log_prop_lem_16 hr hA2 (by linarith) (by linarith) 2 h_step_hyp_6958 hZ2 hσ h_step_hyp_15786 h_le_hyp_1604 h_mem_hyp_4296 h_le_hyp_6070
  rw [h2] at val_fld_2980
  have hfix := (convex_measure_prop_lem_130 2 Prod.snd (convex_measure_prop_lem_130 2 Prod.fst (IsZmodZmodPropPred26 θ q' y))).fix (mvpoly_poly_eq_lem_28 X U) h_le_hyp_10292
  have val_fld_5760 := log_prop_of_card_lem hr hη h_le_hyp_6070 h_le_hyp_10292 hfix 2 h_step_hyp_6958 hσ h_step_hyp_15786 val_fld_5230 val_fld_2980 (by rw [h2]; linarith) (by linarith)
  rw [h2] at val_fld_5760
  have val_fld_918 := log_prop_lem_46 hr val_fld_5760 (by linarith) (by linarith) hX.1 hη h_le_hyp_6070
  exact CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ val_fld_918 (by linarith) (by linarith) (by linarith)

end ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs508
