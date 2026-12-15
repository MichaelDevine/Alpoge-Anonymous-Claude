module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
import Proofs.ConvexMeasure.ArtinDedekindLSeriesSplitConvexMeasureEq
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1060

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem zmod_eq_lem_1066 (q q' : ℕ) [NeZero q] [NeZero q'] :
    CoreArithmeticNs118 fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q) := by
  intro c
  have e : {v : ZMod q × ZMod q' // v.1 + ((v.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun v => v.1.2
      invFun := fun d => ⟨(c - ((d.val : ℕ) : ZMod q), d), by simp⟩
      left_inv := fun v => by
        obtain ⟨⟨x, d⟩, h⟩ := v
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        rw [← h]
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem convex_measure_eq_lem_6422 {σ : Type} [Fintype σ] {Γ : σ → Type} {W : ∀ α, towerBound → Γ α} (hW : CombinatoricsGraphNs454 W)
    (hL : Loc fun ω α => W α ω) {u v : σ → w.A.M.F}
    (hu : ∀ α, ConvexMeasureConeNs2 (W α) (u α) ∧ (u α).integrable_integral_eq_of_tendsto_lem = 0) (core_arithmetic_eq_lem_15176 : ∀ α, ConvexMeasureConeNs2 (W α) (v α) ∧ (v α).integrable_integral_eq_of_tendsto_lem = 0) :
    core_arithmetic_prop_lem_1546 Finset.univ u ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ v = core_arithmetic_prop_lem_1546 Finset.univ fun α => u α ⊞₂ v α := by
  have hK : ∀ α, ConvexMeasureConeNs22 {y : w.A.M.F | ConvexMeasureConeNs2 (W α) y ∧ y.integrable_integral_eq_of_tendsto_lem = 0} := fun α =>
    { zero := ⟨(closed_abs_eq_lem_2 (W α)).1.zero, FilteredRingGrading.convex_measure_eq_zero_lem_854⟩
      smul := fun c x hx => ⟨(closed_abs_eq_lem_2 (W α)).1.smul c x hx.1, by rw [FilteredRingGrading.integral_le_lem_12, hx.2, mul_zero]⟩
      box := fun x hx y hy => ⟨(closed_abs_eq_lem_2 (W α)).1.box x hx.1 y hy.1, by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hx.2, hy.2, add_zero]⟩ }
  have hI : Indep (fun ω α => W α ω) (fun _ : towerBound => ()) := by
    refine ⟨hL, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    have h1 : (card_abs_prod_le_lem fun ω => (fun α => W α ω) = c ∧ (fun _ : towerBound => ()) ω = z) = card_abs_prod_le_lem fun ω => (fun α => W α ω) = c :=
      CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 (fun ω => by simp)
    have h2 : (card_abs_prod_le_lem fun ω : towerBound => (fun _ : towerBound => ()) ω = z) = 1 :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_1278 (fun ω => Subsingleton.elim _ _)
    rw [h1, h2, mul_one]
  have h := sum_eq_lem_2354 (W := w.A.toConvexMeasureNs210) (Z' := fun _ : towerBound => ()) hW hI hK
    (fun α x hx => ⟨convex_measure_eq_lem_3976 hx.2, hx.1⟩) (x := u) (x' := v) hu core_arithmetic_eq_lem_15176 (y := 0) (y' := 0)
    ((closed_abs_eq_lem_2 _).1.zero) ((closed_abs_eq_lem_2 _).1.zero)
  exact h.2.2.2

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_eq_lem_5968 {Γ Θ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Θ α)] (K : ∀ α, ConvexMeasureNs1988 w (Γ α))
    (φ : ∀ α, Γ α → Θ α) (ρ : ℝ≥0) (V : towerBound → ∀ α, Γ α) (hV : MatrixLinearNs1134 V)
    (hφ : CombinatoricsGraphNs454 fun α o => φ α (V o α)) :
    (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => convex_measure_prop_lem_130 ρ (φ α) (K α)).Y V =
      (ConvexMeasureNs1988.coreArithmeticDef_34 K).Y V ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o α => φ α (V o α)) := by
  obtain ⟨h_step_hyp_53682, h_witt_ne_hyp⟩ := (convex_measure_iff_lem_316 (E := fun α o => V o α)).1 hV
  have h_step_hyp_41246 : ∀ α, Loc fun o => φ α (V o α) := hφ.1
  rw [← AnalyticZeroFree.artin_galois_eq_lem_10080 w.A hφ h_step_hyp_41246, MatrixLinearNs370.convex_measure_eq_lem_336]
  show core_arithmetic_prop_lem_1546 Finset.univ (fun α => (K α).Y (fun o => V o α) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ α (V o α)) = _
  rw [← convex_measure_eq_lem_6422 (W := fun α o => V o α) h_witt_ne_hyp hV.1]
  · rfl
  · exact fun α => ⟨(K α).fix _ (h_step_hyp_53682 α), (K α).mean _ (h_step_hyp_53682 α)⟩
  · intro α
    refine ⟨(closed_abs_eq_lem_2 _).1.smul ρ _ (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (h_step_hyp_41246 α)) (CombinatoricsGraphNs104.convex_measure_exists_lem_434 _ _)), ?_⟩
    rw [FilteredRingGrading.integral_le_lem_12, convex_measure_eq_zero_lem_636 _ (h_step_hyp_41246 α), mul_zero]

end Pi

section Split

def zmodZmodDef_48 {q q' : ℕ} [NeZero q] [NeZero q'] (θ : ℝ≥0) (F : ConvexMeasureNs1988 w (ZMod q)) : ConvexMeasureNs1988 w (ZMod q × ZMod q') :=
  convex_measure_prop_lem_130 θ Prod.snd (tensorLiouvilleDef_10 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) (zmod_eq_lem_1066 q q') F)

def idealIdealDef_52 {q q' : ℕ} [NeZero q] [NeZero q'] (θ : ℝ≥0) (F : ConvexMeasureNs1988 w (ZMod q)) : ConvexMeasureNs1988 w (ZMod q × ZMod q') :=
  card_prop_lem_8 θ (convex_measure_prop_lem_130 θ Prod.fst (ideal_exists_lem 2 Prod.fst Prod.snd (zmodZmodDef_48 (q' := q') θ F)))

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem convex_measure_prop_of_zmod_lem_200 (θ : ℝ≥0) {F G : ∀ α, ConvexMeasureNs1988 w (ZMod (q α))} {H : ∀ α, ConvexMeasureNs1988 w (ZMod (q' α))}
    {e : σ → ℝ} (he : ∀ α, 0 ≤ e α)
    (h : ∀ α (Z : towerBound → ZMod (q α)) (X' : towerBound → ZMod (q' α)), MatrixLinearNs1134 (fun o => (Z o, X' o)) →
      dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 2
        ((F α).Y (fun o => Z o + ((X' o).val : ZMod (q α))) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' ⊞₂
          (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂ (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') ⊞₂
          θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)) ((G α).Y Z ⊞₂ (H α).Y X') ≤ e α) :
    MatrixLinearExpansionNs (card_prop_lem_8 θ (convex_measure_prop_lem_130 θ Prod.fst (ideal_exists_lem 2 Prod.fst Prod.snd (IsZmodZmodPropPred26 θ q' (ConvexMeasureNs1988.coreArithmeticDef_34 F)))))
      (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 G) (ConvexMeasureNs1988.coreArithmeticDef_34 H)) (√(∑ α, e α ^ 2)) := by
  have hN : MatrixLinearExpansionNs (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => idealIdealDef_52 (q' := q' α) θ (F α)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.box (G α) (H α))
      (√(∑ α, e α ^ 2)) :=
    MatrixLinearExpansionNs.coreArithmeticDef_34 fun α U hU => h α (fun o => (U o).1) (fun o => (U o).2) hU
  intro V hV
  have h_prod_eq_hyp_8 : MatrixLinearNs1134 fun o => IsConvexMeasureEqPred198 (V o) := convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 IsConvexMeasureEqPred198) V hV
  obtain ⟨h_step_hyp_53648, h_integrable_hyp_114⟩ := (convex_measure_iff_lem_316 (E := fun α o => IsConvexMeasureEqPred198 (V o) α)).1 h_prod_eq_hyp_8
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun o => (V o).1 := convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9628 V hV
  have hX : MatrixLinearNs1134 fun o => (V o).2 := convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9380 V hV
  obtain ⟨h_step_hyp_26140, h_step_hyp_14122⟩ := (convex_measure_iff_lem_316 (E := fun α o => (V o).1 α)).1 IsConvexMeasureExistsPred82
  obtain ⟨h_step_hyp_7040, h_step_hyp_38152⟩ := (convex_measure_iff_lem_316 (E := fun α o => (V o).2 α)).1 hX
  have linear_recurrence_eq_lem_500 : (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 G) (ConvexMeasureNs1988.coreArithmeticDef_34 H)).Y V =
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.box (G α) (H α)).Y (fun o => IsConvexMeasureEqPred198 (V o)) := by
    show core_arithmetic_prop_lem_1546 Finset.univ (fun α => (G α).Y fun o => (V o).1 α) ⊞₂
      core_arithmetic_prop_lem_1546 Finset.univ (fun α => (H α).Y fun o => (V o).2 α) = _
    rw [convex_measure_eq_lem_6422 (W := fun α o => IsConvexMeasureEqPred198 (V o) α) h_integrable_hyp_114 h_prod_eq_hyp_8.1]
    · rfl
    · exact fun α => ⟨ConvexMeasureConeNs2.mono ((G α).fix _ (h_step_hyp_26140 α))
        (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (fun o => IsConvexMeasureEqPred198 (V o) α) Prod.fst), (G α).mean _ (h_step_hyp_26140 α)⟩
    · exact fun α => ⟨ConvexMeasureConeNs2.mono ((H α).fix _ (h_step_hyp_7040 α))
        (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (fun o => IsConvexMeasureEqPred198 (V o) α) Prod.snd), (H α).mean _ (h_step_hyp_7040 α)⟩
  have linear_recurrence_eq_lem_486 : (card_prop_lem_8 θ (convex_measure_prop_lem_130 θ Prod.fst (ideal_exists_lem 2 Prod.fst Prod.snd (IsZmodZmodPropPred26 θ q' (ConvexMeasureNs1988.coreArithmeticDef_34 F))))).Y V =
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => idealIdealDef_52 (q' := q' α) θ (F α)).Y (fun o => IsConvexMeasureEqPred198 (V o)) := by
    rw [show (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => idealIdealDef_52 (q' := q' α) θ (F α)) =
      ConvexMeasureNs1988.coreArithmeticDef_34 fun α => card_prop_lem_8 θ (convex_measure_prop_lem_130 θ Prod.fst (ideal_exists_lem 2 Prod.fst Prod.snd (zmodZmodDef_48 (q' := q' α) θ (F α)))) from rfl,
      ← convex_measure_eq_lem_3404 θ _ _ h_prod_eq_hyp_8]
    show core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ _ = core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ _
    congr 1
    rw [convex_measure_eq_lem_5968 _ (fun α => Prod.fst) θ _ h_prod_eq_hyp_8 h_step_hyp_14122]
    show (ideal_exists_lem 2 Prod.fst Prod.snd (IsZmodZmodPropPred26 θ q' (ConvexMeasureNs1988.coreArithmeticDef_34 F))).Y V ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1) = _
    congr 1
    rw [show (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ideal_exists_lem 2 Prod.fst Prod.snd (zmodZmodDef_48 (q' := q' α) θ (F α))) =
      ConvexMeasureNs1988.coreArithmeticDef_34 fun α => card_prop_lem_8 2 (convex_measure_prop_lem_130 2 Prod.snd (convex_measure_prop_lem_130 2 Prod.fst (zmodZmodDef_48 (q' := q' α) θ (F α)))) from rfl,
      ← convex_measure_eq_lem_3404 2 _ _ h_prod_eq_hyp_8]
    show core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 2 _ = core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 2 _
    congr 1
    rw [convex_measure_eq_lem_5968 _ (fun α => Prod.snd) 2 _ h_prod_eq_hyp_8 h_step_hyp_38152, convex_measure_eq_lem_5968 _ (fun α => Prod.fst) 2 _ h_prod_eq_hyp_8 h_step_hyp_14122,
      show (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => zmodZmodDef_48 (q' := q' α) θ (F α)) = ConvexMeasureNs1988.coreArithmeticDef_34 fun α => convex_measure_prop_lem_130 θ Prod.snd
        (tensorLiouvilleDef_10 (fun v : ZMod (q α) × ZMod (q' α) => v.1 + ((v.2.val : ℕ) : ZMod (q α)))
          (zmod_eq_lem_1066 (q α) (q' α)) (F α)) from rfl,
      convex_measure_eq_lem_5968 _ (fun α => Prod.snd) θ _ h_prod_eq_hyp_8 h_step_hyp_38152]
    rfl
  rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500]
  exact hN _ h_prod_eq_hyp_8

end Split

end ArtinDedekindLSeries.ConvexMeasureNs1060
