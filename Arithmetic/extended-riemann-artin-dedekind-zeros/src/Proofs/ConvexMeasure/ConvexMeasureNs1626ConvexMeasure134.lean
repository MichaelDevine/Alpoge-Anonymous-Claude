module
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq
import Proofs.CombinatoricsGraph.AnalyticZeroFreeLogCardNe
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic222
import Proofs.CoreArithmetic.AnalyticZeroFreeZmodAbsZmod
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1626

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem convex_measure_prop_lem_134 {Θ Λ : Type} {Y : towerBound → Θ} {Z : towerBound → Λ} (h : IsConvexMeasureEqPred184 Y Z) {u : w.A.M.F}
    (hu : ConvexMeasureConeNs2 Y u) : ConvexMeasureConeNs2 Z u := by
  intro r hr
  apply hu r
  funext ω
  exact h _ _ (congrFun hr ω)

private theorem sum_exists_of_zmod_lem {A : towerBound → ∀ α, ZMod (q' α)} {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {D : towerBound → ∀ α, ZMod (q'' α)} (hA : MatrixLinearNs1134 A) (hI : Indep A D) :
    (card_abs_prod_le_lem fun ω => ∃ α ∈ (Finset.univ : Finset σ), q' α ≤ (A ω α).val + (D ω α).val) ≤
      ∑ α, (q'' α : ℝ) / q' α := by
  refine (AnalyticZeroFree.sum_exists_lem_126 Finset.univ
    (fun α ω => q' α ≤ (A ω α).val + (D ω α).val)).trans (Finset.sum_le_sum fun α _ => ?_)
  have h_step_hyp_15150 : MatrixLinearNs1134 fun ω => A ω α := ((convex_measure_iff_lem_316 (E := fun α ω => A ω α)).1 hA).1 α
  have h_integrable_hyp_174 : Indep (fun ω => A ω α) (fun ω => ((D ω α).val : ℤ)) :=
    hI.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => by rw [h])
  have hV : ∀ ω, |((((D ω α).val : ℤ)) : ℝ)| ≤ (q'' α : ℝ) := by
    intro ω
    have := ZMod.val_lt (D ω α)
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω hω => ?_) (convex_measure_ne_lem_50 h_step_hyp_15150 h_integrable_hyp_174 hV)
  intro heq
  simp only [core_arithmetic_iff_lem_206, mvpolyPolyDef_12] at heq
  have h1 := ZMod.val_lt (A ω α + (((D ω α).val : ℤ) : ZMod (q' α)))
  omega

private theorem convex_measure_le_of_log_card_lem_2 {Γ Δ : Type} [Fintype Γ] {D : towerBound → Δ} {C₁ C₂ : towerBound → Γ} (hD : Loc D)
    (h₁ : Loc C₁) (h₂ : Loc C₂) {τ h : ℝ} (hτ : 0 ≤ τ) (hpr : (card_abs_prod_le_lem fun o => C₁ o ≠ C₂ o) ≤ τ)
    (hh : Real.log (Fintype.card Γ) ≤ h) :
    dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 D C₁)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 D C₂)) ≤ 2 * artinGaloisDef_72 τ h := by
  have h_step_hyp_40950 : Loc (mvpoly_poly_eq_lem_28 D C₁) := ConvexMeasureNs72.convex_measure_eq_lem_6678 hD h₁ Prod.mk
  have h_step_hyp_23534 : Loc (mvpoly_poly_eq_lem_28 D C₂) := ConvexMeasureNs72.convex_measure_eq_lem_6678 hD h₂ Prod.mk
  have hP : Loc (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 D C₁) (mvpoly_poly_eq_lem_28 D C₂)) := ConvexMeasureNs72.convex_measure_eq_lem_6678 h_step_hyp_40950 h_step_hyp_23534 Prod.mk
  have e1 : H (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 D C₁) (mvpoly_poly_eq_lem_28 D C₂)) = H (mvpoly_poly_eq_lem_28 C₁ (mvpoly_poly_eq_lem_28 D C₂)) :=
    core_arithmetic_eq_lem_23304 hP (ConvexMeasureNs72.convex_measure_eq_lem_6678 h₁ h_step_hyp_23534 Prod.mk)
      (fun ω ω' he => by
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at he ⊢
        exact ⟨⟨he.2.1, he.1⟩, he.2⟩)
      (fun ω ω' he => by
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at he ⊢
        exact ⟨he.1.2, he.2⟩)
  have e2 : H (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 D C₁) (mvpoly_poly_eq_lem_28 D C₂)) = H (mvpoly_poly_eq_lem_28 C₂ (mvpoly_poly_eq_lem_28 D C₁)) :=
    core_arithmetic_eq_lem_23304 hP (ConvexMeasureNs72.convex_measure_eq_lem_6678 h₂ h_step_hyp_40950 Prod.mk)
      (fun ω ω' he => by
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at he ⊢
        exact ⟨he.2, ⟨he.2.1, he.1⟩⟩)
      (fun ω ω' he => by
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at he ⊢
        exact ⟨he.2.2, he.1⟩)
  have diff_on_diff_exists_lem_8 : Real.log ((Finset.univ : Finset Γ).card : ℝ) ≤ h := by rw [Finset.card_univ]; exact hh
  have linear_recurrence_eq_lem_486 := combinatorics_graph_le_of_log_card_lem h₁ h_step_hyp_23534 Prod.snd Finset.univ (fun _ => Finset.mem_univ _) hτ hpr diff_on_diff_exists_lem_8
  have h_not_hyp_156 : (card_abs_prod_le_lem fun o => C₂ o ≠ C₁ o) ≤ τ := by
    simpa only [ne_comm] using hpr
  have linear_recurrence_eq_lem_500 := combinatorics_graph_le_of_log_card_lem h₂ h_step_hyp_40950 Prod.snd Finset.univ (fun _ => Finset.mem_univ _) hτ h_not_hyp_156 diff_on_diff_exists_lem_8
  rw [← e1] at linear_recurrence_eq_lem_486
  rw [← e2] at linear_recurrence_eq_lem_500
  have core_arithmetic_exists_lem_758 : 0 ≤ artinGaloisDef_72 τ h := Real.sqrt_nonneg _
  have s1 : √(H (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 D C₁) (mvpoly_poly_eq_lem_28 D C₂)) - H (mvpoly_poly_eq_lem_28 D C₂)) ≤ artinGaloisDef_72 τ h :=
    (Real.sqrt_le_sqrt linear_recurrence_eq_lem_486).trans_eq (Real.sqrt_sq core_arithmetic_exists_lem_758)
  have s2 : √(H (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 D C₁) (mvpoly_poly_eq_lem_28 D C₂)) - H (mvpoly_poly_eq_lem_28 D C₁)) ≤ artinGaloisDef_72 τ h :=
    (Real.sqrt_le_sqrt linear_recurrence_eq_lem_500).trans_eq (Real.sqrt_sq core_arithmetic_exists_lem_758)
  have hd := convex_measure_le_lem_2762 (W := w.A.toConvexMeasureNs210) h_step_hyp_40950 h_step_hyp_23534
  linarith

theorem sum_zmod_eq_of_log_prod_lem (ρ : ℝ≥0) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    Le (fun (a : ∀ α, ZMod (q' α)) (d : ∀ α, ZMod (q'' α)) => IsZmodZmodEqPred20 a d) (core_arithmetic_prop_of_inj_lem ρ q' y)
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ConvexMeasureNs1988.coreArithmeticDef_2316 ρ : ConvexMeasureNs1988 w (ZMod (q'' α))))
      (2 * ρ * artinGaloisDef_72 (∑ α, (q'' α : ℝ) / q' α) S) := by
  classical
  refine ⟨fun d => ⟨fun a a' he => funext fun α => ?_, fun c => ⟨fun α => c α - ((d α).val : ZMod (q' α)), ?_⟩⟩,
    fun A D h_step_hyp_46404 => ?_⟩
  · have := congrFun he α
    simp only [IsZmodZmodEqPred20] at this
    exact add_right_cancel this
  · funext α
    simp [IsZmodZmodEqPred20]
  obtain ⟨h_not_hyp_8, h_step_hyp_36800, h_step_hyp_35258⟩ := convex_measure_iff_lem_102.1 h_step_hyp_46404
  obtain ⟨C, h_eq_hyp_7768, h_step_hyp_44032⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, ZMod (q α)) h_step_hyp_46404.1
  have hT : MatrixLinearNs1134 fun o => (C o, (A o, D o)) := convex_measure_iff_lem_102.2 ⟨h_eq_hyp_7768, h_step_hyp_46404, h_step_hyp_44032⟩
  let e1 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × (∀ α, ZMod (q'' α)) :=
    { toFun := fun p => ((p.2.1, p.1), p.2.2)
      invFun := fun r => (r.1.2, (r.1.1, r.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have val_fld_5822 : MatrixLinearNs1134 fun o => ((A o, C o), D o) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hT e1
  obtain ⟨hAC, -, h_step_hyp_1834⟩ := convex_measure_iff_lem_102.1 val_fld_5822
  let e2 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × (∀ α, ZMod (q'' α)) :=
    { toFun := fun p => ((IsZmodZmodEqPred20 p.2.1 p.2.2,
        fun α => IsZmodZmodEqPred20 p.1 p.2.1 α - ((IsZmodZmodEqPred20 p.2.1 p.2.2 α).val : ZMod (q α))), p.2.2)
      invFun := fun r => (fun α => r.1.2 α + ((r.1.1 α).val : ZMod (q α)) -
          ((r.1.1 α - ((r.2 α).val : ZMod (q' α))).val : ZMod (q α)),
        (fun α => r.1.1 α - ((r.2 α).val : ZMod (q' α)), r.2))
      left_inv := by
        rintro ⟨c, a, d⟩
        refine Prod.ext (funext fun α => ?_) (Prod.ext (funext fun α => ?_) rfl) <;>
          simp [IsZmodZmodEqPred20]
      right_inv := by
        rintro ⟨⟨a, c⟩, d⟩
        refine Prod.ext (Prod.ext (funext fun α => ?_) (funext fun α => ?_)) rfl <;>
          simp [IsZmodZmodEqPred20] }
  let matrix_linear_eq_lem_9940 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) :=
    { toFun := fun p => (IsZmodZmodEqPred20 p.1 p.2.1, p.2)
      invFun := fun r => (fun α => r.1 α - ((r.2.1 α).val : ZMod (q α)), r.2)
      left_inv := by
        rintro ⟨c, a, d⟩
        refine Prod.ext (funext fun α => ?_) rfl
        simp [IsZmodZmodEqPred20]
      right_inv := by
        rintro ⟨b, a, d⟩
        refine Prod.ext (funext fun α => ?_) rfl
        simp [IsZmodZmodEqPred20] }
  set B : towerBound → ∀ α, ZMod (q α) := fun o => IsZmodZmodEqPred20 (C o) (A o) with hB
  set A' : towerBound → ∀ α, ZMod (q' α) := fun o => IsZmodZmodEqPred20 (A o) (D o) with hA'
  set C' : towerBound → ∀ α, ZMod (q α) := fun o α => B o α - ((A' o α).val : ZMod (q α)) with hC'
  set C'' : towerBound → ∀ α, ZMod (q α) := fun o α => C o α - ((D o α).val : ZMod (q α)) with hC''
  have val_fld_6406 : MatrixLinearNs1134 fun o => ((A' o, C' o), D o) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hT e2
  obtain ⟨h_step_hyp_15530, -, h_step_hyp_50612⟩ := convex_measure_iff_lem_102.1 val_fld_6406
  have val_fld_5644 : MatrixLinearNs1134 fun o => (B o, (A o, D o)) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hT matrix_linear_eq_lem_9940
  have h_ne_zero_hyp_2002 : MatrixLinearNs1134 B := (convex_measure_iff_lem_102.1 val_fld_5644).1
  have h_step_hyp_29092 : MatrixLinearNs1134 C' := (convex_measure_iff_lem_102.1 h_step_hyp_15530).2.1
  have h_step_hyp_50558 : Indep D (mvpoly_poly_eq_lem_28 A C) := h_step_hyp_1834.symm
  have h_step_hyp_7416 : Indep D (mvpoly_poly_eq_lem_28 A' C') := h_step_hyp_50612.symm
  have polynomial_rings_eq_lem_3538 : IsConvexMeasureEqPred184 C (mvpoly_poly_eq_lem_28 A C) := fun ω ω' h => (Prod.mk.inj h).2
  have coreArithmeticDef_1330 : IsConvexMeasureEqPred184 A (mvpoly_poly_eq_lem_28 A C) := fun ω ω' h => (Prod.mk.inj h).1
  have h_step_hyp_25306 : IsConvexMeasureEqPred184 C' (mvpoly_poly_eq_lem_28 A' C') := fun ω ω' h => (Prod.mk.inj h).2
  have h_step_hyp_39374 : IsConvexMeasureEqPred184 A' (mvpoly_poly_eq_lem_28 A' C') := fun ω ω' h => (Prod.mk.inj h).1
  have h_step_hyp_8570 : Indep D C := h_step_hyp_50558.mono (fun _ _ h => h) polynomial_rings_eq_lem_3538
  have h_step_hyp_40082 : Indep D C' := h_step_hyp_7416.mono (fun _ _ h => h) h_step_hyp_25306
  have h_eq_hyp_9552 : (fun o => IsZmodZmodEqPred20 (C' o) (A' o)) = B := by
    funext o α
    simp [IsZmodZmodEqPred20, hC']
  have schemesCurvesDef_832 : IsConvexMeasureEqPred184 B (mvpoly_poly_eq_lem_28 A C) := fun ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show IsZmodZmodEqPred20 (C ω) (A ω) = IsZmodZmodEqPred20 (C ω') (A ω')
    rw [h1, h2]
  have h_step_hyp_32968 : IsConvexMeasureEqPred184 B (mvpoly_poly_eq_lem_28 A' C') := fun ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← congrFun h_eq_hyp_9552 ω, ← congrFun h_eq_hyp_9552 ω']
    show IsZmodZmodEqPred20 (C' ω) (A' ω) = IsZmodZmodEqPred20 (C' ω') (A' ω')
    rw [h1, h2]
  have h_sum_ne_hyp_2 : (card_abs_prod_le_lem fun o => C'' o ≠ C' o) ≤ ∑ α, (q'' α : ℝ) / q' α := by
    refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω coeff_ne_zero_of_val_lem => ?_) (sum_exists_of_zmod_lem h_not_hyp_8 h_step_hyp_35258)
    by_contra hcon
    push Not at hcon
    apply coeff_ne_zero_of_val_lem
    funext α
    have hlt := hcon α (Finset.mem_univ _)
    have hd : (((D ω α).val : ZMod (q' α))).val = (D ω α).val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have core_arithmetic_eq_lem_15176 : (A ω α + ((D ω α).val : ZMod (q' α))).val = (A ω α).val + (D ω α).val := by
      rw [ZMod.val_add_of_lt (by rw [hd]; exact hlt), hd]
    show C ω α - ((D ω α).val : ZMod (q α)) =
      (C ω α + ((A ω α).val : ZMod (q α))) - (((A ω α + ((D ω α).val : ZMod (q' α))).val : ℕ) : ZMod (q α))
    rw [core_arithmetic_eq_lem_15176, Nat.cast_add]
    ring
  have hs0 : 0 ≤ ∑ α, (q'' α : ℝ) / q' α := Finset.sum_nonneg fun α _ => by positivity
  have hcard : Real.log (Fintype.card (∀ α, ZMod (q α)) : ℝ) ≤ S := by
    have : (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
      simp [Fintype.card_pi, ZMod.card]
    rw [this]; exact hS
  have h_step_hyp_48508 : Loc C'' := ConvexMeasureNs72.convex_measure_eq_lem_6678 h_eq_hyp_7768.1 h_step_hyp_36800.1 fun c d α => c α - ((d α).val : ZMod (q α))
  have h_eq_hyp_322 := convex_measure_le_of_log_card_lem_2 (w := w) h_step_hyp_36800.1 h_step_hyp_48508 h_step_hyp_29092.1 hs0 h_sum_ne_hyp_2 hcard
  have h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 D C) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 D C'') := by
    refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      have := congrFun h2 α
      simp only [hC''] at this
      rw [h1] at this
      exact sub_left_inj.mp this
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      simp only [hC'', h1, h2]
  set P := (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ConvexMeasureNs1988.coreArithmeticDef_2316 ρ : ConvexMeasureNs1988 w (ZMod (q'' α)))).Y D with h_step_hyp_50862
  have h_step_hyp_420 : ConvexMeasureConeNs2 D P := (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ConvexMeasureNs1988.coreArithmeticDef_2316 ρ : ConvexMeasureNs1988 w (ZMod (q'' α)))).fix D h_step_hyp_36800
  have h_step_hyp_62150 : P.integrable_integral_eq_of_tendsto_lem = 0 := (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ConvexMeasureNs1988.coreArithmeticDef_2316 ρ : ConvexMeasureNs1988 w (ZMod (q'' α)))).mean D h_step_hyp_36800
  have h_eq_hyp_7744 : P = ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D := by
    have hpi := (convex_measure_iff_lem_316 (E := fun α o => D o α)).1 h_step_hyp_36800
    show (core_arithmetic_prop_lem_1546 Finset.univ fun α => ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => D o α)) = ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D
    rw [← PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_336, AnalyticZeroFree.artin_galois_eq_lem_10080 (A := w.A) hpi.2 (fun α => (hpi.1 α).1)]
  set R := IsZmodZmodPropPred32 ρ q' y with hR
  have h_le_hyp_3174 : (core_arithmetic_prop_of_inj_lem ρ q' y).Y A = absDef_484 A (R.Y (mvpoly_poly_eq_lem_28 A C)) := matrix_linear_eq_lem_12342 R A C hAC
  have h_eq_hyp_3832 : (core_arithmetic_prop_of_inj_lem ρ q' y).Y A' = absDef_484 A' (R.Y (mvpoly_poly_eq_lem_28 A' C')) := matrix_linear_eq_lem_12342 R A' C' h_step_hyp_15530
  have hu : R.Y (mvpoly_poly_eq_lem_28 A C) = y.Y B ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C := rfl
  have hu' : R.Y (mvpoly_poly_eq_lem_28 A' C') = y.Y B ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C' := by
    show y.Y (fun o => IsZmodZmodEqPred20 (C' o) (A' o)) ⊞₂ _ = _
    rw [h_eq_hyp_9552]
  have h_step_hyp_12098 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A C) (ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) :=
    convex_measure_prop_lem_134 polynomial_rings_eq_lem_3538 (ConvexMeasureNs1988.convex_measure_eq_lem_5764 (w := w) ρ C h_eq_hyp_7768)
  have h_step_hyp_20128 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A' C') (ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C') :=
    convex_measure_prop_lem_134 h_step_hyp_25306 (ConvexMeasureNs1988.convex_measure_eq_lem_5764 (w := w) ρ C' h_step_hyp_29092)
  have h_step_hyp_20210 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A C) (y.Y B) := convex_measure_prop_lem_134 schemesCurvesDef_832 (y.fix B h_ne_zero_hyp_2002)
  have h_step_hyp_61584 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A' C') (y.Y B) := convex_measure_prop_lem_134 h_step_hyp_32968 (y.fix B h_ne_zero_hyp_2002)
  have e_1 : absDef_484 (mvpoly_poly_eq_lem_28 D A) (P ⊞₂ R.Y (mvpoly_poly_eq_lem_28 A C)) = P ⊞₂ absDef_484 A (R.Y (mvpoly_poly_eq_lem_28 A C)) :=
    convex_measure_eq_lem_5218 (W := w.A.toConvexMeasureNs210) h_step_hyp_50558 coreArithmeticDef_1330 (convex_measure_eq_lem_3976 h_step_hyp_62150) h_step_hyp_420 (R.fix _ hAC)
  have e_2 : absDef_484 (mvpoly_poly_eq_lem_28 D A') (P ⊞₂ R.Y (mvpoly_poly_eq_lem_28 A' C')) = P ⊞₂ absDef_484 A' (R.Y (mvpoly_poly_eq_lem_28 A' C')) :=
    convex_measure_eq_lem_5218 (W := w.A.toConvexMeasureNs210) h_step_hyp_7416 h_step_hyp_39374 (convex_measure_eq_lem_3976 h_step_hyp_62150) h_step_hyp_420 (R.fix _ h_step_hyp_15530)
  have h_integral_hyp_50 : ∀ v : w.A.M.F, absDef_484 (mvpoly_poly_eq_lem_28 D A') v = absDef_484 (mvpoly_poly_eq_lem_28 D A) v := by
    refine convex_measure_eq_lem_4194 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 ?_
      show IsZmodZmodEqPred20 (A ω) (D ω) = IsZmodZmodEqPred20 (A ω') (D ω')
      rw [h1, h2]
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      have := congrFun h2 α
      simp only [hA', IsZmodZmodEqPred20, h1] at this
      exact add_right_cancel this
  have hN := (convex_measure_eq_lem_3186 (W := w.A.toConvexMeasureNs210) h_step_hyp_50558 (convex_measure_eq_lem_3976 h_step_hyp_62150) h_step_hyp_420 h_step_hyp_12098 h_step_hyp_20210).2
  have hN' := (convex_measure_eq_lem_3186 (W := w.A.toConvexMeasureNs210) h_step_hyp_7416 (convex_measure_eq_lem_3976 h_step_hyp_62150) h_step_hyp_420 h_step_hyp_20128 h_step_hyp_61584).2
  calc dist ((core_arithmetic_prop_of_inj_lem ρ q' y).Y A ⊞₂ P) ((core_arithmetic_prop_of_inj_lem ρ q' y).Y A' ⊞₂ P)
      = dist (P ⊞₂ (core_arithmetic_prop_of_inj_lem ρ q' y).Y A) (P ⊞₂ (core_arithmetic_prop_of_inj_lem ρ q' y).Y A') := by
        rw [convex_measure_eq_lem_5090 ((core_arithmetic_prop_of_inj_lem ρ q' y).Y A), convex_measure_eq_lem_5090 ((core_arithmetic_prop_of_inj_lem ρ q' y).Y A')]
    _ = dist (absDef_484 (mvpoly_poly_eq_lem_28 D A) (P ⊞₂ R.Y (mvpoly_poly_eq_lem_28 A C))) (absDef_484 (mvpoly_poly_eq_lem_28 D A) (P ⊞₂ R.Y (mvpoly_poly_eq_lem_28 A' C'))) := by
        rw [h_le_hyp_3174, h_eq_hyp_3832, ← e_1, ← e_2, h_integral_hyp_50]
    _ ≤ dist (P ⊞₂ R.Y (mvpoly_poly_eq_lem_28 A C)) (P ⊞₂ R.Y (mvpoly_poly_eq_lem_28 A' C')) := CoreArithmeticNs24.core_arithmetic_le_lem_4532 _ _ _
    _ = dist ((P ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) ⊞₂ y.Y B) ((P ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C') ⊞₂ y.Y B) := by
        rw [hu, hu', convex_measure_eq_lem_5090 (y.Y B), convex_measure_eq_lem_5090 (y.Y B), hN, hN']
    _ ≤ dist (P ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) (P ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C') + dist (y.Y B) (y.Y B) :=
        CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _
    _ = ρ * dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 D C'')) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 D C')) := by
        rw [dist_self, add_zero, h_eq_hyp_7744, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054,
          ← (convex_measure_eq_zero_lem_1022 (W := w.A.toConvexMeasureNs210) h_step_hyp_8570).1, ← (convex_measure_eq_zero_lem_1022 (W := w.A.toConvexMeasureNs210) h_step_hyp_40082).1,
          CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_step_hyp_45158]
    _ ≤ ρ * (2 * artinGaloisDef_72 (∑ α, (q'' α : ℝ) / q' α) S) := mul_le_mul_of_nonneg_left h_eq_hyp_322 ρ.2
    _ = 2 * ρ * artinGaloisDef_72 (∑ α, (q'' α : ℝ) / q' α) S := by ring

end ArtinDedekindLSeries.ConvexMeasureNs1626
