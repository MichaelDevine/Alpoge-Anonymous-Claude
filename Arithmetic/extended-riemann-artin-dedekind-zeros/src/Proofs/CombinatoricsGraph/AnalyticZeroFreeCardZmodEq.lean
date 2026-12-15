module

public import Proofs.CombinatoricsGraph.AnalyticZeroFreeArtinGaloisPred10
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
public import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart15

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3052

variable {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → WittSubspaceNs8 g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (S α).convex_measure_eq_lem_2594} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem card_zmod_eq_lem_20 {X : ∀ α, towerBound → ZMod (q α)} (hU : MatrixLinearNs1134 fun ω α => X α ω) : CombinatoricsGraphNs454 X := by
  refine ⟨fun α => (convex_measure_prop_of_zmod_lem_206 hU α).1, fun c => ?_⟩
  have h1 : card_abs_prod_le_lem (fun ω => ∀ α, X α ω = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hU.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, card_abs_prod_le_lem (fun ω => X α ω = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(convex_measure_prop_of_zmod_lem_206 hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

theorem artin_galois_prop_of_log_card_lem (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS)
    (h_step_hyp_30200 : ∀ α, (S α).Below (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_eq_hyp_9780 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (U : ∀ α, towerBound → ZMod (ST.val_fld_1148 α)) (hU : MatrixLinearNs1134 fun ω α => U α ω)
    (Y : ∀ α, towerBound → ZMod (ST.D α * ST.h ^ 2)) (hY : MatrixLinearNs1134 fun ω α => Y α ω)
    (Z : towerBound → ∀ α, ZMod (q α)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    norm_integral_eq_of_measurable_lem ((w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) U ⊞₂ w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) Y) ⊞₂
            coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α ω => Z ω α) (fun α => (s α).toNNReal)) ≤
      10 * s₀ * √(Fintype.card σ * z) := by
  obtain ⟨h1, h2⟩ := artin_galois_prop_of_log_card_lem_30 ST h_step_hyp_30200 hf hP hσ hs hs₀ h_eq_hyp_9780 hq hz U hU Y hY
  set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with h_step_hyp_54254
  have hs' : ∀ α, (s' α : ℝ) ≤ s₀ := fun α => by
    exact_mod_cast Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hZ' : MatrixLinearNs1134 fun ω α => (fun α ω => Z ω α) α ω := IsConvexMeasureExistsPred82
  have hI : CombinatoricsGraphNs454 (fun α ω => Z ω α) := card_zmod_eq_lem_20 hZ'
  have hL : ∀ α, Loc (fun ω => Z ω α) := fun α => (convex_measure_prop_of_zmod_lem_206 hZ' α).1
  have matrix_linear_eq_zero_lem_508 : norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α ω => Z ω α) s') ^ 2 ≤ (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
    rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_2882 w.A.toConvexMeasureNs210 ⟨(2 : ℚ), by norm_num, by norm_num⟩ hI hL s' s']
    calc ∑ α, (s' α : ℝ) * s' α * H (fun ω => Z ω α) ≤ ∑ _α : σ, (s₀ : ℝ) * s₀ * z := by
          refine Finset.sum_le_sum fun α _ => ?_
          have hH : H (fun ω => Z ω α) = Real.log (q α) := by
            rw [(convex_measure_prop_of_zmod_lem_206 hZ' α).H, ZMod.card]
          have h_ne_zero_hyp_280 : 0 ≤ H (fun ω => Z ω α) := by
            rw [hH]; exact Real.log_natCast_nonneg _
          have hss : (s' α : ℝ) * s' α ≤ s₀ * s₀ :=
            mul_le_mul (hs' α) (hs' α) (s' α).2 s₀.2
          exact mul_le_mul hss (hH ▸ hq α) h_ne_zero_hyp_280 (mul_nonneg s₀.2 s₀.2)
      _ = (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hm : norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α ω => Z ω α) s') ≤ s₀ * √(Fintype.card σ * z) := by
    calc norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α ω => Z ω α) s')
        = √(norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α ω => Z ω α) s') ^ 2) := (Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)).symm
      _ ≤ √((s₀ : ℝ) ^ 2 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt matrix_linear_eq_zero_lem_508
      _ = s₀ * √(Fintype.card σ * z) := by
          rw [Real.sqrt_mul (sq_nonneg _)]
          congr 1
          exact Real.sqrt_sq s₀.2
  have h_step_hyp_56404 : √(2 * Fintype.card σ * z) ≤ 2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have hR : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg s₀.2 (Real.sqrt_nonneg _)
  have h_lt_hyp_1694 : (s₀ : ℝ) * √(2 * Fintype.card σ * z) ≤ 2 * (s₀ * √(Fintype.card σ * z)) := by
    calc (s₀ : ℝ) * √(2 * Fintype.card σ * z) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
          mul_le_mul_of_nonneg_left h_step_hyp_56404 s₀.2
      _ = 2 * (s₀ * √(Fintype.card σ * z)) := by ring
  calc _ ≤ norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 s' U ⊞₂ w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 s' Y) + norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α ω => Z ω α) s') :=
        PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64.convex_measure_le_lem_1508 _ _
    _ ≤ (norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 s' U) + norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 s' Y)) + norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α ω => Z ω α) s') := by
        gcongr; exact PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64.convex_measure_le_lem_1508 _ _
    _ ≤ 10 * s₀ * √(Fintype.card σ * z) := by linarith

end AnalyticZeroFree
