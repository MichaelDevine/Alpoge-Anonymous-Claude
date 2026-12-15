module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisPred10
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart25
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart37

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {convexMeasureDef_462 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → WittSubspaceNs8 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.ConvexMeasureNs1206 sc convexMeasureDef_462 (q α) (S α).convex_measure_eq_lem_2594}
  {p : CoreArithmeticNs226 L} {s : σ → ℝ} {cS : ℕ}

theorem artin_galois_prop_of_log_card_lem (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS)
    (h_step_hyp_30200 : ∀ α, (S α).Below (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_eq_hyp_9780 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (U : ∀ α, towerBound → convexMeasureDef_696 w.D (ST.val_fld_1148 α)) (hU : MatrixLinearNs1134 fun ω α => U α ω)
    (Y : ∀ α, towerBound → convexMeasureDef_696 w.D (ST.D α * ST.h ^ 2)) (hY : MatrixLinearNs1134 fun ω α => Y α ω)
    (Z : towerBound → ∀ α, convexMeasureDef_696 w.D (q α)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    norm_integral_eq_of_measurable_lem ((w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) U ⊞₂ w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) Y) ⊞₂
            coreArithmeticDef_1216 w.W (fun α ω => Z ω α) (fun α => (s α).toNNReal)) ≤
      10 * s₀ * √(Fintype.card σ * z) := by
  obtain ⟨h1, h2⟩ := artin_galois_prop_of_log_card_lem_30 ST h_step_hyp_30200 hf hP hσ hs hs₀ h_eq_hyp_9780 hq hz U hU Y hY
  set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with h_step_hyp_54254
  have hs' : ∀ α, (s' α : ℝ) ≤ s₀ := fun α => by
    exact_mod_cast Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hZ' : MatrixLinearNs1134 fun ω α => (fun α ω => Z ω α) α ω := IsConvexMeasureExistsPred82
  obtain ⟨h_step_hyp_4644, hI⟩ := convex_measure_iff_lem_316.mp hZ'
  have hL : ∀ α, Loc (fun ω => Z ω α) := fun α => (h_step_hyp_4644 α).1
  have hK : ∃ a : L, a ≠ 0 ∧ a ≠ 1 := ⟨2, two_ne_zero, by
    intro h
    have h2 : ((2 : ℕ) : L) = ((1 : ℕ) : L) := by exact_mod_cast h
    exact absurd (Nat.cast_injective h2) (by norm_num)⟩
  have matrix_linear_eq_zero_lem_508 : norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 w.W (fun α ω => Z ω α) s') ^ 2 ≤ (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
    rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_2882 w.W hK hI hL s' s']
    calc ∑ α, (s' α : ℝ) * s' α * H (fun ω => Z ω α) ≤ ∑ _α : σ, (s₀ : ℝ) * s₀ * z := by
          refine Finset.sum_le_sum fun α _ => ?_
          have hH : H (fun ω => Z ω α) = (Fintype.card w.D : ℝ) * Real.log (q α) := by
            rw [(h_step_hyp_4644 α).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
          have h_ne_zero_hyp_280 : 0 ≤ H (fun ω => Z ω α) := by
            rw [hH]; exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
          have hss : (s' α : ℝ) * s' α ≤ s₀ * s₀ :=
            mul_le_mul (hs' α) (hs' α) (s' α).2 s₀.2
          exact mul_le_mul hss (hH ▸ hq α) h_ne_zero_hyp_280 (mul_nonneg s₀.2 s₀.2)
      _ = (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hm : norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 w.W (fun α ω => Z ω α) s') ≤ s₀ * √(Fintype.card σ * z) := by
    calc norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 w.W (fun α ω => Z ω α) s')
        = √(norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 w.W (fun α ω => Z ω α) s') ^ 2) := (Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)).symm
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
  calc _ ≤ norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 s' U ⊞₂ w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 s' Y) + norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 w.W (fun α ω => Z ω α) s') :=
        PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64.convex_measure_le_lem_1508 _ _
    _ ≤ (norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 s' U) + norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 s' Y)) + norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 w.W (fun α ω => Z ω α) s') := by
        gcongr; exact PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64.convex_measure_le_lem_1508 _ _
    _ ≤ 10 * s₀ * √(Fintype.card σ * z) := by linarith

end AnalyticZeroFree.Field.Quantitative
