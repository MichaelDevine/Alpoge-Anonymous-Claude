module
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ConvexMeasureNs1226ZmodZmod98
public import Proofs.ConvexMeasure.ConvexMeasureNs1226ConvexMeasureLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem log_card_le_lem_292 : ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {matrixLinearDef_1292 : CoreArithmeticNs2422} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {p g g' top : σ → ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}, lam ≤ 1 → ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, AnalyticZeroFree.ConvexMeasureNs1910 sc.n (p α) ∧ AnalyticZeroFree.ConvexMeasureNs1910 sc.n (g α) ∧ AnalyticZeroFree.ConvexMeasureNs1910 sc.n (g' α) ∧ AnalyticZeroFree.ConvexMeasureNs1910 sc.n (top α)) →
    (∀ α, matrixLinearDef_1292.CoreArithmeticNs2604 (p α) ∧ matrixLinearDef_1292.CoreArithmeticNs2604 (g α) ∧ matrixLinearDef_1292.CoreArithmeticNs2604 (g' α) ∧ matrixLinearDef_1292.CoreArithmeticNs2604 (top α)) →
    (∀ α j μ, g α j μ = 0 ∨ g α j μ = 1) → (∀ α j μ, g' α j μ = 0 ∨ g' α j μ = 1) →
    (∀ α j μ, top α j μ = 0 ∨ top α j μ = 1) →
    (∀ α j μ, g α j μ ≤ g' α j μ) → (∀ α j μ, p α j μ ≤ lam) → (∀ α j μ, g' α j μ ≠ 0 → p α j μ = lam) →
    (∀ α j μ, p α j μ + (1 - lam) * g' α j μ ≤ top α j μ) →
    (∀ α (a : ℕ → ℝ → ℝ≥0), AnalyticZeroFree.ConvexMeasureNs1910 sc.n a → matrixLinearDef_1292.CoreArithmeticNs2604 a → (∀ j μ, a j μ ≤ top α j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.ConvexMeasureNs1206 sc Q a)) ∧
      (∃ ζ : ZmodLogZmodStruct w sc (q α) a, ConvexMeasureNs1482.AbsZmodStruct2 ζ) ∧ (∃ ζ : ZmodLogZmodStruct w sc (q' α) a, ConvexMeasureNs1482.AbsZmodStruct2 ζ)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, Real.log (q α) ≤ sc.T ^ (1 / 2000 : ℝ)) →
    ∀ (ζ₁ : ∀ α, ZmodLogZmodStruct w sc (q α) (p α + (1 - lam) • g' α)) (ζ₂ : ∀ α, ZmodLogZmodStruct w sc (q' α) (g α))
      (ζ : ∀ α, ZmodLogZmodStruct w sc (q α) (p α + (1 - lam) • g α)),
    (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ₁ α)) → (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ₂ α)) → (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
    PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.push (IsZmodZmodPropPred48 lam (1 - lam) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ₁ α).toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ₂ α).toConvexMeasureNs1988)))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (ConvexMeasureNs1482.tendstoDef sc 5 * √(Fintype.card σ)) := by
  intro w sc matrixLinearDef_1292 σ _ _ q q' _ _ p g g' top lam val_fld_4140 hT h_card_lt_hyp _ hst h_eq_hyp_7156 hg hg' h_step_hyp_40792 hgg' hp h_dvd_hyp_164 htop hsup
    h_step_hyp_62604 h_step_hyp_43328 ζ₁ ζ₂ ζ hζ₁ hζ₂ hζ
  have h_sum_hyp_8 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have h_eq_hyp_1326 := ConvexMeasureNs1226.sum_prop_of_zmod_lem (w := w) lam (1 - lam) (F := fun α => (ζ₁ α).toConvexMeasureNs1988)
    (G := fun α => (ζ₂ α).toConvexMeasureNs1988) (H := fun α => (ζ α).toConvexMeasureNs1988) (e := fun _ => ConvexMeasureNs1482.tendstoDef sc 5) (fun _ => h_sum_hyp_8)
    (fun α _ _ h_eq_hyp_4346 => ConvexMeasureNs1226.convex_measure_prop_of_log_lem_24 val_fld_4140 hT h_card_lt_hyp (hst α) (h_eq_hyp_7156 α) (hg α) (hg' α) (h_step_hyp_40792 α)
      (hgg' α) (hp α) (h_dvd_hyp_164 α) (htop α) (hsup α) (h_step_hyp_62604 α) (h_step_hyp_43328 α) (hζ₁ α) (hζ₂ α) (hζ α) h_eq_hyp_4346)
  intro X hX
  refine (h_eq_hyp_1326 X hX).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq h_sum_hyp_8]
  ring

end ArtinDedekindLSeries.MatrixLinearNs28
