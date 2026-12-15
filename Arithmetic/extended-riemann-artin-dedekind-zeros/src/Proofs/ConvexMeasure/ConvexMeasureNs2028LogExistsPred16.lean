module
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart4
public import Proofs.ConvexMeasure.CoreArithmeticNs2428SumLe320

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1532.ConvexMeasureNs2028
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

def IsLogExistsPred16 : Prop :=
  ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → AbelianHeightsNs136} {q : ℕ} [NeZero q]
    {D₁ R₁ o ε D R : ℝ}, AbelianHeightsNs16 w sc h η P (fun _ => q) D₁ R₁ o ε → ConvexMeasureNs1482.IsTendstoEqPred20 sc → Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (w.ConvexMeasureNs1206 sc Q ((P α).convex_measure_eq_lem_2594 h η))) →
    D₁ ≤ D → R₁ ≤ R →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc q ((P α).convex_measure_eq_lem_2594 h η)) (X : ∀ α, towerBound → ZMod q), MatrixLinearNs1134 (fun ω α => X α ω) →
      w.ConvexMeasureNs14 (w.IsZmodEqPred2 J X) R D (o + ε * Real.sqrt (Fintype.card σ) + 2 * (Fintype.card σ : ℝ) / sc.T)

theorem convex_measure_le_lem_2164 : IsLogExistsPred16 := by
  intro w sc h η σ _ _ P q _ D₁ R₁ o ε D R st hT h_step_hyp_43328 hQ hD hR J X hX
  choose ζ hζ _ using fun α => ConvexMeasureNs1482.convex_measure_eq_of_log_lem_16 hT h_step_hyp_43328 (J α)
  have hcell : ∀ α, dist ((st.ζ α).Y (X α)) ((J α).Y (X α)) ≤ 2 / sc.T := by
    intro α
    obtain ⟨Q, _, h_step_hyp_9322, h_le_hyp_5894, ⟨h_le_hyp_11868⟩⟩ := hQ α
    have hn := ConvexMeasureNs1482.convex_measure_prop_of_log_lem_74 h_step_hyp_9322 h_le_hyp_5894 h_le_hyp_11868 (st.ζ α) (ζ α) (X α) ((convex_measure_iff_lem_316.mp hX).1 α)
    have hY : (ζ α).Y (X α) = (J α).Y (X α) := congrArg (fun F : ConvexMeasureNs1988 w (ZMod q) => F.Y (X α)) (hζ α)
    rw [← hY]
    exact hn
  have hpi : dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (st.ζ α).toConvexMeasureNs1988).Y fun o α => X α o) (w.IsZmodEqPred2 J X) ≤
      (Fintype.card σ : ℝ) * (2 / sc.T) := by
    show dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => (st.ζ α).Y (X α)) (core_arithmetic_prop_lem_1546 Finset.univ fun α => (J α).Y (X α)) ≤ _
    refine (ArtinDedekindLSeries.CoreArithmeticNs2428.sum_le_lem_320 Finset.univ _ _).trans ?_
    calc ∑ α, dist ((st.ζ α).Y (X α)) ((J α).Y (X α)) ≤ ∑ _α : σ, 2 / sc.T :=
          Finset.sum_le_sum fun α _ => hcell α
      _ = (Fintype.card σ : ℝ) * (2 / sc.T) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd : dist (st.y.Y fun o α => X α o) (w.IsZmodEqPred2 J X) ≤
      ε * Real.sqrt (Fintype.card σ) + (Fintype.card σ : ℝ) * (2 / sc.T) :=
    (dist_triangle _ _ _).trans (add_le_add (st.sum_ne_zero_of_abs_lem _ hX) hpi)
  refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ (CombinatoricsGraphNs232.ConvexMeasureNs14.convex_measure_prop_lem_1040 _ (st.rat _ hX) hd) hR hD (le_of_eq ?_)
  ring

end ArtinDedekindLSeries.ConvexMeasureNs1532.ConvexMeasureNs2028
