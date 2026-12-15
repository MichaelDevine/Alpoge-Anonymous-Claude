module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
public import Proofs.ConvexMeasure.ConvexMeasureNs1308SumsConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
public import Proofs.CoreArithmetic.MatrixLinearNs370AbsSumMem

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphNs128

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem card_eq_lem_632 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ]
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α))
    (g : Γ → Box Q) (hg : CoreArithmeticNs118 g) {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hR : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ R) :
    WittSubspaceNs982 (tensorLiouvilleDef_10 g hg (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) (R / t) (Fintype.card σ * sc.e) := by
  intro X hX
  have h_eq_hyp_3916 : MatrixLinearNs1134 fun o => g (X o) := convex_measure_eq_lem_5558 hg X hX
  have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 fun o => g (X o) α := AnalyticZeroFree.convex_measure_prop_of_zmod_lem_206 (X := fun α o => g (X o) α) h_eq_hyp_3916
  choose u hu hd using fun α => (J α).toArtinGaloisNs814.approx _ (h_step_hyp_7040 α)
  refine ⟨core_arithmetic_prop_lem_1546 Finset.univ u, ?_, ?_⟩
  · have prod_prop_lem : ConvexMeasureExactNs (core_arithmetic_prop_lem_1546 Finset.univ u) (∑ _α : σ, sc.G) :=
      sum_mem_lem_336 (r := fun x a => ConvexMeasureExactNs x a) ConvexMeasureNs1308.convex_measure_le_lem_2760
        (fun x a y b hx hy => hx.box hy) (fun α _ => (hu α).range)
    refine prod_prop_lem.mono ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_div_iff₀ (by exact_mod_cast ht)]
    have hσ : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  · calc dist (core_arithmetic_prop_lem_1546 Finset.univ u) ((tensorLiouvilleDef_10 g hg (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X)
        ≤ ∑ α : σ, dist (u α) ((J α).Y fun o => g (X o) α) := sum_le_lem_206 _ _ _
      _ ≤ ∑ _α : σ, sc.e := Finset.sum_le_sum fun α _ => hd α
      _ = Fintype.card σ * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphNs128
