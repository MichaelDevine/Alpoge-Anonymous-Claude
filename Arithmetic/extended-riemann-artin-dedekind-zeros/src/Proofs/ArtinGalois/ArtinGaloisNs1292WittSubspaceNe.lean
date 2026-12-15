module

public import Proofs.CoreArithmetic.CoreArithmeticNs3248CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinGaloisNs36ZmodIff8

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1292
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.Local2.CoreArithmeticNs3248

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem witt_subspace_ne_zero_of_prime_spectrum_ideal_lem (S : CoreArithmeticNs3722) {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (hq : q ≤ S.Ω)
    (X : towerBound → convexMeasureDef_696 D q) (hX : MatrixLinearNs1134 X) :
    ∃ Lt : CoreArithmeticNs2822 S D, card_abs_prod_le_lem (fun o => ∃ j, (Lt.IsAbsLePred26 o j).val ≠ (X o j).val) ≤
      Fintype.card D * ((S.Ω : ℝ) - q) / S.Ω := by
  obtain ⟨Θ, _, W, f, h_le_hyp_4652, hf, hpr⟩ := ArtinDedekindLSeries.ArtinGaloisNs36.CardStruct108 hq X hX
  obtain ⟨PolynomialRingsNs1928, h_step_hyp_57612, h_lt_hyp_2190⟩ := sum_eq_zero_of_submodule_card_lem
    (convexMeasureDef_696 D S.cardSumZmodDef × ((j : Fin S.r) → convexMeasureDef_696 D (S.N (j + 1))) × (Fin S.r → convexMeasureDef_696 D S.IsDetNormEqPred)) (Loc.mvpoly_poly_eq_lem_28 h_le_hyp_4652.1 h_le_hyp_4652.2.1)
  have hI : Indep (fun o => f (X o) (W o)) PolynomialRingsNs1928 :=
    h_lt_hyp_2190.symm.mono (fun ω ω' h => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
      rw [h.1, h.2]) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 PolynomialRingsNs1928)
  exact ⟨⟨fun o => f (X o) (W o), fun o => (PolynomialRingsNs1928 o).1, fun o => (PolynomialRingsNs1928 o).2.1, fun o => (PolynomialRingsNs1928 o).2.2,
    convex_measure_iff_lem_102.mpr ⟨hf, h_step_hyp_57612, hI⟩⟩, hpr⟩

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1292

end
