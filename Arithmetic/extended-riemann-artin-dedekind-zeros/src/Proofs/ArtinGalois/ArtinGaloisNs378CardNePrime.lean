module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.ArtinGaloisNs378ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2788ArtinGaloisNe
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs378
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_ne_of_prime_lem (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (n : ℕ) {q q' : ℕ} [NeZero q]
    [NeZero q'] {κ : Type} [Fintype κ] [DecidableEq κ] (Y : towerBound → convexMeasureDef_696 w.D q') (X : κ → towerBound → convexMeasureDef_696 w.D q)
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y fun o k => X k o)) (k : κ) (τ : L ≃ₐ[ℚ] L) :
    card_abs_prod_le_lem (fun o => w.matrix_linear_exists_lem_470 P n (τ • w.artinGaloisDef_1058 1 (X k) o) ≠
      w.matrix_linear_exists_lem_470 P n (τ • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (w.zmodDef_188 1 (X k) (fun o' => -w.artinGaloisDef_1058 1 Y o') o)) + w.matrix_linear_exists_lem_470 P n (τ • w.artinGaloisDef_1058 1 Y o)) ≤
      (Fintype.card w.D : ℝ) * q' / q := by
  classical
  set A : towerBound → convexMeasureDef_696 w.D q := w.zmodDef_188 1 (X k) (fun o' => -w.artinGaloisDef_1058 1 Y o') with hA
  obtain ⟨hY, h_step_hyp_352, h_step_hyp_26658⟩ := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_102.1 (artin_galois_eq_lem_9460 w Y X hU)
  have h_step_hyp_5882 : MatrixLinearNs1134 A :=
    ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := fun k o => w.zmodDef_188 1 (X k) (fun o' => -w.artinGaloisDef_1058 1 Y o') o)).1 h_step_hyp_352).1 k
  have h_step_hyp_36920 : Indep A Y :=
    (h_step_hyp_26658.mono (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Y) (fun o o' h => congrFun h k)).symm
  have h_le_hyp_12510 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A Y) := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_102.2 ⟨h_step_hyp_5882, hY, h_step_hyp_36920⟩
  have hw := AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2788.card_ne_lem_22 w h_le_hyp_12510 1
  have h_step_hyp_16948 : w.zmodDef_188 1 A (fun o => ((1 : ℤ) : 𝓞 L) * w.artinGaloisDef_1058 1 Y o) = X k := by
    funext o j
    show (X k o + zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) q (-core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Y o))) j +
      zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) q (((1 : ℤ) : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Y o)) j = X k o j
    simp only [zmodDef_370, Int.cast_one, one_mul, Pi.add_apply, map_neg, Finsupp.coe_neg, Pi.neg_apply,
      Int.cast_neg]
    ring
  calc card_abs_prod_le_lem _ ≤ card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (w.zmodDef_188 1 A (fun o => ((1 : ℤ) : 𝓞 L) * w.artinGaloisDef_1058 1 Y o)) o ≠
        w.artinGaloisDef_1058 1 A o + ((1 : ℤ) : 𝓞 L) * w.artinGaloisDef_1058 1 Y o) := by
        refine PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 fun o coeff_ne_zero_of_val_lem heq => coeff_ne_zero_of_val_lem ?_
        rw [h_step_hyp_16948] at heq
        simp only [Int.cast_one, one_mul] at heq
        rw [heq, smul_add, map_add]
    _ ≤ _ := by simpa using hw

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs378
