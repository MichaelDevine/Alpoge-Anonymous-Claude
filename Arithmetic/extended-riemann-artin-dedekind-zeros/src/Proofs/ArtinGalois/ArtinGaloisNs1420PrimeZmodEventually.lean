module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.ArtinGaloisNs378CardZmodEq
public import Proofs.ArtinGalois.ArtinGaloisNs378ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs378ArtinGaloisEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs378CardNePrime

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs1420
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prime_zmod_eventually_lem (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {n q q' : ℕ} [NeZero q] [NeZero q']
    [NeZero ((P : ℕ) ^ n)] {κ : Type} [Fintype κ] [DecidableEq κ]
    [DecidableEq (L ≃ₐ[ℚ] L)] (log_height_le_lem_26 : (P : ℕ) ^ n ∣ q ∨ Fintype.card κ ≤ 1) (h_eq_hyp_1520 : (P : ℕ) ^ n ≤ q')
    (X : towerBound → convexMeasureDef_696 w.D q') (h_eq_hyp_9606 : κ → towerBound → convexMeasureDef_696 w.D q) (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X fun o k => h_eq_hyp_9606 k o)) :
    ∃ E' : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
      w.IsPrimeZmodPropPred2 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q') E' (fun _ => w.artinGaloisDef_1058 1 X) ∧
      Indep (fun o i => E' i o) (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o) ∧
      MatrixLinearNs1134 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o +
        w.matrix_linear_exists_lem_470 P n (i.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (w.zmodDef_188 1 (h_eq_hyp_9606 i.1) (fun o' => -w.artinGaloisDef_1058 1 X o') o))) ∧
      w.IsPrimeZmodPropPred2 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q)
        (fun i o => E' ((), i.2) o + w.matrix_linear_exists_lem_470 P n (i.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (w.zmodDef_188 1 (h_eq_hyp_9606 i.1) (fun o' => -w.artinGaloisDef_1058 1 X o') o)))
        (fun k => w.artinGaloisDef_1058 1 (h_eq_hyp_9606 k)) := by
  classical
  have hD := ArtinGaloisNs378.artin_galois_eq_lem_9460 w X h_eq_hyp_9606 hU
  obtain ⟨hX, h_not_hyp_8, h_step_hyp_31534⟩ := convex_measure_iff_lem_102.1 hD
  obtain ⟨E', h_exp_le_hyp_114, hind⟩ := ArtinGaloisNs378.card_zmod_eq_of_prime_lem w hP n h_eq_hyp_1520 hX h_step_hyp_31534
  have h_step_hyp_398 := h_exp_le_hyp_114
  unfold AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.IsPrimeZmodPropPred2 at h_step_hyp_398
  have h_step_hyp_6654 := ArtinGaloisNs378.artin_galois_eq_of_prime_card_lem w hP log_height_le_lem_26
    (fun k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o')) h_not_hyp_8 E' (by convert h_step_hyp_398.1) hind
  refine ⟨E', h_exp_le_hyp_114, hind, by convert h_step_hyp_6654, ?_⟩
  unfold AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.IsPrimeZmodPropPred2
  refine ⟨by convert h_step_hyp_6654, fun k τ' => ?_⟩
  dsimp only
  have h1 := h_step_hyp_398.2 () τ'
  have h2 := ArtinGaloisNs378.card_ne_of_prime_lem w hP n X h_eq_hyp_9606 hU k τ'
  refine le_trans (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun o => E' ((), τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 X o))
    (C := fun o => w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (h_eq_hyp_9606 k) o) ≠
      w.matrix_linear_exists_lem_470 P n (τ' • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o)) +
        w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 X o)) ?_) (add_le_add h1 h2)
  intro o hB hC hA
  apply hA
  push_neg at hB hC
  rw [hC, hB, add_comm]

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs1420
