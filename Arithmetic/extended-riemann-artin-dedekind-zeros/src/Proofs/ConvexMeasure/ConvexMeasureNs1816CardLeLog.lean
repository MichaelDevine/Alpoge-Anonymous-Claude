module
public import Proofs.ConvexMeasure.ConvexMeasureNs1448PolynomialRingsNs50
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1448.ConvexMeasureNs1816

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries

theorem card_le_of_log_prime_lem {σ : Type} [Fintype σ] [DecidableEq σ] (N : ℕ) (ch : Finset σ) (q CoreArithmeticNs3504 : σ → ℕ)
    [∀ α, NeZero (q α)] [∀ α, NeZero (CoreArithmeticNs3504 α)] {z : ℝ} (hz : 0 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z)
    {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ) (h_le_hyp_12796 : ∀ α ∈ ch, CoreArithmeticNs3504 α = primeProdPrimeDef_2 Q A α)
    (hL : ∑ j, Real.log (Q j) ≤ 2 * z) (C : towerBound → PolynomialRingsNs50 N ch q CoreArithmeticNs3504) (hC : MatrixLinearNs1134 C) :
    PlacedTensorLiouville.MatrixLinearNs370.H C ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by
  have h_abs_hyp_36 : ∀ k : {k : σ × Fin N // k.1 ∈ ch},
      Real.log (((q k.1.1 : ℕ) : ℝ) * ((CoreArithmeticNs3504 k.1.1 : ℕ) : ℝ)) ≤ 3 * z := by
    intro k
    have polynomial_rings_eq_lem_1442 : ((q k.1.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
    have val_fld_4070 : ((CoreArithmeticNs3504 k.1.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
    rw [Real.log_mul polynomial_rings_eq_lem_1442 val_fld_4070]
    have h_log_le_hyp_632 : Real.log ((CoreArithmeticNs3504 k.1.1 : ℕ) : ℝ) ≤ 2 * z := by
      rw [h_le_hyp_12796 _ k.2, primeProdPrimeDef_2, Nat.cast_prod, Real.log_prod]
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) hL
        intro j _ _
        exact Real.log_nonneg (by exact_mod_cast (Q j).2.one_lt.le)
      · intro j _
        exact_mod_cast (Q j).2.ne_zero
    linarith [hq k.1.1]
  rw [PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.H hC, Fintype.card_pi]
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_prod, Nat.cast_mul]
  rw [Real.log_prod (fun k _ => mul_ne_zero (by exact_mod_cast NeZero.ne _) (by exact_mod_cast NeZero.ne _))]
  have hcard : (Fintype.card {k : σ × Fin N // k.1 ∈ ch} : ℝ) ≤ (Fintype.card σ : ℝ) * N := by
    exact_mod_cast (Fintype.card_subtype_le _).trans (le_of_eq (by rw [Fintype.card_prod, Fintype.card_fin]))
  calc ∑ k : {k : σ × Fin N // k.1 ∈ ch}, Real.log (((q k.1.1 : ℕ) : ℝ) * ((CoreArithmeticNs3504 k.1.1 : ℕ) : ℝ))
        ≤ ∑ _k : {k : σ × Fin N // k.1 ∈ ch}, 3 * z := Finset.sum_le_sum fun k _ => h_abs_hyp_36 k
    _ = (Fintype.card {k : σ × Fin N // k.1 ∈ ch} : ℝ) * (3 * z) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card σ : ℝ) * N * (3 * z) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = 3 * z * ((Fintype.card σ : ℝ) * N) := by ring

end ArtinDedekindLSeries.ConvexMeasureNs1448.ConvexMeasureNs1816
