import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308

noncomputable section

open NumberField Module

namespace Arithmetic2.WittSubspaceNs904.WittSubspaceNs894

variable {F : Type} [Field F] [NumberField F]

theorem ideal_norm_ideal_ne_of_fin_place_lem (w : FinitePlace F) : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

theorem ideal_norm_ideal_le_of_fin_place_lem_18 (w : FinitePlace F) {x : F} (hx : w x < 1) :
    w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  have core_arithmetic_eq_lem_15176 : w.maximalIdeal.valuation F x ≠ 0 := by simpa using h0
  have key : w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (WithZero.unzero core_arithmetic_eq_lem_15176).toAdd := by
    rw [← FinitePlace.norm_embedding_eq, NumberField.FinitePlace.norm_embedding',
      WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176]
    simp
  have h1 := ideal_norm_ideal_ne_of_fin_place_lem w
  rw [key] at hx ⊢
  have hn : (WithZero.unzero core_arithmetic_eq_lem_15176).toAdd < 0 := (zpow_lt_one_iff_right₀ h1).1 hx
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ h1.le (by omega)

theorem finrank_coeff_nat_deg_eq_zero_lem_2 (w : FinitePlace F) (N : ℕ) : w (N : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, show (N : F) = algebraMap (𝓞 F) F (N : 𝓞 F) by simp]
  exact NumberField.FinitePlace.norm_le_one F _ _

omit [NumberField F] in
theorem mvpoly_poly_inf_place_exists_lem (v : InfinitePlace F) (N : ℕ) : v (N : F) = N := by
  exact v.map_natCast N

theorem fin_place_abs_ne_zero_lem (l : ℕ) (hl : 0 < l) : {w : FinitePlace F | w (l : F) < 1}.Finite := by
  have h0 : (l : F) ≠ 0 := by exact_mod_cast hl.ne'
  exact (FinitePlace.hasFiniteMulSupport h0).subset fun w hw => ne_of_lt hw

theorem fin_place_finrank_eq_of_sum_lem_4 (N : ℕ) (hN : 0 < N) :
    ∑ᶠ w : FinitePlace F, -Real.log (w (N : F)) = finrank ℚ F * Real.log N := by
  have h0 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hpos : ∀ w : FinitePlace F, 0 < w (N : F) := fun w => FinitePlace.pos_iff.2 h0
  have hnorm : Algebra.norm ℚ (N : F) = (N : ℚ) ^ finrank ℚ F := by
    rw [show (N : F) = algebraMap ℚ F N by simp, Algebra.norm_algebraMap]
  rw [finsum_neg_distrib, ← Real.log_finprod hpos, FinitePlace.prod_eq_inv_abs_norm h0, hnorm]
  push_cast
  rw [Real.log_inv, neg_neg, abs_pow, Real.log_pow, Nat.abs_cast]

theorem fin_place_ideal_norm_ideal_le_lem_2 (l : ℕ) (hl : 0 < l) :
    ∑ᶠ (w : FinitePlace F) (_ : w (l : F) < 1), Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      finrank ℚ F * Real.log l := by
  classical
  have h0 : (l : F) ≠ 0 := by exact_mod_cast hl.ne'
  rw [← fin_place_finrank_eq_of_sum_lem_4 l hl]
  simp_rw [finsum_eq_if]
  apply finsum_le_finsum
  · refine (fin_place_abs_ne_zero_lem l hl).subset fun w hw => ?_
    by_contra h
    exact hw (ite_eq_right_iff.2 fun h' => absurd h' h)
  · refine (fin_place_abs_ne_zero_lem l hl).subset fun w hw => ?_
    refine lt_of_le_of_ne (finrank_coeff_nat_deg_eq_zero_lem_2 w l) fun h => hw ?_
    simp [h]
  · intro w
    dsimp only
    split_ifs with h
    · have hle := ideal_norm_ideal_le_of_fin_place_lem_18 w h
      have hp : 0 < w (l : F) := FinitePlace.pos_iff.2 h0
      have := Real.log_le_log hp hle
      rw [Real.log_inv] at this
      linarith
    · exact neg_nonneg.2 (Real.log_nonpos (apply_nonneg w _) (finrank_coeff_nat_deg_eq_zero_lem_2 w l))

end Arithmetic2.WittSubspaceNs904.WittSubspaceNs894
