module
public import Proofs.NumberField.NumberFieldDerivationMvpoly52
import Proofs.NumberField.NumberFieldPolyLogEq

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs6255

private lemma log_le_lem_121 {a : ℤ} {H : ℝ} (hH : 1 ≤ H) (ha : |(a : ℝ)| ≤ H) :
    logHeight₁ (a : ℚ) ≤ Real.log H := by
  rw [Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact max_le ha hH

theorem log_sum_le_of_poly_lem {n H : ℕ} {φ : ℤ[X]} {m x y : ℤ} (hn : 1 ≤ n) (hH : 1 ≤ H)
    (hφ : ∀ i, |φ.coeff i| ≤ H) (hm : m ≠ 0) (hy : y ≠ 0) :
    ∑ j, logHeight₁ (polyCoeffDef_15 n φ m j) + ∑ l, logHeight₁ (auxDef_12191 x y l) ≤
      ((n : ℝ) + 1) * Real.log H + Real.log |(m : ℝ)| + Real.log n +
        4 * Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) := by
  have hy1 : (1 : ℝ) ≤ |(y : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hy
  have h_step_42628 : |(x : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_left _ _
  have h_step_9341 : |(y : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_right _ _
  have hM1 : 1 ≤ max |(x : ℝ)| |(y : ℝ)| := hy1.trans h_step_9341
  have h_step_50112 : (1 : ℝ) ≤ 2 * max |(x : ℝ)| |(y : ℝ)| := by linarith
  have hx' := abs_le.mp h_step_42628
  have hy' := abs_le.mp h_step_9341
  have h_step_29670 : ∑ j, logHeight₁ (polyCoeffDef_15 n φ m j) ≤
      ((n : ℝ) + 1) * Real.log H + Real.log |(m : ℝ)| + Real.log n := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hc : ∑ i : Fin (n + 1), logHeight₁ (polyCoeffDef_15 n φ m (Sum.inl i)) ≤
        ∑ _i : Fin (n + 1), Real.log H := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine log_le_lem_121 (by exact_mod_cast hH) ?_
      rw [← Int.cast_abs]; exact_mod_cast hφ i
    have hmm : logHeight₁ (polyCoeffDef_15 n φ m (Sum.inr 0)) ≤ Real.log |(m : ℝ)| :=
      log_le_lem_121 (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm) le_rfl
    have hnn : logHeight₁ (polyCoeffDef_15 n φ m (Sum.inr 1)) ≤ Real.log n := by
      have h := log_le_lem_121 (a := (n : ℤ)) (H := (n : ℝ)) (by exact_mod_cast hn)
        (by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)])
      simpa [polyCoeffDef_15] using h
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
    push_cast at hc
    linarith
  have aux_sym_2202 : ∑ l, logHeight₁ (auxDef_12191 x y l) ≤ 4 * Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_unique]
    have h0 : logHeight₁ (auxDef_12191 x y (Sum.inl default)) ≤
        Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) :=
      log_le_lem_121 h_step_50112 (by linarith)
    have h1 : logHeight₁ (auxDef_12191 x y (Sum.inr 0)) ≤ Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) :=
      log_le_lem_121 h_step_50112 (by linarith)
    have h2 : logHeight₁ (auxDef_12191 x y (Sum.inr 1)) ≤ Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) := by
      have h := log_le_lem_121 (a := x + 1) h_step_50112
        (by push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      simpa [auxDef_12191] using h
    have h3 : logHeight₁ (auxDef_12191 x y (Sum.inr 2)) ≤ Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) := by
      have h := log_le_lem_121 (a := y + 1) h_step_50112
        (by push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      simpa [auxDef_12191] using h
    linarith
  linarith

end AuxNs3019.Integral
