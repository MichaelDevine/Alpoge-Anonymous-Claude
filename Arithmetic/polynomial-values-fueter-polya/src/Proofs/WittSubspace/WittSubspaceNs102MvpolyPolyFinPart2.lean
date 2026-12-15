module
public import Proofs.AbelianHeights.WittSubspaceNs102PrimeSpectrum6

@[expose] public section

namespace WittSubspaceNs102

open NumberField Real Height Module AbcStatement

variable {F : Type} [Field F] [NumberField F]

private lemma mvpoly_poly_fin_place_le_lem (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  have hna : IsNonarchimedean (⇑w) := fun a b ↦ map_add_le_max w a b
  exact hna.apply_natCast_le_one (by simp) (map_one w)

private lemma finrank_lt_lem_70 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos

theorem log_height_finrank_eq_lem_68 {n : ℕ} (hn : n ≠ 0) :
    logHeight₁ (n : F) = finrank ℚ F * log n := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [Nat.abs_cast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hinf : ∀ v : InfinitePlace F, log⁺ (v (n : F)) = log n := fun v ↦ by
    rw [InfinitePlace.map_natCast, posLog_eq_log h1]
  have hfin : ∀ v : FinitePlace F, log⁺ (v (n : F)) = 0 := fun v ↦ by
    rw [posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v _)]
    exact mvpoly_poly_fin_place_le_lem v n
  rw [NumberField.logHeight₁_eq]
  simp only [hinf, hfin, finsum_zero, add_zero, ← Finset.sum_mul]
  rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem log_abs_le_lem_140 {n : ℕ} (hn : n ≠ 0) : ht (n : F) = log n := by
  rw [ht, log_height_finrank_eq_lem_68 hn, mul_div_cancel_left₀ _ finrank_lt_lem_70.ne']

theorem log_le_of_inf_place_lem_20 (x : F) {n : ℕ} (hn : n ≠ 0) : ht (x / n) ≤ ht x + log n := by
  have hd := finrank_lt_lem_70 (F := F)
  rw [← log_abs_le_lem_140 (F := F) hn, ht, ht, ht, ← add_div]
  gcongr
  rw [div_eq_mul_inv, ← logHeight₁_inv (n : F)]
  exact logHeight₁_mul_le x _

theorem witt_subspace_le_lem_250 (x : F) {n : ℕ} (hn : n ≠ 0) : ht x ≤ ht (x / n) + log n := by
  have hd := finrank_lt_lem_70 (F := F)
  have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← log_abs_le_lem_140 (F := F) hn, ht, ht, ht, ← add_div]
  gcongr
  calc logHeight₁ x = logHeight₁ (x / n * n) := by rw [div_mul_cancel₀ x hn']
    _ ≤ logHeight₁ (x / n) + logHeight₁ (n : F) := logHeight₁_mul_le _ _

theorem witt_subspace_le_lem_912 (x : F) : ht (x - 1) ≤ ht x + log 2 := by
  have hd := finrank_lt_lem_70 (F := F)
  have h := logHeight₁_sub_le x (1 : F)
  rw [logHeight₁_one, add_zero, NumberField.totalWeight_eq_finrank] at h
  rw [ht, ht, div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

end WittSubspaceNs102
