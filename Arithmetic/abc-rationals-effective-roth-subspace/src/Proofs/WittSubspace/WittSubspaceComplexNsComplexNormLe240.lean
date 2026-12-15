import Proofs.AbelianHeights.WittSubspaceComplexNsLogLe76
import Proofs.AbelianHeights.WittSubspaceComplexNsPrimesSumLe1122
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds

section

noncomputable section

namespace ExplicitBounds.WittSubspaceComplexNs

open NumberField Module

section Complex

private theorem norm_le_lem_240 (z : ℂ) : ‖polynomialRingsDef_970 z‖ = 4 * ‖z‖ / ‖1 + z‖ ^ 2 := by
  simp [polynomialRingsDef_970]

private theorem norm_le_lem_164 {z : ℂ} (hz : 2 ≤ ‖z‖) : ‖polynomialRingsDef_970 z‖ * ‖z‖ ≤ 16 := by
  have h : ‖z‖ ≤ ‖1 + z‖ + 1 := by simpa using norm_sub_le (1 + z) 1
  rw [norm_le_lem_240, div_mul_eq_mul_div, div_le_iff₀ (by nlinarith)]
  nlinarith

private theorem norm_le_lem_334 {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖polynomialRingsDef_970 z‖ ≤ 16 * ‖z‖ := by
  have h : 1 ≤ ‖1 + z‖ + ‖z‖ := by simpa using norm_sub_le (1 + z) z
  rw [norm_le_lem_240, div_le_iff₀ (by nlinarith)]
  nlinarith [mul_nonneg (norm_nonneg z) (mul_nonneg (by linarith : 0 ≤ 2 * ‖1 + z‖ - 1)
    (by linarith : 0 ≤ 2 * ‖1 + z‖ + 1))]

private theorem norm_le_lem_820 {d : ℕ} {z : ℂ} (hz : 2 * 16 ^ d < ‖z‖) :
    ∀ m < d, ‖polynomialRingsDef_970^[m + 1] z‖ * ‖z‖ ≤ 16 ^ (m + 1) := by
  have h_norm_lt_hyp_22 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  intro m
  induction m with
  | zero => intro _; simpa using norm_le_lem_164 (by linarith)
  | succ m ih =>
    intro hm
    have h_le_hyp_6356 := ih (by omega)
    have deriv_coeff_nat_deg_le_lem_6 : (16 : ℝ) ^ (m + 1) * 16 ≤ 16 ^ d := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hm
    have h_step_hyp_47216 : ‖polynomialRingsDef_970^[m + 1] z‖ ≤ 1 / 2 := by
      by_contra! hc
      nlinarith
    rw [Function.iterate_succ_apply']
    calc ‖polynomialRingsDef_970 (polynomialRingsDef_970^[m + 1] z)‖ * ‖z‖ ≤ 16 * ‖polynomialRingsDef_970^[m + 1] z‖ * ‖z‖ := by
          gcongr; exact norm_le_lem_334 h_step_hyp_47216
      _ ≤ 16 * 16 ^ (m + 1) := by rw [mul_assoc]; gcongr
      _ = 16 ^ (m + 1 + 1) := by ring

private theorem norm_le_lem_234 {d i j : ℕ} {z : ℂ} (hij : i < j) (h_lt_hyp_170 : j ≤ i + d)
    (hi : 2 * 16 ^ d < ‖polynomialRingsDef_970^[i] z‖) : ‖polynomialRingsDef_970^[j] z‖ ≤ 2 * 16 ^ d := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 + i := ⟨j - i - 1, by omega⟩
  rw [Function.iterate_add_apply]
  have hb := norm_le_lem_820 hi m (by omega)
  have deriv_coeff_nat_deg_le_lem_6 : (16 : ℝ) ^ (m + 1) ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
  have h_norm_lt_hyp_22 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  by_contra! hc
  nlinarith

end Complex

private theorem exp_le_lem_640 (d : ℕ) :
    (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1) := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (16 : ℝ) ≤ Real.exp 1 ^ 3 :=
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
  calc (2 : ℝ) * 16 ^ d ≤ Real.exp 1 * (Real.exp 1 ^ 3) ^ d := by
        gcongr; linarith
    _ = Real.exp (3 * d + 1) := by
        rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf

private theorem witt_subspace_prop_lem_556 {K L : Type} [Field K] [Field L] (φ : K →+* L) :
    Function.Semiconj φ polynomialRingsDef_970 polynomialRingsDef_970 := fun X => by
  simp [polynomialRingsDef_970, map_ofNat]

section Field

variable {F : Type} [Field F]

private theorem norm_eq_of_inf_place_lem_4 (w : InfinitePlace F) (k : ℕ) (x : F) :
    w (polynomialRingsDef_970^[k] x) = ‖polynomialRingsDef_970^[k] (w.embedding x)‖ := by
  rw [← InfinitePlace.norm_embedding_eq, (witt_subspace_prop_lem_556 w.embedding).iterate_right k x]

variable [NumberField F]

private theorem witt_subspace_ne_zero_lem_212 {X : F} (h : 5 ≤ AbcStatement.ht X) :
    X ≠ 0 ∧ X ≠ 1 ∧ X ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> unfold AbcStatement.ht at h <;>
    norm_num [Height.logHeight₁_neg] at h

private theorem inf_place_finrank_card_le_lem : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have := InfinitePlace.card_add_two_mul_card_eq_rank F
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

private theorem inf_place_finrank_le_lem (x : F) : ∃ k ≤ finrank ℚ F, ∀ w : InfinitePlace F,
    w (polynomialRingsDef_970^[k] x) ≤ 2 * 16 ^ finrank ℚ F := by
  by_contra! h
  choose g hg using fun k : Fin (finrank ℚ F + 1) => h k (Nat.lt_succ_iff.mp k.isLt)
  obtain ⟨i, j, coeff_ne_zero_of_val_lem, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    simpa using Nat.lt_succ_of_le (inf_place_finrank_card_le_lem (F := F)))
  wlog hij : i < j generalizing i j
  · exact this j i coeff_ne_zero_of_val_lem.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij) coeff_ne_zero_of_val_lem.symm)
  have hi := hg i
  have hj := hg j
  rw [norm_eq_of_inf_place_lem_4] at hi hj
  rw [← heq] at hj
  exact (norm_le_lem_234 (Fin.lt_def.mp hij) (by omega) hi).not_gt hj

private theorem witt_subspace_le_lem_910 (x : F) (hx : 5 ≤ AbcStatement.ht x) (k : ℕ) :
    AbcStatement.ht x ≤ AbcStatement.ht (polynomialRingsDef_970^[k] x) ∧
      AbcStatement.ht (polynomialRingsDef_970^[k] x) + 5 ≤ 2 ^ k * (AbcStatement.ht x + 5) ∧
      AbcStatement.ht x - AbcStatement.logarithmicRadical x - 7 * k ≤
        AbcStatement.ht (polynomialRingsDef_970^[k] x) - AbcStatement.logarithmicRadical (polynomialRingsDef_970^[k] x) := by
  induction k with
  | zero =>
    dsimp only [Function.iterate_zero, id]
    rw [pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨hle, mvpoly_poly_ideal_exists_lem_42, val_fld_2332⟩ := ih
    obtain ⟨h0, h1, hm1⟩ := witt_subspace_ne_zero_lem_212 (hx.trans hle)
    have hH := abelian_heights_le_lem_838 _ hm1
    have hN := abelian_heights_le_lem_1162 _ h0 h1 hm1
    rw [Function.iterate_succ_apply', pow_succ, Nat.cast_succ]
    refine ⟨by linarith [hH.1], by linarith [hH.2], by linarith [hH.1]⟩

end Field

private theorem witt_subspace_le_lem_800 {d k : ℕ} (hk : k ≤ d) {δ h n H N : ℝ} (prop_fld_1244 : 0 ≤ δ)
    (hh : 5 ≤ h) (hn : n ≤ (1 - δ) * h) (hH : H + 5 ≤ 2 ^ k * (h + 5))
    (val_fld_2332 : h - n - 7 * k ≤ H - N) : δ / 2 ^ (d + 2) * H - (7 * d + 5) ≤ H - N := by
  have hk' : (k : ℝ) ≤ d := by exact_mod_cast hk
  have h_le_hyp_2840 : (2 : ℝ) ^ k ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hk
  have h_step_hyp_52890 : H ≤ 2 ^ d * (h + 5) := by
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_2840 (by linarith : (0 : ℝ) ≤ h + 5)]
  have hc : δ / 2 ^ (d + 2) * H ≤ δ * (h + 5) / 4 :=
    calc _ ≤ δ / 2 ^ (d + 2) * (2 ^ d * (h + 5)) := by gcongr
      _ = δ * (h + 5) / 4 := by rw [pow_add]; field_simp; ring
  nlinarith [mul_nonneg prop_fld_1244 (by linarith : 0 ≤ h)]

theorem inf_place_finrank_exp_ne_zero_lem {F : Type} [Field F] [NumberField F] (x : F) (δ : ℝ)
    (prop_fld_1244 : 0 ≤ δ) (h_le_hyp_12322 : δ ≤ 1) (h_integral_hyp_2 : AbcStatement.logarithmicRadical x ≤ (1 - δ) * AbcStatement.ht x)
    (hx : 5 ≤ AbcStatement.ht x) :
    ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
      AbcStatement.ht x ≤ AbcStatement.ht X ∧
      δ / 2 ^ (finrank ℚ F + 2) * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤
        AbcStatement.ht X - AbcStatement.logarithmicRadical X := by
  obtain ⟨k, hk, hw⟩ := inf_place_finrank_le_lem x
  obtain ⟨hle, mvpoly_poly_ideal_exists_lem_42, val_fld_2332⟩ := witt_subspace_le_lem_910 x hx k
  obtain ⟨h0, h1, -⟩ := witt_subspace_ne_zero_lem_212 (hx.trans hle)
  exact ⟨polynomialRingsDef_970^[k] x, h0, h1, fun w => (hw w).trans (exp_le_lem_640 _), hle,
    witt_subspace_le_lem_800 hk prop_fld_1244 hx h_integral_hyp_2 mvpoly_poly_ideal_exists_lem_42 val_fld_2332⟩

end ExplicitBounds.WittSubspaceComplexNs
