import Proofs.NumberField.NumberFieldFinrankLogLe23
import Proofs.NumberField.NumberFieldPlaceValuationLe10
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds

section

noncomputable section

namespace aux_sym_4781.AuxNs3872

open NumberField Module

section Complex

private theorem norm_eq_of_complex_lem_13 (z : ℂ) : ‖auxDef_10936 z‖ = 4 * ‖z‖ / ‖1 + z‖ ^ 2 := by
  simp [auxDef_10936]

private theorem aux_sym_1542 {z : ℂ} (hz : 2 ≤ ‖z‖) : ‖auxDef_10936 z‖ * ‖z‖ ≤ 16 := by
  have h : ‖z‖ ≤ ‖1 + z‖ + 1 := by simpa using norm_sub_le (1 + z) 1
  rw [norm_eq_of_complex_lem_13, div_mul_eq_mul_div, div_le_iff₀ (by nlinarith)]
  nlinarith

private theorem norm_le_of_complex_lem_57 {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖auxDef_10936 z‖ ≤ 16 * ‖z‖ := by
  have h : 1 ≤ ‖1 + z‖ + ‖z‖ := by simpa using norm_sub_le (1 + z) z
  rw [norm_eq_of_complex_lem_13, div_le_iff₀ (by nlinarith)]
  nlinarith [mul_nonneg (norm_nonneg z) (mul_nonneg (by linarith : 0 ≤ 2 * ‖1 + z‖ - 1)
    (by linarith : 0 ≤ 2 * ‖1 + z‖ + 1))]

private theorem norm_le_of_complex_lem_134 {d : ℕ} {z : ℂ} (hz : 2 * 16 ^ d < ‖z‖) :
    ∀ m < d, ‖auxDef_10936^[m + 1] z‖ * ‖z‖ ≤ 16 ^ (m + 1) := by
  have h_step_17156 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  intro m
  induction m with
  | zero => intro _; simpa using aux_sym_1542 (by linarith)
  | succ m ih =>
    intro hm
    have h_step_22851 := ih (by omega)
    have aux_sym_5406 : (16 : ℝ) ^ (m + 1) * 16 ≤ 16 ^ d := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hm
    have h_step_41736 : ‖auxDef_10936^[m + 1] z‖ ≤ 1 / 2 := by
      by_contra! hc
      nlinarith
    rw [Function.iterate_succ_apply']
    calc ‖auxDef_10936 (auxDef_10936^[m + 1] z)‖ * ‖z‖ ≤ 16 * ‖auxDef_10936^[m + 1] z‖ * ‖z‖ := by
          gcongr; exact norm_le_of_complex_lem_57 h_step_41736
      _ ≤ 16 * 16 ^ (m + 1) := by rw [mul_assoc]; gcongr
      _ = 16 ^ (m + 1 + 1) := by ring

private theorem norm_le_of_complex_lem_39 {d i j : ℕ} {z : ℂ} (hij : i < j) (h_step_4516 : j ≤ i + d)
    (hi : 2 * 16 ^ d < ‖auxDef_10936^[i] z‖) : ‖auxDef_10936^[j] z‖ ≤ 2 * 16 ^ d := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 + i := ⟨j - i - 1, by omega⟩
  rw [Function.iterate_add_apply]
  have hb := norm_le_of_complex_lem_134 hi m (by omega)
  have aux_sym_5406 : (16 : ℝ) ^ (m + 1) ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
  have h_step_17156 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  by_contra! hc
  nlinarith

end Complex

private theorem exp_le_lem_334 (d : ℕ) :
    (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1) := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (16 : ℝ) ≤ Real.exp 1 ^ 3 :=
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
  calc (2 : ℝ) * 16 ^ d ≤ Real.exp 1 * (Real.exp 1 ^ 3) ^ d := by
        gcongr; linarith
    _ = Real.exp (3 * d + 1) := by
        rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf

private theorem of_ring_hom_lem_128 {K L : Type} [Field K] [Field L] (φ : K →+* L) :
    Function.Semiconj φ auxDef_10936 auxDef_10936 := fun X => by
  simp [auxDef_10936, map_ofNat]

section Field

variable {F : Type} [Field F]

private theorem norm_eq_of_place_lem (w : InfinitePlace F) (k : ℕ) (x : F) :
    w (auxDef_10936^[k] x) = ‖auxDef_10936^[k] (w.embedding x)‖ := by
  rw [← InfinitePlace.norm_embedding_eq, (of_ring_hom_lem_128 w.embedding).iterate_right k x]

variable [NumberField F]

private theorem aux_ne_zero_lem_846 {X : F} (h : 5 ≤ aux_sym_4157.ht X) :
    X ≠ 0 ∧ X ≠ 1 ∧ X ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> unfold aux_sym_4157.ht at h <;>
    norm_num [Height.logHeight₁_neg] at h

private theorem place_finrank_le_lem_9 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have := InfinitePlace.card_add_two_mul_card_eq_rank F
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

private theorem place_finrank_le_lem_3 (x : F) : ∃ k ≤ finrank ℚ F, ∀ w : InfinitePlace F,
    w (auxDef_10936^[k] x) ≤ 2 * 16 ^ finrank ℚ F := by
  by_contra! h
  choose g hg using fun k : Fin (finrank ℚ F + 1) => h k (Nat.lt_succ_iff.mp k.isLt)
  obtain ⟨i, j, aux_sym_8036, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    simpa using Nat.lt_succ_of_le (place_finrank_le_lem_9 (F := F)))
  wlog hij : i < j generalizing i j
  · exact this j i aux_sym_8036.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij) aux_sym_8036.symm)
  have hi := hg i
  have hj := hg j
  rw [norm_eq_of_place_lem] at hi hj
  rw [← heq] at hj
  exact (norm_le_of_complex_lem_39 (Fin.lt_def.mp hij) (by omega) hi).not_gt hj

private theorem aux_le_lem_7083 (x : F) (hx : 5 ≤ aux_sym_4157.ht x) (k : ℕ) :
    aux_sym_4157.ht x ≤ aux_sym_4157.ht (auxDef_10936^[k] x) ∧
      aux_sym_4157.ht (auxDef_10936^[k] x) + 5 ≤ 2 ^ k * (aux_sym_4157.ht x + 5) ∧
      aux_sym_4157.ht x - aux_sym_4157.finrankIdealLogDef_6 x - 7 * k ≤
        aux_sym_4157.ht (auxDef_10936^[k] x) - aux_sym_4157.finrankIdealLogDef_6 (auxDef_10936^[k] x) := by
  induction k with
  | zero =>
    dsimp only [Function.iterate_zero, id]
    rw [pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨hle, aux_sym_10764, aux_sym_3898⟩ := ih
    obtain ⟨h0, h1, hm1⟩ := aux_ne_zero_lem_846 (hx.trans hle)
    have hH := le_of_number_field_lem_94 _ hm1
    have hN := le_of_number_field_lem_124 _ h0 h1 hm1
    rw [Function.iterate_succ_apply', pow_succ, Nat.cast_succ]
    refine ⟨by linarith [hH.1], by linarith [hH.2], by linarith [hH.1]⟩

end Field

private theorem aux_le_lem_6308 {d k : ℕ} (hk : k ≤ d) {δ h n H N : ℝ} (aux_sym_6035 : 0 ≤ δ)
    (hh : 5 ≤ h) (hn : n ≤ (1 - δ) * h) (hH : H + 5 ≤ 2 ^ k * (h + 5))
    (aux_sym_3898 : h - n - 7 * k ≤ H - N) : δ / 2 ^ (d + 2) * H - (7 * d + 5) ≤ H - N := by
  have hk' : (k : ℝ) ≤ d := by exact_mod_cast hk
  have h_step_10441 : (2 : ℝ) ^ k ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hk
  have h_step_46829 : H ≤ 2 ^ d * (h + 5) := by
    nlinarith [mul_le_mul_of_nonneg_right h_step_10441 (by linarith : (0 : ℝ) ≤ h + 5)]
  have hc : δ / 2 ^ (d + 2) * H ≤ δ * (h + 5) / 4 :=
    calc _ ≤ δ / 2 ^ (d + 2) * (2 ^ d * (h + 5)) := by gcongr
      _ = δ * (h + 5) / 4 := by rw [pow_add]; field_simp; ring
  nlinarith [mul_nonneg aux_sym_6035 (by linarith : 0 ≤ h)]

theorem place_finrank_ne_zero_of_number_field_lem_6 {F : Type} [Field F] [NumberField F] (x : F) (δ : ℝ)
    (aux_sym_6035 : 0 ≤ δ) (h_step_44272 : δ ≤ 1) (h_step_3470 : aux_sym_4157.finrankIdealLogDef_6 x ≤ (1 - δ) * aux_sym_4157.ht x)
    (hx : 5 ≤ aux_sym_4157.ht x) :
    ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
      aux_sym_4157.ht x ≤ aux_sym_4157.ht X ∧
      δ / 2 ^ (finrank ℚ F + 2) * aux_sym_4157.ht X - (7 * finrank ℚ F + 5) ≤
        aux_sym_4157.ht X - aux_sym_4157.finrankIdealLogDef_6 X := by
  obtain ⟨k, hk, hw⟩ := place_finrank_le_lem_3 x
  obtain ⟨hle, aux_sym_10764, aux_sym_3898⟩ := aux_le_lem_7083 x hx k
  obtain ⟨h0, h1, -⟩ := aux_ne_zero_lem_846 (hx.trans hle)
  exact ⟨auxDef_10936^[k] x, h0, h1, fun w => (hw w).trans (exp_le_lem_334 _), hle,
    aux_le_lem_6308 hk aux_sym_6035 hx h_step_3470 aux_sym_10764 aux_sym_3898⟩

end aux_sym_4781.AuxNs3872
