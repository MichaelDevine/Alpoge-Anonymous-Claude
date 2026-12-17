import Mathlib
import Proofs.Calculus.LinIndepComplexDeriv
import Proofs.Convex.ConvexComplexDerivLe
import Proofs.General.ExpLogCardLt
import Proofs.Calculus.ComplexDerivDistEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Complex Metric

namespace aux_sym_1422.A.AuxNs3498

theorem aux_lem_22898 (μ : ℕ) : sig μ * (4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2) = 1 / 2 := by
  unfold sig
  have : (0 : ℝ) < (4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2) := by positivity
  field_simp

end aux_sym_1422.A.AuxNs3498

namespace aux_sym_1422.A

open aux_sym_1422.A.AuxNs3498

theorem aux_lem_16989 (h_step_28244 : complexNormFinsetDef_3) (h2b : sumDef_31) : aux_sym_705 := by
  intro μ κ ρ f t s hρ aux_sym_812 hs h_step_41910 hnz z hz
  have h_step_7460 := aux_sym_812
  obtain ⟨hκ, hdiff, aux_sym_7933, h_step_17229, h_step_10728, -⟩ := h_step_7460
  set θ := aux_sym_153 μ κ with h_step_34178
  have hθ : 0 < θ := aux_lt_lem_492 μ κ hκ
  have h_step_11842 : θ * (16 * κ * 8 ^ (μ + 1)) = 1 := aux_eq_lem_6279 μ κ hκ
  have h_step_22440 := aux_le_lem_6713 μ κ hκ
  have h_step_30164 : θ ≤ 1 / 16 := by nlinarith
  have h_step_21241 : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  have h_step_17674 : κ * θ ≤ 1 / 16 := by nlinarith
  set L : ℝ := 4 * ((μ : ℝ) + 1) with hL
  have aux_sym_2854 : 4 ≤ L := by rw [hL]; have : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ; linarith
  have aux_sym_9303 : 1 < L := by linarith
  have hσ : 0 < sig μ := by unfold sig; positivity
  obtain ⟨i, hi, h_step_52168⟩ := h2b Unit (fun _ => Fin (μ + 1)) (fun _ l => ‖aux_sym_905 (l : ℕ) f t‖)
    (fun _ l => ((l : ℕ) : ℤ)) L ((μ + 1) ^ 2) (Real.log (sig μ * s)) (fun _ _ => norm_nonneg _)
    (fun _ a b h => Fin.ext (by simpa using h)) aux_sym_9303 (by simp)
  set s' : ℝ := sig μ * s * L ^ (3 * i) with hs'
  have aux_sym_4200 : Real.exp (Real.log (sig μ * s) + 3 * (i : ℝ) * Real.log L) = s' := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
    have : 3 * (i : ℝ) * Real.log L = ((3 * i : ℕ) : ℝ) * Real.log L := by push_cast; ring
    rw [this, Real.exp_nat_mul, Real.exp_log (by linarith)]
  obtain ⟨k, hk⟩ := h_step_52168 ()
  have h_step_13135 : ∀ m : ℕ, Real.exp (((m : ℤ) : ℝ) * (Real.log (sig μ * s) + 3 * (i : ℝ) * Real.log L)) = s' ^ m := by
    intro m
    rw [Int.cast_natCast, Real.exp_nat_mul, aux_sym_4200]
  have h_step_26368 : (1 : ℝ) ≤ L ^ (3 * i) := one_le_pow₀ aux_sym_9303.le
  have h_step_44165 : 0 < s' := by positivity
  have h_step_14720 : sig μ * s ≤ s' := by rw [hs']; nlinarith [mul_pos hσ hs]
  have h_step_25765 : s' ≤ s / 2 := by
    have h1 : L ^ (3 * i) ≤ L ^ (3 * (μ + 1) ^ 2) := pow_le_pow_right₀ aux_sym_9303.le (by omega)
    have h2 := aux_lem_22898 μ
    rw [← hL] at h2
    rw [hs']
    nlinarith [mul_pos hσ hs]
  simp only [h_step_13135] at hk
  set X := ‖aux_sym_905 (k : ℕ) f t‖ * s' ^ (k : ℕ) with h_step_47152
  have hlt : ∀ l : Fin (μ + 1), l ≠ k → ‖aux_sym_905 (l : ℕ) f t‖ * s' ^ (l : ℕ) ≤ X / L := by
    intro l hl
    rw [le_div_iff₀ (by linarith)]
    linarith [hk l hl]
  have aux_sym_3246 : ∀ l : Fin (μ + 1), ‖aux_sym_905 (l : ℕ) f t‖ * s' ^ (l : ℕ) ≤ X := by
    intro l
    by_cases hl : l = k
    · rw [hl]
    · have h1 := hk l hl
      have h2 : 0 ≤ ‖aux_sym_905 (l : ℕ) f t‖ * s' ^ (l : ℕ) := by positivity
      nlinarith
  have h_step_24650 : 0 < X := by
    have h := aux_sym_3246 ⟨aux_sym_7933, by omega⟩
    have : 0 < ‖aux_sym_905 aux_sym_7933 f t‖ * s' ^ aux_sym_7933 := mul_pos (norm_pos_iff.mpr h_step_10728) (pow_pos h_step_44165 _)
    simp only at h
    linarith
  have h_step_18966 : ∀ y : ℂ, ‖y - t‖ ≤ s' → ‖f y - aux_sym_905 (k : ℕ) f t * (y - t) ^ (k : ℕ)‖ ≤ 3 / 8 * X := by
    intro y hy
    have h_step_42386 : ‖y - t‖ ≤ ρ / 2 := by nlinarith
    obtain ⟨l, hl, htail⟩ := h_step_28244 μ κ ρ f t hρ aux_sym_812 y h_step_42386
    have hsplit : f y - aux_sym_905 (k : ℕ) f t * (y - t) ^ (k : ℕ) =
        (f y - ∑ j ∈ Finset.range (μ + 1), aux_sym_905 j f t * (y - t) ^ j) +
          ∑ j ∈ Finset.univ.erase k, aux_sym_905 (j : ℕ) f t * (y - t) ^ (j : ℕ) := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), Finset.sum_range
        (fun j => aux_sym_905 j f t * (y - t) ^ j)]
      ring
    have hsum : ‖∑ j ∈ Finset.univ.erase k, aux_sym_905 (j : ℕ) f t * (y - t) ^ (j : ℕ)‖ ≤ X / 4 := by
      refine (norm_sum_le _ _).trans ?_
      have h_step_12338 : ∀ j ∈ Finset.univ.erase k, ‖aux_sym_905 (j : ℕ) f t * (y - t) ^ (j : ℕ)‖ ≤ X / L := by
        intro j hj
        rw [norm_mul, norm_pow]
        have h_step_52459 : ‖y - t‖ ^ (j : ℕ) ≤ s' ^ (j : ℕ) := pow_le_pow_left₀ (norm_nonneg _) hy _
        have := hlt j (Finset.ne_of_mem_erase hj)
        have : ‖aux_sym_905 (j : ℕ) f t‖ * ‖y - t‖ ^ (j : ℕ) ≤ ‖aux_sym_905 (j : ℕ) f t‖ * s' ^ (j : ℕ) :=
          mul_le_mul_of_nonneg_left h_step_52459 (norm_nonneg _)
        linarith
      refine (Finset.sum_le_sum h_step_12338).trans ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.add_sub_cancel, mul_div_assoc',
        div_le_div_iff₀ (by linarith) (by norm_num)]
      rw [hL]
      nlinarith
    have h_step_48832 : 2 * κ * (‖y - t‖ / ρ) * (‖aux_sym_905 l f t‖ * ‖y - t‖ ^ l) ≤ 1 / 16 * X := by
      have hc : 2 * κ * (‖y - t‖ / ρ) ≤ 1 / 16 := by
        rw [mul_div_assoc', div_le_iff₀ hρ]
        nlinarith
      have hb : ‖aux_sym_905 l f t‖ * ‖y - t‖ ^ l ≤ X := by
        have h := aux_sym_3246 ⟨l, by omega⟩
        simp only at h
        have : ‖aux_sym_905 l f t‖ * ‖y - t‖ ^ l ≤ ‖aux_sym_905 l f t‖ * s' ^ l :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _)
        linarith
      exact mul_le_mul hc hb (by positivity) (by norm_num)
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hft : aux_sym_905 0 f t = f t := by simp [aux_sym_905]
  rcases Nat.eq_zero_or_pos (k : ℕ) with aux_sym_6142 | aux_sym_6142
  ·
    have hX : X = ‖f t‖ := by rw [h_step_47152, aux_sym_6142, pow_zero, mul_one, hft]
    have hzt : ‖z - t‖ ≤ s' := by
      rw [mem_ball, dist_eq_norm] at hz
      linarith
    have h := h_step_18966 z hzt
    rw [aux_sym_6142, pow_zero, mul_one, hft] at h
    have h2 := norm_sub_norm_le (f z) (f t)
    rw [hX] at h
    linarith
  ·
    exfalso
    have h_step_39667 : f t ≠ 0 := hnz t (mem_ball_self hs)
    have h_step_2061 : (⟨0, by omega⟩ : Fin (μ + 1)) ≠ k := by
      intro h
      rw [← h] at aux_sym_6142
      simp at aux_sym_6142
    have h_step_41736 := hlt ⟨0, by omega⟩ h_step_2061
    simp only [pow_zero, mul_one, hft] at h_step_41736
    have h_step_22265 : ‖f t‖ ≤ X / 4 := by
      refine h_step_41736.trans ?_
      exact div_le_div_of_nonneg_left h_step_24650.le (by norm_num) aux_sym_2854
    have hs's : s' < s := by linarith
    have hball : ball t s ⊆ ball t (2 * ρ) := ball_subset_ball (by nlinarith)
    have h_step_10356 : DifferentiableOn ℂ (fun y => (f y)⁻¹) (ball t s) :=
      (hdiff.mono hball).inv (fun y hy => hnz y hy)
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball t s') isBounded_ball
      (h_step_10356.diffContOnCl_ball (closedBall_subset_ball hs's)) (C := (5 / 8 * X)⁻¹) (z := t) ?_
      (by rw [closure_ball _ h_step_44165.ne']; exact mem_closedBall_self h_step_44165.le)
    · rw [norm_inv, inv_le_inv₀ (norm_pos_iff.mpr h_step_39667) (by positivity)] at hmax
      linarith
    · rw [frontier_ball _ h_step_44165.ne']
      intro y hy
      rw [mem_sphere, dist_eq_norm] at hy
      have h := h_step_18966 y hy.le
      have hak : ‖aux_sym_905 (k : ℕ) f t * (y - t) ^ (k : ℕ)‖ = X := by
        rw [norm_mul, norm_pow, hy]
      have h2 := norm_sub_norm_le (aux_sym_905 (k : ℕ) f t * (y - t) ^ (k : ℕ)) (f y)
      rw [norm_sub_rev, hak] at h2
      have hfy : 5 / 8 * X ≤ ‖f y‖ := by linarith
      rw [norm_inv]
      exact inv_anti₀ (by positivity) hfy

theorem aux_sym_7925 : aux_sym_705 := aux_lem_16989 aux_lem_25261 aux_lem_21158

end aux_sym_1422.A
