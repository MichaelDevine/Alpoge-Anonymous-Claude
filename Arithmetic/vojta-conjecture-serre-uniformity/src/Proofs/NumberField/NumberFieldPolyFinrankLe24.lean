import Proofs.NumberField.NumberFieldPlaceMvpoly23

namespace aux_sym_5167.aux_sym_10058
open NumberField Polynomial aux_sym_4249 aux_sym_5167.D aux_sym_349

private theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ aux_sym_4157.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem aux_lem_10464 : auxDef_8025 := by
  intro B hT hD h_step_53000 δ K _ _ i G H aux_sym_8921 h_step_30432 hH P hP j
  obtain ⟨h0, hmono, aux_sym_1561, habs, hmul⟩ := hT K
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = ∑ N ∈ Finset.range (δ + 1), B (28 * δ ^ 9) N := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = (δ + 2) ^ 216 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = (δ + 2) ^ 6 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = q * (S + 1) := ⟨_, rfl⟩
  have h_step_46747 : aux_sym_10775 B δ = 4 * C := by
    simp only [aux_sym_10775]
    rw [← hS, ← hq, hC, mul_assoc]
  have hpq : p ≤ q := by rw [hp, hq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have aux_sym_1386 : 1 ≤ q := by rw [hq]; exact Nat.one_le_pow _ _ (by omega)
  have aux_sym_9197 : 1 ≤ C := by rw [hC]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hpS : p * S ≤ C := by rw [hC]; exact Nat.mul_le_mul hpq (Nat.le_succ S)
  have hx : (1 : ℝ) ≤ (δ : ℝ) + 2 := by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)]
  have aux_sym_5336 : ((δ : ℝ) + 2) ^ 6 ≤ ((δ : ℝ) + 2) ^ 216 := pow_le_pow_right₀ hx (by norm_num)
  have aux_sym_5555 : ((δ : ℝ) + 2) ^ 210 ≤ ((δ : ℝ) + 2) ^ 216 := pow_le_pow_right₀ hx (by norm_num)
  have aux_sym_3657 : (1 : ℝ) ≤ ((δ : ℝ) + 2) ^ 6 := one_le_pow₀ hx
  have aux_sym_9236 : ((δ : ℝ) + 2) ^ 6 * ((δ : ℝ) + 2) ^ 210 = ((δ : ℝ) + 2) ^ 216 := by rw [← pow_add]
  have aux_sym_4183 : (q : ℝ) = ((δ : ℝ) + 2) ^ 216 := by rw [hq, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  have aux_sym_7150 : (p : ℝ) = ((δ : ℝ) + 2) ^ 6 := by rw [hp, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  obtain ⟨N, hN, G', α, β, lam, h_step_15124, h_step_53698, h_step_31441⟩ := hD δ K i G H aux_sym_8921 h_step_30432 hH
  have aux_sym_2202 := h_step_31441 P hP j
  rw [h_step_46747]
  generalize ((δ : ℝ) + 2) ^ 6 = a at *
  generalize ((δ : ℝ) + 2) ^ 210 = c at *
  generalize ((δ : ℝ) + 2) ^ 216 = e at *
  clear hp hq
  have h_step_8519 : 0 ≤ H := (aux_sym_6339 _).trans (hH 0)
  have hL : 0 ≤ Real.log (Module.finrank ℚ K) := Real.log_natCast_nonneg _
  have hE : 0 ≤ aux_sym_7889 K := add_nonneg (by linarith) (by linarith)
  have hCE : (C : ℝ) * aux_sym_7889 K ≤ auxDef_26 C K := by simpa [aux_sym_7889] using habs C 1 aux_sym_9197
  have h_step_2179 : (C : ℝ) ≤ auxDef_26 C K := aux_sym_1561 C
  have h4 : (4 : ℝ) * auxDef_26 C K ≤ auxDef_26 (4 * C) K := by exact_mod_cast hmul C 4
  have h_step_49870 : ((4 * C : ℕ) : ℝ) = 4 * (C : ℝ) := by push_cast; ring
  rw [h_step_49870]
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have aux_sym_8794 : (C : ℝ) = e * (S + 1) := by rw [hC, ← aux_sym_4183]; push_cast; ring
  have he1 : (1 : ℝ) ≤ e := by rw [← aux_sym_4183]; exact_mod_cast aux_sym_1386
  have heC : e ≤ C := by rw [aux_sym_8794]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have h_step_34840 : (C : ℝ) * H ≤ 4 * C * H := by
    have : 0 ≤ (C : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) h_step_8519
    linarith
  rcases aux_sym_2202 with h_step_41736 | ⟨s, t, hst, h_step_26073⟩
  · have a1 : c * H ≤ C * H := mul_le_mul_of_nonneg_right (aux_sym_5555.trans heC) h_step_8519
    have a2 : c * aux_sym_7889 K ≤ C * aux_sym_7889 K := mul_le_mul_of_nonneg_right (aux_sym_5555.trans heC) hE
    have a3 : c * (H + aux_sym_7889 K) = c * H + c * aux_sym_7889 K := by ring
    linarith
  have h_step_36891 := h_step_53000 (28 * δ ^ 9) N K G' α β lam h_step_15124 s t hst
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = B (28 * δ ^ 9) N := ⟨_, rfl⟩
  rw [← hb] at h_step_36891
  have h_step_23559 : b ≤ S := by
    rw [hb, hS]
    exact Finset.single_le_sum (f := fun N => B (28 * δ ^ 9) N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have h_step_24754 : (b : ℝ) ≤ S := by exact_mod_cast h_step_23559
  have aux_sym_989 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have he0 : (0 : ℝ) ≤ e := by linarith
  have h_step_39596 : (b : ℝ) * numberFieldDef_65 G' α β lam ≤ b * (c * (H + aux_sym_7889 K)) := mul_le_mul_of_nonneg_left h_step_53698 aux_sym_989
  have hP1 : a * (H + 1 + aux_sym_4157.ht t) ≤ a * (H + 1 + (b * (c * (H + aux_sym_7889 K)) + auxDef_26 b K)) :=
    mul_le_mul_of_nonneg_left (by linarith) ha0
  have aux_sym_4200 : a * (H + 1 + (b * (c * (H + aux_sym_7889 K)) + auxDef_26 b K)) =
      (a + e * b) * H + a + e * b * aux_sym_7889 K + a * auxDef_26 b K := by rw [← aux_sym_9236]; ring
  have h_step_42796 : e * b ≤ e * S := mul_le_mul_of_nonneg_left h_step_24754 he0
  have aux_sym_10470 : e * S + e ≤ C := by rw [aux_sym_8794]; linarith
  have aux_sym_826 : (a + e * b) * H ≤ C * H := mul_le_mul_of_nonneg_right (by linarith) h_step_8519
  have t1 : a ≤ auxDef_26 C K := by linarith
  have aux_sym_9222 : e * b * aux_sym_7889 K ≤ auxDef_26 C K :=
    (mul_le_mul_of_nonneg_right (by linarith : e * b ≤ C) hE).trans hCE
  have t2 : a * auxDef_26 b K ≤ auxDef_26 C K := by
    have e1 : a * auxDef_26 b K ≤ a * auxDef_26 S K := mul_le_mul_of_nonneg_left (hmono b S h_step_23559) ha0
    have e2 : (p : ℝ) * auxDef_26 S K ≤ auxDef_26 (p * S) K := hmul S p
    have aux_sym_7858 := hmono _ _ hpS
    rw [aux_sym_7150] at e2
    linarith
  linarith

end aux_sym_5167.aux_sym_10058
