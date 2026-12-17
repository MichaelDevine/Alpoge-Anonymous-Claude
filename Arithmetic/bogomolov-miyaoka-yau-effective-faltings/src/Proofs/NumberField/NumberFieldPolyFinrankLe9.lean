import Proofs.NumberField.NumberFieldPlacePolyEq9

noncomputable section

open NumberField Module Polynomial

namespace aux_sym_5167.aux_sym_7962.aux_sym_6479
open aux_sym_279

namespace AuxNs2458

theorem finrank_le_of_number_field_lem_23 (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {x y : ℝ}
    (h : finrank ℚ E * x ≤ y) : finrank ℚ F * x ≤ y / finrank F E := by
  have hE := finrank_mul_finrank ℚ F E
  have hpos : 0 < finrank F E := Nat.pos_of_mul_pos_left (hE ▸ finrank_pos (R := ℚ) (M := E))
  rw [le_div_iff₀ (Nat.cast_pos.2 hpos), mul_right_comm, ← Nat.cast_mul, hE]
  exact h

end AuxNs2458

theorem aux_lem_32546 : auxDef_4968 := by
  intro hD hH hP hF d hd
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 0 < n := by omega
  obtain ⟨B, hB, hH⟩ := hH n (by omega)
  refine ⟨(n + 1) * (Real.log (2 * n : ℕ) + (B + n * Real.log 2)), fun M => ?_⟩
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (Real.exp ((n + 1) * (|M| + B))) one_lt_two
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (n + 1) ^ (n + 1) + 2 ^ j := ⟨_, rfl⟩
  have hN₀ : 0 < N := by rw [hN]; positivity
  obtain ⟨F, _, _, u, hu, hr, hdisc⟩ := hF (n + 1) N n.succ_pos hN₀
  have hsub : u ^ (n + 1) - (n + 1) ^ (n + 1) = 2 ^ j := by
    rw [hu, hN]
    push_cast
    ring
  have hint : IsIntegral ℤ u := IsIntegral.of_pow n.succ_pos (hu ▸ isIntegral_natCast N)
  obtain ⟨E, _, _, _, α, hα, aux_sym_8200⟩ := (hD n F u hn).2.2.2
    (by rw [← sub_ne_zero, hsub]; exact pow_ne_zero _ two_ne_zero)
  obtain ⟨hfin, hsum⟩ := hP n F u (2 * n) hn (by omega) hint fun w hw => by
    rw [hsub]
    exact eq_of_place_lem_98 w n j hw
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log N / (n + 1) := ⟨_, rfl⟩
  have hd₀ : (0 : ℝ) < n + 1 := by positivity
  have hL₁ : |M| + B ≤ L := by
    rw [hL, le_div_iff₀' hd₀, Real.le_log_iff_exp_le (Nat.cast_pos.2 hN₀), hN]
    push_cast
    exact hj.le.trans (le_add_of_nonneg_left (by positivity))
  have aux_sym_4200 : Real.exp L ^ (n + 1) = N := by
    rw [← Real.exp_nat_mul, hL, Nat.cast_succ, mul_div_cancel₀ _ hd₀.ne', Real.exp_log (Nat.cast_pos.2 hN₀)]
  have hM := abs_nonneg M
  have h_step_13691 := AuxNs2458.finrank_le_of_number_field_lem_23 F E <| hH E _ α (Real.exp L) hint.algebraMap aux_sym_8200
    (by linarith [Real.add_one_le_exp L]) fun v => by
      refine (pow_le_pow_iff_left₀ (Real.exp_pos L).le (apply_nonneg v _) n.succ_ne_zero).1 (le_of_eq ?_)
      rw [aux_sym_4200, ← map_pow, ← map_pow, hu, map_natCast, v.map_natCast]
  rw [Real.log_exp] at h_step_13691
  rw [Nat.cast_succ, add_sub_cancel_right, ← hL] at hdisc
  have hr₁ : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have hr₂ : (finrank ℚ F : ℝ) ≤ n + 1 := by exact_mod_cast hr
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have aux_sym_5417 : 0 ≤ Real.log (2 * n : ℕ) := Real.log_natCast_nonneg _
  have h_step_12352 : 0 ≤ B + n * Real.log 2 := by have := Real.log_pos one_lt_two; positivity
  have aux_sym_8976 : |M| ≤ n * L - B := by nlinarith
  refine ⟨F, E, _, inferInstance, _, inferInstance, inferInstance, aux_sym_104 n u, α, hr, hα,
    by rw [aux_eq_lem_3452, aux_sym_8200], hfin, ?_, hsum.trans ?_, hdisc.trans ?_⟩
  · exact (le_abs_self M).trans (aux_sym_8976.trans ((le_mul_of_one_le_left (hM.trans aux_sym_8976) hr₁).trans h_step_13691))
  · exact mul_le_mul hr₂ (le_add_of_nonneg_right h_step_12352) aux_sym_5417 hd₀.le
  · have := mul_le_mul hr₂ (le_add_of_nonneg_left aux_sym_5417) h_step_12352 hd₀.le
    linarith

end aux_sym_5167.aux_sym_7962.aux_sym_6479
