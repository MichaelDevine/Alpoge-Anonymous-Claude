import Proofs.WittSubspace.MatrixLinearNs1664ProdEqNat

noncomputable section

open NumberField Module Polynomial

namespace Arithmetic2.MilnorWood.MatrixLinearNs1664
open MatrixLinearNs110

namespace CoreArithmeticNs1402

theorem finrank_le_lem_332 (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {x y : ℝ}
    (h : finrank ℚ E * x ≤ y) : finrank ℚ F * x ≤ y / finrank F E := by
  have hE := finrank_mul_finrank ℚ F E
  have hpos : 0 < finrank F E := Nat.pos_of_mul_pos_left (hE ▸ finrank_pos (R := ℚ) (M := E))
  rw [le_div_iff₀ (Nat.cast_pos.2 hpos), mul_right_comm, ← Nat.cast_mul, hE]
  exact h

end CoreArithmeticNs1402

theorem core_arithmetic_exists_lem_1352 : IsWittSubspaceEqPred590 := by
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
  obtain ⟨E, _, _, _, α, hα, mvpoly_poly_tot_deg_le_lem_206⟩ := (hD n F u hn).2.2.2
    (by rw [← sub_ne_zero, hsub]; exact pow_ne_zero _ two_ne_zero)
  obtain ⟨hfin, hsum⟩ := hP n F u (2 * n) hn (by omega) hint fun w hw => by
    rw [hsub]
    exact witt_subspace_eq_of_fin_place_lem_96 w n j hw
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log N / (n + 1) := ⟨_, rfl⟩
  have hd₀ : (0 : ℝ) < n + 1 := by positivity
  have hL₁ : |M| + B ≤ L := by
    rw [hL, le_div_iff₀' hd₀, Real.le_log_iff_exp_le (Nat.cast_pos.2 hN₀), hN]
    push_cast
    exact hj.le.trans (le_add_of_nonneg_left (by positivity))
  have matrix_linear_eq_lem_5150 : Real.exp L ^ (n + 1) = N := by
    rw [← Real.exp_nat_mul, hL, Nat.cast_succ, mul_div_cancel₀ _ hd₀.ne', Real.exp_log (Nat.cast_pos.2 hN₀)]
  have hM := abs_nonneg M
  have h_le_hyp_3772 := CoreArithmeticNs1402.finrank_le_lem_332 F E <| hH E _ α (Real.exp L) hint.algebraMap mvpoly_poly_tot_deg_le_lem_206
    (by linarith [Real.add_one_le_exp L]) fun v => by
      refine (pow_le_pow_iff_left₀ (Real.exp_pos L).le (apply_nonneg v _) n.succ_ne_zero).1 (le_of_eq ?_)
      rw [matrix_linear_eq_lem_5150, ← map_pow, ← map_pow, hu, map_natCast, v.map_natCast]
  rw [Real.log_exp] at h_le_hyp_3772
  rw [Nat.cast_succ, add_sub_cancel_right, ← hL] at hdisc
  have hr₁ : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have hr₂ : (finrank ℚ F : ℝ) ≤ n + 1 := by exact_mod_cast hr
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (2 * n : ℕ) := Real.log_natCast_nonneg _
  have h_prod_mem_hyp_4 : 0 ≤ B + n * Real.log 2 := by have := Real.log_pos one_lt_two; positivity
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : |M| ≤ n * L - B := by nlinarith
  refine ⟨F, E, _, inferInstance, _, inferInstance, inferInstance, mvpolyPolyAbsDef n u, α, hr, hα,
    by rw [artin_galois_eq_lem_2092, mvpoly_poly_tot_deg_le_lem_206], hfin, ?_, hsum.trans ?_, hdisc.trans ?_⟩
  · exact (le_abs_self M).trans (polynomial_rings_le_of_mvpoly_poly_lem_152.trans ((le_mul_of_one_le_left (hM.trans polynomial_rings_le_of_mvpoly_poly_lem_152) hr₁).trans h_le_hyp_3772))
  · exact mul_le_mul hr₂ (le_add_of_nonneg_right h_prod_mem_hyp_4) diff_on_diff_exists_lem_8 hd₀.le
  · have := mul_le_mul hr₂ (le_add_of_nonneg_left diff_on_diff_exists_lem_8) h_prod_mem_hyp_4 hd₀.le
    linarith

end Arithmetic2.MilnorWood.MatrixLinearNs1664
