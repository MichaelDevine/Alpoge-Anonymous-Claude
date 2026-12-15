import Proofs.WittSubspace.MatrixLinearNs1664ProdEqNat

noncomputable section

open NumberField Module Polynomial

namespace Arithmetic2.MilnorWood.MatrixLinearNs1664
open MatrixLinearNs110

namespace CoreArithmeticNs2570

theorem mvpoly_poly_sum_exists_lem (n c : ℕ) : ∃ s : ℕ, 0 < s ∧ s ≤ (n + 1) * (c + (n + 1)) ^ n ∧
    s * c + (n + 1) ^ (n + 1) = (c + (n + 1)) ^ (n + 1) := by
  refine ⟨∑ i ∈ Finset.range (n + 1), (c + (n + 1)) ^ i * (n + 1) ^ (n + 1 - 1 - i),
    Finset.sum_pos (fun i _ => by positivity) Finset.nonempty_range_add_one, ?_, geom_sum₂_mul_add _ _ _⟩
  refine (Finset.sum_le_card_nsmul _ _ ((c + (n + 1)) ^ n) fun i hi => ?_).trans (by simp)
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (c + (n + 1)) ^ i * (n + 1) ^ (n + 1 - 1 - i) ≤ (c + (n + 1)) ^ i * (c + (n + 1)) ^ (n + 1 - 1 - i) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
    _ = (c + (n + 1)) ^ n := by rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_cancel' hi']

end CoreArithmeticNs2570

theorem discr_exists_lem_4 : IsWittSubspaceEqPred1204 := by
  intro discr height IsDisjointAbsPrimeEventuallyPred d hd
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 2 ≤ n := by omega
  obtain ⟨B, hB, h_le_hyp_3772⟩ := height n hn
  refine ⟨B + Real.log (2 * (n * (n + 1))), fun M => ?_⟩
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (max B (Real.exp (M + B))) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨s, hs, hsle, artin_galois_eq_lem_9628⟩ := CoreArithmeticNs2570.mvpoly_poly_sum_exists_lem n (2 ^ j)
  set u : ℕ := 2 ^ j + (n + 1) with hu
  have h_step_hyp_53842 : (2 : ℝ) ^ j ≤ u := by exact_mod_cast Nat.le_add_right _ _
  have h_ne_zero_hyp_2002 : B ≤ u := ((le_max_left _ _).trans hj.le).trans h_step_hyp_53842
  have hu0 : (0 : ℝ) < u := by linarith
  have diff_on_diff_exists_lem_8 : M + B ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr (((le_max_right _ _).trans hj.le).trans h_step_hyp_53842)
  have h_log_le_hyp_998 : 0 ≤ Real.log u := Real.log_natCast_nonneg u
  have hdiff : (u : ℚ) ^ (n + 1) - (n + 1) ^ (n + 1) = s * 2 ^ j := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast artin_galois_eq_lem_9628.symm
  obtain ⟨E, _, _, inst, α, hα, mvpoly_poly_tot_deg_le_lem_206⟩ := (discr n ℚ u (by omega)).2.2.2 (by
    rw [← sub_ne_zero, hdiff]
    positivity)
  rw [map_natCast] at mvpoly_poly_tot_deg_le_lem_206
  clear inst
  obtain ⟨hfin, hsum⟩ := IsDisjointAbsPrimeEventuallyPred n ℚ u (2 * (n * s)) (by omega) (by positivity) (isIntegral_natCast u) fun w hw => by
    rw [hdiff, ← mul_assoc, ← Nat.cast_mul]
    exact witt_subspace_eq_of_fin_place_lem_96 w _ j hw
  have hr : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hH : n * Real.log u - B ≤ diffHeight α / finrank ℚ E := by
    rw [le_div_iff₀' hr]
    exact h_le_hyp_3772 E u α u (isIntegral_natCast u) mvpoly_poly_tot_deg_le_lem_206 h_ne_zero_hyp_2002 fun v => by simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨E, inferInstance, inferInstance, mvpolyPolyAbsDef n u, α, hα, by rw [artin_galois_eq_lem_2092, map_natCast, mvpoly_poly_tot_deg_le_lem_206], hfin,
    by nlinarith, hsum.trans ?_⟩
  have hm : Real.log (2 * (n * s) : ℕ) ≤ Real.log (2 * (n * (n + 1))) + n * Real.log u := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : 2 * (n * s) ≤ 2 * (n * (n + 1)) * u ^ n := by
      rw [mul_assoc, mul_assoc]
      gcongr
    exact_mod_cast this
  rw [finrank_self, Nat.cast_one, one_mul]
  linarith

end Arithmetic2.MilnorWood.MatrixLinearNs1664
