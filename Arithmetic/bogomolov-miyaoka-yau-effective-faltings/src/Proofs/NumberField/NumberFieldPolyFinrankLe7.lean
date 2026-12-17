import Proofs.NumberField.NumberFieldPlacePolyEq9

noncomputable section

open NumberField Module Polynomial

namespace aux_sym_5167.aux_sym_7962.aux_sym_6479
open aux_sym_279

namespace AuxNs4397

theorem aux_lem_346 (n c : ℕ) : ∃ s : ℕ, 0 < s ∧ s ≤ (n + 1) * (c + (n + 1)) ^ n ∧
    s * c + (n + 1) ^ (n + 1) = (c + (n + 1)) ^ (n + 1) := by
  refine ⟨∑ i ∈ Finset.range (n + 1), (c + (n + 1)) ^ i * (n + 1) ^ (n + 1 - 1 - i),
    Finset.sum_pos (fun i _ => by positivity) Finset.nonempty_range_add_one, ?_, geom_sum₂_mul_add _ _ _⟩
  refine (Finset.sum_le_card_nsmul _ _ ((c + (n + 1)) ^ n) fun i hi => ?_).trans (by simp)
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (c + (n + 1)) ^ i * (n + 1) ^ (n + 1 - 1 - i) ≤ (c + (n + 1)) ^ i * (c + (n + 1)) ^ (n + 1 - 1 - i) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
    _ = (c + (n + 1)) ^ n := by rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_cancel' hi']

end AuxNs4397

theorem aux_lem_13699 : auxDef_10584 := by
  intro discr height aux_sym_5528 d hd
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 2 ≤ n := by omega
  obtain ⟨B, hB, h_step_13691⟩ := height n hn
  refine ⟨B + Real.log (2 * (n * (n + 1))), fun M => ?_⟩
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (max B (Real.exp (M + B))) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨s, hs, hsle, aux_sym_10045⟩ := AuxNs4397.aux_lem_346 n (2 ^ j)
  set u : ℕ := 2 ^ j + (n + 1) with hu
  have h_step_47659 : (2 : ℝ) ^ j ≤ u := by exact_mod_cast Nat.le_add_right _ _
  have h_step_53770 : B ≤ u := ((le_max_left _ _).trans hj.le).trans h_step_47659
  have hu0 : (0 : ℝ) < u := by linarith
  have aux_sym_5417 : M + B ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr (((le_max_right _ _).trans hj.le).trans h_step_47659)
  have h_step_46413 : 0 ≤ Real.log u := Real.log_natCast_nonneg u
  have hdiff : (u : ℚ) ^ (n + 1) - (n + 1) ^ (n + 1) = s * 2 ^ j := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast aux_sym_10045.symm
  obtain ⟨E, _, _, inst, α, hα, aux_sym_8200⟩ := (discr n ℚ u (by omega)).2.2.2 (by
    rw [← sub_ne_zero, hdiff]
    positivity)
  rw [map_natCast] at aux_sym_8200
  clear inst
  obtain ⟨hfin, hsum⟩ := aux_sym_5528 n ℚ u (2 * (n * s)) (by omega) (by positivity) (isIntegral_natCast u) fun w hw => by
    rw [hdiff, ← mul_assoc, ← Nat.cast_mul]
    exact eq_of_place_lem_98 w _ j hw
  have hr : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hH : n * Real.log u - B ≤ diffHeight_2 α / finrank ℚ E := by
    rw [le_div_iff₀' hr]
    exact h_step_13691 E u α u (isIntegral_natCast u) aux_sym_8200 h_step_53770 fun v => by simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨E, inferInstance, inferInstance, aux_sym_104 n u, α, hα, by rw [aux_eq_lem_3452, map_natCast, aux_sym_8200], hfin,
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

end aux_sym_5167.aux_sym_7962.aux_sym_6479
