module
public import Proofs.AbelianHeights.CorollariesNumberFieldTwoCubic

public section

noncomputable section

namespace Corollaries

open Real

private theorem abs_ne_zero_lem_244 (α β : ℝ) (hβ : β ≠ 0) :
    ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ ((m : ℝ) + n * α) ^ 2 + (n * β) ^ 2 ≤ 2 * |β| := by
  have hb : 0 < |β| := abs_pos.mpr hβ
  rcases le_or_gt 1 |β| with h1 | h1
  · exact ⟨1, 0, Or.inl one_ne_zero, by norm_num; linarith⟩
  set s := √|β| with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hb
  have hss : s ^ 2 = |β| := Real.sq_sqrt hb.le
  have hs1 : s < 1 := by
    rw [hs, Real.sqrt_lt' one_pos]; simpa using h1
  set Q : ℕ := ⌊s⁻¹⌋₊ with hQ
  have h_lt_hyp_742 : 0 < Q := by
    rw [hQ, Nat.floor_pos]; exact (one_le_inv₀ hs0).mpr hs1.le
  have h_mem_hyp_1032 : (Q : ℝ) * s ≤ 1 := by
    have := Nat.floor_le (inv_nonneg.mpr hs0.le) (a := s⁻¹)
    rw [← hQ] at this
    calc (Q : ℝ) * s ≤ s⁻¹ * s := by gcongr
      _ = 1 := inv_mul_cancel₀ hs0.ne'
  have h_lt_hyp_1106 : 1 < ((Q : ℝ) + 1) * s := by
    have := Nat.lt_floor_add_one s⁻¹
    rw [← hQ] at this
    calc (1 : ℝ) = s⁻¹ * s := (inv_mul_cancel₀ hs0.ne').symm
      _ < ((Q : ℝ) + 1) * s := by gcongr
  obtain ⟨j, k, core_arithmetic_exists_lem_758, h_log_le_hyp_818, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α h_lt_hyp_742
  refine ⟨-j, k, Or.inr core_arithmetic_exists_lem_758.ne', ?_⟩
  have h_step_hyp_9322 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  have h_eq_hyp_8490 : ((-j : ℤ) + (k : ℝ) * α) ^ 2 ≤ s ^ 2 := by
    have hlt : 1 / ((Q : ℝ) + 1) < s := by
      rw [div_lt_iff₀ h_step_hyp_9322]; linarith
    have habs : |((-j : ℤ) : ℝ) + (k : ℝ) * α| ≤ s := by
      have : ((-j : ℤ) : ℝ) + (k : ℝ) * α = (k : ℝ) * α - j := by push_cast; ring
      rw [this]; linarith
    calc ((-j : ℤ) + (k : ℝ) * α) ^ 2 = |((-j : ℤ) : ℝ) + (k : ℝ) * α| ^ 2 := (sq_abs _).symm
      _ ≤ s ^ 2 := by gcongr
  have h2' : ((k : ℝ) * β) ^ 2 ≤ s ^ 2 := by
    have hk : (k : ℝ) ≤ Q := by exact_mod_cast h_log_le_hyp_818
    have h_le_hyp_568 : (0 : ℝ) ≤ k := by exact_mod_cast core_arithmetic_exists_lem_758.le
    have abs_eq_lem_1206 : (k : ℝ) * |β| ≤ s := by
      calc (k : ℝ) * |β| = (k : ℝ) * s * s := by rw [mul_assoc, ← sq, hss]
        _ ≤ Q * s * s := by gcongr
        _ ≤ 1 * s := by gcongr
        _ = s := one_mul s
    calc ((k : ℝ) * β) ^ 2 = ((k : ℝ) * |β|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
      _ ≤ s ^ 2 := by gcongr
  rw [← hss]; linarith

private theorem norm_exists_lem_138 (L : PeriodPair) :
    ∃ v ∈ L.lattice, v ≠ 0 ∧ ‖v‖ ^ 2 ≤ 2 * absDef_354 L := by
  have hω₁ : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  set z := L.ω₂ / L.ω₁ with hz
  have hω₂ : L.ω₂ = z * L.ω₁ := by rw [hz, div_mul_cancel₀ _ hω₁]
  have core_arithmetic_eq_of_has_deriv_lem : z.im ≠ 0 := by
    intro h0
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    have := (LinearIndependent.pair_iff.mp L.indep) z.re (-1) (by
      rw [hω₂, hzr]; simp [Complex.real_smul])
    norm_num at this
  obtain ⟨m, n, hmn, hle⟩ := abs_ne_zero_lem_244 z.re z.im core_arithmetic_eq_of_has_deriv_lem
  have core_arithmetic_eq_lem_15176 : (m : ℂ) * L.ω₁ + n * L.ω₂ = ((m : ℂ) + n * z) * L.ω₁ := by rw [hω₂]; ring
  have core_arithmetic_eq_of_has_deriv_lem_2 : ((m : ℂ) + n * z).re = (m : ℝ) + n * z.re := by simp
  have hIm : ((m : ℂ) + n * z).im = n * z.im := by simp
  have h_step_hyp_2292 : absDef_354 L = |z.im| * Complex.normSq L.ω₁ := by
    have : (L.ω₁ * (starRingEnd ℂ) L.ω₂).im = -(z.im * Complex.normSq L.ω₁) := by
      rw [hω₂]; simp [Complex.normSq_apply, Complex.mul_im, Complex.mul_re]; ring
    rw [absDef_354, this, abs_neg, abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
  refine ⟨(m : ℂ) * L.ω₁ + n * L.ω₂, L.mem_lattice.mpr ⟨m, n, rfl⟩, ?_, ?_⟩
  · rw [core_arithmetic_eq_lem_15176]
    refine mul_ne_zero (fun h ↦ ?_) hω₁
    have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    rw [hIm, Complex.zero_im] at h1
    rw [core_arithmetic_eq_of_has_deriv_lem_2, Complex.zero_re] at h2
    have hn : (n : ℝ) = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h core_arithmetic_eq_of_has_deriv_lem
    have hm : (m : ℝ) = 0 := by rw [hn] at h2; simpa using h2
    rcases hmn with h | h
    · exact h (by exact_mod_cast hm)
    · exact h (by exact_mod_cast hn)
  · rw [core_arithmetic_eq_lem_15176, norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, core_arithmetic_eq_of_has_deriv_lem_2, hIm,
      h_step_hyp_2292]
    have := Complex.normSq_nonneg L.ω₁
    nlinarith

theorem matrix_linear_eq_lem_4932 : IsAbelianHeightsEqPred398 := by
  intro hS W L hL
  obtain ⟨v, h_step_hyp_16782, abs_sum_le_lem_246, h_step_hyp_13546⟩ := norm_exists_lem_138 L
  have hsize : 0 ≤ normDef W := le_max_of_le_left (by positivity)
  have hρ := hS W L hL v h_step_hyp_16782 abs_sum_le_lem_246
  have hsq : normDef W ^ (-(1 / 6 : ℝ)) = (normDef W ^ (-(1 / 12 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsize]; norm_num
  have h0 : 0 ≤ normDef W ^ (-(1 / 12 : ℝ)) := Real.rpow_nonneg hsize _
  have : (normDef W ^ (-(1 / 12 : ℝ))) ^ 2 ≤ ‖v‖ ^ 2 := by gcongr
  rw [hsq]; linarith

end Corollaries
