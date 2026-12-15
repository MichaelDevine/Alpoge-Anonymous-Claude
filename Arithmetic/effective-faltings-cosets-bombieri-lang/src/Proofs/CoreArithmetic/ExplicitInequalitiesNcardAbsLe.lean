module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCombinatoricsGraphNs1026
public import Proofs.CoreArithmetic.CoreArithmeticNs1844PrimeLePred76

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

namespace CoreArithmeticNs1200

theorem ncard_abs_le_lem_50 (hper : CombinatoricsGraphNs1026) (h_step_hyp_6094 : IsCoreArithmeticIffPred58)
    (hdiff : IsSqrtNcardAbsLePred) {g j z N : ℕ} (hg : 1 ≤ g) (hz : z = 8 * (g + 1) * (j + 1) + 1)
    (hMN : 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g ≤ N) (h_dvd_hyp_110 : 8 * (j + 1) * z.factorial ^ 2 ≤ N) :
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ IsAbsLePred136 m = g}.ncard : ℝ) / N -
        ({m : ℕ | m < z.factorial ^ 2 ∧ IsCoreArithmeticLePred280 z g m}.ncard : ℝ) / (z.factorial ^ 2 : ℕ)| ≤
      1 / (2 * ((j : ℝ) + 1)) := by
  have polynomial_rings_eq_lem_1442 : 0 < z.factorial ^ 2 := by positivity
  have h_le_hyp_1950 : (0 : ℝ) < N := by
    have : 0 < N := lt_of_lt_of_le (by positivity) h_dvd_hyp_110
    exact_mod_cast this
  have h_le_hyp_4956 : 8 * ((j : ℝ) + 1) * ((z.factorial ^ 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast h_dvd_hyp_110
  have h_mem_hyp_2100 : (z : ℝ) = 8 * ((g : ℝ) + 1) * ((j : ℝ) + 1) + 1 := by rw [hz]; push_cast; ring
  have hcb := CoreArithmeticNs2894.card_le_lem_214 (g := g) (z := z) (M := 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1)
    (N := N) (η := 1 / (4 * ((j : ℝ) + 1))) (by positivity)
    (by rw [h_mem_hyp_2100]; field_simp; nlinarith)
    (by push_cast; field_simp; nlinarith) hMN
  have artin_galois_eq_lem_3870 := hdiff z g N (by omega) hg
  have hpc := hper (IsCoreArithmeticLePred280 z g) _ polynomial_rings_eq_lem_1442 (fun m => h_step_hyp_6094 z g m) N
  have h_step_hyp_16228 : (0 : ℝ) < ((z.factorial ^ 2 : ℕ) : ℝ) := by exact_mod_cast polynomial_rings_eq_lem_1442
  generalize ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ IsAbsLePred136 m = g}.ncard : ℝ) = a at *
  generalize ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ IsCoreArithmeticLePred280 z g m}.ncard : ℝ) = b at *
  generalize ({m : ℕ | m < z.factorial ^ 2 ∧ IsCoreArithmeticLePred280 z g m}.ncard : ℝ) = c at *
  generalize ((z.factorial ^ 2 : ℕ) : ℝ) = q at *
  have h_exp_le_hyp_150 : 2 * q ≤ 1 / (4 * ((j : ℝ) + 1)) * N := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; nlinarith
  have h_le_hyp_7034 : |a - c / q * N| ≤ 1 / (2 * ((j : ℝ) + 1)) * N := by
    calc |a - c / q * N| ≤ |a - b| + |b - c / q * N| := abs_sub_le a b _
      _ ≤ 1 / (4 * ((j : ℝ) + 1)) * N + 1 / (4 * ((j : ℝ) + 1)) * N := by linarith
      _ = 1 / (2 * ((j : ℝ) + 1)) * N := by field_simp; ring
  have e : a / N - c / q = (a - c / q * N) / N := by field_simp
  rw [e, abs_div, abs_of_pos h_le_hyp_1950, div_le_iff₀ h_le_hyp_1950]
  exact h_le_hyp_7034

end CoreArithmeticNs1200

open CoreArithmeticNs1200 in
theorem core_arithmetic_le_lem_688 : CoreArithmeticNs1200 := by
  intro hper h_step_hyp_6094 hdiff g hg j N N' hN hN'
  have hM : ∀ {N}, coreArithmeticDef_1486 g j ≤ N → 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g ≤ N :=
    fun h => by unfold coreArithmeticDef_1486 at h; omega
  have hq : ∀ {N}, coreArithmeticDef_1486 g j ≤ N → 8 * (j + 1) * (8 * (g + 1) * (j + 1) + 1).factorial ^ 2 ≤ N :=
    fun h => by unfold coreArithmeticDef_1486 at h; omega
  have h1 := ncard_abs_le_lem_50 hper h_step_hyp_6094 hdiff hg rfl (hM hN) (hq hN)
  have h2 := ncard_abs_le_lem_50 hper h_step_hyp_6094 hdiff hg rfl (hM hN') (hq hN')
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) := by
        rw [abs_sub_comm] at h2; exact add_le_add h1 h2
    _ = 1 / ((j : ℝ) + 1) := by field_simp; ring

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
