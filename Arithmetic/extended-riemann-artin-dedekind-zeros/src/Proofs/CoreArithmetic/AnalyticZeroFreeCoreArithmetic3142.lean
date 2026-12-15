module
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNs228
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticIff

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem core_arithmetic_prop_lem_3142 {ω : ConvexMeasureNs10} {S ζ : ℝ} {n Y N' : ℕ} [NeZero (Y * N')] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hS : 1 ≤ S) (h_sum_eq_hyp_14 : S ^ 5 ≤ (Y : ℝ)) (h_step_hyp_14172 : ω.CoreArithmeticNs198 Y ζ) (hζ : ζ ≤ 1)
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ)) :
    IsZmodExistsPred4 ω S n (coreArithmeticDef_1686 Y N') (Y * N') Y := by
  have h_mem_hyp_2608 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have h_mem_hyp_2592 : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hS0 : (0 : ℝ) < S := by linarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨X, hX, hXe⟩ := zmod_eq_lem_950 hY hN (N' := N')
    exact ⟨X, hX, by simp [coreArithmeticDef_1686, hXe]⟩
  · obtain ⟨g, hg₁, hg₂⟩ := combinatorics_graph_eq_lem_3894 hY hN (N' := N')
    exact ⟨g, by simpa [coreArithmeticDef_1686] using hg₁, by simpa [coreArithmeticDef_1686] using hg₂⟩
  · intro P hP
    obtain ⟨h_step_hyp_31808, h_step_hyp_49020⟩ := h_step_hyp_14172 P hP
    have hP2 : (P : ℝ) ≤ 2 * Y := by nlinarith
    have h_lt_hyp_200 : 0 < (P : ℕ) := P.2.pos
    refine ⟨?_, ?_⟩
    · intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    ·
      have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n :=
        pow_le_pow_left₀ (by positivity) hP2 n
      have h_lt_hyp_424 : (1 : ℝ) ≤ 2 * Y := by linarith
      have h_dvd_hyp_110 : ((Y * N' : ℕ) : ℝ) = (Y : ℝ) * N' := by push_cast; ring
      have hN' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := h_dvd_hyp_110 ▸ hq
      have h_le_hyp_1950 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
      have h_eq_hyp_322 : (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 ≤ (Y : ℝ) * N' := by rw [← pow_add]; exact hN'
      have hmN : (P : ℕ) ^ n ≤ N' := by
        have h1 : (2 * (Y : ℝ)) ^ n * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (Y : ℝ) ≤ 2 * Y := by linarith
            _ = (2 * (Y : ℝ)) ^ 1 := (pow_one _).symm
            _ ≤ (2 * (Y : ℝ)) ^ 6 := pow_le_pow_right₀ h_lt_hyp_424 (by norm_num)
        have h2 : (2 * (Y : ℝ)) ^ n ≤ N' := by
          have := h1.trans h_eq_hyp_322
          nlinarith
        exact_mod_cast h_mem_hyp_3346.trans h2
      obtain ⟨E₁, E₂, hU, hI, he₁, he₂⟩ := zmod_ne_lem_28 (m := (P : ℕ) ^ n) hY hN
        (Nat.one_le_pow _ _ h_lt_hyp_200) hmN (N' := N')
      have h_sum_hyp_8 : 2 * (((P : ℕ) ^ n : ℕ) : ℝ) / N' ≤ tau_2 S := by
        have h_le_hyp_6028 : S ^ 20 ≤ (Y : ℝ) ^ 5 := by
          calc S ^ 20 ≤ S ^ 25 := pow_le_pow_right₀ hS (by norm_num)
            _ = (S ^ 5) ^ 5 := by ring
            _ ≤ (Y : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h_sum_eq_hyp_14 5
        have hA : 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 ≤ N' := by
          have h_le_hyp_118 : (2 * (Y : ℝ)) ^ 6 = 64 * Y ^ 6 := by ring
          rw [h_le_hyp_118] at h_eq_hyp_322
          nlinarith [pow_pos h_mem_hyp_2608 5, pow_pos (show (0:ℝ) < 2 * Y by linarith) n]
        rw [tau_2, div_le_iff₀ h_le_hyp_1950]
        push_cast
        rw [inv_pow]
        calc 2 * ((P : ℕ) : ℝ) ^ n ≤ 2 * (2 * (Y : ℝ)) ^ n := by linarith
          _ ≤ (S ^ 20)⁻¹ * N' := by
            rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
            calc 2 * (2 * (Y : ℝ)) ^ n * S ^ 20 ≤ 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 :=
                  mul_le_mul_of_nonneg_left h_le_hyp_6028 (by positivity)
              _ ≤ N' := hA
      refine ⟨![E₁, E₂], ⟨core_arithmetic_iff_lem_186.2 hU, ?_⟩, by simpa [coreArithmeticDef_1686] using hI⟩
      intro α
      fin_cases α
      · simpa [coreArithmeticDef_1686] using he₁.trans (by exact_mod_cast h_sum_hyp_8)
      · simpa [coreArithmeticDef_1686] using he₂.trans (by exact_mod_cast h_sum_hyp_8)

end AnalyticZeroFree
