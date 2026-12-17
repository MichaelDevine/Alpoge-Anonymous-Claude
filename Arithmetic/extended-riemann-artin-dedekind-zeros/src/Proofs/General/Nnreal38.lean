module
public import Proofs.ZMod.ZmodNnrealFinsetLe
public import Proofs.Measure.MeasureMatrixDetDefs4
public import Proofs.General.AuxIffLemmas2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem aux_lem_26703 {ω : AuxNs26} {S ζ : ℝ} {n Y N' : ℕ} [NeZero (Y * N')] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hS : 1 ≤ S) (h_step_13787 : S ^ 5 ≤ (Y : ℝ)) (h_step_12496 : ω.AuxNs397 Y ζ) (hζ : ζ ≤ 1)
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ)) :
    zmodDef_130 ω S n (auxDef_7976 Y N') (Y * N') Y := by
  have h_step_33655 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have h_step_33477 : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hS0 : (0 : ℝ) < S := by linarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨X, hX, hXe⟩ := zmod_eq_lem_213 hY hN (N' := N')
    exact ⟨X, hX, by simp [auxDef_7976, hXe]⟩
  · obtain ⟨g, hg₁, hg₂⟩ := aux_eq_lem_10394 hY hN (N' := N')
    exact ⟨g, by simpa [auxDef_7976] using hg₁, by simpa [auxDef_7976] using hg₂⟩
  · intro P hP
    obtain ⟨h_step_28053, h_step_43370⟩ := h_step_12496 P hP
    have hP2 : (P : ℝ) ≤ 2 * Y := by nlinarith
    have h_step_5230 : 0 < (P : ℕ) := P.2.pos
    refine ⟨?_, ?_⟩
    · intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    ·
      have h_step_43576 : ((P : ℕ) : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n :=
        pow_le_pow_left₀ (by positivity) hP2 n
      have h_step_10908 : (1 : ℝ) ≤ 2 * Y := by linarith
      have h_step_23624 : ((Y * N' : ℕ) : ℝ) = (Y : ℝ) * N' := by push_cast; ring
      have hN' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := h_step_23624 ▸ hq
      have h_step_7190 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
      have h_step_2030 : (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 ≤ (Y : ℝ) * N' := by rw [← pow_add]; exact hN'
      have hmN : (P : ℕ) ^ n ≤ N' := by
        have h1 : (2 * (Y : ℝ)) ^ n * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (Y : ℝ) ≤ 2 * Y := by linarith
            _ = (2 * (Y : ℝ)) ^ 1 := (pow_one _).symm
            _ ≤ (2 * (Y : ℝ)) ^ 6 := pow_le_pow_right₀ h_step_10908 (by norm_num)
        have h2 : (2 * (Y : ℝ)) ^ n ≤ N' := by
          have := h1.trans h_step_2030
          nlinarith
        exact_mod_cast h_step_43576.trans h2
      obtain ⟨E₁, E₂, hU, hI, he₁, he₂⟩ := zmod_le_lem_15 (m := (P : ℕ) ^ n) hY hN
        (Nat.one_le_pow _ _ h_step_5230) hmN (N' := N')
      have h_step_1806 : 2 * (((P : ℕ) ^ n : ℕ) : ℝ) / N' ≤ aux_sym_358 S := by
        have h_step_21643 : S ^ 20 ≤ (Y : ℝ) ^ 5 := by
          calc S ^ 20 ≤ S ^ 25 := pow_le_pow_right₀ hS (by norm_num)
            _ = (S ^ 5) ^ 5 := by ring
            _ ≤ (Y : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h_step_13787 5
        have hA : 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 ≤ N' := by
          have h_step_504 : (2 * (Y : ℝ)) ^ 6 = 64 * Y ^ 6 := by ring
          rw [h_step_504] at h_step_2030
          nlinarith [pow_pos h_step_33655 5, pow_pos (show (0:ℝ) < 2 * Y by linarith) n]
        rw [aux_sym_358, div_le_iff₀ h_step_7190]
        push_cast
        rw [inv_pow]
        calc 2 * ((P : ℕ) : ℝ) ^ n ≤ 2 * (2 * (Y : ℝ)) ^ n := by linarith
          _ ≤ (S ^ 20)⁻¹ * N' := by
            rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
            calc 2 * (2 * (Y : ℝ)) ^ n * S ^ 20 ≤ 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 :=
                  mul_le_mul_of_nonneg_left h_step_21643 (by positivity)
              _ ≤ N' := hA
      refine ⟨![E₁, E₂], ⟨aux_iff_lem_313.2 hU, ?_⟩, by simpa [auxDef_7976] using hI⟩
      intro α
      fin_cases α
      · simpa [auxDef_7976] using he₁.trans (by exact_mod_cast h_step_1806)
      · simpa [auxDef_7976] using he₂.trans (by exact_mod_cast h_step_1806)

end aux_sym_9833
