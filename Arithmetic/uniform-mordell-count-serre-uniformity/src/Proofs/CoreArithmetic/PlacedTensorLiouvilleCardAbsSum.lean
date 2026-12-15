module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs2748

@[expose] public section

open Finset

namespace PlacedTensorLiouville

open CoreArithmeticNs552

namespace CoreArithmeticNs1708

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def IsCardAbsSumLePred2 (D : (CoreArithmeticNs2748 → Q) → ℚ) (Z : (CoreArithmeticNs2748 → Q) → ℤ) : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ :=
  ![(2 : ℚ) • D, fun z => coreArithmeticDef_1280 Q z - 2 * D z - 2 * Z z, fun z => 2 * Z z]

omit [DecidableEq Q] in
theorem abs_sum_le_lem_166 {T : (CoreArithmeticNs2748 → Q) → ℚ} {t : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ t) :
    ∑ z, |(T z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ 4 * t := by
  simpa using sum_le_card_nsmul univ _ t fun z _ => h z

theorem card_prop_of_abs_lem_4 (hQ : 2 ≤ Fintype.card Q) {K : ℕ} {D : (CoreArithmeticNs2748 → Q) → ℚ} {Z : (CoreArithmeticNs2748 → Q) → ℤ}
    (hE : ∀ z, |(coreArithmeticDef_1280 Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6)
    (hD : ∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) :
    MatrixLinearNs30 (IsCardAbsSumLePred2 D Z) (1 / Fintype.card Q) ((Fintype.card Q : ℝ) ^ (K + 7)) := by
  have hc : (2 : ℝ) ≤ Fintype.card Q := by exact_mod_cast hQ
  generalize h_eq_hyp_6320 : (Fintype.card Q : ℝ) = c at *
  have hc1 : 1 ≤ c := by linarith
  have hK : 1 ≤ c ^ K := one_le_pow₀ hc1
  have h_eq_hyp_6070 : c ^ 4 * (8 * c ^ K) ≤ c ^ (K + 7) := by
    have : 8 ≤ c ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hc 3)
    calc c ^ 4 * (8 * c ^ K) ≤ c ^ 4 * (c ^ 3 * c ^ K) := by gcongr
      _ = _ := by ring
  have hW : ∀ z, |(coreArithmeticDef_1280 Q z : ℝ)| ≤ 1 := fun z => by
    unfold coreArithmeticDef_1280
    split_ifs <;> simp
  refine ⟨funext fun z => ?_, fun z => ⟨Z z, rfl⟩, ?_, ?_, one_le_pow₀ hc1, ?_, ?_⟩
  · simp only [IsCardAbsSumLePred2, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · refine (abs_sum_le_lem_166 (t := 2 * (1 / c ^ 6)) fun z => ?_).trans ?_
    · have := abs_le.1 (hE z)
      simp only [IsCardAbsSumLePred2, Matrix.cons_val]
      push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [h_eq_hyp_6320]
      field_simp
      exact hc
  · exact (div_le_one (by linarith)).2 hc1
  · refine (abs_sum_le_lem_166 (t := 8 * c ^ K) fun z => ?_).trans (h_eq_hyp_6320 ▸ h_eq_hyp_6070)
    have := abs_le.1 (hD z)
    simp only [IsCardAbsSumLePred2, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
    push_cast
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine (abs_sum_le_lem_166 (t := 8 * c ^ K) fun z => ?_).trans (h_eq_hyp_6320 ▸ h_eq_hyp_6070)
    have h1 := abs_le.1 (hD z)
    have h2 := abs_le.1 (hW z)
    have h3 := abs_le.1 ((hE z).trans ((div_le_one (by positivity)).2 (one_le_pow₀ hc1)))
    simp only [IsCardAbsSumLePred2, Matrix.cons_val]
    push_cast
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem exp_le_lem_82 {c : ℝ} {K : ℕ} (hc : 2 * 3 ^ (2 * K + 1 + 2) ≤ c) :
    3 ^ (2 * K + 1 + 2) * (1 / c) ^ (2 * K + 1) * (c ^ K) ^ 2 ≤ 1 / 2 := by
  have h0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have : (1 / c) ^ (2 * K + 1) * (c ^ K) ^ 2 = 1 / c := by
    rw [one_div_pow, ← pow_mul, mul_comm K, pow_succ]
    field_simp
  rw [mul_assoc, this, mul_one_div, div_le_iff₀ h0]
  linarith

end CoreArithmeticNs1708

end PlacedTensorLiouville
