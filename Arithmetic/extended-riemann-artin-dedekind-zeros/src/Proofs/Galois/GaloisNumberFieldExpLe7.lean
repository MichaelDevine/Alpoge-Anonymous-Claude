module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Finset.LogFinsetCardNonempty

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs3196

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_8432 {x : ℝ} (hx : 2 ≤ x) : (x + 1) * x ≤ x ^ 6 := by
  have h4 : (2 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
  have aux_sym_10106 : x ^ 6 = x ^ 4 * x ^ 2 := by ring
  nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg x)]

theorem log_lem_12 (β₀ A a : ℝ) (K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 c : ℕ) (B : ℝ) : ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
      3 * Real.log AuxStruct101.sc.lo + Real.log Q + AuxStruct101.sc.n * R.aux_sym_3124 * (((AuxStruct101.K + 2 : ℕ) : ℝ) + 4) ≤
        Real.log AuxStruct101.x ^ 2 := by
  refine ⟨max 2 (Real.exp (3 * |B| + Real.log K₀ + 1)), ?_⟩
  intro AuxStruct101 R hx
  have hx2 : (2 : ℝ) ≤ AuxStruct101.x := (le_max_left _ _).trans hx
  have hx0 : 0 < AuxStruct101.x := by linarith
  have hl : 3 * |B| + Real.log K₀ + 1 ≤ Real.log AuxStruct101.x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact (le_max_right _ _).trans hx
  have hK₀ : 0 ≤ Real.log (K₀ : ℝ) := Real.log_natCast_nonneg K₀
  have hB : 0 ≤ |B| := abs_nonneg B
  have aux_sym_2961 : 1 ≤ Real.log AuxStruct101.x := by linarith
  have hs := AuxStruct101.aux_sym_4392
  have hT : (100 : ℝ) ≤ AuxStruct101.sc.T := AuxStruct101.sc.aux_sym_5686
  have hh : 1 ≤ AuxStruct101.h := by
    have : (1 : ℝ) ≤ AuxStruct101.sc.T ^ c := one_le_pow₀ (by linarith)
    linarith [hs.fld_2143]
  have h_step_11548 : 1 ≤ AuxStruct101.sc.lo := by
    have : (1 : ℝ) ≤ (AuxStruct101.h * AuxStruct101.sc.T) ^ c := one_le_pow₀ (by nlinarith)
    linarith [hs.aux_sym_4805]
  have hlo : Real.log AuxStruct101.sc.lo ≤ |B| * Real.log AuxStruct101.x :=
    calc Real.log AuxStruct101.sc.lo ≤ Real.log AuxStruct101.sc.Y := Real.log_le_log (by linarith) AuxStruct101.sc.aux_le_lem_5434
      _ ≤ B * Real.log AuxStruct101.x := hs.log_fld_51
      _ ≤ |B| * Real.log AuxStruct101.x := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
  have hQ : Real.log (Q : ℝ) ≤ Real.log (K₀ : ℝ) := by
    have h5 : (5 : ℝ) ≤ Q := by exact_mod_cast R.fld_645
    exact Real.log_le_log (by linarith) (by exact_mod_cast R.fld_1327)
  have hη : 0 < AuxStruct101.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) AuxStruct101.fld_2507
  have h_step_42876 : 0 ≤ R.aux_sym_3124 := div_nonneg hη.le (Nat.cast_nonneg _)
  have h_step_20624 : R.aux_sym_3124 ≤ AuxStruct101.η * (AuxStruct101.x ^ 6)⁻¹ := by
    have h := R.fld_60
    rw [Real.rpow_neg hx0.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hn : (AuxStruct101.sc.n : ℝ) ≤ AuxStruct101.x + 1 := by
    rw [hs.n_eq]
    exact (Nat.ceil_lt_add_one hx0.le).le
  have h_step_27655 : (AuxStruct101.K : ℝ) * AuxStruct101.η = Real.log AuxStruct101.x := AuxStruct101.aux_sym_8422
  have h_step_45079 : AuxStruct101.η ≤ 1 / 50 := AuxStruct101.fld_1681
  have h_step_15339 : 0 < AuxStruct101.x ^ 6 := by positivity
  have aux_sym_5417 : Real.log AuxStruct101.x + 1 ≤ AuxStruct101.x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have h3 : (AuxStruct101.sc.n : ℝ) * R.aux_sym_3124 * (((AuxStruct101.K + 2 : ℕ) : ℝ) + 4) ≤ 1 := by
    push_cast
    have h_step_16383 : 0 ≤ (AuxStruct101.K : ℝ) + 2 + 4 := by positivity
    have aux_sym_6672 : (AuxStruct101.sc.n : ℝ) * R.aux_sym_3124 ≤ (AuxStruct101.x + 1) * (AuxStruct101.η * (AuxStruct101.x ^ 6)⁻¹) :=
      mul_le_mul hn h_step_20624 h_step_42876 (by linarith)
    calc (AuxStruct101.sc.n : ℝ) * R.aux_sym_3124 * ((AuxStruct101.K : ℝ) + 2 + 4)
        ≤ (AuxStruct101.x + 1) * (AuxStruct101.η * (AuxStruct101.x ^ 6)⁻¹) * ((AuxStruct101.K : ℝ) + 2 + 4) :=
          mul_le_mul_of_nonneg_right aux_sym_6672 h_step_16383
      _ = (AuxStruct101.x + 1) * ((AuxStruct101.K : ℝ) * AuxStruct101.η + 6 * AuxStruct101.η) * (AuxStruct101.x ^ 6)⁻¹ := by ring
      _ ≤ (AuxStruct101.x + 1) * AuxStruct101.x * (AuxStruct101.x ^ 6)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 h_step_15339.le)
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [h_step_27655]
          linarith
      _ ≤ 1 := by
          rw [← div_eq_mul_inv]
          exact (div_le_one h_step_15339).2 (aux_le_lem_8432 hx2)
  have h4 : 3 * |B| * Real.log AuxStruct101.x + Real.log K₀ + 1 ≤ Real.log AuxStruct101.x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ Real.log AuxStruct101.x),
      mul_nonneg (sub_nonneg.2 aux_sym_2961) (by linarith : (0 : ℝ) ≤ Real.log K₀ + 1)]
  nlinarith

end aux_sym_10207.AuxNs3196
