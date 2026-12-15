module
public import Proofs.CoreArithmetic.ModularFormCoeffEq258
public import Proofs.CoreArithmetic.ModularFormProd136

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

private lemma core_arithmetic_mem_of_coeff_lem_2 {p : PowerSeries ℂ}
    (h : ∀ n, ∃ z : ℤ, p.coeff n = z) :
    p ∈ (PowerSeries.map (Int.castRingHom ℂ)).range :=
  ⟨PowerSeries.mk fun n ↦ (h n).choose, by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact (h n).choose_spec.symm⟩

private lemma coeff_eq_lem_666 {p : PowerSeries ℂ}
    (h : p ∈ (PowerSeries.map (Int.castRingHom ℂ)).range) (n : ℕ) : ∃ z : ℤ, p.coeff n = z := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨q.coeff n, by simp⟩

theorem discr_coeff_exists_lem {m i : ℕ} (hi : i ≤ m) :
    ∃ B : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ),
      (∀ τ, B τ = ModularForm.discriminant τ ^ i * E₄ τ ^ (3 * (m - i))) ∧
      (∀ n, ∃ z : ℤ, (qExpansion 1 B).coeff n = z) ∧ (∀ n < i, (qExpansion 1 B).coeff n = 0) ∧
      (qExpansion 1 B).coeff i = 1 := by
  have hw : ((i : ℕ) : ℤ) * 12 + ((3 * (m - i) : ℕ) : ℤ) * 4 = ((12 * m : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hi]
    ring
  let D : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
  have hq : qExpansion 1 (mcast hw ((D.pow i).mul (E₄.pow (3 * (m - i))))) =
      qExpansion 1 ModularForm.discriminant ^ i * qExpansion 1 E₄ ^ (3 * (m - i)) := by
    rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    rfl
  refine ⟨mcast hw ((D.pow i).mul (E₄.pow (3 * (m - i)))), fun τ ↦ ?_, ?_⟩
  · simp only [D, coe_mcast, coe_mul, coe_pow, Pi.mul_apply, Pi.pow_apply]
    rfl
  rw [hq]
  set h_step_hyp_62858 := qExpansion 1 ModularForm.discriminant with h_le_hyp_12776
  set h_step_hyp_49130 := qExpansion 1 E₄ with h_ne_zero_hyp_1862
  have hD0 : h_step_hyp_62858.coeff 0 = 0 :=
    PowerSeries.coeff_of_lt_order 0 (by rw [h_le_hyp_12776, discriminant_qExpansion_order]; norm_num)
  have h_step_hyp_4904 : h_step_hyp_49130.coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
  set r := PowerSeries.mk fun n ↦ h_step_hyp_62858.coeff (n + 1) with hr
  have h_le_hyp_5952 : h_step_hyp_62858 = PowerSeries.X * r := by
    ext n
    rcases n with _ | n
    · simp [hD0]
    · simp [r, PowerSeries.coeff_succ_X_mul]
  have hr0 : r.coeff 0 = 1 := by simpa [r] using discriminant_qExpansion_coeff_one
  have hs0 : (r ^ i * h_step_hyp_49130 ^ (3 * (m - i))).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hr0 h_step_hyp_4904 ⊢
    simp [map_mul, map_pow, hr0, h_step_hyp_4904]
  have hX : h_step_hyp_62858 ^ i * h_step_hyp_49130 ^ (3 * (m - i)) = PowerSeries.X ^ i * (r ^ i * h_step_hyp_49130 ^ (3 * (m - i))) := by
    rw [h_le_hyp_5952, mul_pow, mul_assoc]
  refine ⟨coeff_eq_lem_666 ?_, fun n hn ↦ ?_, ?_⟩
  · exact Subring.mul_mem _ (Subring.pow_mem _ (core_arithmetic_mem_of_coeff_lem_2
      discr_coeff_eq_lem_2) _) (Subring.pow_mem _
      (core_arithmetic_mem_of_coeff_lem_2 coeff_eq_lem_258) _)
  · rw [hX, PowerSeries.coeff_X_pow_mul']
    simp [Nat.not_le.mpr hn]
  · rw [hX, PowerSeries.coeff_X_pow_mul']
    simpa using hs0

end ModularForm
