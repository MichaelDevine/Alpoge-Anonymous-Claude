module
public import Proofs.NumberField.NumberFieldValuationMatrix4

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma complex_eq_zero_lem_12 (U : SL(2, ℤ)) (z : ℍ) (h : U • z = z) :
    ((U.1 1 0 : ℤ) : ℂ) * (z : ℂ) ^ 2 + ((U.1 1 1 - U.1 0 0 : ℤ) : ℂ) * z - ((U.1 0 1 : ℤ) : ℂ) = 0 := by
  have h1 := congrArg (fun w : ℍ => (w : ℂ)) h
  simp only [coe_specialLinearGroup_apply, algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    at h1
  have hd : ((U.1 1 0 : ℤ) : ℂ) * z + ((U.1 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro hd
    rw [hd, div_zero] at h1
    exact z.ne_zero h1.symm
  rw [div_eq_iff hd] at h1
  push_cast
  linear_combination -h1

private lemma aux_eq_lem_14412 (U : SL(2, ℤ)) (h_step_42554 : U.1 1 0 = 0) (aux_sym_3145 : U.1 0 1 = 0)
    (h_step_11541 : U.1 1 1 = U.1 0 0) : U.1 = U.1 0 0 • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h_step_42554, aux_sym_3145, h_step_11541]

theorem trace_ne_zero_lem_2 (c : ℕ) (U : SL(2, ℤ)) (hU : U • complexDef_102 c = complexDef_102 c)
    (hns : ∀ s : ℤ, U.1 ≠ s • 1) :
    (c = 0 → U.1.trace = 1 ∨ U.1.trace = -1) ∧ (c ≠ 0 → U.1.trace = 0) := by
  have hq := complex_eq_zero_lem_12 U _ hU
  have aux_sym_6395 : U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0 = 1 := by
    have := U.2
    rwa [Matrix.det_fin_two] at this
  have aux_sym_9897 := fun h_step_42554 aux_sym_3145 h_step_11541 => hns _ (aux_eq_lem_14412 U h_step_42554 aux_sym_3145 h_step_11541)
  rw [Matrix.trace_fin_two]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hz : ((complexDef_102 c : ℍ) : ℂ) = -1 / 2 + ((√3 / 2 : ℝ) : ℂ) * Complex.I := by
      simp [complexDef_102, hc]
    rw [hz] at hq
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hs : √3 ≠ 0 := by positivity
    have aux_sym_8919 := congrArg Complex.re hq
    have aux_sym_6739 := congrArg Complex.im hq
    simp [pow_two] at aux_sym_8919 aux_sym_6739
    generalize U.1 0 0 = a at *
    generalize U.1 0 1 = b at *
    generalize U.1 1 0 = e at *
    generalize U.1 1 1 = f at *
    have hfe : (f : ℝ) - a = e := by
      have : ((f : ℝ) - a - e) * √3 = 0 := by linear_combination 2 * aux_sym_6739
      have := (mul_eq_zero.mp this).resolve_right hs
      linarith
    have h_step_17430 : f - a = e := by exact_mod_cast hfe
    have aux_sym_4030 : √3 / 2 * (√3 / 2) = 3 / 4 := by linear_combination h3 / 4
    rw [aux_sym_4030] at aux_sym_8919
    have hb : (b : ℝ) = -e := by linarith
    have hb' : b = -e := by exact_mod_cast hb
    subst hb'
    have hf : f = a + e := by omega
    subst hf
    have ha : 3 * a ^ 2 ≤ 4 := by nlinarith [sq_nonneg (a + 2 * e)]
    have he : 3 * e ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * a + e)]
    have aux_sym_4153 : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have he1 : -1 ≤ e ∧ e ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨aux_sym_4153, aux_sym_2090⟩ := aux_sym_4153
    obtain ⟨he1, aux_sym_5187⟩ := he1
    interval_cases a <;> interval_cases e <;> simp_all
  · have hz : ((complexDef_102 c : ℍ) : ℂ) = Complex.I := by
      simp [complexDef_102, hc]
    rw [hz] at hq
    have aux_sym_8919 := congrArg Complex.re hq
    have aux_sym_6739 := congrArg Complex.im hq
    simp [pow_two] at aux_sym_8919 aux_sym_6739
    generalize U.1 0 0 = a at *
    generalize U.1 0 1 = b at *
    generalize U.1 1 0 = e at *
    generalize U.1 1 1 = f at *
    have hf : a = f := by
      have : (f : ℝ) - a = 0 := by linarith
      exact_mod_cast (sub_eq_zero.mp this).symm
    have hb : b = -e := by
      have : (b : ℝ) = -e := by linarith
      exact_mod_cast this
    subst hf hb
    by_cases he : e = 0
    · exact absurd (aux_sym_9897 he (by simp [he]) rfl) id
    · have : 1 ≤ e ^ 2 := by
        rcases lt_or_gt_of_ne he with h | h <;> nlinarith
      have : a ^ 2 ≤ 0 := by nlinarith
      have : a = 0 := by nlinarith
      subst this
      simp

end AuxNs3019
