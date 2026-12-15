import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem core_arithmetic_ne_zero_lem_134 : IsMatrixLinearEqPred918 := by
  intro cl hm hT hL hE hK L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ a a' i N ha ha' s hs c y hy hc hgm coeff_ne_zero_of_val_lem h_step_hyp_30152
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact coeff_ne_zero_of_val_lem (by simpa [ComplexAnalyticNs64.norm_le_lem_972] using hM.toCoreArithmeticNs1792.core_arithmetic_eq_zero_lem_278 β.1)
  have main : ∀ η > (0 : ℝ), (i - N : ℝ) * M.log_card_sum_le_lem β / 2 ≤ matrixLinearDef_900 (b.1 c) + (i + N) * η / 2 := by
    intro η hη
    obtain ⟨m, x, y', c₀, A, h⟩ := hT L Ω F t ht hg X b S M hM hB β hβ η hη
    have hc₀ : algebraMap Ω F c₀ ≠ 0 := by simpa using h.size.1
    have hξ : m (x / algebraMap Ω F c₀) = 1 := by simpa using (h.matrix_linear_dvd_of_ideal_prime_lem 0).2
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hξ
    have h_coeff_ne_zero_hyp_14 : X.D x ≠ 0 := by
      obtain ⟨D, hD⟩ := cl.val_fld_2444 Ω F x fun e he => by
        have := (h.matrix_linear_dvd_of_ideal_prime_lem (e / c₀)).2
        rw [he, map_div₀, sub_self, map_zero] at this
        exact absurd (this ▸ le_max_left _ _) (by simp)
      intro h0
      rw [cl.val_fld_2134 Ω F X.D D X.x X.hD] at hD
      simp [h0] at hD
    set u := x / X.D x with hu
    have hu0 : u ≠ 0 := div_ne_zero hx0 h_coeff_ne_zero_hyp_14
    have sum_ne_zero_of_abs_lem := hE Ω F b.1 m (x / algebraMap Ω F c₀) c₀ A (fun e => (h.matrix_linear_dvd_of_ideal_prime_lem e).1) hξ h.size.2.1.le h.le
      (fun f hf => by
        obtain ⟨e, he, f', hf', f'', hf'', rfl⟩ := h.split f hf
        refine ⟨e, he, f', hf', f'', hf'', ?_⟩
        have e' : y' = algebraMap Ω F c₀ ^ 2 / x := by rw [eq_div_iff hx0, mul_comm, h.mul, map_pow]
        rw [e', Algebra.smul_def, Algebra.smul_def]
        field_simp) i
    obtain ⟨core_arithmetic_eq_lem_15176, hlead⟩ := hL Ω F X.D u (u ^ a) (u ^ a') i s hs.2
    have small := hK Ω F b.1 m (x / algebraMap Ω F c₀) (b.1 c₀) (u • X.D) i h.size.2.1.le
      (by
        rw [Derivation.smul_apply, div_eq_inv_mul x (algebraMap Ω F c₀), ← map_inv₀, ← Algebra.smul_def,
          Derivation.map_smul, smul_comm, smul_eq_mul, hu, div_mul_cancel₀ _ h_coeff_ne_zero_hyp_14])
      (fun f => by
        have := h.deriv_sum_eq_of_coeff_lem f
        rwa [Derivation.smul_apply, smul_eq_mul, hu, div_mul_eq_mul_div])
      (hm.gaussSum L Ω F t ht X b m _ h.matrix_linear_dvd_of_ideal_prime_lem) _
      (matrix_linear_mem_lem_126 (fun f hf => sum_ne_zero_of_abs_lem (mul_comm f _ ▸ (h.form a ha f hf.1 hf.2).1))
        (fun f hf => sum_ne_zero_of_abs_lem (mul_comm f _ ▸ (h.form a' ha' f hf.1 hf.2).1)) hs.1) core_arithmetic_eq_lem_15176
    have e : u ^ a * u ^ a' * u ^ i * artinGaloisDef_1108 X.D i s = algebraMap Ω F c * (y * u ^ (a + a' + i)) := by
      rw [hgm, Algebra.smul_def, zpow_add₀ hu0, zpow_add₀ hu0, zpow_natCast]
      ring
    have h1 : b.1 c ≠ 0 := by simpa using hc
    have h2 : m (y * u ^ (a + a' + i)) ≠ 0 := by simpa using ⟨hy0, zpow_ne_zero _ (by simpa using hu0)⟩
    rw [hlead, e, map_mul, (h.matrix_linear_dvd_of_ideal_prime_lem c).1] at small
    have h3 := log_eq_zero_lem_40 (mul_ne_zero h1 h2) small
    rw [artin_galois_le_lem_1172 h1 h2, card_eq_lem_550] at h3
    have h4 := (h.form (a + a' + i) (by omega) y hy.1 hy.2).2 coeff_ne_zero_of_val_lem
    have h5 : 0 ≤ matrixLinearDef_900 (b.1 c₀) := matrix_le_lem_220 h.size.2.1.le
    have core_arithmetic_eq_lem_23628 := h.size.2.2.1
    have h7 := h.size.2.2.2
    have h_dvd_hyp_98 : (β.2.nat_deg_exists_lem (M.norm_le_lem_972 X (a + a' + i) y β.1 * S.gen β ^ (a + a' + i)) : ℝ) ≤ N := by exact_mod_cast h_step_hyp_30152
    have h_eq_hyp_32 := mul_le_mul_of_nonneg_right h_dvd_hyp_98 (by linarith : 0 ≤ (M.log_card_sum_le_lem β + η) / 2)
    have h_step_hyp_48100 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 (by positivity : (0 : ℝ) ≤ i)
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : (0 : ℝ) < i + N + 1 := by positivity
  refine (main (ε / (i + N + 1)) (by positivity)).trans (add_le_add le_rfl ?_)
  rw [div_le_iff₀ two_pos, mul_div_assoc', div_le_iff₀ hp]
  have : (0 : ℝ) ≤ i + N := by positivity
  nlinarith

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
