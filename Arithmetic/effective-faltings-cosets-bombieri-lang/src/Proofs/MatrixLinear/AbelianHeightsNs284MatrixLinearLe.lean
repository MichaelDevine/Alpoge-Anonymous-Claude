import Proofs.AbelianHeights.AbelianHeightsNs284AbelianHeights194

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284

namespace MatrixLinearNs1004

theorem matrix_linear_le_lem_230 {x : ℝ} (hx : 1 ≤ x) {m R : ℕ} (hm : m ≤ R) :
    (m.factorial • x ^ m : ℝ) ≤ (R ^ R : ℕ) * x ^ R := by
  rw [nsmul_eq_mul]
  have h1 : (m.factorial : ℝ) ≤ (R ^ R : ℕ) := by
    rcases Nat.eq_zero_or_pos R with hR | hR
    · subst hR
      obtain rfl : m = 0 := by omega
      simp
    · exact_mod_cast (Nat.factorial_le_pow m).trans
        ((Nat.pow_le_pow_left hm m).trans (Nat.pow_le_pow_right hR hm))
  have h2 : x ^ m ≤ x ^ R := pow_le_pow_right₀ hx hm
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem matrix_linear_le_lem_1254 {n : ℕ} {B : ℝ} (hn : 1 ≤ n) (hB : 1 ≤ B) :
    (1 : ℝ) ≤ (abelianHeightsDef_460 n : ℝ) * B ^ n := by
  have h : (1 : ℝ) ≤ abelianHeightsDef_460 n := by
    have : 1 ≤ abelianHeightsDef_460 n := by
      unfold abelianHeightsDef_460
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by positivity))
    exact_mod_cast this
  exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ hB)

end MatrixLinearNs1004

open MatrixLinearNs1004 in
theorem coeff_le_lem_110 : MatrixLinearNs1004 := by
  intro h_eq_hyp_5508 h_step_hyp_50738 h_step_hyp_7356 F _ v r n f j B hn hB IsPolyCoeffNatDegLePred6 hcoeff m polynomial_rings_eq_lem_4394 det_ne_zero_of_lin_indep_lem hm
  have hA : (1 : ℝ) ≤ (abelianHeightsDef_460 n : ℝ) * B ^ n := matrix_linear_le_lem_1254 hn hB
  refine ⟨?_, fun hna h_coeff_eq_hyp_18 => ?_⟩
  · set x : ℝ := ((n + 1) ^ r * ((abelianHeightsDef_460 n : ℝ) * B ^ n)) ^ (r * abelianHeightsDef_194 r n) with h_step_hyp_6264
    have hx : 1 ≤ x := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hA)
    have h_step_hyp_1538 : ∀ i k, v ((matrixMvpolyPolyDef_2 f j (abelianHeightsDef_194 r n) (IsSuppCoeffNatDegLePred r n)).submatrix polynomial_rings_eq_lem_4394 det_ne_zero_of_lin_indep_lem i k) ≤ x :=
      fun i k => h_eq_hyp_5508 F v r n f j _ hA IsPolyCoeffNatDegLePred6 hcoeff _ _
    have diff_det_eq_of_matrix_lem_6 := Matrix.det_le h_step_hyp_1538
    rw [Fintype.card_fin] at diff_det_eq_of_matrix_lem_6
    refine diff_det_eq_of_matrix_lem_6.trans ((matrix_linear_le_lem_230 hx hm).trans (le_of_eq ?_))
    simp only [h_step_hyp_6264, abelianHeightsDef_112, mvpolyPolyMatrixDef_98]
    push_cast
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← mul_assoc, ← mul_assoc]
    ring
  · set y : ℝ := (B ^ n) ^ (r * abelianHeightsDef_194 r n) with h_step_hyp_12596
    have h_le_hyp_1628 : (1 : ℝ) ≤ B ^ n := one_le_pow₀ hB
    have hy : 1 ≤ y := one_le_pow₀ h_le_hyp_1628
    have h_step_hyp_1538 : ∀ i k, v ((matrixMvpolyPolyDef_2 f j (abelianHeightsDef_194 r n) (IsSuppCoeffNatDegLePred r n)).submatrix polynomial_rings_eq_lem_4394 det_ne_zero_of_lin_indep_lem i k) ≤ y :=
      fun i k => h_step_hyp_50738 F v r n f j _ hna h_le_hyp_1628 h_coeff_eq_hyp_18 _ _
    refine (h_step_hyp_7356 F v m _ y hna hy h_step_hyp_1538).trans ((pow_le_pow_right₀ hy hm).trans (le_of_eq ?_))
    simp only [h_step_hyp_12596, mvpolyPolyMatrixDef_98, ← pow_mul]
    ring_nf

end Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284
