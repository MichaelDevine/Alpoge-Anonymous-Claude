import Proofs.MatrixLinear.CoreArithmeticNs2568GenMatrixLe124
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix
open L (MatrixLinearNs2814)
section gen
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {v : Val K}
end gen
section h_step_hyp_43996
variable {l : ℕ} [Fact l.Prime]
end h_step_hyp_43996
section prod_mem_of_submodule_lem_12
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)
end prod_mem_of_submodule_lem_12
section h_step_hyp_24870
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)
end h_step_hyp_24870
section h_step_hyp_4556
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)
end h_step_hyp_4556
section h_step_hyp_27622
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)
end h_step_hyp_27622
theorem core_arithmetic_eq_lem_17300 [PureShimuraBounds.T.Sc] (hG : PureShimura.CoreArithmeticNs2568.T.IsFinrankEqPred26) : PureShimura.CoreArithmeticNs2568.T.IsMvpolyPolyExistsPred266 := by
  intro c
  obtain ⟨IsLogSumLePred8, h_step_hyp_55322⟩ := hG c
  refine ⟨0, fun C _ => ⟨2 * IsLogSumLePred8 + 3, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hg : IsPrimeExistsPred114 L l β IsLogSumLePred8 c := h_step_hyp_55322 n L ℚ_[l] (polynomialRingsDef_1212 l) _ d.ok.1
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := prime_le_lem_4 β
  have e1 : (l : ℝ) ^ (4 * a + (2 * IsLogSumLePred8 + 3) * β) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * IsLogSumLePred8 + 3) := by
    rw [pow_add, pow_mul', pow_mul']
  have e2 : (l : ℝ) ^ ((2 * IsLogSumLePred8 + 3) * β) = ((l : ℝ) ^ β) ^ (2 * IsLogSumLePred8 + 3) := by rw [pow_mul']
  intro k hk
  refine ⟨fun k' hk' κ hκ => ?_, fun y hy hb => ?_⟩
  · try intro g
    obtain ⟨h1, h2, h3⟩ := matrix_linear_exists_lem_276 d hg hk hk' hκ
    refine ⟨by rw [e1]; exact h1, by rw [e2]; exact matrix_linear_le_of_matrix_lem_22 h2 (pow_le_pow_right₀ hb1 (by omega)),
      fun y hy hy1 => ?_⟩
    obtain ⟨y', hy', h⟩ := h3 y hy hy1
    refine ⟨y', hy', matrix_linear_eq_lem_10892 h ?_⟩
    rw [e2]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  · rw [e2]; exact matrix_linear_eq_lem_10892 (matrix_linear_prop_lem_1112 d hg hk y hy hb) (le_self_pow₀ hb1 (by omega))
end PureShimura.CoreArithmeticNs2568
