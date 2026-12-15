module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticNePart9

@[expose] public section

namespace Corollaries

open scoped Polynomial

theorem poly_eq_lem_336 : PolyDerivStruct6 := by
  intro L _ _ A B α β hΔ
  refine ⟨(2 * A ^ 2 * α + 9 * B * β) / (4 * A ^ 3 + 27 * B ^ 2) / 2,
    -(3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) / 2,
    Polynomial.C (2 * A * (3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) / 3) +
      Polynomial.C ((2 * A ^ 2 * α + 9 * B * β) / (4 * A ^ 3 + 27 * B ^ 2)) * Polynomial.X +
      Polynomial.C (3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) *
        Polynomial.X ^ 2, ?_, ?_⟩
  · have h_step_hyp_55418 : A ^ 3 * 4 + B ^ 2 * 27 ≠ 0 := by
      rwa [mul_comm (A ^ 3), mul_comm (B ^ 2)]
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.derivative_add,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.derivative_X_pow, zero_mul, zero_add, mul_one]
    field_simp
    ring_nf
  · field_simp
    ring

private lemma poly_ne_zero_lem_54 {L : Type} [Field L] (e : L) : RatFunc.X - RatFunc.C e ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
  intro h
  have h' : Polynomial.X - Polynomial.C e = 0 :=
    RatFunc.algebraMap_injective L (by rw [h, map_zero])
  exact Polynomial.X_sub_C_ne_zero e h'

private lemma core_arithmetic_eq_zero_lem_102 {L : Type} [Field L] (n : ℕ) [n.AtLeastTwo] :
    polyDerivDef_4 (OfNat.ofNat n : RatFunc L) = 0 := by
  have h := poly_deriv_eq_lem_108 (OfNat.ofNat n : L[X])
  rw [map_ofNat, Polynomial.derivative_ofNat, map_zero] at h
  exact h

theorem core_arithmetic_eq_lem_20382 {L : Type} [Field L] (A B : L) :
    polyDerivDef_4 (abelianHeightsDef_666 A B) = 3 * RatFunc.X ^ 2 + RatFunc.C A := by
  unfold abelianHeightsDef_666
  rw [core_arithmetic_eq_lem_13242, core_arithmetic_eq_lem_13242, core_arithmetic_eq_lem_12900, core_arithmetic_eq_lem_14010, core_arithmetic_eq_zero_lem_864,
    core_arithmetic_eq_zero_lem_216, core_arithmetic_eq_zero_lem_216]
  push_cast
  ring

theorem core_arithmetic_eq_lem_2260 {L : Type} [Field L] (A B : L) (h k : RatFunc L) :
    abelianHeightsDef_136 A B (h + k) = abelianHeightsDef_136 A B h + abelianHeightsDef_136 A B k := by
  unfold abelianHeightsDef_136
  rw [core_arithmetic_eq_lem_13242]
  ring

theorem core_arithmetic_eq_lem_18246 {L : Type} [Field L] (A B c : L) (h : RatFunc L) :
    abelianHeightsDef_136 A B (RatFunc.C c * h) = RatFunc.C c * abelianHeightsDef_136 A B h := by
  unfold abelianHeightsDef_136
  rw [core_arithmetic_eq_lem_16284]
  ring

theorem core_arithmetic_eq_lem_10552 {L : Type} [Field L] (A B : L) (h k : RatFunc L) :
    abelianHeightsDef_136 A B (h - k) = abelianHeightsDef_136 A B h - abelianHeightsDef_136 A B k := by
  unfold abelianHeightsDef_136
  rw [core_arithmetic_eq_lem_9406]
  ring

theorem sum_mem_lem_144 {L : Type} [Field L] {ι : Type} (A B : L) (s : Finset ι)
    (h : ι → RatFunc L) :
    abelianHeightsDef_136 A B (∑ i ∈ s, h i) = ∑ i ∈ s, abelianHeightsDef_136 A B (h i) := by
  unfold abelianHeightsDef_136
  rw [sum_mem_lem_32, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem core_arithmetic_eq_lem_11550 : AbelianHeightsStruct218 := by
  intro L _ _ A B e
  have coeff_ne_zero_of_val_lem := poly_ne_zero_lem_54 e
  unfold abelianHeightsDef_136
  rw [core_arithmetic_eq_lem_7224 _ _ coeff_ne_zero_of_val_lem, core_arithmetic_eq_lem_20234, core_arithmetic_eq_zero_lem_102, core_arithmetic_eq_lem_9406,
    core_arithmetic_eq_zero_lem_864, core_arithmetic_eq_zero_lem_216]
  unfold abelianHeightsDef_666
  simp only [map_add, map_mul, map_pow, map_ofNat]
  field_simp
  ring

theorem poly_ne_zero_lem_44 {L : Type} [Field L] (A B : L) : abelianHeightsDef_666 A B ≠ 0 := by
  have h : abelianHeightsDef_666 A B = algebraMap L[X] (RatFunc L)
      (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) := by
    simp [abelianHeightsDef_666, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h]
  intro h0
  have h1 : (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B : L[X]) = 0 :=
    RatFunc.algebraMap_injective L (by rw [h0, map_zero])
  have h2 := congrArg (fun q : L[X] => q.coeff 3) h1
  simp at h2

theorem core_arithmetic_eq_lem_9592 : PolyDerivStruct4 := by
  intro L _ _ A B A' B' I U h_deriv_hyp_18 matrix_eq_zero_lem_168
  have hf := poly_ne_zero_lem_44 A B
  set J := polyDerivDef_4 I with h_log_height_sum_hyp_2
  set G := I ^ 3 + RatFunc.C A' * I + RatFunc.C B' with h_step_hyp_17858
  have hG : G ≠ 0 := by
    rw [← h_deriv_hyp_18]
    exact mul_ne_zero hf (pow_ne_zero 2 matrix_eq_zero_lem_168)
  have h_le_hyp_8456 : polyDerivDef_4 G = (3 * I ^ 2 + RatFunc.C A') * J := by
    rw [h_step_hyp_17858, core_arithmetic_eq_lem_13242, core_arithmetic_eq_lem_13242, core_arithmetic_eq_lem_12900, core_arithmetic_eq_lem_16284,
      core_arithmetic_eq_zero_lem_216]
    push_cast
    ring
  have hD := congrArg polyDerivDef_4 h_deriv_hyp_18
  rw [core_arithmetic_eq_lem_14010, core_arithmetic_eq_lem_12900, core_arithmetic_eq_lem_20382, h_le_hyp_8456] at hD
  have hJ2 : polyDerivDef_4 J =
      (3 * I ^ 2 + RatFunc.C A' - (3 * RatFunc.X ^ 2 + RatFunc.C A) * J) /
        (2 * abelianHeightsDef_666 A B) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hf)]
    apply mul_left_cancel₀ matrix_eq_zero_lem_168
    push_cast at hD
    linear_combination hD
  unfold abelianHeightsDef_136
  rw [core_arithmetic_eq_lem_14010, core_arithmetic_eq_lem_7224 _ _ hG, poly_deriv_eq_lem_16, h_le_hyp_8456, hJ2]
  rw [← h_deriv_hyp_18]
  field_simp
  ring

end Corollaries
