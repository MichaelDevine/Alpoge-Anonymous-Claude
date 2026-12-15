import Proofs.MatrixLinear.LinearRecurrenceNs130NcardEventually

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : Plane k d}

theorem LinearRecurrenceNs4.det_exists_of_matrix_sum_lem_2 (hb : LinearRecurrenceNs4 φ b) {h : Fin k → A} (hh : LinearRecurrenceNs4 φ h) {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (hM : ∀ a, h a = ∑ a', aeval φ (M a a') * b a') : ∃ c ≠ (0 : ℂ), M.det = C c := by
  obtain ⟨M', hM'⟩ := hh.matrix_exists_lem_84 b
  have h1 : M' * M = 1 := by
    ext1 a a'
    refine congrFun (hb.core_arithmetic_eq_lem_2728 (q := (M' * M) a) (q' := (1 : Matrix (Fin k) (Fin k) ℂ[X]) a) ?_) a'
    have h2 : ∑ l, aeval φ ((1 : Matrix (Fin k) (Fin k) ℂ[X]) a l) * b l = b a := by
      simp [Matrix.one_apply, apply_ite (aeval φ)]
    rw [h2, hM' a]
    simp only [hM, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  obtain ⟨c, hc, e⟩ := Polynomial.isUnit_iff.1 (Matrix.isUnit_det_of_left_inverse h1)
  exact ⟨c, hc.ne_zero, e.symm⟩

theorem CoreArithmeticNs946.core_arithmetic_eq_lem_4392 (hF : IsSeparableNatDegEventuallyPred) (hA : CoreArithmeticEchelonNs A γ) (hk : 0 < k) (hφ : CoreArithmeticEchelonNs2 k φ.1)
    (hf : CoreArithmeticEchelonNs2 (k + 1) f.1) {D : ℂ[X]} (hD : CoreArithmeticNs946 k φ D) (hb : LinearRecurrenceNs4 φ b) :
    ∃ c ≠ (0 : ℂ), ∀ T, (matrix_linear_nonempty_lem_12 φ T).ncard = k → matrixMatrixDef_4 φ b T = c * D.eval T := by
  obtain ⟨b₀, c, hb₀, hc, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hD
  obtain ⟨M, hM⟩ := hb₀.matrix_exists_lem_84 b
  obtain ⟨c', hc', diff_det_eq_of_matrix_lem_6⟩ := hb₀.det_exists_of_matrix_sum_lem_2 hb hM
  obtain ⟨G, hG⟩ := hb₀.ncard_eq_lem_32 hk
  obtain rfl : G = C c * D := matrix_ncard_sum_ne_zero_lem <| by
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, ncard_eventually_lem hF hA hk hφ hf] with T h₁ h₂
    rw [← hG T h₂, h₁, eval_C_mul]
  refine ⟨c' ^ 2 * c, mul_ne_zero (pow_ne_zero _ hc') hc, fun T hT => ?_⟩
  rw [det_eq_of_matrix_sum_lem (finite_of_ncard_ne_zero (by omega)) hM, hG T hT, diff_det_eq_of_matrix_lem_6, eval_C, eval_C_mul, mul_assoc]

theorem core_arithmetic_prop_lem_910 (hF : IsSeparableNatDegEventuallyPred) (hA : CoreArithmeticEchelonNs A γ) (hk : 0 < k) (hφ : CoreArithmeticEchelonNs2 k φ.1)
    (hf : CoreArithmeticEchelonNs2 (k + 1) f.1) : ∃! D : ℂ[X], D.Monic ∧ CoreArithmeticNs946 k φ D := by
  obtain ⟨b, hb⟩ := (hF A γ k φ f hA hk hφ hf).1
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := ncard_eventually_lem hF hA hk hφ hf
  refine existsUnique_of_exists_of_unique ?_ fun D D' ⟨hm, hD⟩ ⟨hm', hD'⟩ => ?_
  · obtain ⟨G, hG⟩ := hb.ncard_eq_lem_32 hk
    obtain ⟨T, hT⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.exists
    have h_ne_zero_hyp_1506 : G ≠ 0 := fun e => hb.matrix_linear_ne_zero_of_ncard_lem hk hT (by rw [hG T hT, e, eval_zero])
    have hc := leadingCoeff_ne_zero.2 h_ne_zero_hyp_1506
    refine ⟨_, monic_mul_leadingCoeff_inv h_ne_zero_hyp_1506, b, G.leadingCoeff, hb, hc, matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun T hT => ?_⟩
    rw [hG T hT, eval_mul, eval_C, mul_left_comm, mul_inv_cancel₀ hc, mul_one]
  · obtain ⟨c, hc, h⟩ := hD.core_arithmetic_eq_lem_4392 hF hA hk hφ hf hb
    obtain ⟨c', -, h'⟩ := hD'.core_arithmetic_eq_lem_4392 hF hA hk hφ hf hb
    have e : C c * D = C c' * D' := matrix_ncard_sum_ne_zero_lem <| matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun T hT => by
      rw [eval_C_mul, eval_C_mul, ← h T hT, h' T hT]
    obtain rfl : c = c' := by simpa [hm.leadingCoeff, hm'.leadingCoeff] using congrArg leadingCoeff e
    exact mul_left_cancel₀ (C_ne_zero.2 hc) e

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
