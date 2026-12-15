import Proofs.MatrixLinear.LinearRecurrenceNs130DetNatDegPart2
import Proofs.CoreArithmetic.LinearRecurrenceNs130CoreArithmeticEventually

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : Plane k d}

theorem nat_deg_mem_lem_8 (hG : IsSubmoduleCoeffIffPred2) (hF : IsSeparableNatDegEventuallyPred) {B : Subalgebra ℂ ℂ⸨X⸩} {γ' : ℕ} (i : A ≤ B)
    (hA : CoreArithmeticEchelonNs A γ) (hB : CoreArithmeticEchelonNs B γ') (hk : 0 < k) (hφ : CoreArithmeticEchelonNs2 k φ.1) (hf : CoreArithmeticEchelonNs2 (k + 1) f.1) {D D' : ℂ[X]}
    (hm : D.Monic) (hm' : D'.Monic) (hD : CoreArithmeticNs946 k φ D) (hD' : CoreArithmeticNs946 k (Subalgebra.inclusion i φ) D') :
    ∃ η : ℂ[X], η.Monic ∧ D = D' * η ^ 2 ∧ γ' + η.natDegree = γ ∧ ∀ y ∈ B, aeval φ.1 η * y ∈ A := by
  obtain ⟨b, c, hb, hc, h_step_hyp_39484⟩ := hD
  obtain ⟨b', c', hb', hc', h_step_hyp_59344⟩ := hD'
  obtain ⟨M, hM⟩ := hb'.matrix_exists_lem_84 fun a => Subalgebra.inclusion i (b a)
  have hfin := (hF B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf).2.2.1
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : C c * D = C c' * D' * M.det ^ 2 := matrix_ncard_sum_ne_zero_lem <| by
    filter_upwards [h_step_hyp_39484, h_step_hyp_59344, core_arithmetic_eventually_lem_96 hF i hA hB hk hφ hf b] with T h₁ h₂ h₃
    rw [eval_mul, eval_C, ← h₁, ← h₃, det_eq_of_matrix_sum_lem (hfin T) hM, h₂, eval_mul, eval_mul, eval_C, eval_pow,
      mul_comm]
  have diff_det_eq_of_matrix_lem_6 : M.det ≠ 0 := fun h => mul_ne_zero (C_ne_zero.2 hc) hm.ne_zero (by simp [matrix_linear_eq_of_mvpoly_poly_lem_444, h])
  have hl := leadingCoeff_ne_zero.2 diff_det_eq_of_matrix_lem_6
  have h_step_hyp_40776 : c = c' * M.det.leadingCoeff ^ 2 := by
    simpa [hm.leadingCoeff, hm'.leadingCoeff] using congrArg leadingCoeff matrix_linear_eq_of_mvpoly_poly_lem_444
  have hsum : ∀ q : Fin k → ℂ[X], ∑ a, aeval (Subalgebra.inclusion i φ) (q a) * Subalgebra.inclusion i (b a) =
      Subalgebra.inclusion i (∑ a, aeval φ (q a) * b a) := fun q => by
    simp only [map_sum, map_mul, aeval_algHom_apply]
  have hrank := hb'.det_nat_deg_eq_of_submodule_matrix_lem hM diff_det_eq_of_matrix_lem_6 (Subalgebra.toSubmodule (A.comap B.val)) fun y =>
    ⟨fun hy => let ⟨q, hq⟩ := (hb ⟨y.1, hy⟩).exists; ⟨q, by rw [hsum, ← hq]; rfl⟩,
      fun ⟨q, hq⟩ => by rw [hq, hsum]; exact (∑ a, aeval φ (q a) * b a).2⟩
  refine ⟨M.det * C M.det.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv diff_det_eq_of_matrix_lem_6, ?_, ?_, fun y hy => ?_⟩
  · refine mul_left_cancel₀ (C_ne_zero.2 hc) ?_
    have h₁ : C M.det.leadingCoeff * C M.det.leadingCoeff⁻¹ = (1 : ℂ[X]) := by
      rw [← C_mul, mul_inv_cancel₀ hl, C_1]
    rw [matrix_linear_eq_of_mvpoly_poly_lem_444, h_step_hyp_40776, C_mul, C_pow]
    linear_combination (-(C c' * D' * M.det ^ 2) * (C M.det.leadingCoeff * C M.det.leadingCoeff⁻¹ + 1)) * h₁
  · rw [natDegree_mul_leadingCoeff_inv _ diff_det_eq_of_matrix_lem_6]
    exact (((hG.2 B γ' hB).2.2.1 A i _ hrank).1).convex_measure_mem_lem_14 hA
  · obtain ⟨q, hq⟩ := (hb' ⟨y, hy⟩).exists
    have h₁ := congrArg Subtype.val ((matrix_det_prod_eq_lem_72 hM hq).trans (hsum _))
    rw [Subalgebra.coe_mul, mvpoly_poly_exists_lem_72] at h₁
    rw [map_mul, aeval_C, mul_right_comm]
    exact A.mul_mem (h₁ ▸ (∑ a, aeval φ (M.updateRow a q).det * b a).2) (A.algebraMap_mem _)

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
