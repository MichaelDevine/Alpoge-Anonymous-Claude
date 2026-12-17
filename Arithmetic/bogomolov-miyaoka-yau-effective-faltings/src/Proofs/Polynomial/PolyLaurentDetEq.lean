import Proofs.Polynomial.PolyLaurentMatrixEq8
import Proofs.Polynomial.PolyLaurentAlgHomEq3

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : AuxNs1909 k d}

theorem poly_complex_eq_of_laurent_lem (hG : laurentSubalgebraComplexDef_3) (hF : polyLaurentSubalgebraDef_2) {B : Subalgebra ℂ ℂ⸨X⸩} {γ' : ℕ} (i : A ≤ B)
    (hA : AuxNs923 A γ) (hB : AuxNs923 B γ') (hk : 0 < k) (hφ : AuxNs2916 k φ.1) (hf : AuxNs2916 (k + 1) f.1) {D D' : ℂ[X]}
    (hm : D.Monic) (hm' : D'.Monic) (hD : AuxNs1743 k φ D) (hD' : AuxNs1743 k (Subalgebra.inclusion i φ) D') :
    ∃ η : ℂ[X], η.Monic ∧ D = D' * η ^ 2 ∧ γ' + η.natDegree = γ ∧ ∀ y ∈ B, aeval φ.1 η * y ∈ A := by
  obtain ⟨b, c, hb, hc, h_step_34884⟩ := hD
  obtain ⟨b', c', hb', hc', h_step_52503⟩ := hD'
  obtain ⟨M, hM⟩ := hb'.matrix_lem_41 fun a => Subalgebra.inclusion i (b a)
  have hfin := (hF B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf).2.2.1
  have aux_sym_8159 : C c * D = C c' * D' * M.det ^ 2 := eq_of_poly_complex_lem_13 <| by
    filter_upwards [h_step_34884, h_step_52503, subalgebra_eventually_eq_of_laurent_lem hF i hA hB hk hφ hf b] with T h₁ h₂ h₃
    rw [eval_mul, eval_C, ← h₁, ← h₃, det_eval_eq_of_poly_lem (hfin T) hM, h₂, eval_mul, eval_mul, eval_C, eval_pow,
      mul_comm]
  have aux_sym_6395 : M.det ≠ 0 := fun h => mul_ne_zero (C_ne_zero.2 hc) hm.ne_zero (by simp [aux_sym_8159, h])
  have hl := leadingCoeff_ne_zero.2 aux_sym_6395
  have h_step_36023 : c = c' * M.det.leadingCoeff ^ 2 := by
    simpa [hm.leadingCoeff, hm'.leadingCoeff] using congrArg leadingCoeff aux_sym_8159
  have hsum : ∀ q : Fin k → ℂ[X], ∑ a, aeval (Subalgebra.inclusion i φ) (q a) * Subalgebra.inclusion i (b a) =
      Subalgebra.inclusion i (∑ a, aeval φ (q a) * b a) := fun q => by
    simp only [map_sum, map_mul, aeval_algHom_apply]
  have hrank := hb'.poly_det_eq_of_matrix_lem hM aux_sym_6395 (Subalgebra.toSubmodule (A.comap B.val)) fun y =>
    ⟨fun hy => let ⟨q, hq⟩ := (hb ⟨y.1, hy⟩).exists; ⟨q, by rw [hsum, ← hq]; rfl⟩,
      fun ⟨q, hq⟩ => by rw [hq, hsum]; exact (∑ a, aeval φ (q a) * b a).2⟩
  refine ⟨M.det * C M.det.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv aux_sym_6395, ?_, ?_, fun y hy => ?_⟩
  · refine mul_left_cancel₀ (C_ne_zero.2 hc) ?_
    have h₁ : C M.det.leadingCoeff * C M.det.leadingCoeff⁻¹ = (1 : ℂ[X]) := by
      rw [← C_mul, mul_inv_cancel₀ hl, C_1]
    rw [aux_sym_8159, h_step_36023, C_mul, C_pow]
    linear_combination (-(C c' * D' * M.det ^ 2) * (C M.det.leadingCoeff * C M.det.leadingCoeff⁻¹ + 1)) * h₁
  · rw [natDegree_mul_leadingCoeff_inv _ aux_sym_6395]
    exact (((hG.2 B γ' hB).2.2.1 A i _ hrank).1).aux_lem_392 hA
  · obtain ⟨q, hq⟩ := (hb' ⟨y, hy⟩).exists
    have h₁ := congrArg Subtype.val ((det_sum_eq_of_matrix_lem_28 hM hq).trans (hsum _))
    rw [Subalgebra.coe_mul, aeval_eq_lem_38] at h₁
    rw [map_mul, aeval_C, mul_right_comm]
    exact A.mul_mem (h₁ ▸ (∑ a, aeval φ (M.updateRow a q).det * b a).2) (A.algebraMap_mem _)

end aux_sym_5167.aux_sym_7962.AuxNs5282
