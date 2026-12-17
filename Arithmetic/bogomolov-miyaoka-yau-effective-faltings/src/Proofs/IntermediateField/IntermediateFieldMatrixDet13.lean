import Proofs.IntermediateField.IntermediateFieldMatrixDet12

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_lem_26300 : AuxNs4754 := by
  intro aux_sym_8154 aux_sym_6979 k K _ _ _ _ X s b hb L w M Q r f hw hf hQ hm aux_sym_2060
  obtain ⟨p1, p2, -⟩ := aux_sym_6979 k K X s b hb L w M Q r f hw hf hQ hm
  refine ⟨?_, fun σ f' h1 h2 => ?_⟩
  · obtain ⟨σ, hσ⟩ := (aux_sym_8154 k _ r _).1.mp (p1 aux_sym_2060.1)
    refine ⟨σ, _, AuxNs146.mul aux_sym_2060 (c := ((aux_sym_5600 Q f).submatrix id σ)⁻¹) ?_, ?_⟩
    · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hσ
    · rw [(p2 r _).1]
      exact Matrix.nonsing_inv_mul _ hσ.isUnit
  · choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun k).mp (aux_sym_2060.2 ▸ AuxNs146.aux_sym_208 h1 i)
    have h3 : aux_sym_5600 Q f' = Matrix.of g * aux_sym_5600 Q f := by
      rw [← (p2 r _).1]
      exact congrArg _ (funext fun i => (hg i).symm)
    have h4 : Matrix.of g * (aux_sym_5600 Q f).submatrix id σ = 1 := by
      rw [← h2, h3]
      rfl
    have h5 := mul_eq_one_comm.mp h4
    have aux_sym_10106 := (Matrix.isUnit_det_of_left_inverse h4).ne_zero
    refine ⟨aux_sym_10106, by rw [h3, ← Matrix.mul_assoc, h5, Matrix.one_mul], fun T hT i j => ?_⟩
    let A : Matrix (Fin r) (Fin r) T := .of fun i j => ⟨aux_sym_5600 Q f i (σ j), hT _ _⟩
    have hA : T.subtype.mapMatrix A = (aux_sym_5600 Q f).submatrix id σ := rfl
    have h7 : A.det ≠ 0 := fun h => aux_sym_10106 (by rw [← hA, ← RingHom.map_det, h, map_zero])
    have h_step_21241 : Matrix.of g = T.subtype.mapMatrix A⁻¹ := by
      rw [← mul_one (T.subtype.mapMatrix A⁻¹), ← h5, ← mul_assoc, ← hA, ← map_mul, Matrix.nonsing_inv_mul _ h7.isUnit,
        map_one, one_mul]
    rw [h3, h_step_21241, Matrix.mul_apply]
    exact sum_mem fun l _ => mul_mem (A⁻¹ i l).2 (hT _ _)

end aux_sym_5167.AuxNs6225.AuxStruct29
