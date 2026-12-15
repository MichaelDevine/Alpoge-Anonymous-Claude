import Proofs.MatrixLinear.Data2Mul

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem convex_measure_eq_lem_5998 : ConvexMeasureNs1516 := by
  intro convexMeasureDef_652 core_arithmetic_eq_lem_16174 k K _ _ _ _ X s b hb L w M Q r f hw hf hQ hm artin_galois_eq_lem_1764
  obtain ⟨p1, p2, -⟩ := core_arithmetic_eq_lem_16174 k K X s b hb L w M Q r f hw hf hQ hm
  refine ⟨?_, fun σ f' h1 h2 => ?_⟩
  · obtain ⟨σ, hσ⟩ := (convexMeasureDef_652 k _ r _).1.mp (p1 artin_galois_eq_lem_1764.1)
    refine ⟨σ, _, LinearRecurrenceNs4.mul artin_galois_eq_lem_1764 (c := ((val_prod_le_lem Q f).submatrix id σ)⁻¹) ?_, ?_⟩
    · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hσ
    · rw [(p2 r _).1]
      exact Matrix.nonsing_inv_mul _ hσ.isUnit
  · choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun k).mp (artin_galois_eq_lem_1764.2 ▸ LinearRecurrenceNs4.convex_measure_mem_lem_12 h1 i)
    have h3 : val_prod_le_lem Q f' = Matrix.of g * val_prod_le_lem Q f := by
      rw [← (p2 r _).1]
      exact congrArg _ (funext fun i => (hg i).symm)
    have h4 : Matrix.of g * (val_prod_le_lem Q f).submatrix id σ = 1 := by
      rw [← h2, h3]
      rfl
    have h5 := mul_eq_one_comm.mp h4
    have core_arithmetic_eq_lem_23628 := (Matrix.isUnit_det_of_left_inverse h4).ne_zero
    refine ⟨core_arithmetic_eq_lem_23628, by rw [h3, ← Matrix.mul_assoc, h5, Matrix.one_mul], fun T hT i j => ?_⟩
    let A : Matrix (Fin r) (Fin r) T := .of fun i j => ⟨val_prod_le_lem Q f i (σ j), hT _ _⟩
    have hA : T.subtype.mapMatrix A = (val_prod_le_lem Q f).submatrix id σ := rfl
    have h7 : A.det ≠ 0 := fun h => core_arithmetic_eq_lem_23628 (by rw [← hA, ← RingHom.map_det, h, map_zero])
    have h_dvd_hyp_98 : Matrix.of g = T.subtype.mapMatrix A⁻¹ := by
      rw [← mul_one (T.subtype.mapMatrix A⁻¹), ← h5, ← mul_assoc, ← hA, ← map_mul, Matrix.nonsing_inv_mul _ h7.isUnit,
        map_one, one_mul]
    rw [h3, h_dvd_hyp_98, Matrix.mul_apply]
    exact sum_mem fun l _ => mul_mem (A⁻¹ i l).2 (hT _ _)

end Arithmetic2.Parshin.Data2
