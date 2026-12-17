module
public import Proofs.Derivation.DerivationMvpolyMatrix47
public import Proofs.Measure.MeasureMatrixRingHom

public section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656

open Matrix aux_sym_5167.AuxNs256 AuxNs1443 AuxNs2540

public theorem aux_lem_10284 : matrixDetAlgHomDef_4 := by
  intro R K _ _ _ g F B _ _ _ π hg I
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  obtain ⟨v, aux_sym_6589⟩ := π.fld_1266
  have hX : (Matrix.of fun i a => algHomDef_139 π id (I i) a) =
      (Matrix.of fun b i => π.fld_1200.minor (Function.update π.base b (I i))).transpose *
        Matrix.diagonal fun a => Ring.inverse (π.aux_sym_257 a) := by
    ext i a
    simp [algHomDef_139, Matrix.mul_diagonal, π.aux_sym_4906]
  have aux_sym_8526 := (aux_lem_21594 _ _ _ _ _ _ π.fld_1200 π.injective).2.2.2 I π.base
  rw [← aux_sym_6589] at aux_sym_8526
  have hw : ∏ a, Ring.inverse (π.aux_sym_257 a) = (↑v⁻¹ : B) ^ n := by
    rw [Fin.prod_univ_succ]
    simp [AuxNs4935.aux_sym_257, auxDef_9852, ← aux_sym_6589, Ring.inverse_unit]
  rw [hX, det_mul, det_transpose, det_diagonal, hw, ← π.aux_sym_4906]
  have hC : (Matrix.of fun b i => π.fld_1200.minor (Function.update π.base b (I i))).det =
      (v : B) ^ n * π.fld_1200.minor I := by
    rw [← v.isUnit.mul_left_inj, aux_sym_8526]
    ring
  rw [hC, mul_right_comm, ← mul_pow, Units.mul_inv, one_pow, one_mul]

end aux_sym_5167.aux_sym_6953.AuxNs6656
