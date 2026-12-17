module
public import Proofs.Kaehler.KaehlerMvpolyMatrix

public section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open aux_sym_5167.AuxNs256

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}

private theorem alg_hom_sum_lem_8 (P : AuxNs1344 B ν g y) (E E' : Fin g → ν) (j : Fin g)
    (v : Fin g → K) :
    algebraMap B K (P.minor E) * ∑ k, P.aux_sym_9082 E' j k * v k =
      ∑ i, algebraMap B K (P.minor (Function.update E' j (E i))) *
        ∑ k, P.aux_sym_9082 E i k * v k := by
  calc algebraMap B K (P.minor E) * ∑ k, P.aux_sym_9082 E' j k * v k
      = ∑ k, P.aux_sym_9082 E' j k * (algebraMap B K (P.minor E) • v) k := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i, (∑ k, P.aux_sym_9082 E i k * v k) * ∑ k, P.aux_sym_9082 E' j k * P.fld_1612 (E i) k := by
        rw [P.sum_lem_174]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [P.alg_hom_sum_eq_lem_12, mul_comm]

private theorem measure_matrix_eq_lem (P : AuxNs1344 B ν g y) (E : Fin g → ν) (i k : Fin g) :
    P.aux_sym_9082 E i k = P.volume * (Matrix.of fun i j => P.fld_1612 (E i) j).adjugate k i := by
  rw [Matrix.adjugate_apply]
  rfl

theorem aux_lem_21594 : matrixDetAlgHomDef_2 := by
  intro B K ι ν _ _ _ g y P hinj
  refine ⟨fun E E' j f => ?_, fun E E' j e => hinj ?_, fun E i j => hinj ?_, fun E E' => hinj ?_⟩
  · have hf : ∀ E i, P.field E i f = ∑ k, P.aux_sym_9082 E i k * P.deriv k f := fun E i => by
      rw [P.measure_matrix_lem_2, P.measure_matrix_lem]
    simpa only [hf] using alg_hom_sum_lem_8 P E E' j fun k => P.deriv k f
  · simpa only [map_mul, map_sum, P.alg_hom_sum_eq_lem_12] using
      alg_hom_sum_lem_8 P E E' j (P.fld_1612 e)
  · split_ifs with h
    · rw [h, Function.update_eq_self]
    · rw [map_zero, P.alg_hom_fld_9]
      refine mul_eq_zero_of_right _ (Matrix.det_zero_of_row_eq h ?_)
      ext k
      simp [Function.update_of_ne h, Function.update_self]
  · rcases g with _ | n
    · simp [Subsingleton.elim E E']
    set A := Matrix.of fun i j => P.fld_1612 (E i) j
    set A' := Matrix.of fun i j => P.fld_1612 (E' i) j
    have hM : (algebraMap B K).mapMatrix (Matrix.of fun b i => P.minor (Function.update E' b (E i)))
        = (P.volume • A'.adjugate.transpose) * A.transpose := by
      ext b i
      simp [Matrix.mul_apply, ← P.alg_hom_sum_eq_lem_12, measure_matrix_eq_lem, A, A',
        mul_assoc]
    simp only [map_mul, map_pow, RingHom.map_det, hM, Matrix.det_mul, Matrix.det_smul,
      Matrix.det_transpose, Matrix.det_adjugate, Fintype.card_fin, P.alg_hom_fld_9]
    simp only [A, A', Nat.add_sub_cancel]
    ring

end aux_sym_5167.aux_sym_6953.AuxNs1443
