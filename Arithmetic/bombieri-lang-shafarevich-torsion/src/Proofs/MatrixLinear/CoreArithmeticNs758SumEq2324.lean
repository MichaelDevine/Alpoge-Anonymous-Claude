module
public import Proofs.SchemesCurves.CoreArithmeticNs758InjSumEq

public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}

private theorem sum_eq_lem_2324 (P : SchemesCurvesNs168 B ν g y) (E E' : Fin g → ν) (j : Fin g)
    (v : Fin g → K) :
    algebraMap B K (P.minor E) * ∑ k, P.mvpolyPolyMvpolyDef_354 E' j k * v k =
      ∑ i, algebraMap B K (P.minor (Function.update E' j (E i))) *
        ∑ k, P.mvpolyPolyMvpolyDef_354 E i k * v k := by
  calc algebraMap B K (P.minor E) * ∑ k, P.mvpolyPolyMvpolyDef_354 E' j k * v k
      = ∑ k, P.mvpolyPolyMvpolyDef_354 E' j k * (algebraMap B K (P.minor E) • v) k := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i, (∑ k, P.mvpolyPolyMvpolyDef_354 E i k * v k) * ∑ k, P.mvpolyPolyMvpolyDef_354 E' j k * P.val_fld_3646 (E i) k := by
        rw [P.det_eq_of_submodule_matrix_lem]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [P.sum_eq_lem_2608, mul_comm]

private theorem matrix_eq_lem_1168 (P : SchemesCurvesNs168 B ν g y) (E : Fin g → ν) (i k : Fin g) :
    P.mvpolyPolyMvpolyDef_354 E i k = P.volume * (Matrix.of fun i j => P.val_fld_3646 (E i) j).adjugate k i := by
  rw [Matrix.adjugate_apply]
  rfl

theorem deriv_sum_eq_lem_52 : IsInjSumEqPred := by
  intro B K ι ν _ _ _ g y P hinj
  refine ⟨fun E E' j f => ?_, fun E E' j e => hinj ?_, fun E i j => hinj ?_, fun E E' => hinj ?_⟩
  · have hf : ∀ E i, P.field E i f = ∑ k, P.mvpolyPolyMvpolyDef_354 E i k * P.deriv k f := fun E i => by
      rw [P.matrix_det_deriv_eq_lem_20, P.matrix_det_sum_eq_lem_6]
    simpa only [hf] using sum_eq_lem_2324 P E E' j fun k => P.deriv k f
  · simpa only [map_mul, map_sum, P.sum_eq_lem_2608] using
      sum_eq_lem_2324 P E E' j (P.val_fld_3646 e)
  · split_ifs with h
    · rw [h, Function.update_eq_self]
    · rw [map_zero, P.matrix_det_eq_fld]
      refine mul_eq_zero_of_right _ (Matrix.det_zero_of_row_eq h ?_)
      ext k
      simp [Function.update_of_ne h, Function.update_self]
  · rcases g with _ | n
    · simp [Subsingleton.elim E E']
    set A := Matrix.of fun i j => P.val_fld_3646 (E i) j
    set A' := Matrix.of fun i j => P.val_fld_3646 (E' i) j
    have hM : (algebraMap B K).mapMatrix (Matrix.of fun b i => P.minor (Function.update E' b (E i)))
        = (P.volume • A'.adjugate.transpose) * A.transpose := by
      ext b i
      simp [Matrix.mul_apply, ← P.sum_eq_lem_2608, matrix_eq_lem_1168, A, A',
        mul_assoc]
    simp only [map_mul, map_pow, RingHom.map_det, hM, Matrix.det_mul, Matrix.det_smul,
      Matrix.det_transpose, Matrix.det_adjugate, Fintype.card_fin, P.matrix_det_eq_fld]
    simp only [A, A', Nat.add_sub_cancel]
    ring

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
