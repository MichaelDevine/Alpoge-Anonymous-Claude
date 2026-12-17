module
public import Proofs.WittVector.WittMatrixZmod23
public import Proofs.WittVector.WittMatrixDet27
public import Proofs.Measure.MeasureEventuallyFilterEq5
public import Proofs.Topology.FilterContinuousDistEqZero2
public import Proofs.Measure.MeasurableMeasureIntegral75
public import Proofs.Measure.MeasureZmodPrime96
public import Proofs.Measure.MeasurePrimeCoprime2
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_10207.AuxNs2450
namespace AuxNs3195
variable {p : ℕ} [Fact p.Prime]

theorem of_matrix_det_lem_2 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {M : Matrix ρ ρ (AuxNs265 p)}
    (hM : IsUnit M.det) : AuxNs564 M := by
  have aux_sym_6395 : IsUnit ((WittVector.constantCoeff : AuxNs265 p →+* aux_sym_1256.aux_sym_7932 p).mapMatrix M).det := by
    rw [← RingHom.map_det]; exact hM.map _
  have key := Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 aux_sym_6395)
  unfold AuxNs564
  convert key using 1
  funext α l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem matrix_lem_9 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {d : ρ → AuxNs265 p} (hd : ∀ r, IsUnit (d r)) :
    AuxNs564 (Matrix.diagonal d) :=
  of_matrix_det_lem_2 (by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr hd)

theorem aux_lem_4473 {v : AuxNs265 p} (aux_sym_6589 : (p : AuxNs265 p) ∣ v - 1) : IsUnit v := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  obtain ⟨y, hy⟩ := aux_sym_6589
  have h0 : WittVector.constantCoeff (v - 1) = 0 := by
    rw [hy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_sub, map_one, sub_eq_zero, WittVector.constantCoeff_apply] at h0
  rw [h0]; exact one_ne_zero

theorem le_of_nnreal_lem_102 {n : ℕ} (f : Fin n → ℝ≥0) (m c : ℕ) : aux_sym_5807 f (m + c) ≤ aux_sym_5807 f m := by
  unfold aux_sym_5807
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : m + c ≤ (j : ℕ)
  · simp [h, show m ≤ (j : ℕ) by omega]
  · simp [h]

theorem matrix_lem_142 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (s : AuxNs265 p) :
    Matrix.transvection x y s =
      (1 : Matrix ρ ρ (AuxNs265 p)).updateRow x (Pi.single x 1 + s • (Pi.single y 1 : ρ → AuxNs265 p)) := by
  refine Matrix.ext fun r l => ?_
  by_cases hr : r = x
  · subst hr
    by_cases hl : l = r
    · subst hl; simp [Matrix.transvection, hxy.symm]
    · by_cases h_step_18595 : l = y
      · subst h_step_18595; simp [Matrix.transvection, hxy]
      · simp [Matrix.transvection, hl, h_step_18595, Ne.symm hl, Ne.symm h_step_18595]
  · simp [Matrix.transvection, hr, Ne.symm hr]

def auxDef_8469 {ρ : Type} [DecidableEq ρ] (x y : ρ) (v : (AuxNs265 p)ˣ) : ρ → AuxNs265 p :=
  fun r => if r = x then (v : AuxNs265 p) else if r = y then ((v⁻¹ : (AuxNs265 p)ˣ) : AuxNs265 p) else 1

theorem matrix_eq_lem_331 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (v : (AuxNs265 p)ˣ) :
    Matrix.diagonal (auxDef_8469 x y v) = Matrix.transvection x y (v : AuxNs265 p) *
      (Matrix.transvection y x (-((v⁻¹ : (AuxNs265 p)ˣ) : AuxNs265 p)) * (Matrix.transvection x y (v : AuxNs265 p) *
        (Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1))))) := by
  rw [show Matrix.transvection x y (-1 : AuxNs265 p) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1)) =
      Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * (Matrix.transvection x y (-1) * 1)) by rw [mul_one]]
  have aux_sym_6589 : (v : AuxNs265 p) * ((v⁻¹ : (AuxNs265 p)ˣ) : AuxNs265 p) = 1 := Units.mul_inv v
  refine Matrix.ext fun r l => ?_
  by_cases hrx : r = x
  · rw [hrx]
    simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, auxDef_8469, Matrix.diagonal_apply]
    by_cases h_step_13788 : l = x
    · rw [h_step_13788]; simp [hxy.symm]
    · by_cases h_step_18595 : l = y
      · rw [h_step_18595]; simp [hxy, aux_sym_6589]
      · simp [Ne.symm h_step_13788, Ne.symm h_step_18595]
  · by_cases h_step_52497 : r = y
    · rw [h_step_52497]
      simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, auxDef_8469, Matrix.diagonal_apply]
      by_cases h_step_13788 : l = x
      · rw [h_step_13788]; simp [hxy.symm]
      · by_cases h_step_18595 : l = y
        · rw [h_step_18595]; simp [hxy, hxy.symm]
        · simp [Ne.symm h_step_13788, Ne.symm h_step_18595]
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ hrx, Matrix.transvection_mul_apply_of_ne _ _ _ _ h_step_52497,
        auxDef_8469, Matrix.diagonal_apply, Matrix.one_apply, hrx, h_step_52497, ite_false]

end AuxNs3195
end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
