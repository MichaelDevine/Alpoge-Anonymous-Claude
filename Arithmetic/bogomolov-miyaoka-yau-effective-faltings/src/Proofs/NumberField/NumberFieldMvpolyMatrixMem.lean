module
public import Proofs.MvPolynomial.MvpolyAlgHomSubalgebra3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

variable {ι T F : Type} [Field F] {x : ι → F} {w : ι → MvPowerSeries T F}

theorem AuxNs1037.aux_sym_39 {m : Type} (s : Finset m) {f : m → MvPowerSeries T F}
    (hf : ∀ i ∈ s, AuxNs1037 x w (f i)) : AuxNs1037 x w (∑ i ∈ s, f i) :=
  Subalgebra.sum_mem (subalgebraDef_28 x w) hf

variable {m : Type} [Fintype m] [DecidableEq m] {M : Matrix m m (MvPowerSeries T F)}

private theorem matrix_eq_lem_19 (hM : ∀ i j, AuxNs1037 x w (M i j)) :
    ∃ N : Matrix m m (subalgebraDef_28 x w),
      (subalgebraDef_28 x w).val.toRingHom.mapMatrix N = M :=
  ⟨fun i j => ⟨M i j, hM i j⟩, rfl⟩

theorem AuxNs1037.det (hM : ∀ i j, AuxNs1037 x w (M i j)) : AuxNs1037 x w M.det := by
  obtain ⟨N, rfl⟩ := matrix_eq_lem_19 hM
  rw [← RingHom.map_det]
  exact N.det.2

theorem det_lem_14 (h : MvPowerSeries.constantCoeff M.det ≠ 0) :
    IsUnit M.det :=
  MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

theorem AuxNs1037.of_det_lem (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hM : ∀ i j, AuxNs1037 x w (M i j)) (h : MvPowerSeries.constantCoeff M.det ≠ 0) (i j : m) :
    AuxNs1037 x w (M⁻¹ i j) := by
  have hinv : Ring.inverse M.det = M.det⁻¹ := by
    rw [← mul_one (Ring.inverse M.det), ← MvPowerSeries.mul_inv_cancel _ h, ← mul_assoc,
      Ring.inverse_mul_cancel _ (det_lem_14 h), one_mul]
  have hadj : AuxNs1037 x w (M.adjugate i j) := by
    obtain ⟨N, rfl⟩ := matrix_eq_lem_19 hM
    rw [← RingHom.map_adjugate]
    exact (N.adjugate i j).2
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, hinv]
  exact ((AuxNs1037.det hM).aux_decl_130 hw0 h).mul hadj

end AuxNs3019.AuxNs4389
