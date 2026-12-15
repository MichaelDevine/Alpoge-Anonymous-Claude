module
public import Proofs.PolynomialRings.GeneratedCotangentSchemesCurvesEqPart2

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

variable {ι T F : Type} [Field F] {x : ι → F} {w : ι → MvPowerSeries T F}

theorem PolynomialRingsNs314.core_arithmetic_prop_lem_8 {m : Type} (s : Finset m) {f : m → MvPowerSeries T F}
    (hf : ∀ i ∈ s, PolynomialRingsNs314 x w (f i)) : PolynomialRingsNs314 x w (∑ i ∈ s, f i) :=
  Subalgebra.sum_mem (polynomialRingsDef_1004 x w) hf

variable {m : Type} [Fintype m] [DecidableEq m] {M : Matrix m m (MvPowerSeries T F)}

private theorem matrix_eq_lem_136 (hM : ∀ i j, PolynomialRingsNs314 x w (M i j)) :
    ∃ N : Matrix m m (polynomialRingsDef_1004 x w),
      (polynomialRingsDef_1004 x w).val.toRingHom.mapMatrix N = M :=
  ⟨fun i j => ⟨M i j, hM i j⟩, rfl⟩

theorem PolynomialRingsNs314.det (hM : ∀ i j, PolynomialRingsNs314 x w (M i j)) : PolynomialRingsNs314 x w M.det := by
  obtain ⟨N, rfl⟩ := matrix_eq_lem_136 hM
  rw [← RingHom.map_det]
  exact N.det.2

theorem det_prop_lem_10 (h : MvPowerSeries.constantCoeff M.det ≠ 0) :
    IsUnit M.det :=
  MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

theorem PolynomialRingsNs314.polynomial_rings_prop_of_det_lem (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hM : ∀ i j, PolynomialRingsNs314 x w (M i j)) (h : MvPowerSeries.constantCoeff M.det ≠ 0) (i j : m) :
    PolynomialRingsNs314 x w (M⁻¹ i j) := by
  have hinv : Ring.inverse M.det = M.det⁻¹ := by
    rw [← mul_one (Ring.inverse M.det), ← MvPowerSeries.mul_inv_cancel _ h, ← mul_assoc,
      Ring.inverse_mul_cancel _ (det_prop_lem_10 h), one_mul]
  have hadj : PolynomialRingsNs314 x w (M.adjugate i j) := by
    obtain ⟨N, rfl⟩ := matrix_eq_lem_136 hM
    rw [← RingHom.map_adjugate]
    exact (N.adjugate i j).2
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, hinv]
  exact ((PolynomialRingsNs314.det hM).core_arithmetic_eq_lem_90 hw0 h).mul hadj

end Corollaries.GeneratedCotangent
