module
public import Proofs.ConvexMeasure.CorollariesNormIntegral

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma matrix_linear_prop_lem_2488 (L : PeriodPair) :
    IsAddFundamentalDomain L.lattice (ZSpan.fundamentalDomain L.basis) volume := by
  have h := ZSpan.isAddFundamentalDomain L.basis (volume : Measure ℂ)
  rwa [← L.lattice_eq_span_range_basis] at h

private lemma matrix_linear_eq_lem_9944 :
    volume (ZSpan.fundamentalDomain Complex.basisOneI) = 1 := by
  have h : ZSpan.fundamentalDomain Complex.basisOneI =
      Complex.measurableEquivPi ⁻¹' (Set.univ.pi fun _ => Set.Ico 0 1) := by
    ext z
    simp [ZSpan.mem_fundamentalDomain, Complex.measurableEquivPi, Fin.forall_fin_two]
  rw [h, Complex.volume_preserving_equiv_pi.measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp

private lemma matrix_linear_eq_lem_8834 (L : PeriodPair) :
    volume (ZSpan.fundamentalDomain L.basis) = ENNReal.ofReal (absDef_354 L) := by
  rw [ZSpan.measure_fundamentalDomain L.basis volume Complex.basisOneI,
    matrix_linear_eq_lem_9944, mul_one, Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, Complex.coe_basisOneI_repr, PeriodPair.basis_zero,
    PeriodPair.basis_one, Matrix.cons_val_zero, Matrix.cons_val_one, absDef_354, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  congr 1
  rw [← abs_neg]
  ring_nf

theorem matrix_linear_eq_lem_1928 : IsMeasurableSumIntegralLePred := by
  intro L n k hn
  have hF := matrix_linear_prop_lem_2488 L
  have : VAddInvariantMeasure L.lattice ℂ volume :=
    inferInstanceAs (VAddInvariantMeasure L.lattice.toAddSubgroup ℂ volume)
  have hvol := matrix_linear_eq_lem_8834 L
  have key : ∫⁻ w, n w =
      ∫⁻ w in ZSpan.fundamentalDomain L.basis, ∑' l : L.lattice, n (w + l) := by
    rw [hF.lintegral_eq_tsum'' n, ← lintegral_tsum]
    · refine lintegral_congr fun w => tsum_congr fun l => ?_
      rw [Submodule.vadd_def, vadd_eq_add, add_comm]
    · intro l
      have hmp := measurePreserving_add_left (volume : Measure ℂ) (l : ℂ)
      have h := hn.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
      refine h.restrict.congr (Filter.Eventually.of_forall fun w => ?_)
      simp [Submodule.vadd_def, vadd_eq_add]
  have hpos : 0 < absDef_354 L := by
    rw [← ENNReal.ofReal_pos, ← hvol]
    exact pos_iff_ne_zero.2 (ZSpan.measure_fundamentalDomain_ne_zero L.basis)
  refine ⟨fun h => ?_, fun h => ?_, hpos⟩
  · rw [key, ← hvol, ← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_ae h)
  · rw [key, ← hvol, ← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_ae h)

end Corollaries
