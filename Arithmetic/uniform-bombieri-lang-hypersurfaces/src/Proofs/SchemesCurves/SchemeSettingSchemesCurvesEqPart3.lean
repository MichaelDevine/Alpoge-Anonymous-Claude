module
public import Proofs.ArtinGalois.SchemeSettingAttributeArtinGaloisEq

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry

attribute [-instance] SchemesCurvesNs610.witt_eq_lem_2

theorem schemes_curves_eq_lem_1788 : IsArtinGaloisEqPred50 := by
  intro hz b
  obtain ⟨h, hpre, h_integral_hyp_2, h_step_hyp_46676⟩ := hz b
  refine ⟨h, ?_, h_step_hyp_46676⟩
  rw [idealSchemeDef_44, Scheme.IdealSheafData.vanishingIdeal_ideal]
  refine (congrArg PrimeSpectrum.vanishingIdeal hpre).trans ?_
  rw [← PrimeSpectrum.zeroLocus_span]
  exact (PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical (Ideal.span {h})).trans h_integral_hyp_2.radical

end Arithmetic2.V.SchemeSetting
