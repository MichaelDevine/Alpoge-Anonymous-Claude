module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly25

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry

attribute [-instance] AuxNs4306.witt_lem_2

theorem aux_lem_14627 : auxDef_609 := by
  intro hz b
  obtain ⟨h, hpre, h_step_3470, h_step_41252⟩ := hz b
  refine ⟨h, ?_, h_step_41252⟩
  rw [schemeSheafDef_31, Scheme.IdealSheafData.vanishingIdeal_ideal]
  refine (congrArg PrimeSpectrum.vanishingIdeal hpre).trans ?_
  rw [← PrimeSpectrum.zeroLocus_span]
  exact (PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical (Ideal.span {h})).trans h_step_3470.radical

end aux_sym_5167.V.aux_sym_956
