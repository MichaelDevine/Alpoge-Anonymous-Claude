import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

theorem aux_lem_23254 : numberFieldPlaceDef_5 := by
  intro F _ _ l a
  rw [Valuation.mem_valuationSubring_iff, NumberField.FinitePlace.mk_apply,
    NumberField.FinitePlace.norm_embedding]
  simp [NumberField.HeightOneSpectrum.adicAbv, IsDedekindDomain.HeightOneSpectrum.adicAbv,
    IsDedekindDomain.HeightOneSpectrum.adicAbvDef,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)]

end aux_sym_5167.AuxNs2369
