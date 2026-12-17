import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace33
import Proofs.Measure.MeasureIntegralNumberField7

namespace aux_sym_5167.aux_sym_7962.Field

theorem aux_lem_23993 (m : auxDef_2724) (n : AuxNs1513.AuxNs495) (o : AuxNs1513.numberFieldDef_222) : aux_sym_956 := by
  intro F K _ _ _ _ g j pos hK ht
  obtain ⟨aux_sym_7455, ⟨C, hC, hd, e⟩, good⟩ := m F K g j pos hK ht
  refine ⟨⟨e ▸ n F g C pos (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit hC hd, aux_sym_7455⟩, fun w hw h => ?_⟩
  obtain ⟨O, D, μ, Φ, hO, hD, hd', hΦ, e'⟩ := good w h
  exact o F g _ w O D μ Φ pos hO hw hD hd' hΦ e'

end aux_sym_5167.aux_sym_7962.Field
