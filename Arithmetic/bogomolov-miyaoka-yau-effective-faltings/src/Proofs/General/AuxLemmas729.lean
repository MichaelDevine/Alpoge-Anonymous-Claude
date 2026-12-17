import Proofs.Complex.ComplexFinsetCardEq
noncomputable section
namespace aux_sym_5167.aux_sym_7037
open AuxNs6291 AuxNs2870

theorem aux_sym_8169 : auxDef_7400 := by
  intro L dl aux_sym_4070 pl fd _ kl pb
  exact ⟨pb,
    fun hc hR => exists_of_complex_lem_37 pb hc hR,
    fun hc hR => of_complex_lem_26 dl pb hc hR,
    fun hc hQ hQ' => aux_sym_2078 fd dl kl pb hc hQ hQ',
    fun hc hQ hφ => aux_lem_33023 L dl aux_sym_4070 kl pb hc hQ hφ,
    fun hc hQ hφ => aux_eq_lem_13504 L dl fd kl pb hc hQ hφ,
    fun hc aux_sym_5630 hQ hφ => aux_lem_22649 L dl fd kl pb hc aux_sym_5630 hQ hφ,
    fun hc aux_sym_7413 hφ => complex_le_lem_53 L dl pl fd kl pb hc aux_sym_7413 hφ,
    fun hc hX hQ => eq_zero_of_complex_lem_50 L dl fd kl pb hc hX hQ,
    fun hc hX aux_sym_8248 hφ => mem_of_complex_lem_7 L dl fd kl pb hc hX aux_sym_8248 hφ,
    fun hc hX aux_sym_8248 aux_sym_5952 hφ => submodule_complex_eq_lem_2 L dl fd kl pb hc hX aux_sym_8248 aux_sym_5952 hφ,
    fun hc tg => complex_eq_lem_358 L dl fd kl pb hc tg,
    fun hc hφ h0 hψ => complex_sum_lem_37 L dl aux_sym_4070 pl fd kl pb hc hφ h0 hψ⟩

end aux_sym_5167.aux_sym_7037
