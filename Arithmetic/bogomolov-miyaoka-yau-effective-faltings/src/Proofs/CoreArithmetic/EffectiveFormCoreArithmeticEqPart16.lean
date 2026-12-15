import Proofs.CombinatoricsGraph.MatrixLinearNs1114SumEq1122
noncomputable section
namespace Arithmetic2.EffectiveForm
open CoreArithmeticNs3662 MatrixLinearNs1114

theorem core_arithmetic_eq_lem_18906 : IsMatrixLinearEqPred1022 := by
  intro L dl IsMatrixLinearExistsPred212 pl fd _ kl pb
  exact ⟨pb,
    fun hc hR => core_arithmetic_exists_lem_1062 pb hc hR,
    fun hc hR => core_arithmetic_eq_lem_920 dl pb hc hR,
    fun hc hQ hQ' => core_arithmetic_eq_lem_4430 fd dl kl pb hc hQ hQ',
    fun hc hQ hφ => core_arithmetic_eq_lem_25468 L dl IsMatrixLinearExistsPred212 kl pb hc hQ hφ,
    fun hc hQ hφ => core_arithmetic_eq_lem_20950 L dl fd kl pb hc hQ hφ,
    fun hc mkPlacedTensor hQ hφ => core_arithmetic_eq_lem_17490 L dl fd kl pb hc mkPlacedTensor hQ hφ,
    fun hc core_arithmetic_eq_lem_17194 hφ => combinatorics_graph_le_lem_2762 L dl pl fd kl pb hc core_arithmetic_eq_lem_17194 hφ,
    fun hc hX hQ => core_arithmetic_eq_zero_lem_380 L dl fd kl pb hc hX hQ,
    fun hc hX absDef_436 hφ => matrix_linear_mem_lem_142 L dl fd kl pb hc hX absDef_436 hφ,
    fun hc hX absDef_436 matrix_eq_zero_lem_168 hφ => submodule_eq_lem_118 L dl fd kl pb hc hX absDef_436 matrix_eq_zero_lem_168 hφ,
    fun hc tg => matrix_linear_eq_lem_6752 L dl fd kl pb hc tg,
    fun hc hφ h0 hψ => sum_eq_lem_2218 L dl IsMatrixLinearExistsPred212 pl fd kl pb hc hφ h0 hψ⟩

end Arithmetic2.EffectiveForm
