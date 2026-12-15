module
public import Proofs.AbelianHeights.CorollariesNumberFieldProd90
public import Proofs.AbelianHeights.CorollariesLe128
public import Proofs.AbelianHeights.CorollariesLocalEq60Part5
public import Proofs.AbelianHeights.CorollariesLocalEq60Part4
public import Proofs.AbelianHeights.CorollariesLocalEq450
public import Proofs.AbelianHeights.CorollariesLocalEq60
public import Proofs.AbelianHeights.CorollariesLocalEq60Part3
public import Proofs.AbelianHeights.CorollariesCoreArithmeticLtPart5
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart2

@[expose] public section

namespace Corollaries

open AbcStatement

private theorem core_arithmetic_prop_lem_2986 (h_step_hyp_21286 : PrimeSpectrumStruct22)
    (h_eq_hyp_3940 : IsAbelianHeightsEqPred346) (h_step_hyp_5028 : PrimeSpectrumIdealNormIdealStruct12) (h_step_hyp_496 : AbelianHeightsStruct186)
    (h_le_hyp_8720 : IsAbelianHeightsLtPred18) (h_step_hyp_3872 : IsAbelianHeightsExistsPred216) (hU : Uniform2) :
    IsDiscrFinrankAbsExistsPred30 ∧ IsDiscrFinrankAbsExistsPred18 :=
  h_step_hyp_3872 fun ε hε hε' d ↦
    let ⟨A, hA⟩ := hU ε hε d
    ⟨A, h_le_hyp_8720 d ε A hε hε' hA (h_eq_hyp_3940 h_step_hyp_21286) h_step_hyp_5028 h_step_hyp_496⟩

private theorem core_arithmetic_prop_lem_1484 (h_step_hyp_21286 : PrimeSpectrumStruct22)
    (h_eq_hyp_3940 : IsAbelianHeightsEqPred346) (h_step_hyp_5028 : PrimeSpectrumIdealNormIdealStruct12) (h_step_hyp_496 : AbelianHeightsStruct186)
    (h_le_hyp_8720 : IsAbelianHeightsLtPred38) (h_step_hyp_3872 : IsAbelianHeightsExistsPred22) (hU : IsCoreArithmeticExistsPred98) :
    IsDiscrFinrankAbsExistsPred38 ∧ IsDiscrFinrankAbsExistsPred34 :=
  h_step_hyp_3872 fun ε hε hε' d ↦
    let ⟨C, hC⟩ := hU ε hε d
    ⟨C, h_le_hyp_8720 d ε C hε hε' hC (h_eq_hyp_3940 h_step_hyp_21286) h_step_hyp_5028 h_step_hyp_496⟩

theorem core_arithmetic_eq_lem_15714 : IsAbelianHeightsEqPred122 := fun hU ↦
  (core_arithmetic_prop_lem_2986 abelian_heights_eq_lem_2600 abelian_heights_exists_lem_32
    abelian_heights_eq_lem_2426 prime_spectrum_eq_lem_20 abelian_heights_eq_lem_1248 discr_finrank_abs_exists_lem_4 hU).1

theorem core_arithmetic_eq_lem_15812 : IsAbelianHeightsEqPred340 := fun hU ↦
  (core_arithmetic_prop_lem_2986 abelian_heights_eq_lem_2600 abelian_heights_exists_lem_32
    abelian_heights_eq_lem_2426 prime_spectrum_eq_lem_20 abelian_heights_eq_lem_1248 discr_finrank_abs_exists_lem_4 hU).2

theorem core_arithmetic_eq_lem_4728 : IsAbelianHeightsEqPred138 := fun hU ↦
  (core_arithmetic_prop_lem_1484 abelian_heights_eq_lem_2600 abelian_heights_exists_lem_32
    abelian_heights_eq_lem_2426 prime_spectrum_eq_lem_20 abelian_heights_le_lem_116 core_arithmetic_eq_lem_18146
    hU).1

theorem core_arithmetic_eq_lem_20758 : IsAbelianHeightsEqPred400 := fun hU ↦
  (core_arithmetic_prop_lem_1484 abelian_heights_eq_lem_2600 abelian_heights_exists_lem_32
    abelian_heights_eq_lem_2426 prime_spectrum_eq_lem_20 abelian_heights_le_lem_116 core_arithmetic_eq_lem_18146
    hU).2

end Corollaries
