import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart29
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart7
import Proofs.CoreArithmetic.CoreArithmeticNs3868AbsLt338
import Proofs.CoreArithmetic.CoreArithmeticNs1664CoreArithmeticLe
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart8
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart12
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart60

namespace Arithmetic2.AbelianHeights

open CoreArithmeticNs3868 in
private theorem core_arithmetic_le_lem_976 {r r' : ℕ} (h : r ≤ r') (x : ℕ) : coreArithmeticDef_2796 r x ≤ coreArithmeticDef_2796 r' x :=
  ack_mono_left (x + 5) h

open CoreArithmeticNs3868 in
theorem core_arithmetic_eq_lem_8000 (hD : IsCoreArithmeticLePred54) (hR : IsCoreArithmeticLePred396)
    (hP : IsCoreArithmeticLePred330) :
    (IsPrimeSpectrumIdealNormIdealLePred6 fun g n d => ack 40 (g + n + d + 5)) ∧ IsPrimeSpectrumExistsPred6 ∧
      IsPrimeSpectrumEqPred8 := by
  have hN := core_arithmetic_eq_lem_18994
  have h_step_hyp_62280 := (CoreArithmeticNs2522.computable_le_lem_28).2.2 5 le_rfl
  have h_le_hyp_4148 : ∀ g, 4 * CoreArithmeticNs2522.coreArithmeticDef_1530 g ≤ coreArithmeticDef_2796 4 g := hN.2.2.2.1
  have h_step_hyp_10350 : ∀ g, CoreArithmeticNs2522.coreArithmeticDef_1674 g ≤ coreArithmeticDef_2796 10 g := fun g =>
    (h_le_hyp_4148 g).trans (core_arithmetic_le_lem_976 (by norm_num) g)
  refine ⟨core_arithmetic_prop_lem_1574 core_arithmetic_eq_lem_16244 (r := 25)
    Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256.core_arithmetic_eq_lem_22082
    (core_arithmetic_eq_lem_25008 CoreArithmeticNs2522.computable_le_lem_28.1.1 CoreArithmeticNs2522.computable_le_lem_28.1.2.1
      (B := coreArithmeticDef_318) core_arithmetic_eq_lem_2198
      core_arithmetic_lt_lem_668
      (core_arithmetic_lt_lem_12 core_arithmetic_eq_lem_18034 WittSubspaceNs1154.witt_subspace_eq_lem_2032)
      CoreArithmeticNs2522.computable_le_lem_28.1.2.2)
    core_arithmetic_eq_lem_1596 matrix_exists_lem_288 (fun _ _ hM hd => polynomial_rings_prop_lem_82 hM hd)
    CoreArithmeticNs2522.artin_galois_ne_zero_lem_20 CoreArithmeticNs2522.schemes_curves_exists_lem_4
    CoreArithmeticNs2522.schemes_curves_exists_lem_24 CoreArithmeticNs2522.schemes_curves_ne_zero_lem_36 (by norm_num)
    (fun g n => CoreArithmeticNs1664.core_arithmetic_le_lem_2040 (by norm_num) g n)
    (fun g n M d => CoreArithmeticNs1664.core_arithmetic_le_lem_978 (by norm_num) g n M d)
    (fun g => hN.2.2.2.2.2 10 _ _ _ _ (by norm_num) hD hR h_step_hyp_10350 g)
    (fun g => (h_le_hyp_4148 g).trans (core_arithmetic_le_lem_976 (by norm_num) g))
    (fun g => (hR g).trans (core_arithmetic_le_lem_976 (by norm_num) g))
    (fun g M => (h_step_hyp_62280.2.2.2 g M).trans (ack_mono_left _ (by norm_num)))
    (fun g M => (hP g M).trans (core_arithmetic_le_lem_976 (by norm_num) _))
    (fun g M => (hN.2.2.2.2.1 g M).trans ?_), core_arithmetic_eq_lem_23558, core_arithmetic_eq_lem_7138⟩
  gcongr
  exact_mod_cast core_arithmetic_le_lem_976 (by norm_num) _

theorem core_arithmetic_eq_lem_442 :
    (CoreArithmeticNs3868.IsPrimeSpectrumIdealNormIdealLePred6 fun g n d => ack 40 (g + n + d + 5)) ∧ IsPrimeSpectrumExistsPred6 ∧
      IsPrimeSpectrumEqPred8 :=
  core_arithmetic_eq_lem_8000 core_arithmetic_le_lem_2098 core_arithmetic_eq_lem_15916 core_arithmetic_eq_lem_10350

end Arithmetic2.AbelianHeights
