import Proofs.CoreArithmetic.OrderCoreArithmetic2590
import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart8
import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart6
import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs52CutCoreArithmetic688
import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs52OrientationCoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs52OrientationCoreArithmeticEqPart2
import Proofs.CombinatoricsGraph.CoreArithmeticNs52CombinatoricsGraphEq
import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart7
import Proofs.CoreArithmetic.CoreArithmeticNs52CocycleCoreArithmeticStruct442
import Proofs.CombinatoricsGraph.CoreArithmeticNs52WalkCoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart3
import Proofs.CombinatoricsGraph.CoreArithmeticNs52CoreAbsLt420
import Proofs.CoreArithmetic.CoreArithmeticNs2042CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs2042AbsEq552
import Proofs.CoreArithmetic.CoreArithmeticNs2042CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2042CoreArithmetic48
import Proofs.CoreArithmetic.CoreArithmeticNs2042ParityZmod46
import Proofs.CombinatoricsGraph.CoreArithmeticNs2042CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2042CircularCoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2042CoreArithmeticEqPart2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2042OrientationCoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2042WalkCoreArithmeticEq

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
open CoreArithmeticNs52

theorem core_arithmetic_prop_lem_2590 : WittSubspaceNs1034 where
  erase := core_arithmetic_eq_lem_13802
  val_fld_4240 := core_arithmetic_eq_lem_21752
  val_fld_4972 := core_arithmetic_eq_lem_2948
  val_fld_5916 := core_arithmetic_eq_lem_4698
  val_fld_4520 := core_arithmetic_eq_lem_20972
  val_fld_6614 := combinatorics_graph_eq_lem_690
  val_fld_3746 := core_arithmetic_eq_lem_21004
  val_fld_3460 := core_arithmetic_eq_lem_9780
  val_fld_1162 := combinatorics_graph_eq_lem_3856
  val_fld_6718 := core_arithmetic_eq_lem_25594

theorem IsCombinatoricsGraphIffPred16 : CMFieldProperties := by
  have o := Order.core_arithmetic_prop_lem_2590
  have normalForm := o.normalForm
  have branch := o.branch normalForm
  have val_fld_6504 := o.val_fld_6504 normalForm branch (o.ideal_prop_of_prime_spectrum_val_lem_2 normalForm branch)
  have val_fld_2440 := o.val_fld_2440 normalForm branch
  have val_fld_642 := o.val_fld_642
  have val_fld_4346 := CoreArithmeticNs52.core_arithmetic_eq_lem_22486 normalForm
  have val_fld_6370 := CoreArithmeticNs52.core_arithmetic_eq_lem_16440 val_fld_4346
  have val_fld_3552 := CoreArithmeticNs52.core_arithmetic_mem_lem_680 normalForm branch val_fld_2440 val_fld_4346
  have val_fld_5508 := CoreArithmeticNs52.core_arithmetic_eq_lem_16862 normalForm branch val_fld_642 val_fld_4346 val_fld_3552
  have least := CoreArithmeticNs52.core_arithmetic_eq_lem_1758 normalForm branch val_fld_4346
  have chain := CoreArithmeticNs52.MatrixLinearNs498 normalForm branch val_fld_6504 val_fld_4346 least
  have val_fld_3446 := CoreArithmeticNs52.core_arithmetic_eq_lem_8986 val_fld_6504 val_fld_4346 chain
  have IsPrimeSpectrumIdealNormIdealExistsPred14 := CoreArithmeticNs52.combinatorics_graph_eq_lem_4618 normalForm branch val_fld_4346 least
  have val_fld_1602 := CoreArithmeticNs52.core_arithmetic_eq_lem_2770 normalForm branch val_fld_6504 val_fld_4346 chain
  have val_fld_2652 := CoreArithmeticNs52.core_arithmetic_eq_lem_11842 normalForm val_fld_4346 val_fld_6370
  exact ⟨normalForm, branch, val_fld_6504, o.val_fld_5926 o.val_fld_6338, val_fld_642, o.val_fld_2570, val_fld_4346, val_fld_6370,
    val_fld_5508, chain, val_fld_3446, IsPrimeSpectrumIdealNormIdealExistsPred14, val_fld_1602, val_fld_2652⟩

theorem core_arithmetic_eq_lem_20266 : CoreArithmeticStruct280 := core_arithmetic_prop_lem_2590.top IsCombinatoricsGraphIffPred16

theorem core_arithmetic_eq_lem_6780 : CoreArithmeticStruct504 where
  sum_eq_lem_1714 := IsCombinatoricsGraphIffPred16.val_fld_4346
  carry := IsCombinatoricsGraphIffPred16.val_fld_6370
  lift d V _ _ ε π φ ε' h hd hf := core_arithmetic_eq_lem_20266.val_fld_3460 d V ε π φ ε' h hf fun i hi => absurd hi (hd i)
  val_fld_3850 := combinatorics_graph_eq_lem_5862 IsCombinatoricsGraphIffPred16.normalForm IsCombinatoricsGraphIffPred16.branch IsCombinatoricsGraphIffPred16.val_fld_4346 IsCombinatoricsGraphIffPred16.chain IsCombinatoricsGraphIffPred16.IsPrimeSpectrumIdealNormIdealExistsPred14
  flat := core_arithmetic_eq_lem_10328 IsCombinatoricsGraphIffPred16.val_fld_4346 IsCombinatoricsGraphIffPred16.val_fld_6370 IsCombinatoricsGraphIffPred16.chain
  fix := abs_exists_lem_290 IsCombinatoricsGraphIffPred16.normalForm IsCombinatoricsGraphIffPred16.branch IsCombinatoricsGraphIffPred16.val_fld_4346 IsCombinatoricsGraphIffPred16.chain IsCombinatoricsGraphIffPred16.IsPrimeSpectrumIdealNormIdealExistsPred14
  twist d V _ _ ε m col φ l _ := core_arithmetic_eq_lem_20266.val_fld_3746 d V ε m col φ l
  group d V _ _ ε v h := core_arithmetic_eq_lem_20266.val_fld_6718 d V ε v h.2

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
