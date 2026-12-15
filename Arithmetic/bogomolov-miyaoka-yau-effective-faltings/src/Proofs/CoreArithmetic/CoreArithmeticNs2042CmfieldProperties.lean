import Proofs.CoreArithmetic.CoreArithmeticNs2162CoreArithmeticExistsPart2

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
open Order CoreArithmeticNs52

structure CMFieldProperties : Prop where
  normalForm : DyadicSignedPlaquetteExpansion
  branch : MatrixLinearNs118
  val_fld_6504 : IsCoreArithmeticEqPred12
  val_fld_5926 : CoreArithmeticStruct236
  val_fld_642 : IsCoreArithmeticExistsPred336
  val_fld_2570 : IsCoreArithmeticLtPred90
  val_fld_4346 : IsCombinatoricsGraphMemPred
  val_fld_6370 : IsPrimeEqPred8
  val_fld_5508 : IsCombinatoricsGraphNePred4
  chain : Chain2
  val_fld_3446 : ValStruct2
  IsPrimeSpectrumIdealNormIdealExistsPred14 : IsCardAbsSumExistsPred
  val_fld_1602 : IsMonoCardIffPred
  val_fld_2652 : IsCombinatoricsGraphIffPred26

def IsCoreArithmeticEqPred874 : Prop := CMFieldProperties → IsAbsExistsPred12

def IsCoreArithmeticEqPred2866 : Prop := CMFieldProperties → IsCoreArithmeticMemPred12

def IsCoreArithmeticEqPred648 : Prop := CMFieldProperties → IsAbsExistsPred12 → IsCoreArithmeticMemPred12 → IsAbsMemPred2

def IsCoreArithmeticEqPred2922 : Prop := CMFieldProperties → IsCoreArithmeticNePred16

def IsCoreArithmeticEqPred3014 : Prop := CMFieldProperties → IsAbsExistsPred12 → IsMonoAbsExistsPred

def IsCoreArithmeticEqPred1286 : Prop := CMFieldProperties → IsCoreArithmeticExistsPred384

def IsCoreArithmeticEqPred2986 : Prop := CMFieldProperties → IsCoreArithmeticExistsPred384 → IsMonoCardExistsPred

def IsCoreArithmeticEqPred390 : Prop := CMFieldProperties → IsCoreArithmeticNePred18

def IsCoreArithmeticEqPred2316 : Prop := CMFieldProperties → IsCardExistsPred96

def IsCoreArithmeticEqPred1046 : Prop := CMFieldProperties → IsCoreArithmeticExistsPred384 → IsCardExistsPred96 → IsCoreArithmeticEqPred1450

structure WittSubspaceNs1034 : Prop where
  erase : IsCoreArithmeticEqPred874
  val_fld_4240 : IsCoreArithmeticEqPred2866
  val_fld_4972 : IsCoreArithmeticEqPred648
  val_fld_5916 : IsCoreArithmeticEqPred2922
  val_fld_4520 : IsCoreArithmeticEqPred3014
  val_fld_6614 : IsCoreArithmeticEqPred1286
  val_fld_3746 : IsCoreArithmeticEqPred2986
  val_fld_3460 : IsCoreArithmeticEqPred390
  val_fld_1162 : IsCoreArithmeticEqPred2316
  val_fld_6718 : IsCoreArithmeticEqPred1046

structure CoreArithmeticStruct280 : Prop where
  erase : IsAbsExistsPred12
  val_fld_4972 : IsAbsMemPred2
  val_fld_5916 : IsCoreArithmeticNePred16
  val_fld_4520 : IsMonoAbsExistsPred
  val_fld_3746 : IsMonoCardExistsPred
  val_fld_3460 : IsCoreArithmeticNePred18
  val_fld_6718 : IsCoreArithmeticEqPred1450

theorem WittSubspaceNs1034.top (h : WittSubspaceNs1034) (IsCombinatoricsGraphIffPred16 : CMFieldProperties) : CoreArithmeticStruct280 := by
  have erase : IsAbsExistsPred12 := h.erase IsCombinatoricsGraphIffPred16
  have val_fld_4240 : IsCoreArithmeticMemPred12 := h.val_fld_4240 IsCombinatoricsGraphIffPred16
  have val_fld_4972 : IsAbsMemPred2 := h.val_fld_4972 IsCombinatoricsGraphIffPred16 erase val_fld_4240
  have val_fld_5916 : IsCoreArithmeticNePred16 := h.val_fld_5916 IsCombinatoricsGraphIffPred16
  have val_fld_4520 : IsMonoAbsExistsPred := h.val_fld_4520 IsCombinatoricsGraphIffPred16 erase
  have val_fld_6614 : IsCoreArithmeticExistsPred384 := h.val_fld_6614 IsCombinatoricsGraphIffPred16
  have val_fld_3746 : IsMonoCardExistsPred := h.val_fld_3746 IsCombinatoricsGraphIffPred16 val_fld_6614
  have val_fld_3460 : IsCoreArithmeticNePred18 := h.val_fld_3460 IsCombinatoricsGraphIffPred16
  have val_fld_1162 : IsCardExistsPred96 := h.val_fld_1162 IsCombinatoricsGraphIffPred16
  have val_fld_6718 : IsCoreArithmeticEqPred1450 := h.val_fld_6718 IsCombinatoricsGraphIffPred16 val_fld_6614 val_fld_1162
  exact ⟨erase, val_fld_4972, val_fld_5916, val_fld_4520, val_fld_3746, val_fld_3460, val_fld_6718⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
