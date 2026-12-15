import Proofs.CombinatoricsGraph.CoreArithmeticNs52MatrixLt

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52
open Order

def IsCoreArithmeticEqPred2566 : Prop := DyadicSignedPlaquetteExpansion → IsCombinatoricsGraphMemPred

def IsWittSubspaceEqPred280 : Prop := IsCombinatoricsGraphMemPred → IsPrimeEqPred8

def IsCoreArithmeticEqPred2672 : Prop := DyadicSignedPlaquetteExpansion → MatrixLinearNs118 → IsCoreArithmeticEqPred2000 → IsCombinatoricsGraphMemPred → CoreArithmeticNs826

def IsCoreArithmeticEqPred1878 : Prop := DyadicSignedPlaquetteExpansion → MatrixLinearNs118 → IsCoreArithmeticExistsPred336 → IsCombinatoricsGraphMemPred → CoreArithmeticNs826 → IsCombinatoricsGraphNePred4

def IsCoreArithmeticEqPred3000 : Prop := IsCoreArithmeticExistsPred336 → IsCoreArithmeticLtPred90 → IsCombinatoricsGraphMemPred → IsPrimeEqPred8 → IsCombinatoricsGraphNePred4 → IsCombinatoricsGraphEqPred10

def IsCoreArithmeticEqPred1910 : Prop := DyadicSignedPlaquetteExpansion → MatrixLinearNs118 → IsCombinatoricsGraphMemPred → MatrixLinearNs1578

def IsCoreArithmeticEqPred972 : Prop := DyadicSignedPlaquetteExpansion → MatrixLinearNs118 → IsCoreArithmeticEqPred12 → IsCombinatoricsGraphMemPred → MatrixLinearNs1578 → Chain2

def IsCoreArithmeticEqPred2524 : Prop := IsCoreArithmeticEqPred12 → IsCombinatoricsGraphMemPred → Chain2 → ValStruct2

def IsCoreArithmeticEqPred1150 : Prop := DyadicSignedPlaquetteExpansion → MatrixLinearNs118 → IsCombinatoricsGraphMemPred → MatrixLinearNs1578 → IsCardAbsSumExistsPred

def IsCoreArithmeticEqPred198 : Prop := DyadicSignedPlaquetteExpansion → MatrixLinearNs118 → IsCombinatoricsGraphMemPred → Chain2 → IsCardAbsSumExistsPred → CoreArithmeticNs360

def IsCoreArithmeticEqPred1250 : Prop := IsCombinatoricsGraphMemPred → IsPrimeEqPred8 → Chain2 → IsCombinatoricsGraphEqPred16

def IsCoreArithmeticEqPred2540 : Prop := DyadicSignedPlaquetteExpansion → MatrixLinearNs118 → IsCombinatoricsGraphMemPred → Chain2 → IsCardAbsSumExistsPred → ConvexMeasureConeNs2

def IsCoreArithmeticEqPred2024 : Prop := IsCombinatoricsGraphMemPred → Chain2 → IsCombinatoricsGraphExistsPred48

def IsCoreArithmeticEqPred1220 : Prop := DyadicSignedPlaquetteExpansion → MatrixLinearNs118 → IsCoreArithmeticEqPred12 → IsCombinatoricsGraphMemPred → Chain2 → IsMonoCardIffPred

def IsArtinGaloisEqPred478 : Prop := IsCoreArithmeticEqPred12 → IsCombinatoricsGraphMemPred → ValStruct2 → IsCombinatoricsGraphExistsPred48 → IsMonoCardIffPred → ConvexMeasureNs

def IsCoreArithmeticEqPred26 : Prop := CoreArithmeticStruct236 → IsCoreArithmeticEqPred12 → IsCombinatoricsGraphMemPred → IsPrimeEqPred8 → Chain2 → IsCardExistsPred4

def IsCoreArithmeticEqPred1460 : Prop := DyadicSignedPlaquetteExpansion → IsCombinatoricsGraphMemPred → IsPrimeEqPred8 → IsCombinatoricsGraphIffPred26

def IsCoreArithmeticEqPred2548 : Prop := IsCoreArithmeticEqPred12 → IsCombinatoricsGraphMemPred → IsPrimeEqPred8 → Chain2 → IsCombinatoricsGraphExistsPred48 → IsCardExistsPred4 → IsCombinatoricsGraphIffPred26 → IsCombinatoricsGraphEqPred18

structure WittSubspaceNs1034 : Prop where
  val_fld_4346 : IsCoreArithmeticEqPred2566
  val_fld_6370 : IsWittSubspaceEqPred280
  val_fld_3552 : IsCoreArithmeticEqPred2672
  val_fld_5508 : IsCoreArithmeticEqPred1878
  val_fld_5544 : IsCoreArithmeticEqPred3000
  least : IsCoreArithmeticEqPred1910
  chain : IsCoreArithmeticEqPred972
  val_fld_3446 : IsCoreArithmeticEqPred2524
  IsPrimeSpectrumIdealNormIdealExistsPred14 : IsCoreArithmeticEqPred1150
  val_fld_3850 : IsCoreArithmeticEqPred198
  val_fld_6460 : IsCoreArithmeticEqPred1250
  fix : IsCoreArithmeticEqPred2540
  val_fld_836 : IsCoreArithmeticEqPred2024
  val_fld_1602 : IsCoreArithmeticEqPred1220
  twist : IsArtinGaloisEqPred478
  val_fld_4046 : IsCoreArithmeticEqPred26
  val_fld_2652 : IsCoreArithmeticEqPred1460
  val_fld_6586 : IsCoreArithmeticEqPred2548

structure CoreArithmeticStruct504 : Prop where
  sum_eq_lem_1714 : IsCombinatoricsGraphMemPred
  carry : IsPrimeEqPred8
  lift : IsCombinatoricsGraphEqPred10
  val_fld_3850 : CoreArithmeticNs360
  flat : IsCombinatoricsGraphEqPred16
  fix : ConvexMeasureConeNs2
  twist : ConvexMeasureNs
  group : IsCombinatoricsGraphEqPred18

theorem core_arithmetic_eq_lem_23324 (o : Order.WittSubspaceNs1034) (h : WittSubspaceNs1034) : CoreArithmeticStruct504 := by
  have normalForm := o.normalForm
  have branch := o.branch normalForm
  have val_fld_6504 := o.val_fld_6504 normalForm branch (o.ideal_prop_of_prime_spectrum_val_lem_2 normalForm branch)
  have val_fld_2440 := o.val_fld_2440 normalForm branch
  have val_fld_642 := o.val_fld_642
  have val_fld_2570 := o.val_fld_2570
  have val_fld_5926 := o.val_fld_5926 o.val_fld_6338
  have val_fld_4346 : IsCombinatoricsGraphMemPred := h.val_fld_4346 normalForm
  have val_fld_6370 : IsPrimeEqPred8 := h.val_fld_6370 val_fld_4346
  have val_fld_3552 : CoreArithmeticNs826 := h.val_fld_3552 normalForm branch val_fld_2440 val_fld_4346
  have val_fld_5508 : IsCombinatoricsGraphNePred4 := h.val_fld_5508 normalForm branch val_fld_642 val_fld_4346 val_fld_3552
  have val_fld_5544 : IsCombinatoricsGraphEqPred10 := h.val_fld_5544 val_fld_642 val_fld_2570 val_fld_4346 val_fld_6370 val_fld_5508
  have least : MatrixLinearNs1578 := h.least normalForm branch val_fld_4346
  have chain : Chain2 := h.chain normalForm branch val_fld_6504 val_fld_4346 least
  have val_fld_3446 : ValStruct2 := h.val_fld_3446 val_fld_6504 val_fld_4346 chain
  have IsPrimeSpectrumIdealNormIdealExistsPred14 : IsCardAbsSumExistsPred := h.IsPrimeSpectrumIdealNormIdealExistsPred14 normalForm branch val_fld_4346 least
  have val_fld_3850 : CoreArithmeticNs360 := h.val_fld_3850 normalForm branch val_fld_4346 chain IsPrimeSpectrumIdealNormIdealExistsPred14
  have val_fld_6460 : IsCombinatoricsGraphEqPred16 := h.val_fld_6460 val_fld_4346 val_fld_6370 chain
  have fix : ConvexMeasureConeNs2 := h.fix normalForm branch val_fld_4346 chain IsPrimeSpectrumIdealNormIdealExistsPred14
  have val_fld_836 : IsCombinatoricsGraphExistsPred48 := h.val_fld_836 val_fld_4346 chain
  have val_fld_1602 : IsMonoCardIffPred := h.val_fld_1602 normalForm branch val_fld_6504 val_fld_4346 chain
  have twist : ConvexMeasureNs := h.twist val_fld_6504 val_fld_4346 val_fld_3446 val_fld_836 val_fld_1602
  have val_fld_4046 : IsCardExistsPred4 := h.val_fld_4046 val_fld_5926 val_fld_6504 val_fld_4346 val_fld_6370 chain
  have val_fld_2652 : IsCombinatoricsGraphIffPred26 := h.val_fld_2652 normalForm val_fld_4346 val_fld_6370
  have val_fld_6586 : IsCombinatoricsGraphEqPred18 := h.val_fld_6586 val_fld_6504 val_fld_4346 val_fld_6370 chain val_fld_836 val_fld_4046 val_fld_2652
  exact ⟨val_fld_4346, val_fld_6370, val_fld_5544, val_fld_3850, val_fld_6460, fix, twist, val_fld_6586⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs52
