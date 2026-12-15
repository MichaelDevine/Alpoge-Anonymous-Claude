module
public import Proofs.ZetaLSeries.CorollariesCoeffAbsNe
public import Proofs.WittSubspace.CorollariesWittSubspaceExistsPart2

@[expose] public section

namespace Corollaries

def IsCoreArithmeticEqPred2972 : Prop :=
  IsAbsIffPred44 → IsWittSubspaceNeZeroPred50 → IsWittSubspaceNeZeroPred36 → IsMatrixLinearExistsPred452 → AbelianHeightsNs170 →
    IsLogNeZeroPred4

def IsCoreArithmeticEqPred1380 : Prop := IsDiscrFinrankPrimeNeZeroPred4 → IsZetaLseriesLePred

def IsCoreArithmeticEqPred2072 : Prop :=
  IsNormLePred8 → IsNormAbsLePred10 → IsDiffNormAbsNeZeroPred → IsAbelianHeightsNeZeroPred92 → IsAbsNeZeroPred42 → IsNormNeZeroPred2 →
    IsWittSubspaceNeZeroPred50 → IsWittSubspaceNeZeroPred36 → IsMatrixLinearExistsPred452 → AbelianHeightsNs170 → LinearRecurrenceNs114 →
      IsLogNeZeroPred8

def IsCoreArithmeticEqPred940 : Prop := IsTendstoNeZeroPred → IsCardNeZeroPred16

def IsCoreArithmeticEqPred2036 : Prop :=
  IsAbelianHeightsEqPred164 → IsAbelianHeightsLePred30 → IsAbelianHeightsNeZeroPred84 → IsAbelianHeightsLePred20 → IsZetaLseriesLePred2

end Corollaries
