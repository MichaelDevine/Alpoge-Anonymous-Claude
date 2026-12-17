import Proofs.IntermediateField.IntermediateFieldDerivationKaehler7

open aux_sym_5167.AuxNs4562

namespace aux_sym_5167.AuxNs4944

def auxDef_8668 : Prop := integrableComplexContinuousDef → AuxNs5072

def auxDef_337 : Prop := integrableComplexContinuousDef → AuxNs5072 → AuxNs393 → complexDef_66

def auxDef_1311 : Prop := AuxNs134 → Dual

def auxDef_7527 : Prop := derivationSumDef_9 → derivationSumDef_19

def auxDef_3076 : Prop := derivationSumDef_19 → derivationDef_60

def auxDef_1664 : Prop := AuxNs137 → auxDef_230 → derivationRingHomAlgHomDef

def auxDef_4096 : Prop := AuxNs137 → derivationSumDef_9 → derivationSumDef_19 → derivationSumDef_17 → AuxStruct11 → derivationRingHomAlgHomDef → aux_sym_5890

def auxDef_13717 : Prop := kaehlerFinsetSumDef → AuxNs137 → auxDef_8291 → Dual → derivationSumDef_17 → derivationDef_60 → aux_sym_5890 → aux_sym_388

def auxDef_9320 : Prop := auxDef_2388 → AuxNs1781

def auxDef_13138 : Prop := AuxNs1574 → complexDerivDef → AuxNs1781 → mvpolyComplexFinsetDef_20 → auxDef_11713

def auxDef_1852 : Prop := AuxNs1781 → derivationComplexDerivDef_3

def auxDef_7445 : Prop := AuxNs1781 → AuxStruct286 → derivationComplexDerivDef_3 → AuxNs260

def auxDef_7452 : Prop := derivationSumDef_17 → AuxNs1781 → derivationComplexDerivDef_3 → derivationComplexDerivDef_2

def auxDef_7628 : Prop := derivationSumDef_19 → AuxNs1781 → derivationComplexFinsetDef

def auxDef_1543 : Prop := complexDef_66 → sumDef_8 → derivationSumDef_19 → AuxNs1781 → AuxStruct286 → mvpolyComplexFinsetDef_20 → auxDef_11713 → derivationComplexDerivDef_3
    → AuxNs260 → derivationComplexDerivDef_2 → derivationComplexFinsetDef → derivationComplexDef_12

def auxDef_7472 : Prop := auxDef_11861 → derivationSumDef_9 → Dual → auxDef_181 → AuxNs289 → AuxNs2275 → ringHomAlgHomComplexDef_12 → aux_sym_223 → algHomComplexSumDef_2

def auxDef_10974 : Prop := auxDef_11861 → derivationSumDef_9 → Dual → auxDef_181 → AuxNs289 → AuxNs153 → AuxNs6872 → algHomComplexSumDef_2 → auxDef_69

def auxDef_797 : Prop := auxDef_11861 → derivationSumDef_9 → Dual → auxDef_8624

def auxDef_6319 : Prop := derivationSumDef_9 → AuxNs6872 → auxDef_69 → auxDef_8624 → algHomComplexDef_8

def auxDef_880 : Prop := derivationSumDef_9 → auxDef_69 → auxDef_8624 → AuxNs1184

def auxDef_3650 : Prop := AuxNs4442 → auxDef_2322 → intermediateFieldDef_63 → AuxNs1184 → algHomDef_260 → complexDef_24

def auxDef_12286 : Prop := auxDef_13270 → auxDef_11861 → AuxNs4442 → auxDef_13646 → intermediateFieldAlgHomDef_24 → AuxNs1184 →
    algHomDef_260 → complexDef_493

structure AuxStruct276 : Prop where
  monomial : kaehlerFinsetSumDef
  equations : AuxNs1574
  differentials : AuxNs134
  parameters : auxDef_13270
  trdeg : auxDef_11861
  centre : AuxNs4442
  discrete : AuxNs137
  aux_sym_871 : auxDef_8291
  dependent : auxDef_230
  aux_sym_6358 : auxDef_2388
  aux_sym_4082 : auxDef_2322
  aux_sym_4284 : auxDef_13646
  aux_sym_4031 : intermediateFieldDef_63
  aux_sym_10028 : intermediateFieldAlgHomDef_24

structure AuxNs5867 : Prop where
  aux_sym_9231 : integrableComplexContinuousDef
  parts : auxDef_8668
  change : AuxNs393
  aux_sym_9194 : auxDef_337
  partition : sumDef_8
  implicit : complexDerivDef
  aux_sym_1781 : derivationSumDef_9
  dual : auxDef_1311
  aux_sym_6442 : auxDef_7527
  aux_sym_5255 : derivationSumDef_17
  transport : auxDef_181
  extend : AuxNs289
  embed : AuxNs2275
  aux_sym_4501 : ringHomAlgHomComplexDef_12
  aux_sym_5326 : auxDef_3076
  split : AuxStruct11
  residueField : auxDef_1664
  residue : auxDef_4096
  bounded : auxDef_13717
  aux_sym_2805 : auxDef_9320
  scale : AuxStruct286
  aux_sym_5148 : mvpolyComplexFinsetDef_20
  aux_sym_2018 : auxDef_13138
  aux_sym_3112 : auxDef_1852
  transition : auxDef_7445
  aux_sym_5758 : auxDef_7452
  overlap : auxDef_7628
  aux_sym_9252 : auxDef_1543
  aux_sym_3917 : auxDef_7472
  root : AuxNs153
  aux_sym_6042 : AuxNs6872
  wedge : auxDef_10974
  decompose : auxDef_797
  aux_sym_1983 : auxDef_6319
  aux_sym_668 : auxDef_880
  aux_sym_4765 : algHomDef_260
  aux_sym_2607 : auxDef_3650
  aux_sym_7611 : auxDef_12286

theorem aux_lem_6636 (bounded : aux_sym_388) (aux_sym_9252 : derivationComplexDef_12) : aux_sym_223 := by
  have step : ∀ p, (∀ p', p = p' + 1 → derivationComplexDef_6 p') → derivationComplexDef_6 p := fun p ih K _ _ t c y D _ hK hn hω _ =>
    (bounded K p t c y ih hK hn hω).elim fun X hX => aux_sym_9252 K X p t c y D hn hX.1 hX.2
  intro p
  induction p with
  | zero => exact step 0 fun _ h => absurd h (by omega)
  | succ p ih => exact step _ fun _ h => Nat.succ_injective h ▸ ih

theorem aux_lem_11647 (i : AuxStruct276) (s : AuxNs5867) :
    algHomComplexSumDef_2 ∧ algHomComplexDef_8 ∧ AuxNs1184 ∧ complexDef_24 ∧ complexDef_493 := by
  have aux_sym_9231 : integrableComplexContinuousDef := s.aux_sym_9231
  have parts : AuxNs5072 := s.parts aux_sym_9231
  have change : AuxNs393 := s.change
  have aux_sym_9194 : complexDef_66 := s.aux_sym_9194 aux_sym_9231 parts change
  have partition : sumDef_8 := s.partition
  have implicit : complexDerivDef := s.implicit
  have aux_sym_1781 : derivationSumDef_9 := s.aux_sym_1781
  have dual : Dual := s.dual i.differentials
  have aux_sym_6442 : derivationSumDef_19 := s.aux_sym_6442 aux_sym_1781
  have aux_sym_5255 : derivationSumDef_17 := s.aux_sym_5255
  have transport : auxDef_181 := s.transport
  have extend : AuxNs289 := s.extend
  have embed : AuxNs2275 := s.embed
  have aux_sym_4501 : ringHomAlgHomComplexDef_12 := s.aux_sym_4501
  have aux_sym_5326 : derivationDef_60 := s.aux_sym_5326 aux_sym_6442
  have split : AuxStruct11 := s.split
  have residueField : derivationRingHomAlgHomDef := s.residueField i.discrete i.dependent
  have residue : aux_sym_5890 := s.residue i.discrete aux_sym_1781 aux_sym_6442 aux_sym_5255 split residueField
  have bounded : aux_sym_388 := s.bounded i.monomial i.discrete i.aux_sym_871 dual aux_sym_5255 aux_sym_5326 residue
  have aux_sym_2805 : AuxNs1781 := s.aux_sym_2805 i.aux_sym_6358
  have scale : AuxStruct286 := s.scale
  have aux_sym_5148 : mvpolyComplexFinsetDef_20 := s.aux_sym_5148
  have aux_sym_2018 : auxDef_11713 := s.aux_sym_2018 i.equations implicit aux_sym_2805 aux_sym_5148
  have aux_sym_3112 : derivationComplexDerivDef_3 := s.aux_sym_3112 aux_sym_2805
  have transition : AuxNs260 := s.transition aux_sym_2805 scale aux_sym_3112
  have aux_sym_5758 : derivationComplexDerivDef_2 := s.aux_sym_5758 aux_sym_5255 aux_sym_2805 aux_sym_3112
  have overlap : derivationComplexFinsetDef := s.overlap aux_sym_6442 aux_sym_2805
  have aux_sym_9252 : derivationComplexDef_12 := s.aux_sym_9252 aux_sym_9194 partition aux_sym_6442 aux_sym_2805 scale aux_sym_5148 aux_sym_2018 aux_sym_3112
    transition aux_sym_5758 overlap
  have closed : aux_sym_223 := aux_lem_6636 bounded aux_sym_9252
  have aux_sym_3917 : algHomComplexSumDef_2 := s.aux_sym_3917 i.trdeg aux_sym_1781 dual transport extend embed aux_sym_4501 closed
  have root : AuxNs153 := s.root
  have aux_sym_6042 : AuxNs6872 := s.aux_sym_6042
  have wedge : auxDef_69 := s.wedge i.trdeg aux_sym_1781 dual transport extend root aux_sym_6042 aux_sym_3917
  have decompose : auxDef_8624 := s.decompose i.trdeg aux_sym_1781 dual
  have aux_sym_1983 : algHomComplexDef_8 := s.aux_sym_1983 aux_sym_1781 aux_sym_6042 wedge decompose
  have aux_sym_668 : AuxNs1184 := s.aux_sym_668 aux_sym_1781 wedge decompose
  have aux_sym_4765 : algHomDef_260 := s.aux_sym_4765
  have aux_sym_2607 : complexDef_24 := s.aux_sym_2607 i.centre i.aux_sym_4082 i.aux_sym_4031 aux_sym_668
    aux_sym_4765
  have aux_sym_7611 : complexDef_493 := s.aux_sym_7611 i.parameters i.trdeg i.centre i.aux_sym_4284
    i.aux_sym_10028 aux_sym_668 aux_sym_4765
  exact ⟨aux_sym_3917, aux_sym_1983, aux_sym_668, aux_sym_2607, aux_sym_7611⟩

end aux_sym_5167.AuxNs4944
