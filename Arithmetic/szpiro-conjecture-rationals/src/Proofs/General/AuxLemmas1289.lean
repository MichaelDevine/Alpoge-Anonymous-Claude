module
public import Proofs.Weierstrass.IntegralWeierstrassMatrix
public import Proofs.Weierstrass.WeierstrassMvpolyLinIndep

@[expose] public section

namespace AuxNs3019

def auxDef_13806 : Prop :=
  weierstrassComplexLogDef_8 → auxDef_12913 → weierstrassDef_57 → complexDef_469 → AuxNs1978 →
    complexLogDef_9

def auxDef_6531 : Prop := weierstrassNumberFieldFinrankDef_44 → auxDef_5596

def auxDef_9839 : Prop :=
  complexDerivNormDef_2 → complexNormExpDef_12 → complexDerivNormDef_7 → weierstrassComplexDef_35 → weierstrassDef_37 → weierstrassComplexNormDef_2 →
    auxDef_12913 → weierstrassDef_57 → complexDef_469 → AuxNs1978 → AuxNs4869 →
      complexLogDef_10

def auxDef_4430 : Prop := tendstoNhdsFilterDef_2 → finsetCardDef_63

def auxDef_9696 : Prop :=
  auxDef_2113 → auxDef_4039 → weierstrassDef_67 → auxDef_2401 → auxDef_14211

end AuxNs3019
