module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField20
public import Proofs.Weierstrass.WeierstrassNumberFieldPowerSeries2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module
open scoped MatrixGroups Classical

def weierstrassNumberFieldFinrankDef_58 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    auxDef_5059 ≤ p → 720 * finrank ℚ F < p → ¬ weierstrassMatrixZmodDef_4 W p →
      finrankIdealLogDef_4 (aux_sym_4971 W) ≤ 2 / (p + 1) * ht (aux_sym_4971 W) + log p ^ 2

def auxDef_10850 : Prop :=
  weierstrassNumberFieldZmodDef → matrixSubgroupZmodDef_6 → matrixDetTraceDef_8 → weierstrassNumberFieldFinrankDef_77 → weierstrassGaloisNumberFieldDef_2 →
    AuxNs599 → weierstrassNumberFieldFinrankDef_28 → weierstrassGaloisIntermediateFieldDef_9 → weierstrassNumberFieldFinrankDef_31 → weierstrassNumberFieldFinrankDef_58 →
      weierstrassNumberFieldFinrankDef_19

end AuxNs3019
