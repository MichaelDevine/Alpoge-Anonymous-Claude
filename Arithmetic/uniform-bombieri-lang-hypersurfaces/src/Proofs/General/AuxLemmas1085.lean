module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField16
public import Proofs.PowerSeries.PowerSeriesMatrixDet3
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank10

@[expose] public section

namespace AuxNs3019

theorem aux_lem_1754 (h_step_16629 : AuxNs6365) (h_step_51950 : zmodPrimeDef_22)
    (h_step_31670 : auxDef_11502) (h_step_11312 : auxDef_3275) (h_step_44460 : numberFieldPrimeLogDef_2)
    (hTop : auxDef_7948) : weierstrassNumberFieldFinrankDef_65 :=
  have hL : AuxNs6016 := fun p _ t hp ht => by
    obtain ⟨N₀, m₀, c, F, h⟩ := h_step_16629 p t hp ht
    exact h_step_51950 p t N₀ m₀ c F hp ht h
  hTop h_step_44460 (h_step_11312 hL) (h_step_31670 hL).1

def auxDef_7136 : Prop :=
  weierstrassNumberFieldFinrankDef_65 → weierstrassNumberFieldFinrankDef_47 → weierstrassNumberFieldPrimeDef_17 → numberFieldPrimeLogDef →
    weierstrassNumberFieldFinrankDef_57 → weierstrassNumberFieldDef_4 → weierstrassNumberFieldFinrankDef_2

end AuxNs3019
