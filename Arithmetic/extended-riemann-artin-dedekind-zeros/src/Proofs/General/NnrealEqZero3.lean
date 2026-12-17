module

public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Submodule.FinrankSubmoduleLinearMapEq11
public import Proofs.Measure.MeasureFilterDistEq13

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs3855

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ}

theorem aux_eq_zero_lem_2159 (h : Indep Z Z') {x u : W.M.F} (hN : AuxNs3846 x) (hx : aux_sym_34 Z x) (hu : aux_sym_34 Z' u) :
    aux_sym_6129 x u = 0 := by
  have := AuxNs2796.aux_eq_lem_7479 h hN hx ((aux_lem_5172 Z').1.zero) hu
  rwa [aux_sym_4274, aux_eq_zero_lem_1076] at this

theorem aux_eq_lem_15068 (h : Indep Z Z') {x y z : W.M.F} (hN : AuxNs3846 x) (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z' y)
    (hz : aux_sym_34 Z' z) : (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxz := aux_eq_zero_lem_2159 h hN hx hz
  have hxy := aux_eq_zero_lem_2159 h hN hx hy
  have h_step_29272 := aux_eq_zero_lem_2159 h hN hx ((aux_lem_5172 Z').1.box _ hz _ hy)
  have hzxy : aux_sym_6129 z (x ⊞₂ y) = aux_sym_6129 z y := by
    rw [aux_sym_876, AuxNs2796.aux_eq_lem_7479 h hN hx hy hz, aux_sym_876]
  rw [aux_sym_7494 (x ⊞₂ y) z, Top.aux_eq_lem_14494 (by rw [hzxy, aux_sym_876 z x, hxz, zero_add])
    (by rw [h_step_29272, hxz, hxy, add_zero]), aux_sym_7494 z y]

end aux_sym_10207.aux_sym_7357.AuxNs3855
