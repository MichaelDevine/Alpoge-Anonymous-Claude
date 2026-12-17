module

public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasurableMeasureZmod16
public import Proofs.Measure.MeasureDistSqrt
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Topology.FilterContinuousDistMem2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204.AuxNs243

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355

variable (A : aux_sym_279) {Γ Δ Θ : Type}

theorem sqrt_le_of_dist_lem_2 {U : aux_sym_1797 → Γ} {V : aux_sym_1797 → Δ} {Z : aux_sym_1797 → Θ} (hU : Loc U) (hV : Loc V) (aux_sym_5944 : Loc Z)
    (hUV : Indep U V) (h_step_45647 : Indep (aux_sym_352 Z U) V) {a x : A.M.F} (ha : a.aux_sym_181 = 0) (hxm : x.aux_sym_181 = 0) (hx : aux_sym_34 Z x)
    {Λ e e' T : ℝ} (hΛ : 1 ≤ Λ) (aux_sym_7719 : 0 ≤ e') (h_step_5967 : H U ≤ T) (aux_sym_8532 : H V ≤ T)
    (hd : dist (a ⊞₂ aux_sym_9505 A.toAuxStruct53 V) (x ⊞₂ aux_sym_9505 A.toAuxStruct53 V) ≤ e) (h_step_16059 : aux_sym_6129 a (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 U V)) ≤ e')
    (aux_sym_8976 : 0 ≤ aux_sym_6129 a (aux_sym_9505 A.toAuxStruct53 U) + e') :
    aux_sym_6129 x (aux_sym_9505 A.toAuxStruct53 U) ≤ 2 * Λ * e' + T / (2 * Λ) + e * (1 + Λ) * Real.sqrt T := by
  exact aux_sym_10207.AuxNs204.sqrt_le_of_dist_lem_2 A.toAuxStruct53 hU hV aux_sym_5944 hUV h_step_45647 ha (aux_lem_17726 hxm) hx hΛ aux_sym_7719 h_step_5967 aux_sym_8532 hd h_step_16059 aux_sym_8976

theorem sqrt_le_of_dist_lem {c : aux_sym_1797 → Δ} {Z : aux_sym_1797 → Θ} (hc : Loc c) (aux_sym_5944 : Loc Z) (hZc : Indep Z c)
    {a x' : A.M.F} (ha : a.aux_sym_181 = 0) (hx' : x'.aux_sym_181 = 0) (hfix : aux_sym_34 Z x') {e e' T : ℝ}
    (h_step_3871 : H c ≤ T) (hna : aux_sym_2804 a ≤ 2 * Real.sqrt T) (hnx : aux_sym_2804 x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ aux_sym_9505 A.toAuxStruct53 c) (x' ⊞₂ aux_sym_9505 A.toAuxStruct53 c) ≤ e) (hn : |aux_sym_2804 a ^ 2 - aux_sym_2804 x' ^ 2| ≤ e') :
    |aux_sym_6129 a (aux_sym_9505 A.toAuxStruct53 c)| ≤ (e' + e * (6 * Real.sqrt T + e)) / 2 := by
  exact aux_sym_10207.AuxNs204.sqrt_le_of_dist_lem A.toAuxStruct53 hc aux_sym_5944 hZc ha hx' (aux_lem_17726 hx') hfix h_step_3871 hna hnx hd hn

theorem dist_sqrt_le_of_nnreal_lem {c : aux_sym_1797 → Δ} {Z : aux_sym_1797 → Θ} (hc : Loc c) (aux_sym_5944 : Loc Z) (hZc : Indep Z c)
    {a x' : A.M.F} (ha : a.aux_sym_181 = 0) (hx' : x'.aux_sym_181 = 0) (hfix : aux_sym_34 Z x') {e e' T : ℝ}
    (h_step_3871 : H c ≤ T) (hna : aux_sym_2804 a ≤ 2 * Real.sqrt T) (hnx : aux_sym_2804 x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ aux_sym_9505 A.toAuxStruct53 c) (x' ⊞₂ aux_sym_9505 A.toAuxStruct53 c) ≤ e) (hn : |aux_sym_2804 a ^ 2 - aux_sym_2804 x' ^ 2| ≤ e')
    {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    dist (a ⊞₂ ρ • aux_sym_9505 A.toAuxStruct53 c) (x' ⊞₂ ρ • aux_sym_9505 A.toAuxStruct53 c) ^ 2 ≤ e' + 4 * e * Real.sqrt T := by
  exact aux_sym_10207.AuxNs204.dist_sqrt_le_of_nnreal_lem A.toAuxStruct53 hc aux_sym_5944 hZc ha hx' (aux_lem_17726 hx') hfix h_step_3871 hna hnx hd hn hρ

theorem dist_eq_of_nnreal_lem_9 {X : aux_sym_1797 → Γ} {c : aux_sym_1797 → Δ} (hX : Loc X) (hc : Loc c) (h_step_18364 : Indep X c)
    {x x' : A.M.F} (hxm : x.aux_sym_181 = 0) (h_step_7309 : x'.aux_sym_181 = 0) (hx : aux_sym_34 X x) (hx' : aux_sym_34 X x')
    (ρ : ℝ≥0) :
    dist (x ⊞₂ ρ • aux_sym_9505 A.toAuxStruct53 c) (x' ⊞₂ ρ • aux_sym_9505 A.toAuxStruct53 c) = dist x x' := by
  exact aux_sym_10207.AuxNs204.dist_eq_of_nnreal_lem_9 A.toAuxStruct53 hX hc h_step_18364 (aux_lem_17726 hxm) (aux_lem_17726 h_step_7309)
    (aux_lem_17726 (by rw [aux_sym_6440.aux_eq_lem_2289, hxm, h_step_7309, add_zero])) hx hx' ρ

theorem eq_of_nnreal_lem_279 {X : aux_sym_1797 → Γ} {c : aux_sym_1797 → Δ} (hX : Loc X) (hc : Loc c) (h_step_18364 : Indep X c)
    {x : A.M.F} (hxm : x.aux_sym_181 = 0) (hx : aux_sym_34 X x) (ρ : ℝ≥0) :
    aux_decl_921 X (x ⊞₂ ρ • aux_sym_9505 A.toAuxStruct53 c) = x := by
  exact aux_sym_10207.AuxNs204.eq_of_nnreal_lem_279 A.toAuxStruct53 hX hc h_step_18364 (aux_lem_17726 hxm) hx ρ

end aux_sym_10207.AuxNs204.AuxNs243
