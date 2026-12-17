module
public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureFilterDist21
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFilterDistEq14
import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.ZMod.ZmodPrimeNnreal25
import Proofs.Measure.MeasureFilterDistEq13
import Proofs.Measure.MeasureFilterDist22
import Proofs.Topology.SubgroupFilterDistLe
import Proofs.Measure.MeasureFilterDistLe16
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasurableMeasureIntegrableEq41

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_142.AuxNs1394.AuxNs2957

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ]

theorem eq_of_nnreal_lem_229 (Z : aux_sym_1797 → Γ) (c : ℝ≥0) (z : w.A.M.F) : aux_decl_921 Z (c • z) = c • aux_decl_921 Z z := by
  have hp := dist_le_lem_121 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 z
  have hp1 : aux_sym_34 Z (aux_decl_921 Z z) := hp.1
  have hp2 : aux_sym_6129 z (aux_decl_921 Z z) = aux_sym_2804 (aux_decl_921 Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, aux_sym_34 Z u → aux_sym_6129 z u ≤ aux_sym_6129 (aux_decl_921 Z z) u := fun u hu => hp.2.2.1 u hu
  refine AuxNs6234.aux_eq_lem_5884 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 ((aux_lem_5172 Z).1.smul c _ hp1)
    (fun v aux_sym_6589 => ?_) ?_
  · rw [aux_sym_10020.aux_sym_1725, aux_sym_10020.aux_sym_1725]
    exact mul_le_mul_of_nonneg_left (hp3 v aux_sym_6589) (NNReal.coe_nonneg c)
  · rw [aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.aux_sym_3973, hp2]
    exact le_of_eq (by ring)

theorem eq_of_nnreal_lem_422 {X : aux_sym_1797 → Γ} (hX : AuxNs2909 X) {u : w.A.M.F} (hu : aux_sym_34 X u) (θ c : ℝ≥0) :
    aux_sym_23 w.A.toAuxStruct53 (c * θ) (c • u) = c • aux_sym_23 w.A.toAuxStruct53 θ u := by
  obtain ⟨B, hB⟩ := aux_sym_4366.aux_exists_lem_448 hX
  have hcu : aux_sym_34 X (c • u) := (aux_lem_5172 X).1.smul c _ hu
  rw [aux_eq_lem_11924 hB hcu (c * θ), aux_eq_lem_11924 hB hu θ, mul_smul, ← aux_sym_10020.aux_sym_7451, eq_of_nnreal_lem_229]

theorem of_nnreal_lem_372 (c θ : ℝ≥0) (y : AuxStruct302 w Γ) :
    aux_sym_7087 (aux_sym_1960 (c * θ) (AuxStruct302.smul c y)) (AuxStruct302.smul c (aux_sym_1960 θ y)) 0 := by
  intro X hX
  show dist (aux_sym_23 w.A.toAuxStruct53 (c * θ) (c • y.Y X)) (c • aux_sym_23 w.A.toAuxStruct53 θ (y.Y X)) ≤ 0
  rw [eq_of_nnreal_lem_422 hX (y.fix X hX) θ c, dist_self]

end aux_sym_10207.aux_sym_142.AuxNs1394.AuxNs2957
