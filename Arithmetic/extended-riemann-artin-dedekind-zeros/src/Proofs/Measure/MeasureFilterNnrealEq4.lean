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

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs2086

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

private theorem eq_of_nnreal_lem_272 {Γ : Type} [Fintype Γ] (θ : ℝ≥0) {X : aux_sym_1797 → Γ} (hX : AuxNs2909 X)
    {v : w.A.M.F} (aux_sym_6589 : aux_sym_34 X v) :
    aux_sym_23 w.A.toAuxStruct53 θ (v ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X) = v := by
  obtain ⟨B, hB⟩ := aux_sym_4366.aux_exists_lem_448 hX
  have h_step_20863 : aux_sym_34 X (θ • aux_sym_9505 w.A.toAuxStruct53 X) := (aux_lem_5172 X).1.smul θ _ (aux_sym_9660 hX.1)
  have hu : aux_sym_34 X (v ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X) := (aux_lem_5172 X).1.box _ aux_sym_6589 _ h_step_20863
  rw [aux_eq_lem_11924 hB hu θ, ← aux_sym_788.Is.top (W := w.A.toAuxStruct53) hB]
  have aux_sym_9255 : B.top w.A.toAuxStruct53 ⊞₂ B.aux_sym_191 w.A.toAuxStruct53 = 0 := aux_sym_788.aux_sym_2786 B
  have hp : aux_sym_5591 (B.top w.A.toAuxStruct53) (B.aux_sym_191 w.A.toAuxStruct53) v :=
    AuxNs2796.aux_lem_2025 (AuxNs2796.aux_lem_19688 hB aux_sym_6589)
  have h1 := (aux_sym_5591.eq_of_nnreal_lem_505 aux_sym_9255 hp 0 θ).2
  rw [zero_add, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.aux_sym_4274] at h1
  rw [h1]
  exact AuxNs6234.aux_eq_lem_5884 (aux_lem_5172 X).1 (aux_lem_5172 X).2 aux_sym_6589 (fun v _ => le_rfl) (aux_sym_2604 _).ge

theorem of_nnreal_lem_159 {Γ : Type} [Fintype Γ] (y : AuxStruct302 w Γ) (K : ℝ≥0) :
    AuxNs207.aux_sym_7087 (AuxNs207.aux_sym_1960 K (AuxNs207.add (y.smul K) (AuxStruct302.aux_sym_8746 K))) (y.smul K) 0 := by
  intro X hX
  have aux_sym_6589 : aux_sym_34 X ((y.smul K).Y X) := (y.smul K).fix X hX
  have h : (AuxNs207.aux_sym_1960 K (AuxNs207.add (y.smul K) (AuxStruct302.aux_sym_8746 K))).Y X = (y.smul K).Y X :=
    eq_of_nnreal_lem_272 K hX aux_sym_6589
  rw [h, dist_self]

end aux_sym_10207.Filter.AuxNs2086
