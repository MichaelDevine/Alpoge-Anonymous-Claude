module

public import Proofs.Measure.MeasureGaloisNumberField89
public import Proofs.Measure.MeasurableMeasureGalois7
public import Proofs.General.Nnreal44

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs1851
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : AuxNs3964 L}

theorem aux_sym_5172 (E : AuxNs3964 L) (F : E.AuxNs1635) (j : ℕ) (hj : j < F.S.r) :
    (auxDef_8770 F j, auxDef_8770 F j) ∈ auxDef_2511 E.ℛ E.g := by
  have h := F.X.aux_sym_4795
  have h1 := aux_sym_1069.aux_sym_10511 h
  have h2 := aux_sym_1069.aux_sym_10511 h1
  have hU : AuxNs2909 fun ω => F.X.U ω := aux_sym_1069.aux_sym_10511 h2
  have h_step_7917 : AuxNs2909 fun ω => F.X.U ω ⟨j, hj⟩ := AuxNs214.AuxNs543.aux_lem_23252 hU ⟨j, hj⟩
  refine ⟨F.m', F.S.aux_sym_3030, inferInstance, F.e j, F.e j, fun ω => F.X.U ω ⟨j, hj⟩,
    le_trans F.fld_1701 F.aux_sym_2600, F.fld_2649, AuxNs2764.AuxNs1879.aux_lem_20776 F j, AuxNs2764.AuxNs1879.aux_lem_20776 F j, F.fld_755, h_step_7917, ?_⟩
  rw [auxDef_8770, dif_pos hj]

end aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs1851

end
