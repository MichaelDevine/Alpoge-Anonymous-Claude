module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def AuxNs6591 (h : AuxStruct6 L) (u : h.W.M.F) : Prop := ∃ x : aux_sym_1917 aux_sym_247, x.AuxNs392 ∧ h.W.F x = u

def distDef_18 (h : AuxStruct6 L) : Prop :=
  ∀ (p : aux_sym_360 L) (x x' : aux_sym_1917 aux_sym_247), x.AuxNs392 → x'.AuxNs392 →
    dist ((h.aux_sym_195 p).aux_sym_344 (h.W.F x)) ((h.aux_sym_195 p).aux_sym_344 (h.W.F x')) = dist (h.W.F x).aux_sym_2728 (h.W.F x').aux_sym_2728

theorem aux_lem_15449 (h : AuxStruct6 L) : distDef_18 h := fun p _ _ hx hx' =>
  h.dist_eq_lem_26 p hx hx'

end aux_sym_9833.Field.AuxNs305
