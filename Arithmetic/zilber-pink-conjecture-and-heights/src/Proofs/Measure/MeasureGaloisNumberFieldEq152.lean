module
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Measure.MeasureIntegralFilterLe4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L) (p : aux_sym_360 L)

theorem aux_eq_lem_16120 {u u' y : h.W.M.F} (hu : AuxNs6591 h u) (hu' : AuxNs6591 h u')
    (h_step_19063 : aux_sym_6440.aux_sym_9799 u u') (h0 : u ⊞₂ u' = 0) (hk : aux_sym_6440.AuxNs5301 u u' y)
    (hr : aux_sym_6440.aux_sym_9799 (h.auxDef_6224 p u) (h.auxDef_6224 p u')) :
    aux_sym_6440.AuxNs5301 (h.auxDef_6224 p u) (h.auxDef_6224 p u') (h.auxDef_6224 p y) ∧ aux_sym_6129 (h.auxDef_6224 p y) (h.auxDef_6224 p u) = aux_sym_6129 y u ∧
      h.auxDef_6224 p (y ⊞₂ u) = h.auxDef_6224 p y ⊞₂ h.auxDef_6224 p u := by
  have key : ∀ a b : h.W.M.F, aux_sym_6129 a b ≤ aux_sym_6129 (h.auxDef_6224 p a) (h.auxDef_6224 p b) :=
    fun a b => (aux_sym_6440.aux_le_lem_396 _ (fun S => (h.res p).aux_sym_9838 S) (h.res p).aux_sym_8649 a b).1
  have aux_sym_6142 := (h_step_19063.aux_sym_6701 y).1 hk
  have hle := hr.aux_le_lem_6218 (h.auxDef_6224 p y)
  have h1 := key y u
  have h2 := key y u'
  have hip : aux_sym_6129 (h.auxDef_6224 p y) (h.auxDef_6224 p u) = aux_sym_6129 y u := by linarith
  refine ⟨(hr.aux_sym_6701 _).2 (by linarith), hip, ?_⟩
  exact aux_sym_6440.aux_eq_lem_12610 _ (fun S => (h.res p).aux_sym_9838 S) (h.res p).aux_sym_8649 y u hip

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698
