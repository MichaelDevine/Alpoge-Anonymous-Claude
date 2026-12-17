module
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasureIntegralGalois19

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_lem_32829 (B : aux_sym_788) : aux_sym_6440.aux_sym_9799 (B.top h.W) (B.aux_sym_191 h.W) :=
  aux_sym_788.aux_sym_2786 (W := h.W) B

theorem aux_lem_13546 (B : aux_sym_788) {y : h.W.M.F} (hy : B.aux_sym_7508 y) : aux_sym_6440.AuxNs5301 (B.top h.W) (B.aux_sym_191 h.W) y := by
  haveI := h.toExt.aux_lem_6289
  exact ((aux_lem_32829 h B).aux_iff_lem_232).2 (AuxNs2796.aux_lem_2025 (W := h.W) hy)

theorem aux_lem_24048 (B : aux_sym_788) {y : h.W.M.F} (hy : AuxNs3846 y) (hoff : B.aux_sym_10349 h.W y) :
    aux_sym_6440.AuxNs5301 (B.top h.W) (B.aux_sym_191 h.W) y ∧ aux_sym_6129 (B.top h.W) y = 0 ∧ aux_sym_6129 (B.aux_sym_191 h.W) y = 0 := by
  haveI := h.toExt.aux_lem_6289
  exact aux_eq_zero_lem_1848 (aux_lem_32829 h B) ⟨(aux_sym_788.aux_sym_3123 (W := h.W) B).1, (aux_sym_788.aux_lem_7423 (W := h.W) B).1⟩
    ⟨(aux_sym_788.aux_sym_3123 (W := h.W) B).2, (aux_sym_788.aux_lem_7423 (W := h.W) B).2⟩ hoff

theorem aux_lem_11938 (B : aux_sym_788) {y y' : h.W.M.F} (hy : aux_sym_6440.AuxNs5301 (B.top h.W) (B.aux_sym_191 h.W) y)
    (hy' : aux_sym_6440.AuxNs5301 (B.top h.W) (B.aux_sym_191 h.W) y') : aux_sym_6440.AuxNs5301 (B.top h.W) (B.aux_sym_191 h.W) (y ⊞₂ y') :=
  (aux_lem_32829 h B).aux_lem_29127 hy hy'

theorem of_nnreal_lem_214 (B : aux_sym_788) {c : ℝ≥0} (hc : c ≠ 0) {y : h.W.M.F}
    (hy : aux_sym_6440.AuxNs5301 (B.top h.W) (B.aux_sym_191 h.W) y) :
    aux_sym_6440.aux_sym_9799 (c • B.top h.W) (c • B.aux_sym_191 h.W) ∧ aux_sym_6440.AuxNs5301 (c • B.top h.W) (c • B.aux_sym_191 h.W) y :=
  ⟨(aux_lem_32829 h B).smul c, (aux_lem_32829 h B).of_nnreal_lem_149 hy c⟩

end aux_sym_9833.Field.AuxNs305.AuxNs6869
