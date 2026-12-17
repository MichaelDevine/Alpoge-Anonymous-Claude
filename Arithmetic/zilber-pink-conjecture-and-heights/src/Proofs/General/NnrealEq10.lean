module

public import Proofs.Measure.MeasureIntegralFilterLe4

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_6440.aux_sym_9799
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L] {n n' m m' x z : aux_sym_6440 L} (h : aux_sym_9799 n n')
include h

theorem aux_sym_4301 : aux_sym_2804 n' = aux_sym_2804 n := (dist_eq_lem_16 h).1
theorem aux_sym_187 (hz : AuxNs5301 n n' z) : aux_sym_5591 n n' z := h.aux_iff_lem_232.1 hz
theorem aux_lem_31647 (hz : 0 ≤ aux_sym_6129 z n + aux_sym_6129 z n') : AuxNs5301 n n' z :=
  h.aux_iff_lem_232.2 ((h.aux_le_lem_6218 z).antisymm hz)
theorem aux_eq_lem_14407 (hz : AuxNs5301 n n' z) : aux_sym_6129 z n' = -aux_sym_6129 z n :=
  eq_neg_of_add_eq_zero_right (h.aux_sym_187 hz)
theorem eq_of_nnreal_lem_214 (hx : AuxNs5301 n n' x) (hz : AuxNs5301 n n' z) (t : ℝ≥0) :
    aux_sym_6129 z (x ⊞₂ t • n) = aux_sym_6129 z x + t * aux_sym_6129 z n := by
  rw [(h.smul t).aux_lem_27896 (h.of_nnreal_lem_149 hx t) (h.of_nnreal_lem_149 hz t), eq_of_nnreal_lem_359]
theorem box (hm : aux_sym_9799 m m') (h₁ : AuxNs5301 n n' m) (h₂ : AuxNs5301 n n' m') : aux_sym_9799 (m ⊞₂ n) (m' ⊞₂ n') :=
  (aux_lem_24100 h hm (h.aux_sym_187 h₁) (h.aux_sym_187 h₂)).1
theorem aux_lem_9525 (hm : aux_sym_9799 m m') (h₁ : AuxNs5301 n n' m) (h₂ : AuxNs5301 n n' m') (hz : AuxNs5301 n n' z)
    (hz' : AuxNs5301 m m' z) : AuxNs5301 (m ⊞₂ n) (m' ⊞₂ n') z :=
  (h.box hm h₁ h₂).aux_iff_lem_232.2 ((aux_lem_24100 h hm (h.aux_sym_187 h₁) (h.aux_sym_187 h₂)).2 z (h.aux_sym_187 hz)
    (hm.aux_sym_187 hz'))
end aux_sym_4249.aux_sym_6440.aux_sym_9799
