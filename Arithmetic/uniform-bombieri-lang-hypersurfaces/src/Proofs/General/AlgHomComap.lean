import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldValuationDerivationMem4
import Proofs.Valuation.ValuationDerivationMatrixEq9
set_option autoImplicit false

namespace AuxNs2186.AuxNs2786.C
open aux_sym_9017

theorem aux_sym_7077 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9394 : aux_sym_9017.cardDef_144) (aux_sym_10921 : AuxNs2186.C.auxDef_8799) : AuxNs2186.C.algHomDef_21 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f _ F w aux_sym_6643
  have aux_sym_4713 : ∀ O : ValuationSubring M, aux_sym_10287 k O → (∀ a, algebraMap K M a ∈ O) ∨ IsDiscreteValuationRing (O.comap (algebraMap K M)) := fun O d =>
    have _ := d.1
    aux_sym_9017.aux_sym_7442.aux_sym_5108 (algebraMap K M) O
  refine ⟨fun g h O d n ϖ p => ?_, fun ι κ _ b g m m0 aux_sym_3389 _ hg O d j o => ?_⟩
  · have e : w ⌈/⌉ w = 1 := le_antisymm ((ceilDiv_le_iff_le_mul aux_sym_6643).2 (mul_one w).ge) (Nat.pos_of_ne_zero fun t => aux_sym_6643.not_ge ((ceilDiv_le_iff_le_mul aux_sym_6643).1 t.le))
    show aux_sym_6738 E O w (_ * ϖ ^ (w - w ⌈/⌉ w)) 1
    rw [e]
    exact ((aux_sym_110 f F aux_sym_7649 aux_sym_9242 aux_sym_1466 aux_sym_9394 d (aux_sym_4713 O d) aux_sym_6643 aux_sym_6643 (h _)).1 ϖ p).2 n
  · obtain ⟨a, c⟩ := aux_sym_110 f F aux_sym_7649 aux_sym_9242 aux_sym_1466 aux_sym_9394 d (aux_sym_4713 O d) m0 (μ := AuxNs2186.C.aux_sym_9404 D w b (O.comap (algebraMap K M))) (lt_max_of_lt_left one_pos)
      ((((aux_sym_10921 k K f.fg σ z D f).1 _ m).1 _).1 (hg j) _)
    refine ⟨fun ϖ p => ?_, c ι b w aux_sym_6643 aux_sym_3389 (fun r aux_sym_6612 h => max_le aux_sym_6612 (Nat.sInf_le ⟨aux_sym_6612, h⟩)) o⟩
    show aux_sym_6738 E O m (_ * ϖ ^ (m - m ⌈/⌉ 0)) 1
    rw [ceilDiv_zero]
    exact (a ϖ p).1
end AuxNs2186.AuxNs2786.C
