import Proofs.General.AuxLemmas1668
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyInjective4
import Proofs.Polynomial.PolyLinearMapIdeal
set_option autoImplicit false
namespace aux_sym_6671.aux_sym_3000.AuxNs2729
open aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64

theorem aux_lem_7268 : auxDef_1252 := fun T m V _ _ A A' l ⟨le, e⟩ a b => by
  have l' : m.AuxNs34 A' := ⟨l.1, l.2.1, l.2.2⟩
  refine ⟨m.aux_le_lem_1756 b, fun c hc s hs => localization_subring_of_ring_hom_lem _ (fun f h => m.aux_sym_7997.2 ((m.aux_sym_7997.1 h).imp_left fun u g v => u g (a v))) le
    (fun x h hx => m.aux_sym_7997.2 ⟨fun g u => hx (T.ρ g).toRingEquiv (fun y k => ⟨l'.aux_sym_472 V (b u) k, ?_⟩) fun y k => (m.aux_sym_7997.1 k).1 g u,
      (m.aux_sym_7997.1 h).2⟩) s (e c hc s hs)⟩
  rw [show (T.ρ g).toRingEquiv.symm y = T.ρ g⁻¹ y from (RingEquiv.symm_apply_eq _).2 (aux_eq_lem_28 g y).symm]
  exact l'.aux_sym_472 V (inv_mem (b u)) k

end aux_sym_6671.aux_sym_3000.AuxNs2729
