import Proofs.Complex.RingHomComplex
import Proofs.Complex.RingHomComplexExpExists
import Proofs.NumberField.NumberFieldPlacePadicLe
import Proofs.NumberField.NumberFieldFinrankRingHom5
import Proofs.NumberField.NumberFieldLogComputable

namespace AuxNs4304

theorem aux_lem_26555 (h : auxDef_255) : auxDef_2194 := by
  refine ⟨fun _ => of_ring_hom_complex_lem_76, fun ⟨e, C, aux_sym_3533⟩ => ?_, fun ⟨e, C, he, hC, aux_sym_3533⟩ => ?_⟩
  · obtain ⟨M, C', t, -⟩ := (h e C aux_sym_3533).1
    obtain ⟨D, -, p⟩ := aux_lem_14706
    exact ⟨aux_lem_29461 aux_sym_555 t, fun g => ⟨_, (t g).1, (t g).2.1, fun d k z => ⟨_, _, p g _ d k _ _ (t g).1 (t g).2.1 z
      (t g).2.2 fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩, aux_lem_1388.1 (aux_lem_29461 aux_sym_555 t)⟩
  · obtain ⟨M, C', hM, hC', t⟩ := (h e C aux_sym_3533).2 he hC
    exact ⟨of_computable_lem_18 aux_sym_555 t hM hC', aux_lem_1388.2.1 (of_computable_lem_18 aux_sym_555 t hM hC'),
      aux_lem_1388.2.2 M C' aux_lem_14706 hM hC' t⟩

end AuxNs4304
