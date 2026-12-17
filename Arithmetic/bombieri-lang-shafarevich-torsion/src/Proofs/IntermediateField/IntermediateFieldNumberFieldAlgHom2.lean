import Proofs.NumberField.NumberFieldFinrankLinearMap
import Proofs.NumberField.NumberFieldFinrankIdealLe4
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe5
import Proofs.NumberField.NumberFieldTraceFinrank2
set_option autoImplicit false

theorem aux_sym_3085.P.aux_sym_10188 : aux_sym_3085.numberFieldFinrankAlgHomDef_28 := by
  intro K L _ _ N le aux_sym_3759 h
  letI : Algebra K L := (IntermediateField.inclusion le).toAlgebra
  refine aux_sym_3085.P.NumberFieldFinrankNs6.aux_decl_21 K L aux_sym_3759 aux_sym_8266.F.AuxNs1267.finrank_le_of_prime_lem fun v c => AuxNs5712.eq_of_alg_hom_lem (fun _ => rfl) v ?_
  rintro g ⟨E, a⟩
  refine h _ (AlgEquiv.ofRingEquiv (f := g.1) fun q => map_ratCast g.1 q) (fun m => c ?_) (fun x => g.2 x x.2) ⟨E.p, E.prime, E.e, E.above, fun z l => ?_⟩
  · have k : algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) N ∈ v.asIdeal := m
    rwa [map_natCast] at k
  · have k := a z l
    rw [pow_one] at k
    exact k
