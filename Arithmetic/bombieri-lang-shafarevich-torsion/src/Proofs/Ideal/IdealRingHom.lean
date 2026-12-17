import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.MvPolynomial.MvpolyPolyIdealLe2

set_option autoImplicit false
namespace AuxNs2186.AuxNs2488

theorem aux_sym_5809 : AuxNs2186.auxDef_11003 := fun _ _ _ _ _ _ _ _ => ⟨fun _ => aux_sym_4779, fun _ i => ⟨fun _ h p => le_antisymm
  (fun _ a => Ideal.mem_span_singleton.2 (gen i p h a)) ((Ideal.span_singleton_le_iff_mem _).2 h),
    fun n => ((RingHom.ker_isPrime _).exists_mem_prime_of_ne_bot n).imp fun _ q => ⟨q.1, q.2.irreducible⟩⟩⟩

end AuxNs2186.AuxNs2488
