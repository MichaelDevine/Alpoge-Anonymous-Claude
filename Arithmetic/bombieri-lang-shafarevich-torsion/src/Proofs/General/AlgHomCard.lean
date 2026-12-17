import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.Galois.GaloisIntermediateFieldPoly

set_option autoImplicit false

namespace aux_sym_7646.B
theorem aux_lem_10296 : AlgHomStruct → auxDef_7618 := by
  intro _ K Ω R _ _ _ _ _ _ _ _ _ T 𝓕 aux_sym_10448 f _ h u
  obtain ⟨M, _, hM⟩ := aux_sym_10448 Ω T (Nat.card (R ≃ₐ[Ω] R)) f
  exact AuxNs475.aux_sym_4293 (fun W m => AuxNs475.ex (h W m).2.1 (h W m).2.2) (I := fun σ => ∃ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) ∧ aux_sym_4033.auxDef_11916 O σ)
    (fun W m W' m' σ α β ⟨O, a, b⟩ l l' => u W m W' m' O σ α β a b (fun c => ⟨l.1 c, l'.1 c⟩) l.2 l'.2) M fun y d v => hM y d fun O a σ b => v σ ⟨O, a, b⟩
end aux_sym_7646.B
