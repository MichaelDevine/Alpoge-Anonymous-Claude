import Proofs.MvPolynomial.MvpolyComplex2
import Proofs.Galois.GaloisIntermediateFieldPoly
import Proofs.Galois.GaloisIntermediateFieldPolyLe
set_option autoImplicit false

namespace aux_sym_7646.C
open aux_sym_7646.B

theorem aux_lem_16260 : AuxStruct259 → intermediateFieldRingHomAlgHomDef_5 := by
  intro _ K Ω R _ _ _ _ _ _ _ _ _ T 𝓕 c 𝓛 hL hc h u
  obtain ⟨_, hc⟩ := aux_sym_428.fin hc
  have ex := fun W m => AuxNs475.ex (h W m).2.1 (h W m).2.2
  exact aux_sym_428.aux_sym_4293 (V := fun σ α => ∀ a, α (algebraMap Ω R a) = algebraMap Ω R (σ a)) (fun σ τ α β p q a => (congrArg β (p a)).trans (q _))
    (fun W m => (ex W m).1.elim fun κ p => p.elim fun B b => ⟨κ, B, b, fun σ α l => AuxNs475.co B b l⟩) (fun W m => (ex W m).2) (fun W W' σ α β l l' => AuxNs475.aux_sym_3724 (W := W) (W' := W') l l')
    (I := fun σ => ∃ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) ∧ aux_sym_4033.auxDef_11916 O σ)
    (fun W m W' m' σ α β ⟨O, a, b⟩ l l' => u W m W' m' O σ α β a b (fun c => ⟨l.1 c, l'.1 c⟩) l.2 l'.2) hc fun L d v => hL L d fun y n O a σ b => v y n σ ⟨O, a, b⟩
end aux_sym_7646.C
