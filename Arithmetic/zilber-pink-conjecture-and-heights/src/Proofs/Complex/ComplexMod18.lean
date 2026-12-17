import Proofs.MvPolynomial.MvpolySubgroupComplex4

set_option autoImplicit false
namespace aux_sym_4729
open aux_sym_6671

def complexDef_559 : Prop := AuxNs366 fun {n} L J₀ M s => ∀ Γ, AuxNs73 L J₀ Γ s → ∀ (r : ℕ) (θ : Fin r → aux_sym_2504 L J₀ → ℂ) ζ,
  MvpolyComplexCardStruct2 L J₀ θ (Γ ⊓ aux_sym_5807 L J₀ M) s ζ → ∃ ξ, MvpolyComplexCardStruct2 L J₀ θ (Γ ⊓ aux_sym_5807 L J₀ M) (aux_sym_10288 s) ξ ∧
    intermediateFieldComplexDef_2 L J₀ θ Γ ξ (aux_sym_1797 n (aux_sym_10288 (aux_sym_10288 s))) (aux_sym_10288 (aux_sym_10288 s)) ∧ auxDef_1373 L J₀ θ M (fun ω => aux_sym_10288 (ω + aux_sym_10288 s)) ∧
      mvpolyAevalDef_99 L J₀ θ Γ fun b => aux_sym_10288^[12] (b + s)

end aux_sym_4729
