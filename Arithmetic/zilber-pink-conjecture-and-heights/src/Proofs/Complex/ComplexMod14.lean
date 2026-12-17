import Proofs.MvPolynomial.MvpolySubgroupComplex8

set_option autoImplicit false
namespace aux_sym_4729
open aux_sym_6671

def complexDef_363 : Prop := AuxNs366 fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → aux_sym_2504 L J₀ → ℂ) ζ, AuxNs400 L J₀ θ M s ζ →
  AuxNs203 L J₀ θ M ζ (aux_sym_1797 n (aux_sym_10288 s)) (aux_sym_10288 s) ∧ auxDef_147 L J₀ θ M (fun ω => aux_sym_10288 (ω + s)) ∧ auxDef_7968 L J₀ θ M fun b => aux_sym_10288^[12] (b + s)

end aux_sym_4729
