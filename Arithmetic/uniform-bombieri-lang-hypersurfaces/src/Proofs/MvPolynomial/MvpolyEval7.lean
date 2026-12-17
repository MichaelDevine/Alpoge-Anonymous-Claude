import Proofs.MvPolynomial.MvpolyPolyFinset17
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix14
set_option autoImplicit false

namespace AuxNs3136
open AuxNs

def AuxNs36 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (f : ∀ i, AuxNs1847 1 (d i))
  (x : ι → Fin 2 → aux_sym_7787) (W : Set (MvPolynomial (ι × Fin 2) aux_sym_7787)), (∀ i, 2 ≤ d i) → (∀ i, x i ≠ 0) →
  (∀ A ∈ W, ∀ i, ∃ m : ℕ, A.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) m) →
  AuxNs5292.auxDef_11902 {n : ι → ℕ | ∀ A ∈ W, MvPolynomial.eval (fun p => (f p.1).aux_decl_327 (x p.1) (n p.1) p.2) A = 0}

end AuxNs3136
