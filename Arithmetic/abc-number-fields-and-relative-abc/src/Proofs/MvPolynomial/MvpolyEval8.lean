import Proofs.NumberField.NumberFieldFinrankIdeal24

section

noncomputable section
namespace aux_sym_5167.AuxNs3002
open Module MvPolynomial
variable {F : Type} [Field F] {M : ℕ}

def lift (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x : Fin (M + 1) → F) : Fin (M + 1) → F :=
  fun l => eval x (f l)

end aux_sym_5167.AuxNs3002
