module
public import Proofs.MvPolynomial.MvpolyPrimeLog5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open MvPolynomial

def mvpolyDef_183 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) F

end aux_sym_5167.AuxNs191
