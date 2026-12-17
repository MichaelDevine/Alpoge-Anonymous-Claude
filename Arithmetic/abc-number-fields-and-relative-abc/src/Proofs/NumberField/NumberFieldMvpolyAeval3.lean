import Proofs.WittVector.WittNumberFieldMvpoly69
import Proofs.NumberField.NumberFieldPlaceFinrank66

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField aux_sym_5167.aux_sym_349 aux_sym_5167.F
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

def aux_sym_4519 {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G

end aux_sym_5167.AuxNs477
