import Proofs.NumberField.NumberFieldMvpolyPoly132
import Proofs.NumberField.NumberFieldCard4

noncomputable section
namespace aux_sym_5167.D
open NumberField Polynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section
variable {R : Type} [CommRing R]
end

def aux_decl_983 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K :=
  WittVector.constantCoeff

end aux_sym_5167.D
