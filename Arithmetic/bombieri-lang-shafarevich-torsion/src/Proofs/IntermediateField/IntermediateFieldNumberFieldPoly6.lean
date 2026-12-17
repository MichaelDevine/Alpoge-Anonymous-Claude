import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.NumberField.NumberFieldComputable2

namespace AuxNs1944.AuxNs3433

open Height NumberField Polynomial Module IntermediateField AuxNs5077

theorem aux_lem_67 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n := computable_lem_48.to_comp.comp hf hg

theorem aux_sym_10502 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n := Primrec.nat_add.to_comp.comp hf hg

theorem aux_sym_828 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n := Primrec.nat_mul.to_comp.comp hf hg

end AuxNs1944.AuxNs3433
