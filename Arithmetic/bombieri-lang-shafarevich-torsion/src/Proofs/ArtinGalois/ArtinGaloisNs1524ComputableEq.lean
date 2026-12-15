import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.CoreArithmetic.ArtinGaloisNs2322LinearRecurrenceEq

namespace ArtinGaloisNs790.ArtinGaloisNs1524

open Height NumberField Polynomial Module IntermediateField ArtinGaloisNs2322

theorem computable_eq_lem {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n := linear_recurrence_eq_lem_46.to_comp.comp hf hg

theorem mvpoly_poly_deriv_exists_lem_52 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n := Primrec.nat_add.to_comp.comp hf hg

theorem matrix_det_eq_zero_lem_2 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n := Primrec.nat_mul.to_comp.comp hf hg

end ArtinGaloisNs790.ArtinGaloisNs1524
