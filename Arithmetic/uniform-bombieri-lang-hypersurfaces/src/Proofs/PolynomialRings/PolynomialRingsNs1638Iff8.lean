import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.ArtinGaloisNs2964ArtinGaloisLe
import Proofs.PolynomialRings.PolynomialRingsNs1638ArtinGaloisNs2082
import Proofs.ArtinGalois.ArtinGaloisNs2964MatrixLinearIff
import Proofs.ArtinGalois.TensorLiouvilleNs102
import Proofs.TensorLiouville.TensorLiouvilleNs14CoreArithmeticNs812
set_option autoImplicit false
open PolynomialRingsNs ArtinGaloisNs2408 TensorLiouvilleNs102 MatrixLinearNs360.EffectiveForm
open MvPolynomial (aeval)
open PolynomialRingsNs1172.B.Z (mvpoly_poly_eq_lem_672 mvpoly_poly_eq_lem_126 coreArithmeticDef_2754 matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_468 deriv_eq_lem_116 IsSumPrimeExistsPred2 polynomial_rings_le_lem_1924)
open TensorLiouvilleNs102.TensorLiouvilleNs14 (CoreArithmeticNs812)
open scoped Classical
noncomputable section

namespace ArtinGaloisNs2964.PolynomialRingsNs1638
attribute [local irreducible] PolynomialRingsNs1172.T
section
end

section
end

section
section
end
end
theorem val_iff_lem_8 {g : ℕ} {a : AlgebraicNumbers} : MatrixLinearNs1586 g a ↔ MatrixLinearNs466 (Empty.elim : Empty → AlgebraicNumbers) g a :=
  ⟨fun h => ⟨Nat.zero_le _, IsSumPrimeExistsPred2 (f := fun _ : Unit => none) (fun _ _ _ => rfl) h le_rfl⟩, fun h => IsSumPrimeExistsPred2 (f := fun _ : Option Empty => ())
    (by rintro (_ | ⟨⟨⟩⟩) (_ | ⟨⟨⟩⟩) -; rfl) ((congrArg (Exceptional g) (funext (by rintro (_ | ⟨⟨⟩⟩); rfl))).mp h.2) le_rfl⟩

section
end

end ArtinGaloisNs2964.PolynomialRingsNs1638
