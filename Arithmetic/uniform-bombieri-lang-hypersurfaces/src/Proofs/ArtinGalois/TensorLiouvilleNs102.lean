import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.ArtinGaloisNs2408LogHeightFinrankPart2
import Proofs.WittSubspace.TensorLiouvilleNs102CoreArithmeticNs12
import Proofs.PolynomialRings.ArtinGaloisNs3042Full
set_option autoImplicit false
open Filter IntermediateField PolynomialRingsNs ArtinGaloisNs2408
open scoped ENNReal Classical
noncomputable section
namespace TensorLiouvilleNs102
abbrev F : Type := RatFunc AlgebraicNumbers
instance : MatrixLinearNs232 AlgebraicNumbers F := finrank_sum_iff_lem RatFunc.transcendental_X RatFunc.adjoin_X
section
end
end TensorLiouvilleNs102
