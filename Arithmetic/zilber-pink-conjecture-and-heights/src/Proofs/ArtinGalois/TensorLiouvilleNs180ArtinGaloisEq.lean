import Proofs.ArtinGalois.TensorLiouvilleNs180CoeffSumMem
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.ArtinGalois.CoreArithmeticNs16ArtinGaloisEqPart2
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.TensorLiouvilleNs180
open Polynomial IntermediateField NumberField
open PolynomialRingsNs1684 (ArtinGaloisNs2550 val_iff_lem_160)
open ArtinGaloisNs1064 (LinearRecurrenceNatNs8)
open Top (CoreArithmeticNs2402)
open Top.ArtinGaloisNs3056
variable {k E : CoreArithmeticNs2402} {σ τ : LinearRecurrenceNs94} {p : ℕ} {v : ArtinGaloisNs2550 p}
theorem artin_galois_eq_lem_3392 (E : CoreArithmeticNs2402) [FiniteDimensional ℚ E] : PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs3798 E) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun N => 0 < N ∧ ∀ σ : LinearRecurrenceNs94, ConvexMeasureConeNs2 E (σ ^ N) :=
  PureShimuraBounds.CoreArithmeticNs3352.mvpoly_poly_coeff_ne_zero_lem 1 (artin_galois_eq_lem_246 E) fun R b ⟨r, l, z, a, e⟩ => ⟨_, PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (j := 0) b l, r.factorial_pos, e ▸ PureShimuraBounds.CoreArithmeticNs3352.CoreArithmeticNs16.artin_galois_eq_lem_3156 r z a⟩
end PureShimura.TensorLiouvilleNs180
