import Proofs.WittSubspace.WittSubspaceNs908WittTeichmullerPrime
import Proofs.WittSubspace.WittSubspaceNs908ScaleWittSubspaceEq

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 coreArithmeticDef_1746 ackermannBound wittSumDef_2 wittSubspaceDef_96 witt_subspace_eq_of_mvpoly_poly_lem_442 witt_subspace_eq_of_witt_lem_42 witt_exists_of_coeff_lem_4)

theorem witt_subspace_eq_lem_382 : PrimeCoeffStruct4 := by
  intro ι s n k τ p _ P x v _ hx core_arithmetic_eq_lem_15176
  rw [show wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (fun l => threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι Unit s => n) (MatrixLinearNs370.AlgClosureLoc6 p) (Sum.inl l) *
        wittSumDef_2 (ι := ι) (φ := Unit) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n (ackermannBound n k τ l)) P from rfl, witt_subspace_eq_of_mvpoly_poly_lem_442]
  refine witt_subspace_eq_of_witt_lem_42 (fun l => ?_) P
  obtain ⟨b, hb1, hb2⟩ := witt_exists_of_coeff_lem_4 (n := n) k τ x hx l
  have hinv : WittVector.truncate n v ^ ackermannBound n k τ l * WittVector.truncate n (x coreArithmeticDef_1746) ^ ackermannBound n k τ l = 1 := by
    rw [← mul_pow, ← map_mul, core_arithmetic_eq_lem_15176, map_one, one_pow]
  have hb : b = WittVector.truncate n v ^ ackermannBound n k τ l := by
    calc b = (WittVector.truncate n v ^ ackermannBound n k τ l * WittVector.truncate n (x coreArithmeticDef_1746) ^ ackermannBound n k τ l) * b := by
          rw [hinv, one_mul]
      _ = WittVector.truncate n v ^ ackermannBound n k τ l := by rw [mul_assoc, hb2, mul_one]
  change WittVector.truncate n (WittVector.map _ _) = _
  rw [hb1, hb, map_mul, map_pow, mul_comm]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
