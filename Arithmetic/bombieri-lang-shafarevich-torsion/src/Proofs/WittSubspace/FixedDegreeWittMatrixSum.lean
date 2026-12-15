import Proofs.WittSubspace.FixedDegreeSubmoduleStruct84

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66

theorem witt_matrix_sum_eq_lem : IsPrimeEqPred118 := by
  intro p _ m K S ι _ _ _ _ _ x Q
  show ev K _ _ Q = ev K _ _ Q
  have h : (fun l => WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : ι => m + 1) (x l) +
      ∑ k, WittVector.map C ((1 : Matrix ι ι (WittVector p S)) l k) * threeSiteGhzOrWittVar p (fun _ : ι => m + 1) S k) =
      ArtinGaloisNs1088.map (C : S →+* CoreArithmeticNs16 S fun _ : ι => m + 1) x + threeSiteGhzOrWittVar p _ S := by
    funext l
    simp only [Matrix.one_apply, apply_ite (WittVector.map _), map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.add_apply]
    rfl
  exact congrArg (fun y => ev K _ y Q) h

end Arithmetic2.FixedDegree
