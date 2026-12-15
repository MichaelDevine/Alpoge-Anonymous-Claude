import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308

namespace Arithmetic2.WittSubspaceNs904.MatrixLinearNs1274

theorem polynomial_rings_eq_lem_6322 {L K ι : Type} [Field L] [CharZero L] [Field K] [CharZero K] (φ : L →+* K)
    (x : ι → L) (hx : IsTranscendenceBasis ℚ x) :
    IsTranscendenceBasis ℚ (fun i => (⟨φ (x i), ⟨x i, rfl⟩⟩ : φ.toRatAlgHom.fieldRange)) :=
  (AlgEquiv.ofInjectiveField φ.toRatAlgHom).isTranscendenceBasis hx

end Arithmetic2.WittSubspaceNs904.MatrixLinearNs1274
