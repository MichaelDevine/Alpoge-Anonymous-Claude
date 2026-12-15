import Proofs.MatrixLinear.MatrixLinearNs2160ArtinGaloisNs1316
set_option autoImplicit false

namespace MatrixLinearNs2160.ArtinGaloisNs2846
open MvPolynomial IntermediateField Filter ArtinGaloisNs3042 PolynomialRingsNs ENNReal
noncomputable section

theorem IsAbsExistsPred10 : IsMatrixLinearEventuallyPred20 := fun σ _ c h =>
  (σ.prod_eq_lem_8 (fun n i t => ∀ m ≤ n, c m i t) (fun _ _ _ _ l a m b => a m (b.trans l)) h).imp fun _ a n =>
    (a n).mono fun _ b => b n le_rfl

end
end MatrixLinearNs2160.ArtinGaloisNs2846
