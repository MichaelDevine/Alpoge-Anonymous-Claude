import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
import Proofs.MatrixLinear.MatrixLinearNs2450ZmodExists22
set_option autoImplicit false

theorem CanonicalHeights.P.card_le_of_mvpoly_poly_lem_20 (ql : CanonicalHeights.ArtinGaloisRelNs) : CanonicalHeights.TensorLiouvilleNs22 := fun T _ q _ p h =>
  ⟨CanonicalHeights.P.MatrixLinearNs2450.low p.1 (ql T q p).1 h, CanonicalHeights.P.MatrixLinearNs2450.card_le_of_mvpoly_poly_lem_20 p.1 (ql T q p).1 h p.2 (ql T q p).2.1⟩
