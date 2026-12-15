import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
import Proofs.ArtinGalois.ArtinGaloisNs3002Abs436
set_option autoImplicit false

open CanonicalHeights.P.ArtinGaloisNs3002 in
theorem CanonicalHeights.P.core_arithmetic_eq_lem_134 (he : CanonicalHeights.wittDef) : CanonicalHeights.IsMatrixLinearExistsPred430 := fun _ _ _ _ x y =>
  have : Algebra.IsAlgebraic ℚ CanonicalHeights.Q := AlgebraicClosure.isAlgebraic ℚ
  ⟨nat_deg_exists_lem_2 (h := @CanonicalHeights.ht) he x, fun x' ⟨_, n, e⟩ => e ▸ matrix_linear_le_lem_2338 (h := @CanonicalHeights.ht) he x' n, val_lt_lem_128 (h := @CanonicalHeights.ht) he x, mkPlacedTensor (h := @CanonicalHeights.ht) he x y, mvpolyPolySumDef_62 (h := @CanonicalHeights.ht) he x,
    artin_galois_le_lem_2234 (h := @CanonicalHeights.ht) he x y, tendstoDef_18 (h := @CanonicalHeights.ht) he x y, fun a => mvpolyPolyDef_42 (h := @CanonicalHeights.ht) he x fun p => a p.1 p.2⟩
