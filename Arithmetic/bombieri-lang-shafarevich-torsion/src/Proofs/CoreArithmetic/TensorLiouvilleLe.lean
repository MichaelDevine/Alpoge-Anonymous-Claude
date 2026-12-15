import Proofs.SchemesCurves.TorsionPointsDiffDerivNorm
import Proofs.ArtinGalois.TensorRestrictsArtinGaloisEq

set_option autoImplicit false

theorem TorsionPoints.P.tensor_liouville_le_lem_2 : TorsionPoints.CoreArithmeticNs1856 := fun _ e _ hK => ⟨TorsionPoints.P.TensorRestricts.r e hK, TorsionPoints.P.TensorRestricts.artin_galois_eq_lem_1956 e hK⟩
