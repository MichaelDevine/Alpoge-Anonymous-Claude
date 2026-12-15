import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
import Proofs.ArtinGalois.ArtinGaloisNs2550Den
set_option autoImplicit false

theorem CanonicalHeights.P.norm_lt_of_prime_lem (he : CanonicalHeights.wittDef) : CanonicalHeights.IsValIffPred16 := by
  intro ι _ k x fd m
  obtain ⟨N, a, b, c⟩ := CanonicalHeights.P.ArtinGaloisNs2550.ideal_exists_of_prime_lem k (CanonicalHeights.mvpoly_poly_eq_lem x) none rfl (fun o => o.rec k.one_mem m) CanonicalHeights.ht fun F _ _ => he (Option ι) F
  exact ⟨N, a, b, fun v n u i => c v n u (some i)⟩
