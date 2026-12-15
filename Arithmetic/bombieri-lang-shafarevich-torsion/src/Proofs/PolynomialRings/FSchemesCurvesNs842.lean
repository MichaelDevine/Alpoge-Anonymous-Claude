import Proofs.PolynomialRings.FHom
import Proofs.MatrixLinear.MatrixLinearNs1366MatrixLinearExists
import Proofs.MatrixLinear.ProjectiveVarietiesOneDetProdMatrix
set_option autoImplicit false

namespace ProjectiveVarieties.F
open MvPolynomial
theorem SchemesCurvesNs842 : PolynomialRingsStruct168 → MatrixLinearNs30 := fun o N c k J _ _ _ G x hI matrix_linear_le_lem_2338 hx => by
  obtain ⟨P, a, b, d, e, r, t, w⟩ := MatrixLinearNs1366.ideal_exists_of_prime_lem hI (fun y sumDef_200 hy => by
    obtain ⟨ι, κ, h, h1, h2⟩ := matrix_linear_le_lem_2338 k (RingHom.id k) y ⟨sumDef_200, hy⟩
    rw [eval₂_mul] at h2
    obtain ⟨P, p, q⟩ := o.val_fld_4348 N c k (G ∘ ι) κ y (fun i => hy _ (Ideal.subset_span ⟨ι i, rfl⟩)) (right_ne_zero_of_mul h2)
    exact ⟨P, p, fun f => (q f).trans ⟨fun ⟨g, u, v⟩ => ⟨g, u, Ideal.span_mono (Set.range_comp_subset_range ι G) v⟩,
      fun ⟨g, u, v⟩ => ⟨h * g, (map_mul (eval y) h g).trans_ne (mul_ne_zero (left_ne_zero_of_mul h2) u), by rw [mul_assoc]; exact ArtinGaloisNs1548.matrix_linear_mem_of_ideal_lem_16 h1 v⟩⟩⟩) hx.1 hx.2
  exact ⟨P, a, b, d, e, r, t, fun l => ⟨(w l).1, (w l).2.1, fun f m _ => ⟨0, Ideal.mul_mem_left _ _ ((w l).2.2 f m)⟩⟩⟩
end ProjectiveVarieties.F
