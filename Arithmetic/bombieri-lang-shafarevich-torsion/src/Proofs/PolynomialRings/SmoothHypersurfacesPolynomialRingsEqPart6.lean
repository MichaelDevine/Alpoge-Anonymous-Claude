import Proofs.PolynomialRings.SmoothHypersurfacesMvpolyPolyIdeal
import Proofs.ArtinGalois.ArtinGaloisNs472ArtinGaloisIff

set_option autoImplicit false
namespace SmoothHypersurfaces
open MvPolynomial

theorem polynomial_rings_eq_lem_4502 : PolynomialRingsNs368 → MatrixLinearNs2330 → IsMvpolyPolyIdealExistsPred154 := by
  intro fb polynomial_rings_eq_lem_3886 n d N s e k K _ _ _ _ x g F hd hx _ hF hs hm
  have : CharZero k := (algebraMap k ℂ).charZero
  have key := ArtinGaloisNs472.val_iff_lem_464 e x (fun l => aeval x (g l)) hx
  obtain ⟨p, m, τ, f, h, h1, h2, h3, h4⟩ := fb n d k K F _ hd hF hs (ArtinGaloisNs472.val_iff_lem_440 e x fun l => aeval x (g l))
    fun T hT O hO h_step_hyp_24344 => hm O hO ((key O).1 ⟨T, hT, h_step_hyp_24344⟩)
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact Or.inl ⟨h, fun α => ArtinGaloisNs472.schemes_curves_eq_zero_lem_10 _ _ (h3 α)⟩
  refine Or.inr ⟨p, m, τ, fun i => f * mvpoly_poly_eq_lem τ i, hp, (polynomial_rings_eq_lem_3886 k K p m τ f).1 h1 h2, fun i O hO => ?_⟩
  obtain ⟨ρ, h5, core_arithmetic_eq_lem_23628⟩ := h4 O hO
  obtain ⟨t, c, z, h7, h_dvd_hyp_98, h_eq_hyp_32⟩ := (polynomial_rings_eq_lem_3886 k K p m τ (f * mvpoly_poly_eq_lem τ i)).2 O _ ρ hO h5 (core_arithmetic_eq_lem_23628 i)
  exact ⟨t, c, z, h7, fun a e i => ⟨(h_dvd_hyp_98 a e i).1, fun hb => (h_dvd_hyp_98 a e i).2 ((key O).2 hb)⟩, h_eq_hyp_32⟩

end SmoothHypersurfaces
