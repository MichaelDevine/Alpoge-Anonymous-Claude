module
public import Proofs.AbelianHeights.CorollariesArtinGaloisHelpers
import Proofs.PolynomialRings.IsHomogeneousArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1850
open MvPolynomial

theorem sum_mem_lem_848 {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ} {h_step_hyp_20042 : Type}
    {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} {deg : h_step_hyp_20042 → ℕ}
    (h_step_hyp_11380 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (ω : ArtinGaloisHelpersNs4 ρ) (z : Fin (r + 1) → F) (o b : Fin (r + 1)) (h_coeff_ne_hyp : z o = 1) (hzb : z b ≠ 0)
    (y : Fin (r + 1) → F) (hy : Arithmetic2.AmpleCotangent.Tangent2 ρ z y) (a : Fin ω.g) :
    ∑ l, aeval z (ω.c a o l) * y l =
      ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * ((y l - z l / z b * y b) / z b) := by
  have hq : (fun j => z j / z b) = fun j => (z b)⁻¹ * z j := funext fun j => div_eq_inv_mul _ _
  have h_eq_hyp_7932 : Arithmetic2.AmpleCotangent.Tangent2 ρ z z := by
    refine ⟨hy.1, fun i => ⟨(hy.2 i).1, ?_⟩⟩
    have h := congrArg (aeval z) (h_step_hyp_11380 i).sum_X_mul_pderiv
    simpa [map_sum, (hy.2 i).1] using h
  have hsep : ∑ l, aeval z (ω.c a b l) * z l = 0 :=
    (ω.val_ne_lem_10 F z z h_eq_hyp_7932).2 ⟨1, by simp⟩ a b
  have h_step_hyp_4224 := ω.glue F z y hy a b o
  rw [h_coeff_ne_hyp, one_pow, one_mul] at h_step_hyp_4224
  have hL : ∑ l, aeval z (ω.c a o l) * y l =
      (∑ l, aeval z (ω.c a b l) * y l) / z b ^ (ω.M + 1) := by
    rw [h_step_hyp_4224, mul_div_cancel_left₀ _ (pow_ne_zero _ hzb)]
  have hR : ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * ((y l - z l / z b * y b) / z b) =
      ((z b)⁻¹ ^ ω.M / z b) * ∑ l, aeval z (ω.c a b l) * y l -
        ((z b)⁻¹ ^ ω.M / z b / z b * y b) * ∑ l, aeval z (ω.c a b l) * z l := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, hq]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(ω.homogeneous a b l).artin_galois_eq_of_mvpoly_poly_lem]
    ring
  rw [hL, hR, hsep, mul_zero, sub_zero]
  field_simp
  rw [one_div, inv_pow, pow_succ]
  field_simp

end Corollaries.GeneratedCotangent.PolynomialRingsNs1850
