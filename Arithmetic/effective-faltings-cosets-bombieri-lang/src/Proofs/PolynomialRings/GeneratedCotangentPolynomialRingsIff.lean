module
public import Proofs.ArtinGalois.GeneratedCotangentSpecialise

@[expose] public section

namespace Corollaries.GeneratedCotangent

theorem polynomial_rings_iff_of_mvpoly_poly_lem_76 {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : ArtinGaloisHelpersNs4 ρ) {E : Type} [Field E] [Algebra k E]
    (z : Fin (r + 1) → E) {c : E} (hc : c ≠ 0) :
    ω.WittSubspaceNs904 (c • z) ↔ ω.WittSubspaceNs904 z := by
  have coeff_ne_zero_of_val_lem : ∀ b, (c • z) b ≠ 0 ↔ z b ≠ 0 := fun b => by simp [hc]
  have h_eq_hyp_4880 : ∀ b, (fun l => (c • z) l / (c • z) b) = fun l => z l / z b := fun b => by
    funext l
    exact mul_div_mul_left _ _ hc
  unfold ArtinGaloisHelpersNs4.WittSubspaceNs904
  simp_rw [coeff_ne_zero_of_val_lem, h_eq_hyp_4880]

end Corollaries.GeneratedCotangent
