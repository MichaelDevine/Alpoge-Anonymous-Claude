module
public import Proofs.CoreArithmetic.EffectiveFormCoreArithmetic1554
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp

@[expose] public section

namespace Corollaries.GeneratedCotangent.EffectiveForm

open MvPolynomial Arithmetic2.V.EffectiveForm

theorem polynomial_rings_prop_of_mvpoly_poly_lem_446 {G : ℕ → ℕ} (hnorm : PolynomialRingsNs10.IsMvpolyPolyExistsPred G) (h_step_hyp_29918 : PolynomialRingsNs10.ArtinGaloisNs90 G)
    (hgen : Field.PolynomialRingsNs2248) {ι F K : Type} [Fintype ι] [Field F] [Field K] [CharZero K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {x : ι → F} {m : ℕ}
    (hx : IsMvpolyPolyPropPred238 T ρ x) (hρ : ∀ i ∉ T, Bounded2 m (ρ i)) (hcard : Fintype.card ι ≤ m)
    (w : ι → K) (hw : Specialises w x) (h_weighted_homog_hyp : ∀ i ∉ T, aeval w (ρ i) = 0)
    (hind : AlgebraicIndependent ℚ fun t : T => w t)
    (artin_galois_exists_of_submodule_matrix_lem : ¬ Exceptional (G (max m (G m))) fun t : T => x t) (h : MvPolynomial ι ℤ)
    (hh : Bounded2 m h) (coeff_ne_zero_of_val_lem : aeval w h ≠ 0) : aeval x h ≠ 0 := by
  intro witt_subspace_eq_zero_lem_174
  apply artin_galois_exists_of_submodule_matrix_lem
  have h_step_hyp_35742 : IsMvpolyPolyPropPred238 T ρ w := hgen ι K F T ρ w x hw h_weighted_homog_hyp hx
  have halg : ∀ l, AlgOfSize (G m) (fun t : T => w t) (w l) :=
    h_step_hyp_29918 m ι K T ρ w hcard hρ h_step_hyp_35742
  let E : ArtinGaloisNs758 := { K := K, τ := {t // t ∈ T}, y := fun t => w t, indep := hind }
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ := hnorm E (max m (G m)) ι w Subtype.val h rfl
    (fun l => AlgOfSize.mono (le_max_right _ _) (halg l)) (Bounded2.mono (le_max_left _ _) hh) coeff_ne_zero_of_val_lem
  exact ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232 F x hw witt_subspace_eq_zero_lem_174⟩

end Corollaries.GeneratedCotangent.EffectiveForm
