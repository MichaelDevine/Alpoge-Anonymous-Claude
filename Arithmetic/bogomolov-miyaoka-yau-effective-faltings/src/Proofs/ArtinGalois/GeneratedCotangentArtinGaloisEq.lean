module
public import Proofs.ArtinGalois.GeneratedCotangentSpecialise

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField MvPolynomial

namespace PolynomialRingsNs1504
variable {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {ι : Type} [Fintype ι]
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : ArtinGaloisHelpersNs4 ρ} (h : PolynomialRingsNs1504 g θ ρ ω)
include h

theorem artin_galois_eq_lem_5068 : IntermediateField.adjoin ℚ {θ} = ⊤ := h.1

theorem poly_nat_deg_ne_zero_of_mvpoly_lem :
    ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Arithmetic2.V.EffectiveForm.Bounded2 g μ ∧ aeval (fun _ => θ) μ = 0 :=
  h.2.1

theorem artin_galois_le_lem_3206 : r + 1 ≤ g := h.2.2.2.1

theorem artin_galois_exists_lem_86 : ω.g ≤ g := h.2.2.2.2.2.1

theorem polynomial_rings_prop_of_mvpoly_poly_lem_424 : ∀ i, ∃ q, Arithmetic2.V.EffectiveForm.Bounded2 g q ∧ specialise θ q = ρ i :=
  h.2.2.2.2.2.2.1

theorem artin_galois_exists_lem_762 : ∀ a b l, ∃ q, Arithmetic2.V.EffectiveForm.Bounded2 g q ∧ specialise θ q = ω.c a b l :=
  h.2.2.2.2.2.2.2

end PolynomialRingsNs1504

theorem witt_subspace_le_lem_772 {r : ℕ} {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    (t : F) (e : ℕ) : 0 ≤ abelianHeightsDef_184 z t e :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem discr_abs_le_lem_22 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

end Corollaries.GeneratedCotangent
