module
public import Proofs.PolynomialRings.LogCotangentUniversalPolynomialRingsExists
public import Proofs.PolynomialRings.LogCotangentPolynomialRings520

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem PolynomialRingsNs1118.polynomial_rings_prop_lem_1392 (hF : PolynomialRingsNs1744) (hρ : Homogeneous2 ρ) {T : PolynomialRingsNs1094 ρ}
    (hT : ∀ j, T.IsChart j) {t : ℕ} (X : PolynomialRingsNs1118 T t) (hX : X.IsWittPrimeExistsPred10) : X.IsMvpolyPolyExistsPred324 := by
  obtain ⟨D⟩ := PolynomialRingsNs1118.polynomial_rings_exists_lem_30 hT hX
  exact D.polynomial_rings_prop_lem_520 hF hρ hT

end Corollaries.LogCotangent
