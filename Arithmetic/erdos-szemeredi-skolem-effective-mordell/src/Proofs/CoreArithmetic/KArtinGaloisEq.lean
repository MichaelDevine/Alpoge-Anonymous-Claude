import Proofs.ArtinGalois.ArtinGaloisNs790JacobianConvexMeasureCone

namespace CoreArithmeticNs1168.K

open Complex ComplexConjugate
open ArtinGaloisNs790
variable {κ N : ℕ}
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)] {φ : ∀ j, ℂ → d j → ℂ}
namespace PolynomialRingsNs96

theorem artin_galois_eq_lem_84 (ι : AlgebraicNumbers →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ y, ι y = x := by
  obtain ⟨p, p0, hp⟩ := h
  refine (IsAlgClosed.splits (p.map (algebraMap ℚ AlgebraicNumbers))).mem_range_of_isRoot
    (Polynomial.map_ne_zero p0) ?_
  rwa [Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℚ ℂ), Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap]

end PolynomialRingsNs96

open PolynomialRingsNs96
end CoreArithmeticNs1168.K
