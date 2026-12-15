import Proofs.CoreArithmetic.FixedDegreeCoreArithmetic2110

namespace Arithmetic2.FixedDegree
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs1694

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {τ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial τ ℤ}
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end PolynomialRingsNs1694

theorem polynomial_rings_eq_lem_474 : PolynomialRingsNs1694 := by
  intro σ r 𝓛 g g' hg h
  exact ⟨h.1.trans hg, fun i => PolynomialRingsNs1694.witt_subspace_prop_of_mvpoly_poly_lem_190 hg (h.2.1 i),
    fun i => PolynomialRingsNs1694.witt_subspace_prop_of_mvpoly_poly_lem_190 hg (h.2.2 i)⟩

end Arithmetic2.FixedDegree
