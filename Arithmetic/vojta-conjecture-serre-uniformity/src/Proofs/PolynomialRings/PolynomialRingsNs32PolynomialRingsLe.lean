import Proofs.PolynomialRings.PolynomialRingsNs32MatrixLinearLin

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace PolynomialRingsNs1518

variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem polynomial_rings_le_lem_1168 {T T' : Finset ι} (h : T ⊆ T') (l : ι) : wittSubspaceDef_564 T l ≤ wittSubspaceDef_564 T' l := by
  unfold wittSubspaceDef_564
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
theorem polynomial_rings_le_lem_428 {dep : ι → ℕ} {y : ArtinGaloisNs1088 p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    submoduleDef_36 dep K y ω θ ≤ submoduleDef_36 dep K y ω' θ :=
  fun _ hQ => supp_iff_lem_16.2 fun a ha => lt_of_lt_of_le (supp_iff_lem_16.1 hQ a ha) (sum_le_lem_1482 h a)

theorem polynomial_rings_eq_of_coeff_lem [Fintype ι] {dep : ι → ℕ} {y y' : ArtinGaloisNs1088 p ι K} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) :
    submoduleDef_36 dep K y (wittSubspaceDef_564 T) θ = submoduleDef_36 dep K y' (wittSubspaceDef_564 T) θ := by
  refine witt_subspace_eq_of_witt_lem_68 fun l hl => WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun i hi => h l ?_ i hi
  by_contra h'
  exact hl (by simp [wittSubspaceDef_564, h'])

end PolynomialRingsNs1518

open PolynomialRingsNs1518 in
theorem polynomial_rings_eq_lem_5576 : PolynomialRingsNs1518 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [polynomial_rings_eq_of_coeff_lem h]
  exact polynomial_rings_le_lem_428 (polynomial_rings_le_lem_1168 hT)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32
