import Proofs.PolynomialRings.ConstantTuplePrimeStruct64
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLtPart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

omit [Fintype ι] in
theorem polynomial_rings_le_lem_1168 {T T' : Finset ι} (h : T ⊆ T') (l : ι) : wittSubspaceDef_564 T l ≤ wittSubspaceDef_564 T' l := by
  unfold wittSubspaceDef_564
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [Fintype ι] [DecidableEq ι] in
theorem polynomial_rings_le_lem_428 {dep : ι → ℕ} {y : ArtinGaloisNs1088 p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    submoduleDef_36 dep K y ω θ ≤ submoduleDef_36 dep K y ω' θ :=
  fun _ hQ => supp_iff_lem_16.2 fun a ha => lt_of_lt_of_le (supp_iff_lem_16.1 hQ a ha) (sum_le_lem_1482 h a)

theorem polynomial_rings_eq_lem_1842 [CharP K p] {dep : ι → ℕ} {y y' : ι → ℤ} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) :
    submoduleDef_36 dep K (wittDef_82 p K y) (wittSubspaceDef_564 T) θ = submoduleDef_36 dep K (wittDef_82 p K y') (wittSubspaceDef_564 T) θ := by
  refine witt_subspace_eq_of_witt_lem_68 fun l hl => witt_eq_lem_16 ?_
  have hT : l ∈ T := by
    by_contra h'
    exact hl (by simp [wittSubspaceDef_564, h'])
  exact h l hT
end

theorem polynomial_rings_eq_lem_488 : PrimeStruct64 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [polynomial_rings_eq_lem_1842 h]
  exact polynomial_rings_le_lem_428 (polynomial_rings_le_lem_1168 hT)

end Arithmetic2.ConstantTuple
