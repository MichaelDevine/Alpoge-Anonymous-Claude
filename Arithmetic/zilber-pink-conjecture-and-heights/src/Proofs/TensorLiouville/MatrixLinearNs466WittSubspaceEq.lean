import Proofs.ComplexAnalytic.ZComplexAnalyticLt
import Proofs.MatrixLinear.ZMvpolyPolyEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.Z.MatrixLinearNs466
open Matrix MvPolynomial Filter Topology PureShimura.H
open MatrixLinearNs2372.F (AlgebraicNumbers linear_recurrence_le_lem)
open OptimalSubvarieties (ArtinGaloisNs3122)
open OptimalSubvarieties.MatrixLinearNs1842 (absDef_560 discrFinrankLogDef_6)
open Module (finrank)
section
variable {κ κ' : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x x' : ℕ → κ → ℂ} {ξ : κ → ℂ}
theorem witt_subspace_eq_lem_746 (u : κ → ℂ) (Q : MvPolynomial κ K) : eval u (MvPolynomial.map (algebraMap K ℂ) Q) = aeval u Q :=
  (eval_map _ _ _).trans (aeval_def _ _).symm
theorem polynomial_rings_iff_lem_248 : ArtinGaloisNs3122 K 𝒰 x ξ ↔ ∀ Q : MvPolynomial κ K, aeval ξ Q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), aeval (x m) Q = 0 := by
  refine ⟨fun h Q => ?_, fun h P hP => ?_⟩
  · simpa only [witt_subspace_eq_lem_746] using h _ (OptimalSubvarieties.MatrixLinearNs2724.schemes_curves_iff_lem.2 ⟨Q, rfl⟩)
  · obtain ⟨Q, rfl⟩ := OptimalSubvarieties.MatrixLinearNs2724.schemes_curves_iff_lem.1 hP
    simpa only [witt_subspace_eq_lem_746] using h Q
theorem core_arithmetic_eq_lem_15990 (u : κ → ℂ) (P Q : MvPolynomial κ K) : aeval u (P - Q) = aeval u P - aeval u Q :=
  (aeval u : MvPolynomial κ K →ₐ[K] ℂ).toRingHom.map_sub P Q
variable (h : ArtinGaloisNs3122 K 𝒰 x ξ)
include h
theorem tensor_liouville_iff_lem_30 (π : κ' → κ) : ArtinGaloisNs3122 K 𝒰 (fun m => x m ∘ π) (ξ ∘ π) := polynomial_rings_iff_lem_248.2 fun Q => by
  simpa only [aeval_rename] using polynomial_rings_iff_lem_248.1 h (rename π Q)
theorem mvpoly_poly_iff_lem_172 (i j : κ) : ξ i = ξ j ↔ ∀ᶠ m in (𝒰 : Filter ℕ), x m i = x m j := by
  have e : ∀ u : κ → ℂ, aeval u (X i - X j : MvPolynomial κ K) = 0 ↔ u i = u j := fun u =>
    (Eq.congr_left ((core_arithmetic_eq_lem_15990 u _ _).trans (congrArg₂ (· - ·) (aeval_X u i) (aeval_X u j)))).trans sub_eq_zero
  exact (e ξ).symm.trans ((polynomial_rings_iff_lem_248.1 h _).trans (eventually_congr (.of_forall fun m => e (x m))))
theorem mvpoly_poly_iff_lem_86 (i : κ) : ξ i = 1 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), x m i = 1 := by
  have e : ∀ u : κ → ℂ, aeval u (X i - 1 : MvPolynomial κ K) = 0 ↔ u i = 1 := fun u =>
    (Eq.congr_left ((core_arithmetic_eq_lem_15990 u _ _).trans (congrArg₂ (· - ·) (aeval_X u i) (map_one _)))).trans sub_eq_zero
  exact (e ξ).symm.trans ((polynomial_rings_iff_lem_248.1 h _).trans (eventually_congr (.of_forall fun m => e (x m))))
theorem prod_le_of_card_lem_2 (T : Finset κ') (π : κ' → κ) : ∏ i ∈ T, ξ (π i) ≠ 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), ∏ i ∈ T, x m (π i) ≠ 0 := by
  have := polynomial_rings_iff_lem_248.1 h (∏ i ∈ T, X (π i))
  simp only [map_prod, aeval_X] at this
  exact (not_congr this).trans Ultrafilter.eventually_not.symm
theorem tensor_liouville_eq_lem_224 (e : ∀ᶠ m in (𝒰 : Filter ℕ), x m = x' m) : ArtinGaloisNs3122 K 𝒰 x' ξ := fun P hP =>
  (h P hP).trans (eventually_congr (e.mono fun m a => by rw [a]))
end

end PureShimura.Z.MatrixLinearNs466
