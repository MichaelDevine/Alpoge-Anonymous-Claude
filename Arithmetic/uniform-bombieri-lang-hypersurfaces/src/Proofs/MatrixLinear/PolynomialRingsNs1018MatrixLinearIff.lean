import Proofs.PolynomialRings.PolynomialRingsNs1018ArtinGaloisNs674
import Proofs.MatrixLinear.Sized2MatrixLinearMem

noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)

theorem matrix_linear_iff_of_prime_lem_4 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N} (x₀ : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) (l : List (ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V))) :
    q ∈ submoduleAbsDef_12 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l) ↔ q ∈ submoduleAbsDef_12 p dep N y x₀ ∧ ∀ w ∈ l, q ∈ submoduleAbsDef_12 p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ submoduleAbsDef_12 p dep N y a ⊓ submoduleAbsDef_12 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

variable [PolynomialRingsNs10]

theorem matrix_linear_le_of_prime_lem_34 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ} (i : Fin s) :
    submoduleAbsDef_12 p (absDef_140 ι κ φ n s) N y (ConstantTuple.polynomialRingsDef_1168 κ n i) ≤ submoduleAbsDef_12 p (absDef_140 ι κ φ n s) N y (polynomialRingsDef_1168 κ n i) := by
  intro q hq
  unfold ConstantTuple.polynomialRingsDef_1168 at hq
  unfold polynomialRingsDef_1168
  rw [matrix_linear_iff_of_prime_lem_4] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨polynomialRingsDef_1156 g, by simp, rfl⟩)

theorem matrix_linear_eq_lem_7042 : IsMvpolyPolyPrimeLePred2 := by
  intro h ι κ φ _ _ _ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 z ρ u p _ N y' hρ hy i B A complex_analytic_eq_lem_248 h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := Sized2.matrix_linear_eq_lem_7042 h ι κ φ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 z ρ u p N y' hρ hy i B A complex_analytic_eq_lem_248 h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (matrix_linear_le_of_prime_lem_34 i) _ hA⟩

theorem matrix_linear_eq_lem_11390 : IsMvpolyPolyPrimeLePred16 := by
  intro h ι κ φ _ _ _ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 z ρ u p _ N y' hu hy i f gg E A complex_analytic_eq_lem_248 h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := Sized2.matrix_linear_eq_lem_11390 h ι κ φ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 z ρ u p N y' hu hy i f gg E A complex_analytic_eq_lem_248 h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (matrix_linear_le_of_prime_lem_34 i) _ hA⟩

theorem witt_subspace_exists_lem_120 : IsMvpolyPolyPrimeLePred56 := by
  intro h ι κ φ _ _ _ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 z ρ u p _ N y' hy i C A IsArtinGaloisEqPred1512 complex_analytic_eq_lem_248 h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ := Sized2.witt_subspace_exists_lem_120 h ι κ φ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 z ρ u p N y' hy i C A IsArtinGaloisEqPred1512 complex_analytic_eq_lem_248 h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, matrix_linear_le_of_prime_lem_34 i hA⟩

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018
