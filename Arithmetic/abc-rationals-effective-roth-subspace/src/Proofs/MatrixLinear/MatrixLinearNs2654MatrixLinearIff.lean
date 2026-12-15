import Proofs.PolynomialRings.MatrixLinearNs2654WittSubspaceNs738
import Proofs.WittSubspace.CoreArithmeticNs200PointsWittSubspaceWitt
import Proofs.ArtinGalois.CoreArithmeticNs200Prime154
import Proofs.WittSubspace.CoreArithmeticNs200DegreesWittSubspaceEq

noncomputable section
namespace ExplicitBounds.MatrixLinearNs2654
open Arithmetic2 Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)

private theorem matrix_linear_iff_of_prime_lem_6 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ}
    [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N} (x₀ : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) (l : List (ArtinGaloisJoinNs
        (CoreArithmeticNs2806 ι V))) :
    q ∈ submoduleAbsDef_12 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l) ↔ q ∈ submoduleAbsDef_12 p dep N y x₀ ∧ ∀ w ∈ l, q ∈ submoduleAbsDef_12 p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ submoduleAbsDef_12 p dep N y a ⊓ submoduleAbsDef_12 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

variable [PolynomialRingsNs10]

private theorem matrix_linear_le_of_prime_lem_26 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : CoreArithmeticNs200.PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k) → CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s → ℤ}
    (i : Fin s) :
    submoduleAbsDef_12 p (CoreArithmeticNs200.primeDef_182 ι κ φ n s) N y (CoreArithmeticNs200.polynomialRingsDef_216 κ n i) ≤
        submoduleAbsDef_12 p (CoreArithmeticNs200.primeDef_182 ι κ φ n s) N y (polynomialRingsDef_216 κ n i) := by
  intro q hq
  unfold CoreArithmeticNs200.polynomialRingsDef_216 at hq
  unfold polynomialRingsDef_216
  rw [matrix_linear_iff_of_prime_lem_6] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨polynomialRingsDef_1216 g, by simp, rfl⟩)

theorem matrix_linear_eq_lem_13896 : IsMvpolyPolyPrimeLePred52 := by
  intro h ι κ φ _ _ _ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 z ρ u p _ N
      y' hρ hy i B A complex_analytic_eq_lem_248 h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := CoreArithmeticNs200.matrix_linear_eq_lem_13896 h ι κ φ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164
      z ρ u p N
      y' hρ hy i B A complex_analytic_eq_lem_248 h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (matrix_linear_le_of_prime_lem_26 i) _ hA⟩

theorem matrix_linear_eq_lem_10744 : IsMvpolyPolyPrimeLePred42 := by
  intro h ι κ φ _ _ _ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 z ρ u p _ N
      y' hu hy i f gg E A complex_analytic_eq_lem_248 h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := CoreArithmeticNs200.matrix_linear_eq_lem_10744 h ι κ φ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 z ρ u
      p N y'
      hu hy i f gg E A complex_analytic_eq_lem_248 h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (matrix_linear_le_of_prime_lem_26 i) _ hA⟩

theorem matrix_linear_eq_lem_5314 : IsMvpolyPolyPrimeLePred32 := by
  intro h ι κ φ _ _ _ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 z ρ u p _ N
      y' hy i C A IsArtinGaloisEqPred1512 complex_analytic_eq_lem_248 h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ :=
      CoreArithmeticNs200.matrix_linear_eq_lem_5314 h ι κ φ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 z ρ u p N
          y' hy i C A IsArtinGaloisEqPred1512 complex_analytic_eq_lem_248
      h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, matrix_linear_le_of_prime_lem_26 i hA⟩

end ExplicitBounds.MatrixLinearNs2654
