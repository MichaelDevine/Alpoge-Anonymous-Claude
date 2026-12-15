module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

structure WittSubspaceNs958 : Prop where
  arith : ∃ A : MatrixLinearNs110, IsPrimeMemPred4 A
  degree : ∀ A : MatrixLinearNs110, Nonempty (ConvexMeasureNs62 A)
  witt_subspace_eq_of_mvpoly_poly_lem_350 : ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A), d.IsLogLePred30 2000
  matrix_linear_mem_lem_64 : IsConvexMeasureIffPred8

theorem core_arithmetic_eq_lem_1070 (h : WittSubspaceNs958) : Nonempty CombinatoricsGraphNs232 := by
  classical
  obtain ⟨A, hA⟩ := h.arith
  obtain ⟨d⟩ := h.degree A
  have hK : ∀ P : Nat.Primes, ∃ α : PrimeZmodPrimeStruct P, α ≠ 0 ∧ α ≠ 1 := fun P => by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PrimeZmodPrimeStruct P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    exact ⟨α, hα⟩
  let core : ∀ P : Nat.Primes, Core (A.res P) := fun P => (convex_measure_eq_lem_3720 (hK P) (A.res P)).some
  let digits : ∀ P : Nat.Primes, ConvexMeasureNs90 (p := (P : ℕ)) (core P).W' := fun P =>
    (convex_measure_eq_lem_3700 (W := (core P).W')).some
  exact ⟨⟨A, d, h.witt_subspace_eq_of_mvpoly_poly_lem_350 A d, hA, h.matrix_linear_mem_lem_64, core, digits, fun P hP => (PlacedTensorLiouville.MatrixLinearNs1650.core_arithmetic_eq_lem_5154 (digits P) hP).some⟩⟩

end AnalyticZeroFree
