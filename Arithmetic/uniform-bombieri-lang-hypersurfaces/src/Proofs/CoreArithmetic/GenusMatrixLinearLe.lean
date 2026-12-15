import Proofs.MatrixLinear.GenusCoreArithmeticNs2430

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus

variable {R : Type} [CommRing R]

theorem matrix_linear_le_lem_1900 (a : R) : algebraMap R R⸨X⸩ a = HahnSeries.single 0 a := by
  first
    | rfl
    | (rw [HahnSeries.algebraMap_apply']; simp [HahnSeries.C_apply])
    | simp [HahnSeries.algebraMap_apply', HahnSeries.C_apply]

theorem polynomial_rings_eq_lem_646 (a : R) (y : R⸨X⸩) : a • y = algebraMap R R⸨X⸩ a * y := by
  rw [matrix_linear_le_lem_1900, HahnSeries.single_zero_mul_eq_smul]

theorem core_arithmetic_mem_lem_1086 (A : Subalgebra R R⸨X⸩) (a : R) {y : R⸨X⸩} (hy : y ∈ A) : a • y ∈ A := by
  rw [polynomial_rings_eq_lem_646]
  exact A.mul_mem (A.algebraMap_mem a) hy

theorem core_arithmetic_eq_lem_21502 (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (a : R) (y : R⸨X⸩) : Φ (a • y) = a • Φ y := by
  rw [polynomial_rings_eq_lem_646, polynomial_rings_eq_lem_646, map_mul, AlgEquiv.commutes]

end Arithmetic2.MilnorWood.Genus
