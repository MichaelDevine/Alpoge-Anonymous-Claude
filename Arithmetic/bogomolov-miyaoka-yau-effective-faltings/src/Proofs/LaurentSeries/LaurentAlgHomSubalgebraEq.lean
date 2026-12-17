import Proofs.LaurentSeries.LaurentMatrixDetDefs

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968

variable {R : Type} [CommRing R]

theorem laurent_alg_hom_eq_lem_28 (a : R) : algebraMap R R⸨X⸩ a = HahnSeries.single 0 a := by
  first
    | rfl
    | (rw [HahnSeries.algebraMap_apply']; simp [HahnSeries.C_apply])
    | simp [HahnSeries.algebraMap_apply', HahnSeries.C_apply]

theorem laurent_alg_hom_eq_lem_5 (a : R) (y : R⸨X⸩) : a • y = algebraMap R R⸨X⸩ a * y := by
  rw [laurent_alg_hom_eq_lem_28, HahnSeries.single_zero_mul_eq_smul]

theorem mem_of_laurent_subalgebra_lem_7 (A : Subalgebra R R⸨X⸩) (a : R) {y : R⸨X⸩} (hy : y ∈ A) : a • y ∈ A := by
  rw [laurent_alg_hom_eq_lem_5]
  exact A.mul_mem (A.algebraMap_mem a) hy

theorem eq_of_laurent_alg_hom_lem_27 (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (a : R) (y : R⸨X⸩) : Φ (a • y) = a • Φ y := by
  rw [laurent_alg_hom_eq_lem_5, laurent_alg_hom_eq_lem_5, map_mul, AlgEquiv.commutes]

end aux_sym_5167.aux_sym_7962.AuxNs3968
