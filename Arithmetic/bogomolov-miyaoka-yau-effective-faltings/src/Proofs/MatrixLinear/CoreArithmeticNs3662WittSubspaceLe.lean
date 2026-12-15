import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

theorem SchemesCurvesNs8.witt_subspace_le_lem_98 {k F : Type} [Field k] [Field F] [Algebra k F] (D : SchemesCurvesNs8 k F)
    (h : ∀ P, 0 ≤ D P) : 0 ≤ D.deg_ne_lem := by
  unfold SchemesCurvesNs8.deg_ne_lem Finsupp.sum
  exact Finset.sum_nonneg fun P _ => h P

theorem submodule_le_lem_18 : IsArtinGaloisEqPred448 := by
  intro hD IsConvexMeasureExistsPred82 hI hM k F _ _ _ _ E hE
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra core_arithmetic_eq_zero_lem_46
  rw [hI k F] at hf
  have hnn : 0 ≤ (core_arithmetic_eq_lem_300 k f + E).deg_ne_lem := by
    apply SchemesCurvesNs8.witt_subspace_le_lem_98
    intro P
    rw [Finsupp.add_apply, supp_eq_lem IsConvexMeasureExistsPred82 core_arithmetic_eq_zero_lem_46]
    have := (hf P).resolve_left core_arithmetic_eq_zero_lem_46
    omega
  rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, hD k F f core_arithmetic_eq_zero_lem_46] at hnn
  omega

end Arithmetic2.CoreArithmeticNs3662
