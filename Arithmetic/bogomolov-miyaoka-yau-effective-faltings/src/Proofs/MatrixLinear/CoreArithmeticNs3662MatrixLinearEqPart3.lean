import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

namespace Arithmetic2.CoreArithmeticNs3662

open Module

theorem matrix_linear_eq_lem_1128 : IsArtinGaloisEqPred672 := by
  intro _ hM hB L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' W hν hν'
  have hfin : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, mvpoly_poly_submodule_exists_lem_6⟩ := lin_indep_submodule_eq_lem_10 W
  have h_step_hyp_42862 : MatrixLinearLocalNs ν (Submodule.span Ω (Set.range (ArtinGaloisStruct12 W))) := by rw [mvpoly_poly_submodule_exists_lem_6]; exact hν
  have h_step_hyp_61338 : MatrixLinearLocalNs ν' (Submodule.span Ω (Set.range (ArtinGaloisStruct12 W))) := by rw [mvpoly_poly_submodule_exists_lem_6]; exact hν'
  have h1 := hB L Ω t hb V V' V'' ν (finrank Ω W) (ArtinGaloisStruct12 W) h_step_hyp_42862 hi
  have h2 := hB L Ω t hb V V' V'' ν' (finrank Ω W) (ArtinGaloisStruct12 W) h_step_hyp_61338 hi
  have hML := hM L Ω t hb
  refine ⟨ConvexMeasureNs18.map₂ hML.both (fun x y => x - y) (by simp) h1.1 h2.1, ?_⟩
  unfold submoduleDef_78
  rw [← hML.val_fld_2324.core_arithmetic_prop_lem_12 hML.both h1.1 h2.1]
  rfl

end Arithmetic2.CoreArithmeticNs3662
