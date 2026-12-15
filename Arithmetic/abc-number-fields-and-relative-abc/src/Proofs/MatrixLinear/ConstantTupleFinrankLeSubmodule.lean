import Proofs.MatrixLinear.ConstantTupleAbs420Part2
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]

theorem finrank_le_of_submodule_lem_42 {b : Submodule K (SubmoduleStruct50 p dep K N)} {F : CoreArithmeticNs16 K dep} {z : ArtinGaloisNs1088 p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ IsSubmoduleAbsLtPred2 p dep K 1 θ, F * Q ∈ matrix_linear_prop_lem_1924 p dep K N b) :
    (Module.finrank K (IsSubmoduleAbsLtPred2 p dep K 1 θ) : ℝ) ≤
        finrankSubmoduleDef_6 (poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (submoduleDef_36 dep K z (wittSubspaceDef_564 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : wittSubspaceDef_564 (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [wittSubspaceDef_564]
  have := finrank_le_of_submodule_disjoint_lem (a := poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (submoduleDef_36 dep K z (wittSubspaceDef_564 Finset.univ) θ)) (b := b)
    (M := (IsSubmoduleAbsLtPred2 p dep K 1 θ).map (LinearMap.mulLeft K F))
        (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [submodule_eq_lem_38, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : mvpoly_poly_eq_lem_4 dep K z Q ∈ IsSubmoduleAbsLtPred6 p dep K 1 θ := witt_subspace_mem_lem_258 hF h2
      have h4 := witt_subspace_mem_lem_660 (fun _ => zero_le_one) z hQ
      have h5 : mvpoly_poly_eq_lem_4 dep K z Q = 0 := by
        by_contra core_arithmetic_eq_lem_23628
        obtain ⟨a, ha⟩ := support_nonempty.2 core_arithmetic_eq_lem_23628
        exact lt_asymm (supp_iff_lem_16.1 h3 a ha) (supp_iff_lem_40.1 h4 a ha)
      have h7 := artin_galois_eq_zero_lem_142 (-z) z Q
      rw [h5, map_zero, neg_add_cancel, matrix_linear_eq_zero_lem_934] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [finrankSubmoduleDef_6, le_sub_iff_add_le]
  exact_mod_cast this
end

end Arithmetic2.ConstantTuple
