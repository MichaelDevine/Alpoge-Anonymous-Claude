import Proofs.MatrixLinear.ConstantTupleFinrankSubmodule4
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLtPart2
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ℤ}

theorem matrix_linear_le_lem_1402 (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) :
    x.eval (submoduleAbsDef_8 p dep N y) ≤ (submoduleAbsDef_12 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (submoduleAbsDef_8 p dep N y) ⊔ x'.eval (submoduleAbsDef_8 p dep N y) ≤ (submoduleAbsDef_12 p dep N y x ⊓ submoduleAbsDef_12 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (submoduleAbsDef_8 p dep N y) ⊓ x'.eval (submoduleAbsDef_8 p dep N y) ≤ (submoduleAbsDef_12 p dep N y x ⊔ submoduleAbsDef_12 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem matrix_linear_le_lem_742 (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) :
    (submoduleAbsDef_12 p dep N y x).map (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype ≤
      matrix_linear_prop_lem_1924 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N (x.eval (submoduleAbsDef_8 p dep N y)) := by
  have h := submodule_iff_lem_162.1 (matrix_linear_le_lem_1402 (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (submoduleAbsDef_12 p dep N y x).dualAnnihilator =
      poly_deriv_ne_zero_of_inf_place_finrank_lem p dep (MatrixLinearNs370.AlgClosureLoc6 p) N ((submoduleAbsDef_12 p dep N y x).map (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype) := by
    rw [poly_deriv_ne_zero_of_inf_place_finrank_lem, Submodule.comap_map_eq_of_injective (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).injective_subtype]
  rw [e, submodule_eq_lem_38]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]

theorem finrank_le_of_submodule_lem_42 {b : Submodule K (SubmoduleStruct50 p dep K N)} {F : CoreArithmeticNs16 K dep} {z : ArtinGaloisNs1088 p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ IsSubmoduleAbsLtPred2 p dep K 1 θ, F * Q ∈ matrix_linear_prop_lem_1924 p dep K N b) :
    (Module.finrank K (IsSubmoduleAbsLtPred2 p dep K 1 θ) : ℝ) ≤ finrankSubmoduleDef_6 (poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (submoduleDef_36 dep K z (wittSubspaceDef_564 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : wittSubspaceDef_564 (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [wittSubspaceDef_564]
  have := finrank_le_of_submodule_disjoint_lem (a := poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (submoduleDef_36 dep K z (wittSubspaceDef_564 Finset.univ) θ)) (b := b)
    (M := (IsSubmoduleAbsLtPred2 p dep K 1 θ).map (LinearMap.mulLeft K F)) (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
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

theorem matrix_linear_eq_of_prime_lem_92 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} (v : V) (θ : ℝ) :
    (ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t v Finset.univ θ) : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)).eval (submoduleAbsDef_8 p dep N y) =
      poly_deriv_ne_zero_of_inf_place_finrank_lem p dep (MatrixLinearNs370.AlgClosureLoc6 p) N (submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (y v)) (wittSubspaceDef_564 Finset.univ) (θ * N)) :=
  rfl

theorem matrix_linear_mem_lem_730 : FinrankPrimeStruct20 := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ IsSubmoduleAbsLtPred2 p dep (MatrixLinearNs370.AlgClosureLoc6 p) 1 (θ * N),
      F * Q ∈ matrix_linear_prop_lem_1924 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N (x'.eval (submoduleAbsDef_8 p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype) hA
    exact matrix_linear_le_lem_742 x' hm
  have key := finrank_le_of_submodule_lem_42 (N := N) (b := x'.eval (submoduleAbsDef_8 p dep N y)) (θ := θ * N) hF hb
  rw [← matrix_linear_eq_of_prime_lem_92 (N := N) (y := y) v θ] at key
  rw [IsConvexMeasureLePred102]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end Arithmetic2.ConstantTuple
