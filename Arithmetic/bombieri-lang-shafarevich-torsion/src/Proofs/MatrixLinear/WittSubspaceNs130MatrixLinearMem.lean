import Proofs.WittSubspace.WittSubspaceNs130WittLe
import Proofs.WittSubspace.WittSubspaceNs130ComplexAnalyticEq
import Proofs.WittSubspace.WittSubspaceNs130WittSubspaceEqPart2

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs130
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.AllDegreesForm
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data2 p α β κ)

private theorem matrix_linear_mem_lem_1204 {r w : D.Field} (hr : r ∈ D.primePrimeDef)
    (hw : w ∈ D.submodule_abs_le_of_matrix_lem D.wittSubspaceDef_246) :
    ∃ Q : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α,
      algebraMap _ D.Field Q = algebraMap _ D.Field D.coeffDef_80 ^ D.artinGaloisDef_1110 * (r * w) ∧
      D.mvpolyPolyDef_1170 Q ∈ (D.log_exp_le_of_norm_lem_12 0 ⊔ D.submoduleDef_74) * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (D.c ^ 2 : ℕ) := by
  have h4 : (D.n * D.N + 1) * D.wittSubspaceDef_246 ≤ D.c := by
    have e1 : (D.n * D.N + 1) * D.wittSubspaceDef_246 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.wittSubspaceDef_246 := by
      calc (D.n * D.N + 1) * D.wittSubspaceDef_246 = 1 * ((D.n * D.N + 1) * D.wittSubspaceDef_246) := (one_mul _).symm
        _ ≤ 4 * (D.n + 1) * ((D.n * D.N + 1) * D.wittSubspaceDef_246) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have e2 : 4 * (D.n + 1) * (D.n * D.N + 1) * D.wittSubspaceDef_246 ≤
        (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.wittSubspaceDef_246 + D.n * D.N + D.N + 1) :=
      calc _ ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.wittSubspaceDef_246 + D.n * D.N + D.N + 1 := by omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    exact e1.trans (e2.trans D.polynomial_rings_le_lem_1676)
  have h_le_hyp_916 : D.k ≤ D.k' := by
    have h1 : D.k ≤ D.wittSubspaceDef_246 := by
      have hw : D.k ≤ D.core_arithmetic_eq_lem_70 := by
        unfold core_arithmetic_eq_lem_70
        calc D.k ≤ D.k + 1 := Nat.le_succ _
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
      unfold wittSubspaceDef_246
      calc D.k ≤ D.core_arithmetic_eq_lem_70 := hw
        _ ≤ 2 * D.core_arithmetic_eq_lem_70 := by omega
        _ ≤ 2 * D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ (2 * D.len) := Nat.le_mul_of_pos_right _ h2
    have h2 : D.wittSubspaceDef_246 ≤ (D.n * D.N + 1) * D.wittSubspaceDef_246 := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : D.c ≤ D.c ^ 3 := Nat.le_self_pow (by norm_num) _
    exact h1.trans (h2.trans (h4.trans (h3.trans D.prop_fld_1734)))
  obtain ⟨Z, -, h_step_hyp_32580, IsConvexMeasureExistsPred82⟩ := D.mvpoly_poly_sum_exists_lem_16 hr h_le_hyp_916
  obtain ⟨O, hO, h_step_hyp_29090⟩ := D.mvpoly_poly_exists_of_coeff_lem hw
  refine ⟨Z * O, ?_, ?_⟩
  · rw [map_mul, h_step_hyp_32580, h_step_hyp_29090, artinGaloisDef_1110]; ring
  rw [map_mul]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_right IsConvexMeasureExistsPred82) ?_
  have h_eq_hyp_4800 : D.mvpolyPolyDef_1170 O ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 ((D.n * D.N + 1) * D.wittSubspaceDef_246 : ℕ) :=
    ((D.prime_prop_lem_34 (fun a : α => ((Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)))
      (Sum.inl_injective.comp Sum.inl_injective)).1 1 _ O hO)
  refine Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204.witt_subspace_mem_lem_182 h_eq_hyp_4800 ?_
  have h5 : D.c ≤ D.c ^ 2 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast h4.trans h5

theorem matrix_linear_le_of_submodule_lem_20 (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) (h𝒞 : D.IsSubmoduleSubmoduleExistsPred 𝒞) : D.MatrixLinearNs1690 𝒞 0 := by
  intro y hy Q hQ
  rw [pow_zero, pow_one, h𝒞.1, bot_sup_eq] at hy
  have hle : D.submodule_abs_le_of_matrix_lem (D.mvpolyPolyMvpolyDef_354 0) ≤ D.submodule_abs_le_of_matrix_lem D.wittSubspaceDef_246 :=
    D.matrix_linear_le_lem_10 (by
      exact_mod_cast Nat.le_of_add_right_le (D.polynomial_rings_le_lem_1636 (Nat.zero_le _)))
  obtain ⟨Q', hQ', hmem⟩ : ∃ Q' : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α,
      algebraMap _ D.Field Q' = algebraMap _ D.Field D.coeffDef_80 ^ D.artinGaloisDef_1110 * y ∧
      D.mvpolyPolyDef_1170 Q' ∈ (D.log_exp_le_of_norm_lem_12 0 ⊔ D.submoduleDef_74) * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (D.c ^ 2 : ℕ) := by
    refine Submodule.mul_induction_on hy (fun r hr w hw => D.matrix_linear_mem_lem_1204 hr (hle hw)) ?_
    rintro x z ⟨h_mvpoly_poly_eq_hyp_28, hx, hQx⟩ ⟨matrix_linear_eq_zero_lem_310, hz, hQz⟩
    exact ⟨h_mvpoly_poly_eq_hyp_28 + matrix_linear_eq_zero_lem_310, by rw [map_add, hx, hz, mul_add], by rw [map_add]; exact add_mem hQx hQz⟩
  have : Q = Q' := IsFractionRing.injective (MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) D.Field (hQ.trans hQ'.symm)
  subst this
  simpa using hmem

end Data2
end Arithmetic2.FixedDegree.WittSubspaceNs130
