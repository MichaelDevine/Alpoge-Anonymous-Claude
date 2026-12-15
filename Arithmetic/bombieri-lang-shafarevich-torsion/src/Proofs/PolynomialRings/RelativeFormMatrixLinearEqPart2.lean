import Proofs.PolynomialRings.RelativeFormDefsMvpolyPolyPred234
import Proofs.MatrixLinear.PolynomialRingsNs1732MvpolyPolyMatrix
import Proofs.PolynomialRings.PolynomialRingsNs1732PolynomialRingsEq

namespace Arithmetic2.RelativeForm
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 PolynomialRingsNs1732

theorem matrix_linear_eq_lem_10878 : MvpolyPolyMatrixStruct52 := by
  intro k _ _ d g e N 𝓛 c a v ξ he h_eq_hyp_1312 hg hS core_arithmetic_eq_lem_15176 hξ ha
  have hr : 𝓛.s + inj_exists_of_matrix_lem 𝓛 a ξ ≤ d + N + 1 := by
    have h1 : Fintype.card (PolynomialRingsStruct146 𝓛) = d - 𝓛.s := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_map, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
    have h2 : 𝓛.s ≤ d := by simpa using Finset.card_le_univ (Finset.univ.map 𝓛.e)
    have h3 : Fintype.card (PolynomialRingsStruct324 a ξ) ≤ N := by
      simpa using Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i => aeval a (ξ i) ≠ 0))
    simp only [inj_exists_of_matrix_lem, Variants, Fintype.card_sum, Fintype.card_unit]
    omega
  have hT : ∀ j : Fin 𝓛.s, j ∈ Finset.univ.map (abelianHeightsDef_224 𝓛 a ξ).e := fun j =>
    Finset.mem_map_of_mem (abelianHeightsDef_224 𝓛 a ξ).e (Finset.mem_univ j)
  refine ⟨inj_exists_of_matrix_lem 𝓛 a ξ, abelianHeightsDef_224 𝓛 a ξ, c, core_arithmetic_nonempty_lem 𝓛 a ξ, tangent_2 𝓛 a ξ v, tangent_2 𝓛 a ξ v,
    fun z => .inr ((cardDef_6 𝓛 a ξ).symm (.inr (.inr z))), Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, hr, rfl,
    polynomial_rings_prop_lem_1384 𝓛 a ξ hg h_eq_hyp_1312 hξ, rfl, ?_, rfl, fun z => ⟨by simp [core_arithmetic_nonempty_lem, absDef_338], fun j => by
      simp [tangent_2, matrixMatrixDerivDef]⟩, mvpoly_poly_eq_lem_1276 𝓛 a ξ he hξ⟩
  exact
    { ne_zero := abs_ne_zero_lem_314 ξ ha
      zero := fun i => polynomial_rings_eq_zero_lem_412 ξ c hS (cardDef_6 𝓛 a ξ i)
      prop_fld_1786 := matrix_linear_ne_zero_lem_474 ξ c hS
      etale := ⟨fun i hi => absurd (hT i) hi, fun w hw _ => funext fun l => hw l (hT l)⟩
      dual := fun i j => rfl
      tangent := fun i m => polynomial_rings_eq_zero_of_matrix_lem_4 ξ c core_arithmetic_eq_lem_15176 i (cardDef_6 𝓛 a ξ m)
      submodule_exists_of_sum_prod_lem := fun i j => rfl
      prop_fld_1704 := fun i => ⟨fun m => polynomial_rings_eq_zero_of_matrix_lem_4 ξ c core_arithmetic_eq_lem_15176 i (cardDef_6 𝓛 a ξ m),
        fun j hj => absurd (hT j) hj⟩ }

end Arithmetic2.RelativeForm
