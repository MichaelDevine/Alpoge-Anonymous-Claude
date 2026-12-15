import Proofs.PolynomialRings.PolynomialRingsNs1732PolynomialRingsStruct146

noncomputable section
namespace Arithmetic2.RelativeForm.PolynomialRingsNs1732
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.RelativeForm.PolynomialRingsNs592
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : PolynomialRingsNs116 (Fin d) 0} {a : Fin d → k} (ξ : Fin N → MvPolynomial (Fin d) ℤ)

omit [Field k] in
theorem mvpoly_poly_deriv_eq_lem_272 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x w : ι → k) (n : ι) :
    ∑ l, aeval x (pderiv l (X n : MvPolynomial ι ℤ)) * w l = w n := by
  simp [pderiv_X, Pi.single_apply]

omit [Field k] in
theorem mvpoly_poly_eq_lem_2532 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k) (x w : ι → k) (n : ι) :
    mvpolyPolyDerivDef_6 c x w (X (.inr n) : MvPolynomial (γ ⊕ ι) ℤ) = w n := by
  classical
  simp [mvpolyPolyDerivDef_6, pderiv_X, Pi.single_apply]

theorem deriv_sum_eq_of_mvpoly_poly_lem_122 (c : 𝓛.γ → k) (w : ConvexMeasureNs240 𝓛 a ξ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    mvpolyPolyDerivDef_6 c (core_arithmetic_nonempty_lem 𝓛 a ξ) w (lift 𝓛 a ξ P) =
      ∑ m, abelianHeightsDef_36 c a (pderiv (.inr m) P) * ∑ l, aeval (core_arithmetic_nonempty_lem 𝓛 a ξ) (pderiv l (artinGaloisDef_50 𝓛 a ξ m)) * w l := by
  classical
  have core_arithmetic_eq_lem_15176 : (fun n => abelianHeightsDef_36 c (core_arithmetic_nonempty_lem 𝓛 a ξ)
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (artinGaloisDef_50 𝓛 a ξ l)) n : MvPolynomial _ ℤ)) =
      Sum.elim c a := by
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_400]
    exact mvpoly_poly_eq_lem_1674 𝓛 a ξ c
  rw [lift, deriv_sum_eq_of_mvpoly_poly_lem_48, core_arithmetic_eq_lem_15176, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mvpoly_poly_deriv_eq_zero_lem_22, mul_zero, Finset.sum_const_zero, zero_add,
    mvpoly_poly_deriv_eq_lem_244, polynomial_rings_eq_of_mvpoly_poly_lem_400]

theorem deriv_sum_eq_of_matrix_lem_4 {v : Matrix (Fin 𝓛.s) (Fin d) k} (core_arithmetic_eq_lem_15176 : ∀ i j, v i (𝓛.e j) = if i = j then 1 else 0)
    (i : Fin 𝓛.s) (m : Fin d) :
    ∑ l, aeval (core_arithmetic_nonempty_lem 𝓛 a ξ) (pderiv l (artinGaloisDef_50 𝓛 a ξ m)) * tangent_2 𝓛 a ξ v i l = v i m := by
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [polynomial_rings_eq_lem_614, mvpoly_poly_deriv_eq_lem_272, core_arithmetic_eq_lem_15176]
    rfl
  · rw [mvpoly_poly_eq_lem_1262 𝓛 a ξ ⟨m, h⟩]
    simp only [map_sub, pderiv_C, sub_zero, mvpolyPolyDef_260, mvpoly_poly_deriv_eq_lem_272, tangent_2, Sum.elim_inr,
      Equiv.apply_symm_apply, matrixMatrixDerivDef]

theorem deriv_eq_of_mvpoly_poly_lem_72 (c : 𝓛.γ → k) (Q : MvPolynomial (Fin d) ℤ) (m : Fin d) :
    abelianHeightsDef_36 c a (pderiv (.inr m) (rename .inr Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ)) = aeval a (pderiv m Q) := by
  rw [pderiv_rename Sum.inr_injective, polynomial_rings_eq_of_mvpoly_poly_lem_400, aeval_rename]
  rfl

theorem polynomial_rings_eq_zero_of_matrix_lem_4 (c : 𝓛.γ → k) {v : Matrix (Fin 𝓛.s) (Fin d) k} (core_arithmetic_eq_lem_15176 : IsDerivSumMatrixEqZeroPred 𝓛 c a v)
    (i : Fin 𝓛.s) (δ : Variants 𝓛 a ξ) : mvpolyPolyDerivDef_6 c (core_arithmetic_nonempty_lem 𝓛 a ξ) (tangent_2 𝓛 a ξ v i) (mvpolyPolyDef_368 𝓛 a ξ δ) = 0 := by
  classical
  rcases δ with u | _ | z
  · rw [mvpolyPolyDef_368, deriv_sum_eq_of_mvpoly_poly_lem_122]
    simp only [deriv_sum_eq_of_matrix_lem_4 ξ core_arithmetic_eq_lem_15176.1]
    exact core_arithmetic_eq_lem_15176.2 i u.1 u.2
  · rw [mvpolyPolyDef_368, polynomial_rings_eq_of_mvpoly_poly_lem_334, mvpoly_poly_eq_zero_lem_278, mvpolyPolyDef_260, rename_X, mvpoly_poly_eq_lem_2532]
    simp [tangent_2, matrixMatrixDerivDef]
  · rw [mvpolyPolyDef_368, polynomial_rings_eq_of_mvpoly_poly_lem_334, deriv_sum_eq_of_mvpoly_poly_lem_122, mvpolyPolyDef_260, rename_X, mvpoly_poly_eq_lem_2532]
    simp only [deriv_sum_eq_of_matrix_lem_4 ξ core_arithmetic_eq_lem_15176.1, deriv_eq_of_mvpoly_poly_lem_72]
    simp [tangent_2, matrixMatrixDerivDef]

end Arithmetic2.RelativeForm.PolynomialRingsNs1732
