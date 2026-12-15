import Proofs.PolynomialRings.PolynomialRingsNs1732MvpolyPolyDeriv

noncomputable section
namespace Arithmetic2.RelativeForm.PolynomialRingsNs1732
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.RelativeForm.PolynomialRingsNs592
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : PolynomialRingsNs116 (Fin d) 0} {a : Fin d → k} (ξ : Fin N → MvPolynomial (Fin d) ℤ)

def mvpolyPolyMatrixDef_28 (c : 𝓛.γ → k) : Matrix (Variants 𝓛 a ξ) (Variants 𝓛 a ξ) k :=
  fun δ δ' => abelianHeightsDef_36 c (core_arithmetic_nonempty_lem 𝓛 a ξ) (pderiv (.inr (.inr ((cardDef_6 𝓛 a ξ).symm δ'))) (mvpolyPolyDef_368 𝓛 a ξ δ))

omit [Field k] in
theorem deriv_sum_eq_of_mvpoly_poly_lem_50 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x : ι → k) (Q : MvPolynomial ι ℤ)
    (n : ι) : ∑ l, aeval x (pderiv l Q) * (if l = n then 1 else 0) = aeval x (pderiv n Q) := by
  simp

omit [Field k] in
theorem deriv_eq_of_mvpoly_poly_lem_184 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k) (x : ι → k) (n : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : mvpolyPolyDerivDef_6 c x (fun l => if l = n then 1 else 0) P = abelianHeightsDef_36 c x (pderiv (.inr n) P) := by
  simp [mvpolyPolyDerivDef_6]

theorem deriv_eq_lem_576 (m : Fin d) (u : PolynomialRingsStruct146 𝓛) :
    aeval (core_arithmetic_nonempty_lem 𝓛 a ξ) (pderiv (.inr ((cardDef_6 𝓛 a ξ).symm (.inl u))) (artinGaloisDef_50 𝓛 a ξ m)) = if m = u.1 then 1 else 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    have coeff_ne_zero_of_val_lem : 𝓛.e j ≠ u.1 := fun he => u.2 (he ▸ poly_mem_lem_46 𝓛 j)
    rw [polynomial_rings_eq_lem_614, pderiv_X, if_neg coeff_ne_zero_of_val_lem]
    simp [Pi.single_apply]
  · rw [mvpoly_poly_eq_lem_1262 𝓛 a ξ ⟨m, h⟩, mvpolyPolyDef_260]
    simp only [map_sub, pderiv_C, sub_zero, pderiv_X, Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq,
      Sum.inl.injEq, Subtype.ext_iff]
    split_ifs <;> simp_all

theorem deriv_eq_zero_lem_2 (m : Fin d) (ε : Unit ⊕ PolynomialRingsStruct324 a ξ) :
    aeval (core_arithmetic_nonempty_lem 𝓛 a ξ) (pderiv (.inr ((cardDef_6 𝓛 a ξ).symm (.inr ε))) (artinGaloisDef_50 𝓛 a ξ m)) = 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [polynomial_rings_eq_lem_614, pderiv_X]
    simp [Pi.single_apply]
  · rw [mvpoly_poly_eq_lem_1262 𝓛 a ξ ⟨m, h⟩, mvpolyPolyDef_260]
    simp [pderiv_X, Pi.single_apply]

theorem deriv_sum_eq_of_mvpoly_poly_lem_120 (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) (δ : Variants 𝓛 a ξ) :
    abelianHeightsDef_36 c (core_arithmetic_nonempty_lem 𝓛 a ξ) (pderiv (.inr (.inr ((cardDef_6 𝓛 a ξ).symm δ))) (lift 𝓛 a ξ P)) =
      ∑ m, abelianHeightsDef_36 c a (pderiv (.inr m) P) *
        aeval (core_arithmetic_nonempty_lem 𝓛 a ξ) (pderiv (.inr ((cardDef_6 𝓛 a ξ).symm δ)) (artinGaloisDef_50 𝓛 a ξ m)) := by
  classical
  rw [← deriv_eq_of_mvpoly_poly_lem_184, deriv_sum_eq_of_mvpoly_poly_lem_122]
  simp only [deriv_sum_eq_of_mvpoly_poly_lem_50]

theorem matrix_linear_prop_lem_1148 (c : 𝓛.γ → k) (u u' : PolynomialRingsStruct146 𝓛) :
    mvpolyPolyMatrixDef_28 (a := a) ξ c (.inl u) (.inl u') = abelianHeightsDef_36 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
  rw [mvpolyPolyMatrixDef_28, mvpolyPolyDef_368, deriv_sum_eq_of_mvpoly_poly_lem_120]
  simp only [deriv_eq_lem_576, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem matrix_linear_prop_lem_510 (c : 𝓛.γ → k) (u : PolynomialRingsStruct146 𝓛) (ε : Unit ⊕ PolynomialRingsStruct324 a ξ) :
    mvpolyPolyMatrixDef_28 (a := a) ξ c (.inl u) (.inr ε) = 0 := by
  rw [mvpolyPolyMatrixDef_28, mvpolyPolyDef_368, deriv_sum_eq_of_mvpoly_poly_lem_120]
  simp [deriv_eq_zero_lem_2]

theorem matrix_linear_prop_lem_502 (c : 𝓛.γ → k) (ε ε' : Unit ⊕ PolynomialRingsStruct324 a ξ) :
    mvpolyPolyMatrixDef_28 (a := a) ξ c (.inr ε) (.inr ε') = if ε = ε' then 1 else 0 := by
  classical
  rcases ε with _ | z
  · simp only [mvpolyPolyMatrixDef_28, mvpolyPolyDef_368, mvpolyPolyDef_260, rename_X, map_sub, pderiv_X, Pi.single_apply, Sum.inr.injEq,
      Equiv.apply_eq_iff_eq, map_one, Derivation.map_one_eq_zero, sub_zero]
    split_ifs <;> simp_all [eq_comm]
  · rw [mvpolyPolyMatrixDef_28, mvpolyPolyDef_368, map_sub, map_sub, deriv_sum_eq_of_mvpoly_poly_lem_120]
    simp only [deriv_eq_zero_lem_2, mul_zero, Finset.sum_const_zero, sub_zero, mvpolyPolyDef_260, rename_X, pderiv_X,
      Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all [eq_comm]

theorem matrix_det_deriv_ne_zero_lem (c : 𝓛.γ → k) (hS : IsMvpolyPolyPropPred234 𝓛 c a) :
    (Matrix.of fun u u' : PolynomialRingsStruct146 𝓛 => abelianHeightsDef_36 c a (pderiv (.inr u'.1) (𝓛.R u.1))).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨w, hw, h_eq_hyp_8578⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hw
  have key := hS.2 (fun l => if h : l ∈ Finset.univ.map 𝓛.e then 0 else w ⟨l, h⟩) (fun l hl => by simp [hl])
    (fun i hi => ?_)
  · funext u
    simpa [u.2] using congrFun key u.1
  · have h1 := congrFun h_eq_hyp_8578 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ Finset.univ.map 𝓛.e)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [deriv_eq_of_mvpoly_poly_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_232, dif_neg u.2, mul_comm]

theorem det_ne_zero_lem_4 (c : 𝓛.γ → k) (hS : IsMvpolyPolyPropPred234 𝓛 c a) : (mvpolyPolyMatrixDef_28 (a := a) ξ c).det ≠ 0 := by
  classical
  have h12 : (mvpolyPolyMatrixDef_28 (a := a) ξ c).toBlocks₁₂ = 0 := by
    ext u ε
    exact matrix_linear_prop_lem_510 ξ c u ε
  have h_step_hyp_13280 : (mvpolyPolyMatrixDef_28 (a := a) ξ c).toBlocks₂₂ = 1 := by
    ext ε ε'
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, matrix_linear_prop_lem_502, Matrix.one_apply]
  have h_step_hyp_13094 : (mvpolyPolyMatrixDef_28 (a := a) ξ c).toBlocks₁₁ = Matrix.of fun u u' : PolynomialRingsStruct146 𝓛 => abelianHeightsDef_36 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
    ext u u'
    exact matrix_linear_prop_lem_1148 ξ c u u'
  rw [← Matrix.fromBlocks_toBlocks (mvpolyPolyMatrixDef_28 (a := a) ξ c), h12, Matrix.det_fromBlocks_zero₁₂, h_step_hyp_13280, Matrix.det_one, mul_one,
    h_step_hyp_13094]
  exact matrix_det_deriv_ne_zero_lem c hS

theorem deriv_eq_lem_224 (c : 𝓛.γ → k) (i j : Fin (inj_exists_of_matrix_lem 𝓛 a ξ)) :
    aeval (core_arithmetic_nonempty_lem 𝓛 a ξ) (pderiv (Sum.inr j : ConvexMeasureNs240 𝓛 a ξ) (subst c (mvpolyPolyDef_368 𝓛 a ξ (cardDef_6 𝓛 a ξ i)))) =
      abelianHeightsDef_36 c (core_arithmetic_nonempty_lem 𝓛 a ξ) (pderiv (.inr (.inr j)) (mvpolyPolyDef_368 𝓛 a ξ (cardDef_6 𝓛 a ξ i))) := by
  classical
  rw [deriv_eq_of_mvpoly_poly_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_232]

theorem matrix_linear_ne_zero_lem_474 (c : 𝓛.γ → k) (hS : IsMvpolyPolyPropPred234 𝓛 c a) :
    aeval (core_arithmetic_nonempty_lem 𝓛 a ξ) (Arithmetic2.V.WittSubspaceNs66.matrixDetDerivDef fun j => subst c ((abelianHeightsDef_224 𝓛 a ξ).ρ j)) ≠ 0 := by
  classical
  rw [Arithmetic2.V.WittSubspaceNs66.matrixDetDerivDef, AlgHom.map_det]
  have hE : (aeval (core_arithmetic_nonempty_lem 𝓛 a ξ)).mapMatrix (Matrix.of fun i j => pderiv (.inr j) (subst c ((abelianHeightsDef_224 𝓛 a ξ).ρ i))) =
      (mvpolyPolyMatrixDef_28 (a := a) ξ c).submatrix (cardDef_6 𝓛 a ξ) (cardDef_6 𝓛 a ξ) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, mvpolyPolyMatrixDef_28,
      Equiv.symm_apply_apply]
    exact deriv_eq_lem_224 ξ c i j
  rw [hE, Matrix.det_submatrix_equiv_self]
  exact det_ne_zero_lem_4 ξ c hS

end Arithmetic2.RelativeForm.PolynomialRingsNs1732
