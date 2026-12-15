module
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart3

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem matrix_det_eq_of_zmod_lem_4 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : (-X).det = X.det := by
  rw [Matrix.det_neg]
  simp

private theorem matrix_linear_eq_lem_5096 (τ : ℍ) : ModularGroup.S • (ModularGroup.S • τ) = τ := by
  have hS : ModularGroup.S * ModularGroup.S = -1 := Subtype.ext <| by
    rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.S_mul_S_eq, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one]
  rw [← mul_smul, hS, ModularGroup.SL_neg_smul, one_smul]

theorem MatrixLinearNs2452.core_arithmetic_eq_lem_24324 (hL : IsMatrixPrimeSumExistsPred) {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : MatrixLinearNs2452 F)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) : F (-X) τ = F X τ := by
  symm
  calc F X τ = F X (ModularGroup.S • (ModularGroup.S • τ)) := by rw [matrix_linear_eq_lem_5096]
    _ = ((p : ℂ) ^ 4)⁻¹ * ∑ Y, ∑ Z,
          ZMod.stdAddChar (matrixZmodMatrixDef_16 X Y) * ZMod.stdAddChar (matrixZmodMatrixDef_16 Y Z) * F Z τ := by
        simp only [hF.2, matrixZmodDef_8, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ => ?_
        ring
    _ = F (-X) τ := (hL p).1 (fun Z => F Z τ) X

theorem MatrixLinearNs930.det_zmod_ne_zero_of_matrix_lem (hL : IsMatrixPrimeSumExistsPred) {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ} (hF : MatrixLinearNs2452 F) (hP : MatrixLinearNs930 F P) :
    (∀ m X, P (m, -X) = P (m, X)) ∧ ∀ m X, P (m, X) ≠ 0 → (m : ZMod p) = X.det := by
  obtain ⟨A, c, hc, hPc⟩ := hP
  have hneg : ∀ X, F (-X) = F X := fun X => funext fun τ => hF.core_arithmetic_eq_lem_24324 hL X τ
  have hc' : CoreArithmeticNs320 F A (fun m X => c m (-X)) := by
    intro X
    obtain ⟨h1, h2, h3⟩ := hc (-X)
    refine ⟨by simpa only [hneg] using h1, h2, fun m hm => h3 m ?_⟩
    rwa [matrix_det_eq_of_zmod_lem_4]
  have hcc := hc.coeff_eq_of_mvpoly_poly_lem_10 hc'
  refine ⟨fun m X => ?_, fun m X h_eq_hyp_2828 => ?_⟩
  · have h := congrFun (congrFun hcc (-(m : ℤ))) X
    exact_mod_cast (hPc m (-X)).symm.trans (h.symm.trans (hPc m X))
  · have coeff_ne_zero_of_val_lem : c (-(m : ℤ)) X ≠ 0 := by
      rw [hPc]
      exact_mod_cast h_eq_hyp_2828
    by_contra h
    refine coeff_ne_zero_of_val_lem ((hc X).2.2 _ ?_)
    push_cast
    exact fun h' => h (neg_injective h')

private theorem matrix_linear_eq_zero_of_matrix_det_lem_2 {R : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hR : R ∈ IsSubmoduleMatrixDetExistsPred p) {m : ℕ} {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hm : (m : ZMod p) = X.det) : R (m, X) + R (m, -X) = 0 := by
  let l : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ :=
    Finsupp.lapply (m, X) + Finsupp.lapply (m, -X)
  suffices h : IsSubmoduleMatrixDetExistsPred p ≤ LinearMap.ker l from LinearMap.mem_ker.1 (h hR)
  refine Submodule.span_le.2 ?_
  rintro _ (⟨m', X', hm', rfl⟩ | ⟨m', X', rfl⟩)
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, l, LinearMap.add_apply, Finsupp.lapply_apply,
      Finsupp.single_apply, Prod.mk.injEq]
    have h1 : ¬(m' = m ∧ X' = X) := by
      rintro ⟨rfl, rfl⟩
      exact hm' hm
    have h2 : ¬(m' = m ∧ X' = -X) := by
      rintro ⟨rfl, rfl⟩
      exact hm' (hm.trans (matrix_det_eq_of_zmod_lem_4 X).symm)
    simp [h1, h2]
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, l, LinearMap.add_apply, Finsupp.lapply_apply,
      Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, Prod.mk.injEq, neg_eq_iff_eq_neg, neg_neg]
    ring

theorem matrix_linear_exists_of_matrix_det_lem_8 (hL : IsMatrixPrimeSumExistsPred) {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (heven : ∀ m X, P (m, -X) = P (m, X)) (h_integral_hyp_50 : ∀ m X, P (m, X) ≠ 0 → (m : ZMod p) = X.det)
    (hP : P ∈ IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p) :
    ∃ F, CoreArithmeticNs3774 F ∧ MatrixLinearNs930 F P := by
  obtain ⟨Q, hQ, R, hR, rfl⟩ := Submodule.mem_sup.1 hP
  obtain ⟨F, hF, h_eq_hyp_1298⟩ := matrix_linear_iff_of_matrix_zmod_lem_4.1 hQ
  obtain ⟨hQe, matrix_linear_eq_lem_12664⟩ := h_eq_hyp_1298.det_zmod_ne_zero_of_matrix_lem hL hF.1
  have h_step_hyp_58844 : ∀ m X, R (m, -X) = R (m, X) := fun m X => by
    have h := heven m X
    rw [Finsupp.add_apply, Finsupp.add_apply, hQe] at h
    exact add_left_cancel h
  have h_le_hyp_12520 : ∀ m X, R (m, X) ≠ 0 → (m : ZMod p) = X.det := fun m X h => by
    by_cases hq : Q (m, X) = 0
    · exact h_integral_hyp_50 m X (by rwa [Finsupp.add_apply, hq, zero_add])
    · exact matrix_linear_eq_lem_12664 m X hq
  have h_step_hyp_14068 : R = 0 := by
    refine Finsupp.ext fun ⟨m, X⟩ => ?_
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_contra h
    have h2 := matrix_linear_eq_zero_of_matrix_det_lem_2 hR (h_le_hyp_12520 m X h)
    rw [h_step_hyp_58844] at h2
    exact h (add_self_eq_zero.1 h2)
  subst h_step_hyp_14068
  exact ⟨F, hF, by rwa [add_zero]⟩

end Corollaries
