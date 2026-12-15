import Proofs.PolynomialRings.PolynomialRingsNs2264PolynomialRingsStruct142
import Proofs.PolynomialRings.WittSubspaceNs66AbelianHeightsEq

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
open MvPolynomial NumberField AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.WittSubspaceNs66.PolynomialRingsNs1376
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.V.WittSubspaceNs66.PolynomialRingsNs992 (abelian_heights_eq_of_mvpoly_poly_lem_54)
open Arithmetic2.RelativeForm (ArtinGaloisNs1958)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_18 {γ ι F : Type} [Field F] (c : γ → F) (y : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval y (subst c P) = abelianHeightsDef_36 c y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, abelianHeightsDef_36]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    simp only [subst, map_mul, aeval_X, hp]
    rcases k with k | k <;> simp [abelianHeightsDef_36]

theorem polynomial_rings_mem_lem_172 : PolynomialRingsStruct142 := by
  intro F _ _ σ _ _ r 𝓛 c₀ x V A h_le_hyp_8720
  classical
  have h_mem_hyp_1354 : ∀ i, Sum.inl i ∈ Finset.univ.map (ncard_supp_eq_zero_of_lin_indep_lem 𝓛) ↔ i ∈ Finset.univ.map 𝓛.e := fun i => by
    simp [ncard_supp_eq_zero_of_lin_indep_lem]
  have h_le_hyp_5486 : ∀ k, Sum.inr k ∉ Finset.univ.map (ncard_supp_eq_zero_of_lin_indep_lem 𝓛) := fun k => by simp [ncard_supp_eq_zero_of_lin_indep_lem]
  have h_step_hyp_32514 : ∀ i, subst c₀ (mvpolyPolyDef_368 𝓛 (.inl i)) = rename Sum.inl (subst c₀ (𝓛.R i)) := fun i =>
    abelian_heights_eq_of_mvpoly_poly_lem_54 _ _ _
  refine ⟨?_, fun v h_step_hyp_43026 core_arithmetic_eq_lem_15176 => ?_⟩
  · rintro (i | k) hi
    · beta_reduce
      rw [h_step_hyp_32514, aeval_rename]
      exact h_le_hyp_8720.etale.1 i (by rwa [← h_mem_hyp_1354])
    · beta_reduce
      exact (polynomial_rings_eq_of_mvpoly_poly_lem_18 c₀ x _).trans (h_le_hyp_8720.zero k)
  have hl : v ∘ Sum.inl = 0 := by
    refine h_le_hyp_8720.etale.2 (v ∘ Sum.inl) (fun l hl => h_step_hyp_43026 _ ((h_mem_hyp_1354 l).2 hl)) (fun i hi => ?_)
    have h := core_arithmetic_eq_lem_15176 (.inl i) (by rwa [h_mem_hyp_1354])
    beta_reduce at h ⊢
    rw [h_step_hyp_32514, Fintype.sum_sum_type] at h
    simp only [pderiv_rename Sum.inl_injective, aeval_rename] at h
    have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst c₀ (𝓛.R i)) : MvPolynomial (σ ⊕ Fin r) F) = 0 :=
      fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
        exact Sum.inl_ne_inr ha
    simpa [h0] using h
  have hr : v ∘ Sum.inr = 0 := by
    let M : Matrix (Fin r) (Fin r) F := Matrix.of fun j k => aeval x (pderiv (.inr k) (subst c₀ (𝓛.ρ j)))
    have hM : M.det ≠ 0 := by
      have h := h_le_hyp_8720.prop_fld_1786
      rw [matrixDetDerivDef, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
      exact h
    refine Matrix.eq_zero_of_mulVec_eq_zero hM (funext fun j => ?_)
    have h := core_arithmetic_eq_lem_15176 (.inr j) (h_le_hyp_5486 j)
    beta_reduce at h
    rw [Fintype.sum_sum_type] at h
    simp only [show ∀ l, v (.inl l) = 0 from fun l => congrFun hl l, zero_mul, Finset.sum_const_zero,
      zero_add] at h
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  funext l
  rcases l with l | l
  · exact congrFun hl l
  · exact congrFun hr l

end Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
