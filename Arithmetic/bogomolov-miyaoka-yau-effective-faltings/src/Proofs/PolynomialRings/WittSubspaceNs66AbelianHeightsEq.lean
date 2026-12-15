module
public import Proofs.PolynomialRings.WittSubspaceNs66MatrixLinearNs598
public import Proofs.PolynomialRings.WittSubspaceNs66PolynomialRingsEqPart2
public import Proofs.PolynomialRings.WittSubspaceNs66MvpolyPoly368
public import Proofs.AbelianHeights.PolynomialRingsNs14MvpolyPolyMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial NumberField AbcStatement Arithmetic2.V.EffectiveForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst IsMvpolyPolyExistsPred24)
open Fintype (card)
open PolynomialRingsNs1728 PolynomialRingsNs1376
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (AbelianHeightsNs124.log_height_le_lem_88)

namespace PolynomialRingsNs992

theorem abelian_heights_eq_of_mvpoly_poly_lem_54 {γ ι κ F : Type} [CommRing F] (c : γ → F) (f : ι → κ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst c (rename (Sum.map id f) P) = rename f (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, subst] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    rcases k with k | k <;> simp [subst, hp]

theorem polynomial_rings_mem_lem_172 : PolynomialRingsStruct142 := by
  intro σ _ _ r 𝓛 x V A h_le_hyp_8720
  classical
  have hT : ∀ i, Sum.inl (𝓛.e i) ∈ Finset.univ.map (ncard_supp_eq_zero_of_lin_indep_lem 𝓛) := fun i =>
    Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩
  have h_mem_hyp_1354 : ∀ i, Sum.inl i ∈ Finset.univ.map (ncard_supp_eq_zero_of_lin_indep_lem 𝓛) ↔ i ∈ Finset.univ.map 𝓛.e := fun i => by
    simp [ncard_supp_eq_zero_of_lin_indep_lem]
  have h_le_hyp_5486 : ∀ k, Sum.inr k ∉ Finset.univ.map (ncard_supp_eq_zero_of_lin_indep_lem 𝓛) := fun k => by simp [ncard_supp_eq_zero_of_lin_indep_lem]
  have h_step_hyp_32514 : ∀ i, subst 𝓛.c (mvpolyPolyDef_368 𝓛 (.inl i)) = rename Sum.inl (subst 𝓛.c (𝓛.R i)) := fun i =>
    abelian_heights_eq_of_mvpoly_poly_lem_54 _ _ _
  have h_step_hyp_56728 : ∀ (y : σ ⊕ Fin r → ℚ) (P : MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ),
      aeval y (subst 𝓛.c P) = abelianHeightsDef_36 𝓛.c y P := fun y P => by
    exact (polynomial_rings_eq_of_mvpoly_poly_lem_1112 (S := ℚ) 𝓛.c y P).symm
  refine ⟨?_, fun v h_step_hyp_43026 core_arithmetic_eq_lem_15176 => ?_⟩
  · rintro (i | k) hi
    · beta_reduce
      rw [h_step_hyp_32514, aeval_rename]
      exact h_le_hyp_8720.etale.1 i (by rwa [← h_mem_hyp_1354])
    · beta_reduce
      exact (h_step_hyp_56728 x _).trans (h_le_hyp_8720.zero k)
  have hl : v ∘ Sum.inl = 0 := by
    refine h_le_hyp_8720.etale.2 (v ∘ Sum.inl) (fun l hl => h_step_hyp_43026 _ ((h_mem_hyp_1354 l).2 hl)) (fun i hi => ?_)
    have h := core_arithmetic_eq_lem_15176 (.inl i) (by rwa [h_mem_hyp_1354])
    beta_reduce at h ⊢
    rw [h_step_hyp_32514, Fintype.sum_sum_type] at h
    simp only [pderiv_rename Sum.inl_injective, aeval_rename] at h
    have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst 𝓛.c (𝓛.R i)) : MvPolynomial (σ ⊕ Fin r) ℚ) = 0 :=
      fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
        exact Sum.inl_ne_inr ha
    simpa [h0] using h
  have hr : v ∘ Sum.inr = 0 := by
    let M : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun j k => aeval x (pderiv (.inr k) (subst 𝓛.c (𝓛.ρ j)))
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

end PolynomialRingsNs992
end Arithmetic2.V.WittSubspaceNs66
