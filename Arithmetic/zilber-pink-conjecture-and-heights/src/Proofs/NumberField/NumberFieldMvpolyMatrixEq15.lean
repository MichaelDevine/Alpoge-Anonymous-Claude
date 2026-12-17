import Proofs.NumberField.NumberFieldMvpolyAlgHom3
import Proofs.NumberField.NumberFieldMvpolyMatrixEq4

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.V.AuxNs391.AuxNs4013
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.V.AuxNs391.NumberFieldMvpolyNs18 (of_mvpoly_lem_297)
open aux_sym_5167.AuxNs108 (aux_sym_6738)

private theorem aeval_eq_of_mvpoly_lem_7 {γ ι F : Type} [Field F] (c : γ → F) (y : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval y (subst c P) = aux_sym_636 c y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, aux_sym_636]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    simp only [subst, map_mul, aeval_X, hp]
    rcases k with k | k <;> simp [aux_sym_636]

theorem aux_lem_8584 : finsetDef_142 := by
  intro F _ _ σ _ _ r 𝓛 c₀ x V A h_step_31185
  classical
  have h_step_16490 : ∀ i, Sum.inl i ∈ Finset.univ.map (aux_decl_202 𝓛) ↔ i ∈ Finset.univ.map 𝓛.e := fun i => by
    simp [aux_decl_202]
  have h_step_19766 : ∀ k, Sum.inr k ∉ Finset.univ.map (aux_decl_202 𝓛) := fun k => by simp [aux_decl_202]
  have h_step_28657 : ∀ i, subst c₀ (aux_sym_2690 𝓛 (.inl i)) = rename Sum.inl (subst c₀ (𝓛.R i)) := fun i =>
    of_mvpoly_lem_297 _ _ _
  refine ⟨?_, fun v h_step_37996 aux_sym_6589 => ?_⟩
  · rintro (i | k) hi
    · beta_reduce
      rw [h_step_28657, aeval_rename]
      exact h_step_31185.etale.1 i (by rwa [← h_step_16490])
    · beta_reduce
      exact (aeval_eq_of_mvpoly_lem_7 c₀ x _).trans (h_step_31185.zero k)
  have hl : v ∘ Sum.inl = 0 := by
    refine h_step_31185.etale.2 (v ∘ Sum.inl) (fun l hl => h_step_37996 _ ((h_step_16490 l).2 hl)) (fun i hi => ?_)
    have h := aux_sym_6589 (.inl i) (by rwa [h_step_16490])
    beta_reduce at h ⊢
    rw [h_step_28657, Fintype.sum_sum_type] at h
    simp only [pderiv_rename Sum.inl_injective, aeval_rename] at h
    have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst c₀ (𝓛.R i)) : MvPolynomial (σ ⊕ Fin r) F) = 0 :=
      fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
        exact Sum.inl_ne_inr ha
    simpa [h0] using h
  have hr : v ∘ Sum.inr = 0 := by
    let M : Matrix (Fin r) (Fin r) F := Matrix.of fun j k => aeval x (pderiv (.inr k) (subst c₀ (𝓛.ρ j)))
    have hM : M.det ≠ 0 := by
      have h := h_step_31185.aeval_fld_4
      rw [aux_sym_343, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
      exact h
    refine Matrix.eq_zero_of_mulVec_eq_zero hM (funext fun j => ?_)
    have h := aux_sym_6589 (.inr j) (h_step_19766 j)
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

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
