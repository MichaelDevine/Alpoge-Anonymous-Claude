module
public import Proofs.NumberField.NumberFieldMvpolyPolyDefs
public import Proofs.NumberField.NumberFieldDerivationMvpolyEq3
public import Proofs.NumberField.NumberFieldMvpolyAlgHom6
public import Proofs.NumberField.NumberFieldDerivationMvpoly3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst intermediateFieldMvpolyAlgHomDef)
open Fintype (card)
open NumberFieldDerivationNs2 AuxNs4013
open aux_sym_5167.V.AuxNs1934.AuxNs47 (AuxNs1589.aux_sym_6339)

namespace NumberFieldMvpolyNs18

theorem of_mvpoly_lem_297 {γ ι κ F : Type} [CommRing F] (c : γ → F) (f : ι → κ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst c (rename (Sum.map id f) P) = rename f (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, subst] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    rcases k with k | k <;> simp [subst, hp]

theorem aux_lem_8584 : finsetDef_142 := by
  intro σ _ _ r 𝓛 x V A h_step_31185
  classical
  have hT : ∀ i, Sum.inl (𝓛.e i) ∈ Finset.univ.map (aux_decl_202 𝓛) := fun i =>
    Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩
  have h_step_16490 : ∀ i, Sum.inl i ∈ Finset.univ.map (aux_decl_202 𝓛) ↔ i ∈ Finset.univ.map 𝓛.e := fun i => by
    simp [aux_decl_202]
  have h_step_19766 : ∀ k, Sum.inr k ∉ Finset.univ.map (aux_decl_202 𝓛) := fun k => by simp [aux_decl_202]
  have h_step_28657 : ∀ i, subst 𝓛.c (aux_sym_2690 𝓛 (.inl i)) = rename Sum.inl (subst 𝓛.c (𝓛.R i)) := fun i =>
    of_mvpoly_lem_297 _ _ _
  have h_step_50225 : ∀ (y : σ ⊕ Fin r → ℚ) (P : MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ),
      aeval y (subst 𝓛.c P) = aux_sym_636 𝓛.c y P := fun y P => by
    exact (aux_sym_9093 (S := ℚ) 𝓛.c y P).symm
  refine ⟨?_, fun v h_step_37996 aux_sym_6589 => ?_⟩
  · rintro (i | k) hi
    · beta_reduce
      rw [h_step_28657, aeval_rename]
      exact h_step_31185.etale.1 i (by rwa [← h_step_16490])
    · beta_reduce
      exact (h_step_50225 x _).trans (h_step_31185.zero k)
  have hl : v ∘ Sum.inl = 0 := by
    refine h_step_31185.etale.2 (v ∘ Sum.inl) (fun l hl => h_step_37996 _ ((h_step_16490 l).2 hl)) (fun i hi => ?_)
    have h := aux_sym_6589 (.inl i) (by rwa [h_step_16490])
    beta_reduce at h ⊢
    rw [h_step_28657, Fintype.sum_sum_type] at h
    simp only [pderiv_rename Sum.inl_injective, aeval_rename] at h
    have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst 𝓛.c (𝓛.R i)) : MvPolynomial (σ ⊕ Fin r) ℚ) = 0 :=
      fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
        exact Sum.inl_ne_inr ha
    simpa [h0] using h
  have hr : v ∘ Sum.inr = 0 := by
    let M : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun j k => aeval x (pderiv (.inr k) (subst 𝓛.c (𝓛.ρ j)))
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

end NumberFieldMvpolyNs18
end aux_sym_5167.V.AuxNs391
