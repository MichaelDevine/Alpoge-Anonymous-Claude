module
public import Proofs.MvPolynomial.MvpolyMatrixDet144

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxStruct16
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

private theorem mvpoly_sum_eq_lem_22 {α ι F : Type} [Fintype α] [Fintype ι] [Field F] {f : α → ι}
    (hf : Function.Injective f) (v w : ι → F) (p : MvPolynomial α ℤ) :
    ∑ l, v l * aeval w (pderiv l (rename f p)) = ∑ a, v (f a) * aeval (w ∘ f) (pderiv a p) := by
  classical
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun a => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (vars_rename f p h)
    exact hl ⟨a, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]

private theorem aeval_of_mvpoly_lem_96 {γ σ F : Type} [Field F] (c : γ → F) (t : σ → F)
    (p : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j => C (c j)) X) p : MvPolynomial σ F) = aeval (Sum.elim c t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp, aeval_X]
    rcases n with j | i <;> simp

private theorem mvpoly_lem_25 {γ σ F : Type} [Field F] (c : γ → F) (s : σ)
    (p : MvPolynomial (γ ⊕ σ) ℤ) :
    pderiv s (aeval (Sum.elim (fun j => C (c j)) X) p : MvPolynomial σ F) =
      aeval (Sum.elim (fun j => C (c j)) X) (pderiv (Sum.inr s) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rcases n with j | i
    · simp [hp]
    · by_cases h : i = s <;> simp [hp, h]

theorem aux_lem_22789 : mvpolyMatrixDetDef_29 := by
  intro σ ν F _ _ _ _ _ ρ S x c hρ aux_sym_6395 h_step_31185
  classical
  have memU : ∀ j, (Sum.inl j : S.γ ⊕ (σ ⊕ ν)) ∈ finsetDef_289 ν S ↔ j ∈ S.U := by simp [finsetDef_289]
  have aux_sym_5924 : ∀ i, (Sum.inr (Sum.inl i) : S.γ ⊕ (σ ⊕ ν)) ∈ finsetDef_289 ν S ↔ i ∈ S.T := by simp [finsetDef_289]
  have h_step_54548 : ∀ k, (Sum.inr (Sum.inr k) : S.γ ⊕ (σ ⊕ ν)) ∉ finsetDef_289 ν S := by simp [finsetDef_289]
  have hinj : Function.Injective (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) : S.γ ⊕ σ → S.γ ⊕ (σ ⊕ ν)) := by
    rintro (a | a) (b | b) h <;> simp_all
  have hcomp : (Sum.elim c x ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) : S.γ ⊕ σ → F) =
      Sum.elim c (x ∘ Sum.inl) := by
    ext (a | a) <;> rfl
  refine ⟨fun l hl => ?_, fun v aux_sym_6589 hsum => ?_⟩
  · rcases l with j | i | k
    · simp only [mvpolyDef_331, Sum.elim_inl, aeval_rename, Sum.elim_comp_inl]
      exact h_step_31185.1.1 j fun h => hl ((memU j).2 h)
    · simp only [mvpolyDef_331, Sum.elim_inr, Sum.elim_inl, aeval_rename, hcomp, ← aeval_of_mvpoly_lem_96]
      exact h_step_31185.2.1 i fun h => hl ((aux_sym_5924 i).2 h)
    · simp only [mvpolyDef_331, Sum.elim_inr, aeval_rename, Sum.elim_comp_inr]
      exact hρ k
  have hc : (fun j => v (.inl j)) = 0 := by
    refine h_step_31185.1.2 _ (fun j hj => aux_sym_6589 _ ((memU j).2 hj)) fun j hj => ?_
    have := hsum (.inl j) fun h => hj ((memU j).1 h)
    simp only [mvpolyDef_331, Sum.elim_inl] at this
    rwa [mvpoly_sum_eq_lem_22 Sum.inl_injective, Sum.elim_comp_inl] at this
  have hc' : ∀ j, v (.inl j) = 0 := fun j => congrFun hc j
  have hs : (fun i => v (.inr (.inl i))) = 0 := by
    refine h_step_31185.2.2 _ (fun i hi => aux_sym_6589 _ ((aux_sym_5924 i).2 hi)) fun i hi => ?_
    have := hsum (.inr (.inl i)) fun h => hi ((aux_sym_5924 i).1 h)
    simp only [mvpolyDef_331, Sum.elim_inr, Sum.elim_inl] at this
    rw [mvpoly_sum_eq_lem_22 hinj, hcomp, Fintype.sum_sum_type] at this
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hc', zero_mul, Finset.sum_const_zero,
      zero_add] at this
    simpa only [mvpoly_lem_25, aeval_of_mvpoly_lem_96] using this
  have hs' : ∀ i, v (.inr (.inl i)) = 0 := fun i => congrFun hs i
  have hν : (fun k => v (.inr (.inr k))) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero aux_sym_6395 (funext fun k => ?_)
    have := hsum (.inr (.inr k)) (h_step_54548 k)
    simp only [mvpolyDef_331, Sum.elim_inr] at this
    rw [mvpoly_sum_eq_lem_22 Sum.inr_injective, Sum.elim_comp_inr, Fintype.sum_sum_type] at this
    simp only [hs', zero_mul, Finset.sum_const_zero, zero_add] at this
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  funext l
  rcases l with j | i | k
  · exact hc' j
  · exact hs' i
  · exact congrFun hν k

end aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxStruct16
