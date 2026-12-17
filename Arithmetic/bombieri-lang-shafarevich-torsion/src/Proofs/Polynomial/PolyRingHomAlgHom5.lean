import Mathlib
set_option autoImplicit false

namespace aux_sym_3620.aux_sym_4146

theorem subfield_complex_of_finset_lem (s : Finset ℂ) : Countable (Subfield.closure (s : Set ℂ)) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  exact (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)

theorem complex_of_subfield_lem_5 (E : Subfield ℂ) [Countable E] :
    Countable (algebraicClosure E ℂ).toSubfield := by
  have h : Cardinal.mk (algebraicClosure E ℂ) ≤ Cardinal.aleph0 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max E (algebraicClosure E ℂ)).trans
      (max_le Cardinal.mk_le_aleph0 le_rfl)
  exact Cardinal.mk_le_aleph0_iff.mp h

theorem complex_of_subfield_lem (E : Subfield ℂ) :
    IsAlgClosed (algebraicClosure E ℂ).toSubfield :=
  (algebraicClosure.isAlgClosure E ℂ).isAlgClosed

theorem aux_lem_18188 {E E' : Subfield ℂ} (h : E ≤ E') {a : ℂ} (ha : IsAlgebraic E a) :
    IsAlgebraic E' a := by
  obtain ⟨p, hp, hpa⟩ := ha
  refine ⟨p.map (Subfield.inclusion h), (Polynomial.map_ne_zero_iff (RingHom.injective _)).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hpa

theorem complex_mem_of_subfield_lem {E K : Subfield ℂ} {w : ℕ}
    (t : Fin w → ℂ) (h_step_4225 : ∀ k ∈ K, IsAlgebraic E k) (h_step_1203 : ∀ i, t i ∈ E)
    (ht : AlgebraicIndependent K t) (a : ℂ)
    (h : ¬ AlgebraicIndependent K (Fin.cons a t : Fin (w + 1) → ℂ)) :
    a ∈ algebraicClosure E ℂ := by
  have hcomp : (fun o : Option (Fin w) => o.elim a t) ∘ finSuccEquiv w = Fin.cons a t := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  rw [← hcomp, algebraicIndependent_equiv, AlgebraicIndependent.option_iff_transcendental ht] at h
  have halg : IsAlgebraic (Algebra.adjoin K (Set.range t)) a := not_not.mp h
  set M := algebraicClosure E ℂ
  have h_step_32240 : ∀ x ∈ Algebra.adjoin K (Set.range t), x ∈ M := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨t i, h_step_1203 i⟩ : E))
    | algebraMap k => exact mem_algebraicClosure_iff.mpr (h_step_4225 k.1 k.2)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  let f : Algebra.adjoin K (Set.range t) →+* M :=
    { toFun := fun x => ⟨x.1, h_step_32240 x.1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : M => (z : ℂ)) hxy)
  obtain ⟨p, hp, hpa⟩ := halg
  have hM : IsAlgebraic M a := by
    refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).mpr hp, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hpa
  exact mem_algebraicClosure_iff.mpr (hM.restrictScalars E)

end aux_sym_3620.aux_sym_4146
