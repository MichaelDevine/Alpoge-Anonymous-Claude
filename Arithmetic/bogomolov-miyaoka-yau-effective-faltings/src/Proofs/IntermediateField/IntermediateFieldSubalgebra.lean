import Proofs.IntermediateField.IntermediateFieldPolyRingHom2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq19
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly14

namespace aux_sym_5167.AuxNs5216

open aux_sym_5167.V aux_sym_5167.V.aux_sym_956 AuxNs5664

theorem aux_lem_24237 : auxDef_11073 := by
  intro h_step_51169 h_step_54047 k K _ _ _ _ Y Δ p m τ f hF
  obtain ⟨hp, ⟨h0, g, hg, hgf⟩, hreg⟩ := hF
  replace h0 : aux_decl_196 k m τ (f 0) ≠ 0 := h0
  replace hgf : ∀ i : Fin p, aux_decl_196 k m τ (f i.succ) = g i • aux_decl_196 k m τ (f 0) := hgf
  set W : PluriFormInternal k K p m := PiTensorProduct.tprod K fun _ => wedgeD_2 k p τ with hW
  have aux_sym_5406 : ∀ y, aux_decl_196 k m τ y = y • W := fun _ => rfl
  have h_step_30850 : W ≠ 0 := fun h => h0 (by rw [aux_sym_5406, h, smul_zero])
  have aux_sym_706 : f 0 ≠ 0 := fun h => h0 (by rw [aux_sym_5406, h, zero_smul])
  have aux_sym_6822 : ∀ i : Fin p, f i.succ = g i * f 0 := by
    intro i
    have h := hgf i
    rw [aux_sym_5406, aux_sym_5406, smul_smul, ← sub_eq_zero, ← sub_smul] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right h_step_30850)
  have hfne : ∀ i, f i ≠ 0 := by
    intro i
    refine Fin.cases aux_sym_706 (fun j => ?_) i
    rw [aux_sym_6822 j]
    exact mul_ne_zero (hg.ne_zero j) aux_sym_706
  have h_step_44652 : ∀ i : Fin p, g i = f i.succ / f 0 := fun i => by
    rw [aux_sym_6822 i, mul_div_cancel_right₀ _ aux_sym_706]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · exfalso
    subst hm
    have aux_sym_8854 : ∀ i, f i ∈ algebraicClosure k K := by
      intro i
      have h := aux_lem_24792 (⊥ : IntermediateField k K) (f i) fun O hO =>
        aux_mem_lem_558 Δ τ (f i) O
          (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
      exact mem_algebraicClosure_iff.mpr (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
    have h1 : g ⟨0, hp⟩ ∈ algebraicClosure k K := by
      rw [h_step_44652]
      exact div_mem (aux_sym_8854 _) (aux_sym_8854 _)
    exact hg.transcendental _ (mem_algebraicClosure_iff.mp h1)
  have hτ : AlgebraicIndependent k τ := by
    refine (h_step_54047 k K p).1 τ fun h => h_step_30850 ?_
    rw [hW]
    exact MultilinearMap.map_coord_zero _ (⟨0, hm⟩ : Fin m) h
  have hf : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i) := fun i =>
    aux_lem_24792 _ (f i) fun O hO =>
      mem_of_intermediate_field_alg_hom_lem_7 h_step_51169 h_step_54047 Δ τ hτ (f i) O
        (fun a => hO _ (IntermediateField.algebraMap_mem _ a)) hO
        (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
  exact aux_lem_29971 h_step_51169 τ f hτ hf hfne

end aux_sym_5167.AuxNs5216
