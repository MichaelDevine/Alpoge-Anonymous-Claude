import Proofs.IntermediateField.IntermediateFieldSubmoduleLinIndep3
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly70
import Proofs.IntermediateField.IntermediateFieldAlgHomSubfieldMem

set_option autoImplicit false
namespace aux_sym_9017.AuxNs4804
open IntermediateField GT Set AuxNs5970
open AuxNs5946 (aux_sym_7787)

theorem aux_lem_1755 : aux_sym_9017.auxDef_14167 := by
  intro _ down r k F L _ _ _ _ _ _ _ _ K _ _ j _ f fr W gt
  let _ : Algebra aux_sym_7787 k := (IsAlgClosed.lift (R := ℚ) (S := aux_sym_7787) (M := k)).toRingHom.toAlgebra
  obtain ⟨s, G, fs, aux_sym_6904, -, aux_sym_987, aux_sym_3888⟩ := aux_sym_7871.aux_decl_209 f finite_empty
  obtain ⟨s', g, aux_sym_10636, fg, -, tg, dg⟩ := aux_sym_7871.aux_decl_209 gt.1 finite_empty
  have h_step_53533 : adjoin F (j '' G) = ⊤ := by rw [← eq_of_alg_hom_lem_294, aux_sym_987, coe_top, image_univ, fr.1]
  choose t aux_sym_8806 ht using fun w : W => aux_sym_1916 (h_step_53533.ge (mem_top (x := w.1)))
  obtain ⟨S, aux_sym_5059, a, b⟩ : ∃ S : Set F, S.Finite ∧ s' ⊆ S ∧ ∀ w ∈ g, t w ⊆ S :=
    ⟨s' ∪ ⋃ w ∈ g, t w, aux_sym_10636.union (fg.biUnion fun w _ => aux_sym_8806 w), subset_union_left, fun w m => (subset_biUnion_of_mem (u := t) m).trans subset_union_right⟩
  obtain ⟨M, k₀, hM, f₀, h₀⟩ := aux_lem_24467 (k := k) aux_sym_7787 (((fs.image (algebraMap k L)).union (aux_sym_5059.image (algebraMap F L))).union (aux_sym_6904.image j))
  have := aux_sym_7755 aux_sym_7787 k₀
  obtain ⟨j', hj⟩ : ∃ j' : adjoin k₀ G →ₐ[k₀] L, ∀ a, j' a = j a := ⟨(j.restrictScalars k₀).comp (adjoin k₀ G).val, fun _ => rfl⟩
  have aux_sym_6872 : j '' G ⊆ range j' := by
    rintro _ ⟨x, m, rfl⟩
    exact ⟨⟨x, subset_adjoin _ _ m⟩, hj _⟩
  have fr' : aux_sym_311 F j' := ⟨top_unique (h_step_53533.ge.trans (adjoin.mono _ _ _ aux_sym_6872)), fr.2.trans (aux_sym_3888 k₀ fun x m => ⟨⟨x, (h₀ x).2 (hM (.inl (.inl ⟨x, m, rfl⟩)))⟩, rfl⟩)⟩
  have aux_sym_10862 : AuxNs360 k₀ (adjoin k₀ S) := of_intermediate_field_alg_hom_lem_11 (IsScalarTower.toAlgHom k F L) h₀ fun x m => hM (.inl (.inr ⟨x, m, rfl⟩))
  have aux_sym_8570 : AuxNs360 k₀ (adjoin k₀ G) := of_intermediate_field_alg_hom_lem_11 j h₀ fun x m => hM (.inr ⟨x, m, rfl⟩)
  obtain ⟨C, hC⟩ := aux_lem_32289 down j' (aux_sym_7871.aux_lem_24612 aux_sym_6904) fr' (adjoin k₀ S) W gt fg tg (dg _ fun x m => ⟨⟨x, subset_adjoin _ _ (a m)⟩, rfl⟩)
    (fun w m => ht w (adjoin (adjoin k₀ S) (range j')).toSubfield
      (fun c n => IntermediateField.algebraMap_mem (adjoin (adjoin k₀ S) (range j')) (⟨c, subset_adjoin _ _ (b w m n)⟩ : adjoin k₀ S)) (aux_sym_6872.trans (subset_adjoin _ _)))
    fun L₀ j₀ h => r k₀ (adjoin k₀ S) L₀ (adjoin k₀ G) j₀ f₀ (aux_sym_7871.aux_lem_24612 aux_sym_5059) aux_sym_10862 (aux_sym_7871.aux_lem_24612 aux_sym_6904) aux_sym_8570 h
  refine ⟨adjoin k (Subtype.val '' (C : Set (adjoin k₀ G))), ?_⟩
  rw [eq_of_alg_hom_lem_294, image_image, hC]
  exact congrArg _ (image_congr fun x _ => hj x)
end aux_sym_9017.AuxNs4804
