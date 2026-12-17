import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs2
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleEq2
import Proofs.Galois.GaloisIntermediateFieldMvpoly

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs3543
open IntermediateField GT Set

lemma aux_decl_96 (hS : auxDef_6731) {F F' W W' : Type} [Field F] [CharZero F] [Field F'] [Field W] [Field W'] [Algebra F W] [Algebra F' W']
    (s : F →+* F') (β : W →+* W') (h : ∀ c, β (algebraMap F W c) = algebraMap F' W' (s c)) (hW : auxDef_13048 F W)
    (hg : adjoin F' (range β) = ⊤) : auxDef_13048 F' W' := by
  let _ := s.toAlgebra
  let _ : Algebra F W' := ((algebraMap F' W').comp s).toAlgebra
  have : IsScalarTower F F' W' := .of_algebraMap_eq fun _ => rfl
  let j : W →ₐ[F] W' := ⟨β, h⟩
  exact hS F F' W' W j hW (aux_lem_3165 j hg hW.1) (aux_lem_24894 _ hg)

theorem aux_sym_7594 (hT : aux_sym_9017.auxDef_5391) (hC : aux_sym_9017.auxDef_10406) (hS : aux_sym_9017.auxDef_6731) (hD : aux_sym_9017.AuxNs5791) : aux_sym_9017.AuxNs6879 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ hfg hG hF W hW
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨-, hl, he⟩ := hT.1 k F L K j hfg hG hF
  have hf : ∀ C : IntermediateField k K, C.FG := fun C => GT.GaloisIntermediateFieldNs7.of_intermediate_field_lem_37 le_top hfg
  obtain ⟨C, ι, _, α, hα, h1, h2⟩ := aux_sym_216 j hF.1 (fun s => he F L j s hF) hf W
  have h3 : auxDef_13048 F (⨆ i, adjoin F (α i '' W) :) := hC F L ι (fun i => adjoin F (α i '' W)) fun i => by
    obtain ⟨s, hs⟩ := hα i
    obtain ⟨β, h4, h5⟩ := ring_hom_eq_of_intermediate_field_lem (α i) W
    exact aux_decl_96 hS s β (fun c => Subtype.ext ((h4 _).trans (hs c))) hW h5
  rw [h1] at h3
  obtain ⟨j', h4⟩ := alg_hom_eq_of_intermediate_field_lin_indep_lem j hl C
  exact ⟨C, hD k F _ C j' (intermediate_field_lem_33 C (hf C)) h4 h3, h2⟩

end aux_sym_9017.AuxNs3543
