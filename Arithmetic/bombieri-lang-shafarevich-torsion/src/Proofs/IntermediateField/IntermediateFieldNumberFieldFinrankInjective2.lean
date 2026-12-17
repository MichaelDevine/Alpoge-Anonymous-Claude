module
public import Proofs.General.AuxLemmas259
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationMem
public import Proofs.Scheme.SchemeSheafIntermediateFieldEq

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open NumberField Module AuxNs4886
open scoped TensorProduct

namespace IntermediateFieldNumberFieldNs48

theorem aux_injective_lem_218 {K L E E' : Type} [Field K] [Field L] [Field E] [Field E'] [Algebra K L]
    [Algebra K E] [Algebra L E'] [Algebra K E'] [Algebra E E'] [IsScalarTower K L E'] [IsScalarTower K E E']
    (hli : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (algebraMap E E' ∘ x)) :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E E')
      (IsScalarTower.toAlgHom K L E')) := by
  classical
  set aux_sym_2622 := Module.Basis.ofVectorSpace K E
  have hind : LinearIndependent L (algebraMap E E' ∘ aux_sym_2622) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have := hli s.card (aux_sym_2622 ∘ Subtype.val ∘ s.equivFin.symm)
      ((aux_sym_2622.linearIndependent.comp _ Subtype.val_injective).comp _ s.equivFin.symm.injective)
    exact (linearIndependent_equiv s.equivFin.symm).mp this
  set eq := TensorProduct.equivFinsuppOfBasisLeft (N := L) aux_sym_2622
  have h_step_13455 : ∀ i (n : L), eq.symm (Finsupp.single i n) = aux_sym_2622 i ⊗ₜ n := by
    intro i n
    rw [LinearEquiv.symm_apply_eq]
    simp [eq]
  have key : ∀ f, Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E E')
      (IsScalarTower.toAlgHom K L E') (eq.symm f) = Finsupp.linearCombination L (algebraMap E E' ∘ aux_sym_2622) f := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
    | single i n =>
      rw [h_step_13455, Algebra.TensorProduct.productMap_apply_tmul, Finsupp.linearCombination_single,
        Algebra.smul_def, mul_comm]
      rfl
  intro x y h
  apply eq.injective
  apply hind
  rw [← key, ← key, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, h]

theorem finrank_eq_of_ring_hom_alg_hom_lem_2 {K L E E' : Type} [Field K] [Field L] [CharZero L] [Field E] [Field E']
    [Algebra K E] [Algebra L E'] [Algebra E E'] {a : K →+* L}
    (hc : IsCompositumInternal a (algebraMap K E) (algebraMap L E') (algebraMap E E')) {g : ℕ} (x : Fin g → E)
    (hx : IsTranscendenceBasis K x) : finrank E' Ω[E'⁄L] = g := by
  letI : Algebra K L := a.toAlgebra
  letI : Algebra K E' := ((algebraMap L E').comp a).toAlgebra
  haveI : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun r => (RingHom.congr_fun hc.1 r).symm
  have e₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
  have e₂ : (algebraMap L E').toAlgebra = ‹Algebra L E'› := Algebra.algebra_ext _ _ fun _ => rfl
  have hli := hc.2.1
  rw [e₁, e₂] at hli
  have htop : IntermediateField.adjoin L (Set.range (algebraMap E E')) = ⊤ := by
    have hle : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range (algebraMap E E')) ≤
        (IntermediateField.adjoin L (Set.range (algebraMap E E'))).toSubfield :=
      Subfield.closure_le.mpr (Set.union_subset (by rintro _ ⟨l, rfl⟩; exact IntermediateField.algebraMap_mem _ l)
        (IntermediateField.subset_adjoin L _))
    rw [hc.2.2] at hle
    exact eq_top_iff.mpr fun y _ => hle (Subfield.mem_top y)
  have hT := AuxNs1508.alg_hom_of_intermediate_field_lem x hx (aux_injective_lem_218 hli) htop
  obtain ⟨B, -⟩ := AuxNs1508.aux_eq_lem_11632 _ hT.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.mpr hT.isAlgebraic)
  rw [finrank_eq_card_basis B, Fintype.card_fin]

end IntermediateFieldNumberFieldNs48

public theorem aux_lem_18716 : auxDef_415 := by
  intro aux_sym_6453 hLog C hS
  refine ⟨fun n K _ A S h_step_52683 m hm => ?_, fun n K _ A S h_step_52683 m hm => ?_⟩
  · obtain ⟨L₁, _, _, a, H⟩ := hS n K A S h_step_52683 m hm
    refine ⟨L₁, _, ‹_›, a, fun L' _ _ b A' _ hc 𝒩 h_step_34408 => ?_⟩
    haveI : IsLocalization (⊥ : Submonoid (𝓞 L')) (𝓞 L') := IsLocalization.self bot_le
    have hg := IntermediateFieldNumberFieldNs48.finrank_eq_of_ring_hom_alg_hom_lem_2 hc _ m.isTranscendenceBasis
    rw [aux_sym_6453 L' (𝓞 L') ⊥ A' 𝒩 h_step_34408 _ hg]
    exact H L' A'.auxDef_212 b hc
  · exact hLog _ _ _ m _ (fun x hx => aux_sym_2750 K A x hx.isIntegral) hm (hS n K A S h_step_52683 m hm)

end aux_sym_5167.aux_sym_6953.Dual
