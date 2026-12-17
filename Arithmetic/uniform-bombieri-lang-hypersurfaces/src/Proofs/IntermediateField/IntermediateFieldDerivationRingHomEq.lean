import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs2

set_option autoImplicit false
namespace aux_sym_9017.AuxNs6759
open IntermediateField Set
variable {k F L K : Type} [Field k] [CharZero k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K] (j : K →ₐ[k] L)

theorem aux_eq_lem_16258 [Algebra.IsAlgebraic k F] (fr : adjoin F (range j) = ⊤) (δ : Derivation k K K) : ∃ d : Derivation k L L, ∀ a, d (j a) = j (δ a) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let _ : Algebra K L := (j : K →+* L).toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq fun c => (j.commutes c).symm
  have : Algebra.IsAlgebraic K L := ⟨fun a => by
    have ha : a ∈ adjoin F (range j) := fr.ge mem_top
    induction ha using adjoin_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact isAlgebraic_algebraMap y
    | algebraMap c => exact (Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap.tower_top K
    | add x y _ _ hx hy => exact hx.add hy
    | inv x _ hx => exact hx.inv
    | mul x y _ _ hx hy => exact hx.mul hy⟩
  exact AuxNs5267.aux_sym_2504.J.derivation_eq_lem_22 δ

theorem ne_of_intermediate_field_lem_2 (sub : aux_sym_9017.auxDef_6731) (rat : aux_sym_9017.auxDef_4220) (gt : GT.auxDef_13048 k K) (fr : adjoin F (range j) = ⊤) (K₀ : IntermediateField F L) (t : L) (tr : Transcendental K₀ t) :
    adjoin K₀ {t} ≠ ⊤ := fun aux_sym_5862 => by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : IsScalarTower k K₀ L := .of_algebraMap_eq fun _ => rfl
  refine rat K₀ L t tr aux_sym_5862 (sub k K₀ L K j gt ⟨{t}, by rw [Finset.coe_singleton, aux_sym_5862]⟩ ?_)
  rw [adjoin_eq_top_of_adjoin_eq_top F fr]
  exact ⟨fun a => isAlgebraic_algebraMap (⟨a, mem_top⟩ : (⊤ : IntermediateField K₀ L))⟩

end aux_sym_9017.AuxNs6759
