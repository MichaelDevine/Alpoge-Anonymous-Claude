module
public import Proofs.General.AuxDefs20
public import Proofs.NumberField.NumberFieldValuationDerivation

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual
open scoped NNReal ENNReal
open NumberField AuxNs4886 IntermediateField
open scoped TensorProduct

private theorem aux_lem_544 {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F]
    [Algebra aux_sym_7787 F] {a : L →+* aux_sym_7787} {ψ : K →+* F} (h : AuxNs3603 a ψ) (φ : K →ₐ[L] K) :
    ∃ ν : F →ₐ[aux_sym_7787] F, ∀ y, ν (ψ y) = ψ (φ y) := by
  let _ := a.toAlgebra
  let _ := (ψ.comp (algebraMap L K)).toAlgebra
  have : IsScalarTower L aux_sym_7787 F := .of_algebraMap_eq fun y => RingHom.congr_fun h.1 y
  have := AuxNs6258.of_number_field_ring_hom_lem_7 a
  let ψ' : K →ₐ[L] F := ⟨ψ, fun _ => rfl⟩
  let μ : ∀ _ : K →ₐ[L] F, aux_sym_7787 ⊗[L] K →ₐ[aux_sym_7787] F := fun k => Algebra.TensorProduct.lift (Algebra.ofId _ _) k
    fun _ _ => .all _ _
  have inj : Function.Injective (μ ψ') := by
    let b := Module.Basis.ofVectorSpace L K
    have li := h.2.1
    rw [show (algebraMap L K).toAlgebra = ‹Algebra L K› from Algebra.algebra_ext _ _ fun _ => rfl,
      show (algebraMap aux_sym_7787 F).toAlgebra = ‹Algebra aux_sym_7787 F› from Algebra.algebra_ext _ _ fun _ => rfl] at li
    refine (μ ψ').toLinearMap.injective_of_linearIndependent (Algebra.TensorProduct.basis aux_sym_7787 b).span_eq ?_
    rw [show (μ ψ').toLinearMap ∘ Algebra.TensorProduct.basis aux_sym_7787 b = ψ ∘ b from funext fun i => by simp [μ, ψ'],
      linearIndependent_iff_finset_linearIndependent]
    exact fun t => (linearIndependent_equiv t.equivFin.symm).1
      (li _ _ (b.linearIndependent.comp _ (Subtype.val_injective.comp t.equivFin.symm.injective)))
  have : IsDomain (aux_sym_7787 ⊗[L] K) := inj.isDomain (μ ψ').toRingHom
  have aux_sym_4696 : IsField (aux_sym_7787 ⊗[L] K) := Algebra.TensorProduct.isField_of_isAlgebraic L aux_sym_7787 K (.inl inferInstance)
  have aux_sym_1139 : Function.Surjective (μ ψ') := fun y => by
    let _ := aux_sym_4696.toField
    refine (Subfield.closure_le (t := (μ ψ').toRingHom.fieldRange)).2 ?_ (h.2.2 ▸ Subfield.mem_top y)
    rintro _ (⟨c, rfl⟩ | ⟨x, rfl⟩)
    exacts [⟨_, (μ ψ').commutes c⟩, ⟨1 ⊗ₜ x, by simp [μ, ψ']⟩]
  refine ⟨(μ (ψ'.comp φ)).comp (AlgEquiv.ofBijective _ ⟨inj, aux_sym_1139⟩).symm, fun y => ?_⟩
  have e : (AlgEquiv.ofBijective _ ⟨inj, aux_sym_1139⟩).symm (ψ y) = 1 ⊗ₜ y :=
    (AlgEquiv.symm_apply_eq _).2 (show ψ y = μ ψ' (1 ⊗ₜ y) by simp [μ, ψ'])
  exact (congrArg (μ (ψ'.comp φ)) e).trans (by simp [μ, ψ'])

public theorem aux_lem_27044 : auxDef_14197 := by
  intro K₀ hA hF L K F _ _ _ _ _ _ a ψ hψ g s w O T φ hs hT hb fix
  obtain ⟨ν, hν⟩ := aux_lem_544 hψ φ
  obtain ⟨v, aux_sym_6589, fr, cut⟩ := K₀.aux_sym_2438 L K F a ψ hψ g s w O T hs hT hb
  have h_step_32867 : ∀ (n : ℕ) x, x ∈ O ↔ aux_sym_6637 v (ν ^ n) (ψ x) ≤ 1 := fun n => by
    induction n with
    | zero => exact cut
    | succ n ih => exact fun x => by rw [← fix, ih, ← hν, pow_succ]; rfl
  have pl := fun n : ℕ => hA L K F a ψ hψ g s w O T (aux_sym_6637 v (ν ^ n)) hs hT hb
    (fun c => (congrArg v ((ν ^ n).commutes c)).trans (aux_sym_6589.const c)) (h_step_32867 n)
  have := fr.basis.2
  obtain ⟨i, j, lt, e⟩ := (hF (adjoin aux_sym_7787 (Set.range (ψ ∘ T))) F 
    (v.comap (algebraMap (adjoin aux_sym_7787 (Set.range (ψ ∘ T))) F))).exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => aux_sym_6637 v (ν ^ n)) fun n => by
      refine Valuation.ext (R := adjoin aux_sym_7787 (Set.range (ψ ∘ T))) fun ⟨x, hx⟩ => ?_
      obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff _ _ _).1 hx
      change aux_sym_6637 v (ν ^ n) (_ / _) = v (_ / _)
      rw [map_div₀, map_div₀, K₀.aux_sym_3934 F s _ g _ (pl n).1 (pl n).2 P, K₀.aux_sym_3934 F s _ g _ (pl n).1 (pl n).2 Q,
        K₀.aux_sym_3934 F s _ g _ aux_sym_6589 fr P, K₀.aux_sym_3934 F s _ g _ aux_sym_6589 fr Q]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
  exact ⟨ν, _, m + 1, hν, m.succ_pos, .trans (by rw [add_assoc, pow_add ν i]; rfl) e.symm, (pl i).1, (pl i).2, h_step_32867 i⟩

end aux_sym_5167.aux_sym_6953.AuxNs4104
