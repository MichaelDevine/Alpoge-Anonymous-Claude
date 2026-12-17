module
public import Proofs.Valuation.ValuationRingHomAlgHom

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open scoped NNReal ENNReal
open IntermediateField

variable {E F : Type} [Field E] [Field F] [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 F] {g : ℕ} {s : aux_sym_3292}

public theorem AuxNs2730.eq (h : AuxNs2730) (j : E →ₐ[aux_sym_7787] F) {φ ψ : E} {x T : Fin g → E}
    (e : aux_sym_198 aux_sym_7787 φ x = aux_sym_198 aux_sym_7787 ψ T) : aux_sym_198 aux_sym_7787 (j φ) (j ∘ x) = aux_sym_198 aux_sym_7787 (j ψ) (j ∘ T) := by
  have := (h aux_sym_7787 E aux_sym_7787 F (RingHom.id _) j g 2 ![φ, -ψ] ![x, T] (RingHom.ext j.commutes)).1 (by
    simpa [aux_sym_198, add_neg_eq_zero] using e)
  simpa [aux_sym_198, add_neg_eq_zero] using this

private theorem ring_hom_comap_of_valuation_lem_2 (j : E ≃ₐ[aux_sym_7787] F) {v : Valuation E ℝ≥0} {T : Fin g → E} (h : AuxNs564 v T) :
    AuxNs564 (v.comap (j.symm : F →+* E)) (j ∘ T) := by
  let _ := (j : E →+* F).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := aux_sym_7787) (S := E) (A := F) fun c => (j.commutes c).symm
  refine ⟨⟨h.basis.1.map' (f := (j : E →ₐ[aux_sym_7787] F)) j.injective, ?_⟩, fun i => by simpa using h.mem i, fun f hf => ?_⟩
  · have := h.basis.2
    have e : (adjoin aux_sym_7787 (Set.range T)).map (j : E →ₐ[aux_sym_7787] F) = adjoin aux_sym_7787 (Set.range (j ∘ T)) := by
      rw [adjoin_map, Set.range_comp]
      rfl
    exact Module.Finite.of_equiv_equiv (((adjoin aux_sym_7787 (Set.range T)).equivMap (j : E →ₐ[aux_sym_7787] F)).trans
      (equivOfEq e)).toRingEquiv j.toRingEquiv (RingHom.ext fun _ => rfl)
  · obtain ⟨a, ha, hd⟩ := h.span (j.symm f) hf
    refine ⟨j ∘ a, fun i => by simpa using ha i, ?_⟩
    have := congrArg (KaehlerDifferential.map aux_sym_7787 aux_sym_7787 E F) hd
    simp only [map_sum, map_smul, KaehlerDifferential.map_D] at this
    rw [show algebraMap E F (j.symm f) = f from j.apply_symm_apply f] at this
    rw [this]
    exact Finset.sum_congr rfl fun i _ => (algebraMap_smul F (a i) _).symm

private theorem le_of_alg_hom_lem_64 (h : AuxNs2730) (j : E ≃ₐ[aux_sym_7787] F) (φ : E) (x : Fin g → E) :
    valuationEnnrealNnrealDef s φ x ≤ valuationEnnrealNnrealDef s (j φ) (j ∘ x) :=
  iSup₂_le fun _ _ => iSup_le fun ⟨aux_sym_6589, T, ψ, hT, e, ht⟩ => ennreal_nnreal_le_of_valuation_lem ⟨aux_sym_6589.aux_sym_254 (j.symm : F →ₐ[aux_sym_7787] E), j ∘ T, j ψ,
    ring_hom_comap_of_valuation_lem_2 j hT, h.eq (j : E →ₐ[aux_sym_7787] F) e, by simpa using ht⟩

private theorem aux_sym_351 (c : aux_sym_7787) (φ : E) (x : Fin g → E) :
    s.v c * valuationEnnrealNnrealDef s φ x ≤ valuationEnnrealNnrealDef s (algebraMap aux_sym_7787 E c * φ) x := by
  simp only [valuationEnnrealNnrealDef.eq_1 s φ, ENNReal.mul_iSup]
  refine iSup₂_le fun _ _ => iSup_le fun ⟨aux_sym_6589, T, ψ, hT, e, ht⟩ => ?_
  rw [← ENNReal.coe_mul]
  refine ennreal_nnreal_le_of_valuation_lem ⟨aux_sym_6589, T, algebraMap aux_sym_7787 E c * ψ, hT, ?_, by rw [map_mul, aux_sym_6589.const, ht]⟩
  simp only [aux_sym_198, mul_smul] at e ⊢
  rw [e]

public theorem aux_lem_19782 : auxDef_8374 := by
  intro h E F _ _ _ _ s g φ x
  refine ⟨fun c hc => le_antisymm ?_ (aux_sym_351 c φ x), fun j => le_antisymm ?_ (le_of_alg_hom_lem_64 h j φ x)⟩
  · have := mul_le_mul_right (aux_sym_351 (s := s) c⁻¹ (algebraMap aux_sym_7787 E c * φ) x) (s.v c)
    rwa [← mul_assoc, ← ENNReal.coe_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, ENNReal.coe_one, one_mul,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this
  · simpa [Function.comp_def] using le_of_alg_hom_lem_64 (s := s) h j.symm (j φ) (j ∘ x)

end aux_sym_5167.aux_sym_6953.Dual
