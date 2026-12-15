module
public import Proofs.CoreArithmetic.DualTensorLiouville10

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open scoped NNReal ENNReal
open IntermediateField

variable {E F : Type} [Field E] [Field F] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 F] {g : ℕ} {s : ArtinGaloisDefsNs6}

public theorem SchemesCurvesNs386.eq (h : SchemesCurvesNs386) (j : E →ₐ[ArtinGaloisStruct462] F) {φ ψ : E} {x T : Fin g → E}
    (e : sum_eq_lem_32 ArtinGaloisStruct462 φ x = sum_eq_lem_32 ArtinGaloisStruct462 ψ T) : sum_eq_lem_32 ArtinGaloisStruct462 (j φ) (j ∘ x) = sum_eq_lem_32 ArtinGaloisStruct462 (j ψ) (j ∘ T) := by
  have := (h ArtinGaloisStruct462 E ArtinGaloisStruct462 F (RingHom.id _) j g 2 ![φ, -ψ] ![x, T] (RingHom.ext j.commutes)).1 (by
    simpa [sum_eq_lem_32, add_neg_eq_zero] using e)
  simpa [sum_eq_lem_32, add_neg_eq_zero] using this

private theorem artin_galois_prop_lem_3034 (j : E ≃ₐ[ArtinGaloisStruct462] F) {v : Valuation E ℝ≥0} {T : Fin g → E} (h : IsFrame v T) :
    IsFrame (v.comap (j.symm : F →+* E)) (j ∘ T) := by
  let _ := (j : E →+* F).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := ArtinGaloisStruct462) (S := E) (A := F) fun c => (j.commutes c).symm
  refine ⟨⟨h.basis.1.map' (f := (j : E →ₐ[ArtinGaloisStruct462] F)) j.injective, ?_⟩, fun i => by simpa using h.mem i, fun f hf => ?_⟩
  · have := h.basis.2
    have e : (adjoin ArtinGaloisStruct462 (Set.range T)).map (j : E →ₐ[ArtinGaloisStruct462] F) = adjoin ArtinGaloisStruct462 (Set.range (j ∘ T)) := by
      rw [adjoin_map, Set.range_comp]
      rfl
    exact Module.Finite.of_equiv_equiv (((adjoin ArtinGaloisStruct462 (Set.range T)).equivMap (j : E →ₐ[ArtinGaloisStruct462] F)).trans
      (equivOfEq e)).toRingEquiv j.toRingEquiv (RingHom.ext fun _ => rfl)
  · obtain ⟨a, ha, hd⟩ := h.span (j.symm f) hf
    refine ⟨j ∘ a, fun i => by simpa using ha i, ?_⟩
    have := congrArg (KaehlerDifferential.map ArtinGaloisStruct462 ArtinGaloisStruct462 E F) hd
    simp only [map_sum, map_smul, KaehlerDifferential.map_D] at this
    rw [show algebraMap E F (j.symm f) = f from j.apply_symm_apply f] at this
    rw [this]
    exact Finset.sum_congr rfl fun i _ => (algebraMap_smul F (a i) _).symm

private theorem artin_galois_le_lem_2194 (h : SchemesCurvesNs386) (j : E ≃ₐ[ArtinGaloisStruct462] F) (φ : E) (x : Fin g → E) :
    artinGaloisDef_1520 s φ x ≤ artinGaloisDef_1520 s (j φ) (j ∘ x) :=
  iSup₂_le fun _ _ => iSup_le fun ⟨core_arithmetic_eq_lem_15176, T, ψ, hT, e, ht⟩ => core_arithmetic_le_lem_6520 ⟨core_arithmetic_eq_lem_15176.tensorLiouvilleDef_10 (j.symm : F →ₐ[ArtinGaloisStruct462] E), j ∘ T, j ψ,
    artin_galois_prop_lem_3034 j hT, h.eq (j : E →ₐ[ArtinGaloisStruct462] F) e, by simpa using ht⟩

private theorem tensor_liouville_le_lem_8 (c : ArtinGaloisStruct462) (φ : E) (x : Fin g → E) :
    s.v c * artinGaloisDef_1520 s φ x ≤ artinGaloisDef_1520 s (algebraMap ArtinGaloisStruct462 E c * φ) x := by
  simp only [artinGaloisDef_1520.eq_1 s φ, ENNReal.mul_iSup]
  refine iSup₂_le fun _ _ => iSup_le fun ⟨core_arithmetic_eq_lem_15176, T, ψ, hT, e, ht⟩ => ?_
  rw [← ENNReal.coe_mul]
  refine core_arithmetic_le_lem_6520 ⟨core_arithmetic_eq_lem_15176, T, algebraMap ArtinGaloisStruct462 E c * ψ, hT, ?_, by rw [map_mul, core_arithmetic_eq_lem_15176.const, ht]⟩
  simp only [sum_eq_lem_32, mul_smul] at e ⊢
  rw [e]

public theorem artin_galois_eq_lem_6170 : IsCoreArithmeticEqPred1800 := by
  intro h E F _ _ _ _ s g φ x
  refine ⟨fun c hc => le_antisymm ?_ (tensor_liouville_le_lem_8 c φ x), fun j => le_antisymm ?_ (artin_galois_le_lem_2194 h j φ x)⟩
  · have := mul_le_mul_right (tensor_liouville_le_lem_8 (s := s) c⁻¹ (algebraMap ArtinGaloisStruct462 E c * φ) x) (s.v c)
    rwa [← mul_assoc, ← ENNReal.coe_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, ENNReal.coe_one, one_mul,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this
  · simpa [Function.comp_def] using artin_galois_le_lem_2194 (s := s) h j.symm (j φ) (j ∘ x)

end Arithmetic2.AbelianHeights.Dual
