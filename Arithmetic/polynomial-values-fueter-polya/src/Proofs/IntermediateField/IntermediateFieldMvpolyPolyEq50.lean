module
public import Proofs.MvPolynomial.MvpolyMatrixSubring3

@[expose] public section
namespace AuxNs3019

open IntermediateField

private theorem ring_hom_alg_hom_eq_lem_33 {K : Type} [Field K] [Algebra K ℂ] (s : K ≃+* K) :
    ∃ σ : ℂ ≃+* ℂ, ∀ a : K, σ (algebraMap K ℂ a) = algebraMap K ℂ (s a) := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K ℂ
  set F := adjoin K (Set.range ((↑) : B → ℂ))
  let e := hB.1.aevalEquivField
  let t : F ≃+* F := e.symm.toRingEquiv.trans
    ((IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.mapEquiv B s)).trans e.toRingEquiv)
  have := hB.isAlgebraic_field
  have : IsAlgClosure F ℂ := IsAlgClosure.mk Complex.isAlgClosed inferInstance
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ t, fun a => ?_⟩
  have hc : ∀ b : K, algebraMap K ℂ b =
      algebraMap F ℂ (e (algebraMap _ (FractionRing (MvPolynomial B K))
        (MvPolynomial.C b : MvPolynomial B K))) := by
    intro b
    simp [e, hB.1.aevalEquivField_algebraMap_apply_coe]
  rw [hc, IsAlgClosure.equivOfEquiv_algebraMap, hc]
  congr 1
  simp [t]

theorem ring_hom_complex_eq_of_prime_lem (p l : ℕ) [Fact p.Prime] (hl : l.Coprime p) :
    ∃ σ : ℂ ≃+* ℂ, σ (zmodComplexDef_20 p) = zmodComplexDef_20 p ^ l := by
  have hp : p.Prime := Fact.out
  have hζ : IsPrimitiveRoot (zmodComplexDef_20 p) p := by
    have h := ZMod.stdAddChar_coe (N := p) 1
    simp only [Int.cast_one, mul_one] at h
    rw [zmodComplexDef_20, h]
    exact Complex.isPrimitiveRoot_exp p hp.ne_zero
  set ζ := zmodComplexDef_20 p
  set E := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {p} ℚ E := by
    change IsCyclotomicExtension {p} ℚ E.toSubalgebra
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsIntegral.tower_top (A := ℚ) (hζ.isIntegral hp.pos)).isAlgebraic]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  set h_step_15105 : E := ⟨ζ, mem_adjoin_simple_self ℚ ζ⟩
  have h_step_32120 : IsPrimitiveRoot h_step_15105 p := by
    rwa [← IsPrimitiveRoot.coe_submonoidClass_iff]
  have h_step_1211 : IsPrimitiveRoot (h_step_15105 ^ l) p := h_step_32120.pow_of_coprime l hl
  have hirr := Polynomial.cyclotomic.irreducible_rat hp.pos
  let f : E ≃ₐ[ℚ] E := (h_step_32120.powerBasis ℚ).equivOfMinpoly (h_step_1211.powerBasis ℚ) (by
    rw [IsPrimitiveRoot.powerBasis_gen, IsPrimitiveRoot.powerBasis_gen,
      ← h_step_32120.minpoly_eq_cyclotomic_of_irreducible hirr,
      ← h_step_1211.minpoly_eq_cyclotomic_of_irreducible hirr])
  have hf : f h_step_15105 = h_step_15105 ^ l := by
    have := (h_step_32120.powerBasis ℚ).equivOfMinpoly_gen (h_step_1211.powerBasis ℚ) (by
      rw [IsPrimitiveRoot.powerBasis_gen, IsPrimitiveRoot.powerBasis_gen,
        ← h_step_32120.minpoly_eq_cyclotomic_of_irreducible hirr,
      ← h_step_1211.minpoly_eq_cyclotomic_of_irreducible hirr])
    simpa only [IsPrimitiveRoot.powerBasis_gen] using this
  obtain ⟨σ, hσ⟩ := ring_hom_alg_hom_eq_lem_33 f.toRingEquiv
  refine ⟨σ, ?_⟩
  have := hσ h_step_15105
  simpa [hf] using this

end AuxNs3019
