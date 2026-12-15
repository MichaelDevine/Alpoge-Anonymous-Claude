module
public import Proofs.PolynomialRings.CorollariesCoreArithmeticNs1940Part2

@[expose] public section
namespace Corollaries

open IntermediateField

private theorem polynomial_rings_eq_lem_4606 {K : Type} [Field K] [Algebra K ℂ] (s : K ≃+* K) :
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

theorem polynomial_rings_eq_of_prime_coprime_lem (p l : ℕ) [Fact p.Prime] (hl : l.Coprime p) :
    ∃ σ : ℂ ≃+* ℂ, σ (zmodDef_408 p) = zmodDef_408 p ^ l := by
  have hp : p.Prime := Fact.out
  have hζ : IsPrimitiveRoot (zmodDef_408 p) p := by
    have h := ZMod.stdAddChar_coe (N := p) 1
    simp only [Int.cast_one, mul_one] at h
    rw [zmodDef_408, h]
    exact Complex.isPrimitiveRoot_exp p hp.ne_zero
  set ζ := zmodDef_408 p
  set E := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {p} ℚ E := by
    change IsCyclotomicExtension {p} ℚ E.toSubalgebra
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsIntegral.tower_top (A := ℚ) (hζ.isIntegral hp.pos)).isAlgebraic]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  set h_step_hyp_17120 : E := ⟨ζ, mem_adjoin_simple_self ℚ ζ⟩
  have h_step_hyp_36400 : IsPrimitiveRoot h_step_hyp_17120 p := by
    rwa [← IsPrimitiveRoot.coe_submonoidClass_iff]
  have h_step_hyp_1426 : IsPrimitiveRoot (h_step_hyp_17120 ^ l) p := h_step_hyp_36400.pow_of_coprime l hl
  have hirr := Polynomial.cyclotomic.irreducible_rat hp.pos
  let f : E ≃ₐ[ℚ] E := (h_step_hyp_36400.powerBasis ℚ).equivOfMinpoly (h_step_hyp_1426.powerBasis ℚ) (by
    rw [IsPrimitiveRoot.powerBasis_gen, IsPrimitiveRoot.powerBasis_gen,
      ← h_step_hyp_36400.minpoly_eq_cyclotomic_of_irreducible hirr,
      ← h_step_hyp_1426.minpoly_eq_cyclotomic_of_irreducible hirr])
  have hf : f h_step_hyp_17120 = h_step_hyp_17120 ^ l := by
    have := (h_step_hyp_36400.powerBasis ℚ).equivOfMinpoly_gen (h_step_hyp_1426.powerBasis ℚ) (by
      rw [IsPrimitiveRoot.powerBasis_gen, IsPrimitiveRoot.powerBasis_gen,
        ← h_step_hyp_36400.minpoly_eq_cyclotomic_of_irreducible hirr,
      ← h_step_hyp_1426.minpoly_eq_cyclotomic_of_irreducible hirr])
    simpa only [IsPrimitiveRoot.powerBasis_gen] using this
  obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_4606 f.toRingEquiv
  refine ⟨σ, ?_⟩
  have := hσ h_step_hyp_17120
  simpa [hf] using this

end Corollaries
