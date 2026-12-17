import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace10
import Proofs.IntermediateField.IntermediateFieldValuationDerivation5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X.AuxNs3452

open Polynomial IntermediateField aux_sym_8266.M.AuxNs4799

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem aux_lem_28164 {aux_sym_10288 K : Type} [Field aux_sym_10288] [CharZero aux_sym_10288] [Field K] [Algebra aux_sym_10288 K]
    {s : K} (hK : FiniteDimensional aux_sym_10288⟮s⟯ K) {y : K}
    (hy : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), aux_sym_8266.G.algHomDef_258 (κ := aux_sym_10288) s v π →
      0 ≤ v y) :
    IsIntegral (Algebra.adjoin aux_sym_10288 {s}) y := by
  classical
  let A := Algebra.adjoin aux_sym_10288 {s}
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton aux_sym_10288 s⟩ : A) : aux_sym_10288[X] →ₐ[aux_sym_10288] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin aux_sym_10288 {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap aux_sym_10288 K).injective
  haveI : IsDedekindDomain (integralClosure A K) := integralClosure.isDedekindDomain A aux_sym_10288⟮s⟯ K
  haveI : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_finite_extension aux_sym_10288⟮s⟯ K
  have h_step_590 : ∀ (P : HeightOneSpectrum (integralClosure A K)) (a : A),
      P.valuation K (a : K) ≤ 1 := fun P a =>
    P.valuation_le_one (K := K) (⟨(a : K), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A K)
  have hmem : y ∈ (algebraMap (integralClosure A K) K).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := integralClosure A K) K y fun P => ?_
    obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer K
    rw [← iff_of_valuation_lem_26]
    refine hy (valuationDef_2 (P.valuation K)) π ⟨fun c hc => ?_, ?_, ?_⟩
    · have h1 := h_step_590 P (algebraMap aux_sym_10288 A c)
      have h2 := h_step_590 P (algebraMap aux_sym_10288 A c⁻¹)
      simp only [Subalgebra.coe_algebraMap] at h1 h2
      have hm : P.valuation K (algebraMap aux_sym_10288 K c) * P.valuation K (algebraMap aux_sym_10288 K c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      have : P.valuation K (algebraMap aux_sym_10288 K c) = 1 :=
        le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
      rw [eq_of_valuation_lem_449, valuationLogDef_3, this]; simp
    · rw [iff_of_valuation_lem_26]
      exact h_step_590 P ⟨s, Algebra.self_mem_adjoin_singleton aux_sym_10288 s⟩
    · rw [eq_of_valuation_lem_449, valuationLogDef_3, hπ]; simp
  obtain ⟨r, hr⟩ := hmem
  exact hr ▸ r.2

end aux_sym_8266.X.AuxNs3452
