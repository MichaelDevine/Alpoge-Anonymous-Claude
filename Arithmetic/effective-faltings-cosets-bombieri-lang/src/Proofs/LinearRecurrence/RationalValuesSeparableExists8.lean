module
public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial
namespace CoreArithmeticNs2496

namespace ArtinGaloisNs86

theorem separable_exists_lem_8 (R : BinaryPolynomial) (hm : R.Monic) : ∃ G : BinaryPolynomial, G.Monic ∧ G ∣ R ∧
    (∃ k : ℕ, R ∣ G ^ k) ∧ (G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))).Separable := by
  classical
  have hf : Function.Injective (algebraMap ℚ[X] (FractionRing ℚ[X])) :=
    IsFractionRing.injective _ _
  have h_step_hyp_14068 : R.map (algebraMap ℚ[X] (FractionRing ℚ[X])) ≠ 0 := (hm.map _).ne_zero
  have hgm : (UniqueFactorizationMonoid.radical
      (R.map (algebraMap ℚ[X] (FractionRing ℚ[X])))).Monic := by
    unfold UniqueFactorizationMonoid.radical
    refine monic_prod_of_monic _ _ fun p hp => ?_
    rw [UniqueFactorizationMonoid.mem_primeFactors] at hp
    rw [id, ← UniqueFactorizationMonoid.normalize_normalized_factor p hp]
    exact monic_normalize (UniqueFactorizationMonoid.prime_of_normalized_factor p hp).ne_zero
  obtain ⟨G, hG⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (FractionRing ℚ[X]) hm
    UniqueFactorizationMonoid.radical_dvd_self
  rw [hgm.leadingCoeff, C_1, mul_one] at hG
  have h_measurable_hyp_90 : G.Monic := monic_of_injective hf (hG ▸ hgm)
  obtain ⟨k, hk⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow h_step_hyp_14068
  refine ⟨G, h_measurable_hyp_90, (map_dvd_map _ hf h_measurable_hyp_90).1 (hG ▸ UniqueFactorizationMonoid.radical_dvd_self),
    ⟨k, ?_⟩, ?_⟩
  · rw [← map_dvd_map _ hf hm, Polynomial.map_pow, hG]
    exact hk
  · rw [hG, PerfectField.separable_iff_squarefree]
    exact UniqueFactorizationMonoid.squarefree_radical

theorem separable_prop_lem_34 {G : BinaryPolynomial}
    (hG : (G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))).Separable) :
    ∃ a : ℚ, (G.map (evalRingHom a)).Separable := by
  have hf : Function.Injective (algebraMap ℚ[X] (FractionRing ℚ[X])) :=
    IsFractionRing.injective _ _
  obtain ⟨u, v, huv⟩ := (separable_def' _).1 hG
  obtain ⟨b₁, hb₁, hU⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) u
  obtain ⟨b₂, hb₂, hV⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) v
  set U := IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) u
  set V := IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) v
  have key : C b₂ * U * G + C b₁ * V * derivative G = C (b₁ * b₂) := by
    apply map_injective _ hf
    rw [← IsScalarTower.algebraMap_smul (FractionRing ℚ[X]) b₁ u, smul_eq_C_mul] at hU
    rw [← IsScalarTower.algebraMap_smul (FractionRing ℚ[X]) b₂ v, smul_eq_C_mul] at hV
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hU, hV,
      ← derivative_map, map_mul]
    linear_combination (C (algebraMap ℚ[X] (FractionRing ℚ[X]) b₁) *
      C (algebraMap ℚ[X] (FractionRing ℚ[X]) b₂)) * huv
  have hb : b₁ * b₂ ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hb₁) (nonZeroDivisors.ne_zero hb₂)
  obtain ⟨a, ha⟩ : ∃ a : ℚ, (b₁ * b₂).eval a ≠ 0 := by
    by_contra! h
    exact hb (Polynomial.funext fun r => by simpa using h r)
  refine ⟨a, (separable_def' _).2 ⟨C ((b₁ * b₂).eval a)⁻¹ * C (b₂.eval a) * U.map (evalRingHom a),
    C ((b₁ * b₂).eval a)⁻¹ * C (b₁.eval a) * V.map (evalRingHom a), ?_⟩⟩
  have h := congrArg (Polynomial.map (evalRingHom a)) key
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, coe_evalRingHom,
    ← derivative_map] at h
  have hc : C ((b₁ * b₂).eval a)⁻¹ * C ((b₁ * b₂).eval a) = (1 : ℚ[X]) := by
    rw [← C_mul, inv_mul_cancel₀ ha, C_1]
  linear_combination C ((b₁ * b₂).eval a)⁻¹ * h + hc

end ArtinGaloisNs86

theorem reduce (R : BinaryPolynomial) (hm : R.Monic) (hq : ∀ q : ℚ[X], R.eval q ≠ 0) : ∃ G : BinaryPolynomial, G.Monic ∧
    (∀ q : ℚ[X], G.eval q ≠ 0) ∧ (∃ a : ℚ, (G.map (evalRingHom a)).Separable) ∧
    ∀ s θ : ℚ, R.evalEval s θ = 0 → G.evalEval s θ = 0 := by
  obtain ⟨G, h_measurable_hyp_90, ⟨H, hH⟩, ⟨k, K, hK⟩, hsep⟩ := ArtinGaloisNs86.separable_exists_lem_8 R hm
  refine ⟨G, h_measurable_hyp_90, fun q hG => hq q (by rw [hH, eval_mul, hG, zero_mul]),
    ArtinGaloisNs86.separable_prop_lem_34 hsep, fun s θ h => ?_⟩
  have := congrArg (evalEval s θ) hK
  rw [evalEval_pow, evalEval_mul, h, zero_mul] at this
  exact pow_eq_zero_iff'.1 this |>.1

end CoreArithmeticNs2496
end Arithmetic2.Deduction.RationalValues
