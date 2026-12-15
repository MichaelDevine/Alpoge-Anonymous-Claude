import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.CoreArithmetic.DeductionCoreArithmeticEqPart4

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640

open NumberField

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [NumberField K] [NumberField L] [IsGalois K L] in
private lemma ideal_eq_lem_190 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = p := by
  have := hp
  obtain ⟨Q, h_eq_hyp_5318, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
  exact ⟨Q, h_eq_hyp_5318, hQ.over.symm⟩

private lemma artin_galois_eq_of_ideal_lem_54 (χ : Gal(L/K) →* ℂˣ) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (σ : Gal(L/K)) (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (h : (ArtinGaloisNs2122.artinGaloisDef_146 core_arithmetic_eq_lem_8202 χ).toFun (Q.under (𝓞 K)) ≠ 0 ∨ Q.inertia Gal(L/K) = ⊥) :
    (ArtinGaloisNs2122.artinGaloisDef_146 core_arithmetic_eq_lem_8202 χ).toFun (Q.under (𝓞 K)) = (χ σ : ℂ) := by
  have hs := (core_arithmetic_eq_lem_8202 K L χ).choose_spec.1 Q σ hσ
  change (ArtinGaloisNs2122.artinGaloisDef_146 core_arithmetic_eq_lem_8202 χ).toFun _ = _ at hs
  split_ifs at hs with hc
  · exact hs
  · exfalso
    rcases h with h | h
    · exact h hs
    · apply hc
      intro g hg
      rw [h, Subgroup.mem_bot] at hg
      simp [hg]

theorem artin_galois_eq_of_ideal_lem_38 (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ : Gal(L/K) →* ℂˣ) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (h_sum_eq_zero_hyp : ¬ ArtinGaloisNs1706.IsInfPlaceIdealIdealExistsPred K L p) :
    (ArtinGaloisNs2122.artinGaloisDef_146 core_arithmetic_eq_lem_8202 χ).toFun p = (χ (ArtinGaloisNs1706.convexMeasureDef_12 K L p) : ℂ) := by
  obtain ⟨Q, h_eq_hyp_5318, hQ⟩ := ideal_eq_lem_190 (L := L) p hp
  have := h_eq_hyp_5318
  have core_arithmetic_prop_lem_2620 := ArtinGaloisNs1706.artin_galois_eq_of_galois_ideal_lem_10 h_sum_eq_zero_hyp Q hQ
  have hfr := ArtinGaloisNs1706.artin_galois_prop_of_galois_ideal_lem hab hp h_sum_eq_zero_hyp Q hQ
  have h := artin_galois_eq_of_ideal_lem_54 χ Q _ hfr (Or.inr core_arithmetic_prop_lem_2620)
  rw [hQ] at h
  exact h

theorem artin_galois_prop_of_ideal_lem_16 (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ : Gal(L/K) →* ℂˣ) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (hle : (ArtinGaloisNs2122.artinGaloisDef_146 core_arithmetic_eq_lem_8202 χ).modulus ≤ p) : ArtinGaloisNs1706.IsInfPlaceIdealIdealExistsPred K L p := by
  by_contra h_sum_eq_zero_hyp
  have coeff_ne_zero_of_val_lem : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have h1 := artin_galois_eq_of_ideal_lem_38 hab χ p hp h_sum_eq_zero_hyp
  have h0 : (ArtinGaloisNs2122.artinGaloisDef_146 core_arithmetic_eq_lem_8202 χ).toFun p ≠ 0 := by
    rw [h1]
    exact Units.ne_zero _
  have hcop : IsCoprime p (ArtinGaloisNs2122.artinGaloisDef_146 core_arithmetic_eq_lem_8202 χ).modulus := by
    by_contra h
    exact h0 (((ArtinGaloisNs2122.artinGaloisDef_146 core_arithmetic_eq_lem_8202 χ).eq_zero_iff p coeff_ne_zero_of_val_lem).2 h)
  rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 hle] at hcop
  exact hp.ne_top hcop

theorem artin_galois_eq_of_ideal_coprime_lem {n : ℕ} (hn : ∀ σ : Gal(L/K), σ ^ n = 1) (χ : Gal(L/K) →* ℂˣ)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hcop : IsCoprime I (ArtinGaloisNs2122.artinGaloisDef_146 core_arithmetic_eq_lem_8202 χ).modulus) :
    (ArtinGaloisNs2122.artinGaloisDef_146 core_arithmetic_eq_lem_8202 χ).toFun I ^ n = 1 := by
  set c := ArtinGaloisNs2122.artinGaloisDef_146 (K := K) (L := L) core_arithmetic_eq_lem_8202 χ
  have hprime : ∀ p : Ideal (𝓞 K), p.IsMaximal → c.toFun p ≠ 0 → c.toFun p ^ n = 1 := by
    intro p hp hp0
    obtain ⟨Q, h_eq_hyp_5318, hQ⟩ := ideal_eq_lem_190 (L := L) p hp
    have := h_eq_hyp_5318
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
    have h := artin_galois_eq_of_ideal_lem_54 χ Q σ hσ (Or.inl (by rw [hQ]; exact hp0))
    rw [hQ] at h
    rw [h, ← Units.val_pow_eq_pow_val, ← map_pow, hn, map_one, Units.val_one]
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ x hx =>
    rw [Ideal.isUnit_iff] at hx
    rw [hx, c.map_top, one_pow]
  | h₃ a p ha hp ih =>
    have hpa : IsCoprime p c.modulus := IsCoprime.of_mul_left_left hcop
    have prop_fld_1970 : IsCoprime a c.modulus := IsCoprime.of_mul_left_right hcop
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have matrix_linear_eq_lem_7668 : p.IsMaximal :=
      Ideal.IsPrime.isMaximal ((Ideal.prime_iff_isPrime hp0).1 hp) hp0
    have hcp : c.toFun p ≠ 0 := fun h => ((c.eq_zero_iff p hp0).1 h) hpa
    rw [c.map_mul, mul_pow, hprime p matrix_linear_eq_lem_7668 hcp, ih ha prop_fld_1970, one_mul]

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640
