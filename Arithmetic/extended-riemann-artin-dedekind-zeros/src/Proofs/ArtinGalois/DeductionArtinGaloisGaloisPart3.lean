import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionIdealNormIdealPart3
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart8

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

theorem artin_galois_prop_of_galois_ideal_lem_8 {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] {Q : ℕ} {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (h_step_hyp_23158 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (hab' : ∀ a b : Gal(L'/K), a * b = b * a) {p : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hpQ : (Q : 𝓞 K) ∉ p) (h_sum_eq_zero_hyp : ¬ IsInfPlaceIdealIdealExistsPred K L p) (h_not_hyp_90 : ¬ IsInfPlaceIdealIdealExistsPred K L' p) :
    (convexMeasureDef_12 K L' p).restrictNormal L = convexMeasureDef_12 K L p ∧ convexMeasureDef_12 K L' p • ζ = ζ ^ Ideal.absNorm p := by
  obtain ⟨P, h_step_hyp_2918, h_step_hyp_29210⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') p
  have hPp : P.under (𝓞 K) = p := h_step_hyp_29210.over.symm
  have hσ := artin_galois_prop_of_galois_ideal_lem hab' hp h_not_hyp_90 P hPp
  refine ⟨?_, ?_⟩
  · have h1 := artin_galois_prop_of_galois_ideal_lem_12 (F := L) P (convexMeasureDef_12 K L' p) hσ
    have h_eq_hyp_5534 : (P.under (𝓞 L)).under (𝓞 K) = p := by
      rw [Ideal.under_under]; exact hPp
    have core_arithmetic_prop_lem_2620 := artin_galois_eq_of_galois_ideal_lem_10 h_sum_eq_zero_hyp (P.under (𝓞 L)) h_eq_hyp_5534
    have h2 := artin_galois_eq_of_galois_ideal_lem_4 hab (P.under (𝓞 L)) core_arithmetic_prop_lem_2620 _ h1
    rw [h_eq_hyp_5534] at h2
    exact h2.symm
  · have hd : ((Q : ℕ) : 𝓞 L') ∉ P := by
      intro hmem
      apply hpQ
      rw [← hPp, Ideal.mem_comap, map_natCast]
      exact hmem
    have h3 := ideal_norm_ideal_eq_of_galois_lem (convexMeasureDef_12 K L' p) P hσ hζ.pow_eq_one hd
    rw [hPp] at h3
    exact h3

theorem artin_galois_eq_of_galois_lem_34 {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] {Q : ℕ} {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (h_step_hyp_23158 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1) {g h : Gal(L'/K)}
    (hL : g.restrictNormal L = h.restrictNormal L) (hz : g • ζ = h • ζ) : g = h := by
  have hx : ∀ x : L, g (algebraMap L L' x) = h (algebraMap L L' x) := by
    intro x
    rw [← AlgEquiv.restrictNormal_commutes, ← AlgEquiv.restrictNormal_commutes, hL]
  have h1 : h⁻¹ * g = 1 := by
    apply h_step_hyp_23158
    · intro x
      rw [AlgEquiv.mul_apply, hx x, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    · rw [mul_smul, hz, inv_smul_smul]
  exact (inv_mul_eq_one.mp h1).symm

end

end ArtinGaloisNs1706

end Deduction
