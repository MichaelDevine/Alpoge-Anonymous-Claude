import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.CoreArithmeticNs640Ideal82
import Proofs.ArtinGalois.DeductionArtinGaloisMemPart2

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem artin_galois_not_of_galois_ideal_lem_2 {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) [IsGalois K L]
    {G : Set Kˣ} (h : IsArtinGaloisExistsPred444 K n L G) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (hnp : (n : 𝓞 K) ∉ p) (hG : ∀ u ∈ G, u ∈ ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K p 0) :
    ¬ ArtinGaloisNs1706.IsInfPlaceIdealIdealExistsPred K L p := by
  rintro ⟨Q, hQ, hQp, coeff_ne_zero_of_val_lem⟩
  apply coeff_ne_zero_of_val_lem
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  rw [Ideal.mem_inertia] at hσ
  have hQP : Q.IsPrime := hQ.isPrime
  have hpP : p.IsPrime := hp.isPrime
  apply h.2
  rintro α ⟨u, hu, h_step_hyp_27722⟩
  obtain ⟨x, y, hx, hy, hxy, -⟩ := (ArtinGaloisNs1706.WittSubspaceNs1036.artin_galois_mem_of_ideal_prime_lem_12 p 0 u).mp (hG u hu)
  have hxy' : algebraMap (𝓞 K) K x = (u : K) * algebraMap (𝓞 K) K y := hxy.symm
  have hy0 : algebraMap (𝓞 K) K y ≠ 0 := by
    rw [RingOfIntegers.coe_ne_zero_iff]
    rintro rfl
    exact hy p.zero_mem
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h_le_hyp_8284 : (algebraMap K L (algebraMap (𝓞 K) K y) * α) ^ (m + 1) =
      algebraMap K L (algebraMap (𝓞 K) K (y ^ m * x)) := by
    rw [mul_pow, h_step_hyp_27722, ← map_pow (algebraMap K L), ← map_mul (algebraMap K L)]
    congr 1
    rw [map_mul (algebraMap (𝓞 K) K), map_pow (algebraMap (𝓞 K) K), hxy']
    ring
  have hint : IsIntegral ℤ (algebraMap K L (algebraMap (𝓞 K) K y) * α) := by
    apply IsIntegral.of_pow (Nat.succ_pos m)
    rw [h_le_hyp_8284]
    exact (RingOfIntegers.isIntegral_coe (y ^ m * x)).algebraMap
  obtain ⟨β, h_step_hyp_61750⟩ : ∃ β : 𝓞 L, algebraMap (𝓞 L) L β = algebraMap K L (algebraMap (𝓞 K) K y) * α :=
    ⟨⟨_, hint⟩, rfl⟩
  have h_step_hyp_6498 : ∀ z : 𝓞 K, algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) z) =
      algebraMap K L (algebraMap (𝓞 K) K z) := fun z => rfl
  have h_eq_hyp_7464 : β ^ (m + 1) = algebraMap (𝓞 K) (𝓞 L) (y ^ m * x) := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, h_step_hyp_61750, h_le_hyp_8284, h_step_hyp_6498]
  have h_step_hyp_21682 : β ∉ Q := by
    intro hb
    have h1 : β ^ (m + 1) ∈ Q := Q.pow_mem_of_mem hb _ (Nat.succ_pos m)
    rw [h_eq_hyp_7464] at h1
    have h2 : y ^ m * x ∈ p := by
      rw [← hQp]
      exact Ideal.mem_comap.mpr h1
    rcases hpP.mem_or_mem h2 with h3 | h3
    · exact hy (hpP.mem_of_pow_mem _ h3)
    · exact hx h3
  have hγ : algebraMap (𝓞 L) L (σ • β) = σ (algebraMap (𝓞 L) L β) := rfl
  have h_sum_lt_hyp : (σ • β) ^ (m + 1) = β ^ (m + 1) := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, map_pow, hγ, ← map_pow, h_step_hyp_61750, h_le_hyp_8284, AlgEquiv.commutes]
  by_contra hne1
  have h_step_hyp_3288 : σ • β ≠ β := by
    intro e
    apply hne1
    have e' := congrArg (algebraMap (𝓞 L) L) e
    rw [hγ, h_step_hyp_61750, map_mul, AlgEquiv.commutes] at e'
    exact mul_left_cancel₀ (by simpa using hy0) e'
  have hsum : ∑ i ∈ Finset.range (m + 1), (σ • β) ^ i * β ^ (m + 1 - 1 - i) = 0 := by
    have := geom_sum₂_mul (σ • β) β (m + 1)
    rw [h_sum_lt_hyp, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h_step_hyp_3288)
  have artin_galois_eq_lem_782 : Ideal.Quotient.mk Q (σ • β) = Ideal.Quotient.mk Q β := Ideal.Quotient.eq.mpr (hσ β)
  have h2 := congrArg (Ideal.Quotient.mk Q) hsum
  simp only [map_sum, map_mul, map_pow, artin_galois_eq_lem_782, map_zero] at h2
  rw [geom_sum₂_self] at h2
  rcases mul_eq_zero.mp h2 with h3 | h3
  · apply hnp
    rw [← hQp]
    apply Ideal.mem_comap.mpr
    rw [map_natCast]
    rw [← map_natCast (Ideal.Quotient.mk Q)] at h3
    exact Ideal.Quotient.eq_zero_iff_mem.mp h3
  · apply h_step_hyp_21682
    exact Ideal.Quotient.eq_zero_iff_mem.mp (pow_eq_zero_iff'.mp h3).1

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640
