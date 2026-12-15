import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionLseriesIdealNorm

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs4

open NumberField NumberField.InfinitePlace Filter Topology

private lemma ideal_norm_ideal_eq_lem_12 (K : Type*) [Field K] [NumberField K] {s : ℝ}
    (hs : 1 < s) :
    Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s) := by
  have hs0 : (-s) ≠ 0 := by linarith
  have hL := Deduction.ZetaLSeriesNs2.lseries_ideal_norm_ideal_eq_lem (K := K) (s := (s : ℂ)) (by simpa using hs)
  have hn : Summable fun n : ℕ =>
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) := by
    refine hL.norm.congr fun n => ?_
    rw [LSeries.norm_term_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow hs0]
    · simp only [hn.ne', ↓reduceIte]
      rw [Complex.norm_natCast, Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg n),
        div_eq_mul_inv]
  rw [← (Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => Ideal.absNorm I).summable_iff]
  refine (summable_sigma_of_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr ⟨fun n => ?_, hn.congr fun n => ?_⟩
  · have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
    exact Summable.of_finite
  · have e : ∀ c : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
        (Ideal.absNorm ((Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => Ideal.absNorm I) ⟨n, c⟩) :
          ℝ) ^ (-s) = (n : ℝ) ^ (-s) := fun c => by
      simp only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply, c.2]
    rw [tsum_congr e, tsum_const, nsmul_eq_mul]

theorem prime_spectrum_ideal_norm_ideal_eq_lem_10 (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) :=
  (ideal_norm_ideal_eq_lem_12 K hs).comp_injective
    (fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h)

theorem ideal_norm_ideal_mem_of_prime_spectrum_lem_16 {K : Type*} [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ => ({v ∈ S | Ideal.absNorm v.asIdeal = n}.ncard : ℝ) * (n : ℝ) ^ (-s))
      (S.primeIdealZetaSum s) := by
  have h1 : HasSum (fun v : S => (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-s))
      (S.primeIdealZetaSum s) := ((prime_spectrum_ideal_norm_ideal_eq_lem_10 K hs).subtype S).hasSum
  rw [← (Equiv.sigmaFiberEquiv fun v : S => Ideal.absNorm v.1.asIdeal).hasSum_iff] at h1
  refine h1.sigma fun n => ?_
  have : Finite {v : S // Ideal.absNorm v.1.asIdeal = n} := by
    have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
    refine Finite.of_injective
      (fun c : {v : S // Ideal.absNorm v.1.asIdeal = n} =>
        (⟨c.1.1.asIdeal, c.2⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n})) ?_
    intro a b h
    exact Subtype.ext (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext
      (congrArg Subtype.val h)))
  have hf : Summable fun c : {v : S // Ideal.absNorm v.1.asIdeal = n} =>
      ((fun v : S => (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-s)) ∘
        (Equiv.sigmaFiberEquiv fun v : S => Ideal.absNorm v.1.asIdeal)) ⟨n, c⟩ :=
    Summable.of_finite
  convert hf.hasSum using 1
  have e : ∀ c : {v : S // Ideal.absNorm v.1.asIdeal = n},
      ((fun v : S => (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-s)) ∘
        (Equiv.sigmaFiberEquiv fun v : S => Ideal.absNorm v.1.asIdeal)) ⟨n, c⟩ =
        (n : ℝ) ^ (-s) := fun c => by
    simp only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply, c.2]
  rw [tsum_congr e, tsum_const, nsmul_eq_mul]
  congr 2
  exact (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S)
    (fun v => Ideal.absNorm v.asIdeal = n))).symm

end WittSubspaceNs4

end ArtinGaloisNs1706

end Deduction
