import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdealPart3
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart9

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs4

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

variable (K M m) in
theorem ideal_coprime_le_lem : IsPrimeSpectrumIdealCoprimeExistsPred K M m ⊆ primeSpectrumIdealCoprimeDef K M m := by
  rintro v ⟨hvm, Q, hQ, h_eq_hyp_7032⟩
  refine ⟨hvm, 1, 1, ⊤, Q, artin_galois_eq_of_ideal_lem_44 m, artin_galois_eq_of_ideal_lem_44 m, top_ne_bot, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Ideal.relNorm_bot] at h_eq_hyp_7032
    exact v.ne_bot h_eq_hyp_7032.symm
  · rw [Ideal.isCoprime_iff_sup_eq]
    exact top_sup_eq _
  · rw [Ideal.isCoprime_iff_sup_eq]
    by_contra coeff_ne_zero_of_val_lem
    have hle : m.map (algebraMap (𝓞 K) (𝓞 M)) ≤ Q := by
      have := hQ.eq_of_le coeff_ne_zero_of_val_lem le_sup_left
      rw [this]
      exact le_sup_right
    have hm : m ≤ Q.comap (algebraMap (𝓞 K) (𝓞 M)) := Ideal.map_le_iff_le_comap.mp hle
    have core_arithmetic_eq_lem_15176 : v.asIdeal ≤ Q.comap (algebraMap (𝓞 K) (𝓞 M)) := by
      rw [← h_eq_hyp_7032]
      exact Ideal.relNorm_le_comap (𝓞 K) Q
    have htop : v.asIdeal ⊔ m = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hvm
    have hc : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = ⊤ := by
      rw [eq_top_iff, ← htop]
      exact sup_le core_arithmetic_eq_lem_15176 hm
    exact hQ.ne_top (Ideal.comap_eq_top_iff.mp hc)
  · rw [Ideal.span_singleton_one, Ideal.relNorm_top, h_eq_hyp_7032]
    simp

end WittSubspaceNs4

end ArtinGaloisNs1706

end Deduction
