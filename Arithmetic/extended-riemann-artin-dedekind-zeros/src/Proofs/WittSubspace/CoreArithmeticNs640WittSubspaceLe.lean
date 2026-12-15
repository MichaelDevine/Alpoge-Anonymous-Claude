import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.CoreArithmeticNs640Ideal82
import Proofs.ArtinGalois.CoreArithmeticNs640GaloisStruct20
import Proofs.ArtinGalois.CoreArithmeticNs640ArtinGaloisGalois
import Proofs.ArtinGalois.CoreArithmeticNs640ArtinGaloisNot
import Proofs.ArtinGalois.CoreArithmeticNs640ArtinGaloisEqPart4
import Proofs.WittSubspace.CoreArithmeticNs640WittSubspaceInf
import Proofs.ArtinGalois.CoreArithmeticNs640IdealNeGalois

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem witt_subspace_le_of_ideal_lem_2 {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (polynomial_rings_eq_lem_148 : ArtinGaloisNs1706.WittSubspaceNs1036.IsIdealIdealExistsPred12 K (· ∈ S))
    (hnS : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S) (k : ℕ)
    (hk : ∀ p ∈ S, 2 * ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {(n : 𝓞 K)}) p < k) :
    ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4 K S ⊓ (idealDef_82 K n ⊔ idealIdealDef_50 K S k) ≤ idealDef_82 K n := by
  intro u hu
  rw [Subgroup.mem_inf] at hu
  obtain ⟨hu1, hu2⟩ := hu
  have core_arithmetic_le_lem_1142 : 0 < n := by omega
  obtain ⟨L, _, _, _, _, hL⟩ := GaloisStruct20 core_arithmetic_le_lem_1142 hζ {u}
  have hL' : IsArtinGaloisExistsPred444 K n L {u} := by simpa using hL
  have hcyc := artin_galois_prop_of_galois_lem_20 core_arithmetic_le_lem_1142 hζ hL'
  have hloc : ∀ p ∈ S, u ∈ idealDef_82 K n ⊔ ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K p k := by
    intro p hp
    have hle : idealIdealDef_50 K S k ≤ ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K p k := by
      unfold idealIdealDef_50
      exact iInf₂_le p hp
    exact sup_le_sup_left hle _ hu2
  have h_sum_eq_zero_hyp : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ ArtinGaloisNs1706.IsInfPlaceIdealIdealExistsPred K L p := by
    intro p hp
    by_cases hpS : p ∈ S
    · exact (artin_galois_eq_of_galois_ideal_lem_14 core_arithmetic_le_lem_1142 hζ hL' p hp k (hk p hpS) (hloc p hpS)).1
    · have hnp : (n : 𝓞 K) ∉ p := fun h => hpS (hnS p hp h)
      refine artin_galois_not_of_galois_ideal_lem_2 core_arithmetic_le_lem_1142 hζ hL' p hp hnp ?_
      intro v core_arithmetic_eq_lem_15176
      rw [Set.mem_singleton_iff] at core_arithmetic_eq_lem_15176
      subst core_arithmetic_eq_lem_15176
      unfold ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4 at hu1
      rw [Subgroup.mem_iInf] at hu1
      have := hu1 p
      rw [Subgroup.mem_iInf] at this
      exact this ⟨hp, hpS⟩
  have h_coeff_sum_eq_hyp_2 : ∀ p ∈ S, ArtinGaloisNs1706.convexMeasureDef_12 K L p = 1 := fun p hp =>
    (artin_galois_eq_of_galois_ideal_lem_14 core_arithmetic_le_lem_1142 hζ hL' p (hS p hp) k (hk p hp) (hloc p hp)).2
  have hfin : Module.finrank K L = 1 :=
    finrank_eq_of_bij_lem hcyc (witt_subspace_prop_of_inf_place_lem_4 hn hζ) h_sum_eq_zero_hyp S hS polynomial_rings_eq_lem_148 h_coeff_sum_eq_hyp_2
  obtain ⟨α, hα⟩ := hL'.1 u (Set.mem_singleton u)
  have htop : (⊥ : Subalgebra K L) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one hfin
  have h_mem_hyp_4254 : α ∈ (⊥ : Subalgebra K L) := by rw [htop]; exact Algebra.mem_top
  obtain ⟨a, rfl⟩ := Algebra.mem_bot.1 h_mem_hyp_4254
  have hau : a ^ n = (u : K) := by
    apply (algebraMap K L).injective
    rw [map_pow]
    exact hα
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hau
    exact u.ne_zero hau.symm
  refine ⟨Units.mk0 a ha, ?_⟩
  ext
  simp [hau]

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640
