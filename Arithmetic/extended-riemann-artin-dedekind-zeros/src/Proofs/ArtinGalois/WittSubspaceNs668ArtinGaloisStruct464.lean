import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.WittSubspaceNs668ZetaLseries
import Proofs.WittSubspace.WittSubspaceNs668WittSubspaceEq
import Proofs.ArtinGalois.WittSubspaceNs668ArtinGaloisInf
import Proofs.WittSubspace.WittSubspaceNs668MatrixLinearEq
import Proofs.ArtinGalois.WittSubspaceNs668IdealLeGalois
import Proofs.ArtinGalois.WittSubspaceNs668ArtinGaloisGalois
import Proofs.ZetaLSeries.WittSubspaceNs668ZetaLseriesIdeal
import Proofs.ZetaLSeries.WittSubspaceNs668ZetaLseries8
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart8
import Proofs.CoreArithmetic.DeductionCoreArithmeticEqPart4
import Proofs.CoreArithmetic.DeductionCoreArithmeticEqPart5

namespace Deduction.WittSubspaceNs668

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem ArtinGaloisStruct464 {K : Type} [Field K] [NumberField K] (c : ZetaLSeriesNs6 K) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M), IsZetaLseriesPropPred c M := by
  classical
  obtain ⟨n₀, hn₀, hc⟩ := ideal_coprime_ne_lem c
  have hn : 3 ≤ n₀ * 3 := by omega
  obtain ⟨K', _, _, _, _, hab', hK', ζ, hζ⟩ := artin_galois_prop_of_inf_place_galois_lem_2 K hn
  obtain ⟨c', absDef_164, hc'⟩ := matrix_linear_eq_lem_4742 hK' c
  have h_step_hyp_57630 : ∀ I : Ideal (𝓞 K'), I ≠ ⊥ → IsCoprime I c'.modulus → c'.toFun I ^ (n₀ * 3) = 1 := by
    intro I hI hcop
    have coeff_ne_zero_of_val_lem : c'.toFun I ≠ 0 := fun h0 => ((c'.eq_zero_iff I hI).mp h0) hcop
    have matrix_eq_zero_lem_168 : Ideal.relNorm (𝓞 K) I ≠ ⊥ := fun h => hI (Ideal.relNorm_eq_bot_iff.mp h)
    have h_mem_hyp_1720 : IsCoprime (Ideal.relNorm (𝓞 K) I) c.modulus := by
      by_contra hnc
      apply coeff_ne_zero_of_val_lem
      rw [hc' I]
      exact (c.eq_zero_iff _ matrix_eq_zero_lem_168).mpr hnc
    rw [hc' I, pow_mul, hc _ matrix_eq_zero_lem_168 h_mem_hyp_1720, one_pow]
  obtain ⟨L, _, _, _, _, hab, ψ, a, ha, hψ⟩ := ideal_le_of_galois_lem hn hζ c' h_step_hyp_57630
  have hr : InfPlaceGaloisIdealStruct := Deduction.core_arithmetic_eq_lem_8202
  have hhk : DiffNormStruct := Deduction.core_arithmetic_eq_lem_24156
  have h_step_hyp_48690 : ∀ p : Ideal (𝓞 K'), p.IsMaximal → ¬ a ≤ p →
      c'.toFun p = (ArtinGaloisNs2122.artinGaloisDef_146 hr ψ).toFun p := by
    intro p hp hap
    obtain ⟨h_sum_eq_zero_hyp, zmodDef_48⟩ := hψ p hp hap
    obtain ⟨Q, h_step_hyp_44898, h_step_hyp_52⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
    have hQ : Q.under (𝓞 K') = p := h_step_hyp_52.over.symm
    have core_arithmetic_prop_lem_2620 := ArtinGaloisNs1706.artin_galois_eq_of_galois_ideal_lem_10 h_sum_eq_zero_hyp Q hQ
    have hσ := ArtinGaloisNs1706.artin_galois_prop_of_galois_ideal_lem hab hp h_sum_eq_zero_hyp Q hQ
    have hd := (hr K' L ψ).choose_spec.1 Q (ArtinGaloisNs1706.convexMeasureDef_12 K' L p) hσ
    have h_diff_on_diff_eventually_hyp : ∀ g ∈ Q.inertia Gal(L/K'), ψ g = 1 := by
      intro g hg
      rw [core_arithmetic_prop_lem_2620, Subgroup.mem_bot] at hg
      rw [hg, map_one]
    rw [if_pos h_diff_on_diff_eventually_hyp, hQ] at hd
    rw [zmodDef_48]
    exact hd.symm
  have log_height_le_lem_26 : IsZetaLseriesPropPred c' L :=
    zeta_lseries_prop_of_ideal_lem_6 hhk a ha h_step_hyp_48690 (artin_galois_prop_of_galois_lem_16 hab hr hhk ψ)
  exact ⟨L, inferInstance, inferInstance, zeta_lseries_prop_of_ideal_lem_2 hr hhk hab' c c' hc' log_height_le_lem_26⟩

end

end Deduction.WittSubspaceNs668
