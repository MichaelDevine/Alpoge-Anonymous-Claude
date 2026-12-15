import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdeal
import Proofs.ArtinGalois.DeductionArtinGaloisLePart3

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem ideal_norm_ideal_log_le_lem :
    ∑ᶠ v ∈ IsPrimeSpectrumIdealAbsNePred K L, Real.log (Ideal.absNorm v.asIdeal) ≤
      2 / (Nat.card Gal(L/K) : ℝ) * discrLogAbsDef L := by
  classical
  have hfin := ideal_ne_lem_8 (K := K) (L := L)
  have hdvd := prod_mem_lem_186 (K := K) (L := L)
  set R := hfin.toFinset with hR
  set D := differentIdeal (𝓞 K) (𝓞 L) with hD
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  set n := Module.finrank K L with hn
  have hcard : (Nat.card Gal(L/K) : ℝ) = n := by
    rw [IsGalois.card_aut_eq_finrank]
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := Module.finrank_pos
    exact_mod_cast this
  have hfr : Module.finrank (𝓞 K) (𝓞 L) = n :=
    (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm
  have h_finrank_ne_zero_hyp_2 : D ≠ ⊥ := differentIdeal_ne_bot
  have h1 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  rw [Ideal.absNorm_algebraMap, map_prod, hfr, map_pow] at h1
  have h_lt_hyp_780 : 0 < Ideal.absNorm D := by
    rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact h_finrank_ne_zero_hyp_2
  have h2 := Nat.le_of_dvd (pow_pos h_lt_hyp_780 2) h1
  have h3 : Ideal.absNorm D ≤ (discr L).natAbs := by
    rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)]
    exact Nat.le_mul_of_pos_right _ (pow_pos (Int.natAbs_pos.mpr (discr_ne_zero K)) _)
  have core_arithmetic_eq_lem_15176 : ∀ v ∈ R, (1 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
    intro v _
    have : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hsum : ∑ v ∈ R, Real.log (Ideal.absNorm v.asIdeal) =
      Real.log (∏ v ∈ R, (Ideal.absNorm v.asIdeal : ℝ)) := by
    rw [Real.log_prod]
    intro v h_mem_hyp_3984
    exact (lt_of_lt_of_le one_pos (core_arithmetic_eq_lem_15176 v h_mem_hyp_3984)).ne'
  have h_prod_eq_hyp_18 : (1 : ℝ) ≤ ∏ v ∈ R, (Ideal.absNorm v.asIdeal : ℝ) :=
    Finset.one_le_prod₀ core_arithmetic_eq_lem_15176
  have h_le_hyp_7764 : (∏ v ∈ R, (Ideal.absNorm v.asIdeal : ℝ)) ^ n ≤ (Ideal.absNorm D : ℝ) ^ 2 := by
    exact_mod_cast h2
  have h_le_hyp_5952 : (Ideal.absNorm D : ℝ) ≤ |(discr L : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast h3
  have h_le_hyp_11776 : (0 : ℝ) < Ideal.absNorm D := by exact_mod_cast h_lt_hyp_780
  have h_log_hyp_282 : (n : ℝ) * Real.log (∏ v ∈ R, (Ideal.absNorm v.asIdeal : ℝ)) ≤
      2 * Real.log (Ideal.absNorm D : ℝ) := by
    have e1 := Real.log_pow (∏ v ∈ R, (Ideal.absNorm v.asIdeal : ℝ)) n
    have e2 : Real.log ((Ideal.absNorm D : ℝ) ^ 2) = 2 * Real.log (Ideal.absNorm D : ℝ) := by
      rw [Real.log_pow]
      norm_num
    rw [← e1, ← e2]
    exact Real.log_le_log (pow_pos (lt_of_lt_of_le one_pos h_prod_eq_hyp_18) _) h_le_hyp_7764
  have h_log_eq_hyp_6 : Real.log (Ideal.absNorm D : ℝ) ≤ discrLogAbsDef L :=
    Real.log_le_log h_le_hyp_11776 h_le_hyp_5952
  rw [hsum, hcard, div_mul_eq_mul_div, le_div_iff₀ hnpos]
  nlinarith

end

end ArtinGaloisNs2122
end Deduction
