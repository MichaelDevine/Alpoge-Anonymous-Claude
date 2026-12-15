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

variable {K : Type} [Field K] [NumberField K]

theorem witt_subspace_mem_of_ideal_lem_12 (S : Finset (Ideal (𝓞 K))) {n : ℕ} (hn : 0 < n) (β : Kˣ)
    (h : β ^ n ∈ ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4 K S) : β ∈ ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4 K S := by
  classical
  unfold ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4 at h ⊢
  simp only [Subgroup.mem_iInf] at h ⊢
  intro q hq
  have h_mem_hyp_2486 := h q hq
  obtain ⟨hqm, -⟩ := hq
  have coeff_ne_zero_of_val_lem : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hqm (RingOfIntegers.not_isField K)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨q, hqm.isPrime, coeff_ne_zero_of_val_lem⟩
  have h_le_hyp_120 : v.asIdeal = q := rfl
  have : q.IsPrime := hqm.isPrime
  rw [ArtinGaloisNs1706.WittSubspaceNs1036.artin_galois_mem_of_ideal_prime_lem_12] at h_mem_hyp_2486 ⊢
  obtain ⟨x, y, hx, hy, he, -⟩ := h_mem_hyp_2486
  have hvx : v.valuation K (algebraMap (𝓞 K) K x) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 hx
  have hvy : v.valuation K (algebraMap (𝓞 K) K y) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 hy
  have deriv_coeff_nat_deg_le_lem_6 : v.valuation K (β : K) ^ n = 1 := by
    have := congrArg (v.valuation K) he
    rw [map_mul, Units.val_pow_eq_pow_val, map_pow] at this
    have hx' : v.valuation K (x : K) = 1 := hvx
    have hy' : v.valuation K (y : K) = 1 := hvy
    rw [hx', hy', mul_one] at this
    exact this
  have core_arithmetic_le_lem_1142 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hv1 : v.valuation K (β : K) = 1 := by
    rcases lt_trichotomy (v.valuation K (β : K)) 1 with hlt | heq | hgt
    · exfalso
      have := pow_lt_one₀ zero_le hlt core_arithmetic_le_lem_1142
      rw [deriv_coeff_nat_deg_le_lem_6] at this
      exact lt_irrefl _ this
    · exact heq
    · exfalso
      have := one_lt_pow₀ hgt core_arithmetic_le_lem_1142
      rw [deriv_coeff_nat_deg_le_lem_6] at this
      exact lt_irrefl _ this
  obtain ⟨a, d, matrix_det_le_of_cont_lem⟩ :=
    IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v (β : K) hv1.le
  have h_step_hyp_42908 : v.valuation K (algebraMap (𝓞 K) K (d : 𝓞 K)) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 d.2
  have hav : v.valuation K (algebraMap (𝓞 K) K a) = 1 := by
    rw [← matrix_det_le_of_cont_lem, map_mul, hv1, h_step_hyp_42908, mul_one]
  have ha : a ∉ q :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).1 hav
  refine ⟨a, d, ha, d.2, matrix_det_le_of_cont_lem, ?_⟩
  simp

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640
