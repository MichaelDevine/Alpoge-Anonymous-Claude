module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesPrimeSpectrumIdeal
public import Proofs.ArtinGalois.CoreArithmeticNs70ArtinGaloisPrimePart3
public import Proofs.AbelianHeights.ArtinGaloisNs1190IdealNormIdeal
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs1190

open NumberField IsDedekindDomain

theorem artin_galois_eq_of_prime_spectrum_ideal_lem_24 {K : Type} [Field K] [NumberField K] {w : HeightOneSpectrum (𝓞 K)}
    {v v' : HeightOneSpectrum (𝓞 ℚ)}
    (h : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal)
    (h' : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v'.asIdeal) : v = v' :=
  HeightOneSpectrum.ext (h.symm.trans h')

theorem ideal_norm_ideal_le_of_prime_spectrum_lem_6 {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
    (p : HeightOneSpectrum (𝓞 ℚ)) (h : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal) :
    ∃ f : ℕ, 1 ≤ f ∧ Ideal.absNorm w.asIdeal = Ideal.absNorm p.asIdeal ^ f := by
  haveI : w.asIdeal.LiesOver p.asIdeal := ⟨h.symm⟩
  have hN := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal p.asIdeal p.isPrime p.ne_bot
  refine ⟨_, ?_, hN⟩
  rcases Nat.eq_zero_or_pos (p.asIdeal.inertiaDeg' w.asIdeal) with h0 | h0
  · have h2 := ideal_norm_ideal_le_of_fin_place_lem_14 w
    rw [hN, h0, pow_zero] at h2
    omega
  · exact h0

theorem artin_galois_eq_lem_4566 (a b j n : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a ^ (j + 1) = b ^ (n + 1))
    (x s : ℂ) :
    ((n + 1 : ℕ) : ℂ) * (x / ((j + 1 : ℕ) : ℂ)) * Complex.log (b : ℂ) *
        (b : ℂ) ^ (-(((n : ℂ) + 1) * s)) =
      x * Complex.log (a : ℂ) * (a : ℂ) ^ (-(((j : ℂ) + 1) * s)) := by
  have hR : ((j : ℝ) + 1) * Real.log a = ((n : ℝ) + 1) * Real.log b := by
    have h := congrArg (fun m : ℕ => Real.log (m : ℝ)) hab
    simp only [Nat.cast_pow, Real.log_pow] at h
    push_cast at h
    exact h
  have diff_on_diff_exists_lem_8 : ((j : ℂ) + 1) * Complex.log (a : ℂ) = ((n : ℂ) + 1) * Complex.log (b : ℂ) := by
    rw [← Complex.ofReal_natCast a, ← Complex.ofReal_natCast b,
      ← Complex.ofReal_log (Nat.cast_nonneg a), ← Complex.ofReal_log (Nat.cast_nonneg b)]
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hR
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have polynomial_rings_eq_lem_496 : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hj : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero polynomial_rings_eq_lem_496]
  have matrix_linear_eq_lem_5150 : Complex.log (b : ℂ) * (-(((n : ℂ) + 1) * s)) =
      Complex.log (a : ℂ) * (-(((j : ℂ) + 1) * s)) := by
    linear_combination s * diff_on_diff_exists_lem_8
  rw [matrix_linear_eq_lem_5150]
  push_cast
  have hla : Complex.log (a : ℂ) = ((n : ℂ) + 1) * Complex.log (b : ℂ) / ((j : ℂ) + 1) := by
    rw [eq_div_iff hj]
    linear_combination diff_on_diff_exists_lem_8
  rw [hla]
  field_simp

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

open scoped Classical in
theorem artin_galois_prop_of_prime_spectrum_galois_lem_6 {K : Type} [Field K] [NumberField K] [Algebra K M] [IsGalois K M]
    (φ : Gal(M/K) → ℂ) (B : Set (HeightOneSpectrum (𝓞 ℚ))) {s t : ℂ}
    (ht : HasSum (fun polynomialRingsDef_892 : HeightOneSpectrum (𝓞 K) × ℕ =>
      if ∃ v ∈ B, polynomialRingsDef_892.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal then
        sumPrimeSpectrumDef φ polynomialRingsDef_892.1 (polynomialRingsDef_892.2 + 1) * Complex.log (Ideal.absNorm polynomialRingsDef_892.1.asIdeal : ℂ) *
          (Ideal.absNorm polynomialRingsDef_892.1.asIdeal : ℂ) ^ (-(((polynomialRingsDef_892.2 : ℂ) + 1) * s))
      else 0) t) :
    HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      if vj.1 ∈ B then
        sumPrimeSpectrumDef (K := ℚ) (combinatorics_graph_prop_lem_596 (artinGaloisDef_436 K M) (galoisDef_2 φ)) vj.1 (vj.2 + 1) *
          Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
          (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
      else 0) t := by
  rcases isEmpty_or_nonempty (HeightOneSpectrum (𝓞 ℚ)) with hE | coeff_ne_zero_of_val_lem
  · have h0 : t = 0 := by
      refine ht.unique ?_
      convert hasSum_zero with polynomialRingsDef_892
      rw [if_neg]
      rintro ⟨v, _, _⟩
      exact hE.false v
    rw [h0]
    exact hasSum_empty
  let p0 : HeightOneSpectrum (𝓞 ℚ) := Classical.arbitrary _
  let π : HeightOneSpectrum (𝓞 K) × ℕ → HeightOneSpectrum (𝓞 ℚ) × ℕ := fun polynomialRingsDef_892 =>
    if h : ∃ v : HeightOneSpectrum (𝓞 ℚ), polynomialRingsDef_892.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal
    then (h.choose, Nat.log (Ideal.absNorm h.choose.asIdeal) (Ideal.absNorm polynomialRingsDef_892.1.asIdeal ^ (polynomialRingsDef_892.2 + 1)) - 1)
    else (p0, 0)
  have key := ht.tsum_fiberwise π
  convert key using 1
  funext c
  obtain ⟨p, n⟩ := c
  dsimp only
  have hp2 : 2 ≤ Ideal.absNorm p.asIdeal := ideal_norm_ideal_le_of_fin_place_lem_14 p
  let F' : Set (HeightOneSpectrum (𝓞 K) × ℕ) := {b |
    b.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧
      Ideal.absNorm b.1.asIdeal ^ (b.2 + 1) = Ideal.absNorm p.asIdeal ^ (n + 1)}
  have val_fld_2436 : ∀ b ∈ F', π b = (p, n) := by
    rintro ⟨w, j⟩ ⟨hwp, hN⟩
    have h : ∃ v : HeightOneSpectrum (𝓞 ℚ),
        w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal := ⟨p, hwp⟩
    have hc : h.choose = p := artin_galois_eq_of_prime_spectrum_ideal_lem_24 h.choose_spec hwp
    simp only [π, dif_pos h, hc]
    rw [hN, Nat.log_pow (by omega)]
    simp
  have hB1 : ∀ b : HeightOneSpectrum (𝓞 K) × ℕ, π b = (p, n) → ∀ v : HeightOneSpectrum (𝓞 ℚ),
      b.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal → b ∈ F' := by
    rintro ⟨w, j⟩ hπ v core_arithmetic_eq_lem_15176
    have h : ∃ v : HeightOneSpectrum (𝓞 ℚ),
        w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal := ⟨v, core_arithmetic_eq_lem_15176⟩
    simp only [π, dif_pos h, Prod.mk.injEq] at hπ
    obtain ⟨hc, hn⟩ := hπ
    have hwp : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal := by
      rw [← hc]
      exact h.choose_spec
    obtain ⟨f, hf1, hf⟩ := ideal_norm_ideal_le_of_prime_spectrum_lem_6 w p hwp
    rw [hc, hf, ← pow_mul, Nat.log_pow (by omega)] at hn
    refine ⟨hwp, ?_⟩
    dsimp only
    rw [hf, ← pow_mul]
    congr 1
    have : 1 ≤ f * (j + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hfin : F'.Finite := by
    have hA := abs_finite_lem_12 (K := K) (Set.finite_singleton p)
    refine (hA.prod (Set.finite_Iio (n + 1))).subset ?_
    rintro ⟨w, j⟩ ⟨hwp, hN⟩
    refine ⟨⟨p, rfl, hwp⟩, ?_⟩
    obtain ⟨f, hf1, hf⟩ := ideal_norm_ideal_le_of_prime_spectrum_lem_6 w p hwp
    dsimp only at hN
    rw [hf, ← pow_mul] at hN
    have := Nat.pow_right_injective hp2 hN
    simp only [Set.mem_Iio]
    nlinarith
  let T : HeightOneSpectrum (𝓞 K) × ℕ → ℂ := fun polynomialRingsDef_892 =>
    sumPrimeSpectrumDef φ polynomialRingsDef_892.1 (polynomialRingsDef_892.2 + 1) * Complex.log (Ideal.absNorm polynomialRingsDef_892.1.asIdeal : ℂ) *
      (Ideal.absNorm polynomialRingsDef_892.1.asIdeal : ℂ) ^ (-(((polynomialRingsDef_892.2 : ℂ) + 1) * s))
  have hind : ∀ b : HeightOneSpectrum (𝓞 K) × ℕ,
      Set.indicator (π ⁻¹' {(p, n)}) (fun polynomialRingsDef_892 : HeightOneSpectrum (𝓞 K) × ℕ =>
        if ∃ v ∈ B, polynomialRingsDef_892.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal then T polynomialRingsDef_892 else 0) b =
      Set.indicator F' (fun polynomialRingsDef_892 => if p ∈ B then T polynomialRingsDef_892 else 0) b := by
    intro b
    by_cases hb : b ∈ F'
    · have h_ne_zero_hyp_788 : b ∈ π ⁻¹' {(p, n)} := Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (val_fld_2436 b hb))
      rw [Set.indicator_of_mem h_ne_zero_hyp_788, Set.indicator_of_mem hb]
      by_cases h_step_hyp_24618 : p ∈ B
      · rw [if_pos ⟨p, h_step_hyp_24618, hb.1⟩, if_pos h_step_hyp_24618]
      · rw [if_neg h_step_hyp_24618, if_neg]
        rintro ⟨v, h_step_hyp_54058, core_arithmetic_eq_lem_15176⟩
        rw [artin_galois_eq_of_prime_spectrum_ideal_lem_24 core_arithmetic_eq_lem_15176 hb.1] at h_step_hyp_54058
        exact h_step_hyp_24618 h_step_hyp_54058
    · rw [Set.indicator_of_notMem hb]
      by_cases h_ne_zero_hyp_788 : b ∈ π ⁻¹' {(p, n)}
      · rw [Set.indicator_of_mem h_ne_zero_hyp_788, if_neg]
        rintro ⟨v, _, core_arithmetic_eq_lem_15176⟩
        exact hb (hB1 b h_ne_zero_hyp_788 v core_arithmetic_eq_lem_15176)
      · exact Set.indicator_of_notMem h_ne_zero_hyp_788 _
  symm
  refine ((tsum_subtype (π ⁻¹' {(p, n)}) (fun polynomialRingsDef_892 : HeightOneSpectrum (𝓞 K) × ℕ =>
    if ∃ v ∈ B, polynomialRingsDef_892.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal then T polynomialRingsDef_892 else 0)).trans
    ((tsum_congr hind).trans ?_))
  rw [tsum_eq_finsum (hfin.subset Set.support_indicator_subset), ← finsum_mem_def]
  by_cases h_step_hyp_24618 : p ∈ B
  swap
  · simp [h_step_hyp_24618]
  simp only [h_step_hyp_24618, if_true]
  have core_arithmetic_le_lem_1142 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hL := (div_eq_iff core_arithmetic_le_lem_1142).mp (artin_galois_prop_of_prime_spectrum_galois_lem_4 φ p (n + 1) (by omega))
  rw [hL]
  have hbij : Set.BijOn (fun b : HeightOneSpectrum (𝓞 K) × ℕ => (b.1, b.2 + 1)) F'
      {vj : HeightOneSpectrum (𝓞 K) × ℕ | vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧
        1 ≤ vj.2 ∧ Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ (n + 1)} := by
    refine ⟨fun b hb => ⟨hb.1, Nat.le_add_left 1 b.2, hb.2⟩, fun b _ b' _ h => ?_,
      fun vj h_eq_zero_hyp_56 => ⟨(vj.1, vj.2 - 1), ⟨h_eq_zero_hyp_56.1, ?_⟩, ?_⟩⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
    · dsimp only
      rw [Nat.sub_add_cancel h_eq_zero_hyp_56.2.1]
      exact h_eq_zero_hyp_56.2.2
    · dsimp only
      rw [Nat.sub_add_cancel h_eq_zero_hyp_56.2.1]
  have core_arithmetic_eq_of_has_deriv_lem_2 : (∑ᶠ (vj : HeightOneSpectrum (𝓞 K) × ℕ)
        (_ : vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
          Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ (n + 1)),
        sumPrimeSpectrumDef φ vj.1 vj.2 / (vj.2 : ℂ)) =
      ∑ᶠ b ∈ F', sumPrimeSpectrumDef φ b.1 (b.2 + 1) / ((b.2 + 1 : ℕ) : ℂ) :=
    (finsum_mem_eq_of_bijOn (fun b : HeightOneSpectrum (𝓞 K) × ℕ => (b.1, b.2 + 1)) hbij
      (fun b _ => rfl)).symm
  rw [core_arithmetic_eq_of_has_deriv_lem_2, finsum_mem_mul, finsum_mem_mul, finsum_mem_mul]
  refine finsum_mem_congr rfl (fun b hb => ?_)
  have h_abs_hyp_36 := artin_galois_eq_lem_4566 (Ideal.absNorm b.1.asIdeal) (Ideal.absNorm p.asIdeal) b.2 n
    (ideal_norm_ideal_le_of_fin_place_lem_14 _) hp2 hb.2 (sumPrimeSpectrumDef φ b.1 (b.2 + 1)) s
  simp only [T]
  rw [← h_abs_hyp_36]
  ring

end ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs1190
