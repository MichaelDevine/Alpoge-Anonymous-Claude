module

public import Proofs.ArtinGalois.AnalyticZeroFreeArtinGaloisMem
public import Proofs.WittSubspace.AnalyticZeroFreeInfPlace32

@[expose] public section

namespace AnalyticZeroFree.CoreArithmeticNs198

open NumberField

variable {L : Type*} [Field L] [NumberField L]

theorem core_arithmetic_mem_of_ideal_lem_6 {𝔓 𝔪 : Ideal (𝓞 L)} {π : 𝓞 L} (h : Ideal.span {π} = 𝔓 * 𝔪) :
    π ∈ 𝔓 := by
  have hle : Ideal.span {π} ≤ 𝔓 := h ▸ (Ideal.mul_le_left : 𝔓 * 𝔪 ≤ 𝔓)
  exact (Ideal.span_singleton_le_iff_mem 𝔓).mp hle

theorem core_arithmetic_prop_of_ideal_prime_lem_10 {P m₀ : ℕ} (hP : P.Prime) (hm : 0 < m₀) (h_eq_hyp_7688 : m₀ < P)
    {𝔓 𝔪 : Ideal (𝓞 L)} {π : 𝓞 L} (h_step_hyp_63464 : 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L))
    (h : Ideal.span {π} = 𝔓 * 𝔪) (h_step_hyp_60104 : 𝔪 ∣ Ideal.span {(m₀ : 𝓞 L)}) : π ∉ 𝔓 ^ 2 := by
  intro hπ
  have coeff_ne_zero_of_val_lem : 𝔓 ≠ ⊥ := artin_galois_ne_of_ideal_prime_lem hP h_step_hyp_63464
  have h1 : 𝔓 ^ 2 ∣ 𝔓 * 𝔪 := by
    rw [Ideal.dvd_iff_le, ← h, Ideal.span_le, Set.singleton_subset_iff]
    exact hπ
  rw [pow_two, mul_dvd_mul_iff_left coeff_ne_zero_of_val_lem] at h1
  exact artin_galois_prop_of_ideal_prime_lem_6 hP h_step_hyp_63464 hm h_eq_hyp_7688 (Ideal.le_of_dvd h1 (artin_galois_mem_of_ideal_lem_38 h_step_hyp_60104))

theorem core_arithmetic_prop_of_ideal_norm_ideal_lem {P Q m₀ : ℕ} (hP : P.Prime) (hQ : Q.Prime) (hm : 0 < m₀)
    (h_eq_hyp_7688 : m₀ < P) (hPQ : P ≠ Q) {𝔓 𝔔 𝔪 : Ideal (𝓞 L)} {H : 𝓞 L}
    (h_step_hyp_63464 : 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)) (h_ideal_norm_ideal_hyp_8 : Ideal.absNorm 𝔓 = P)
    (h_prime_hyp_20 : 𝔔.IsPrime) (h_ideal_norm_ideal_hyp_16 : Ideal.absNorm 𝔔 = Q) (h : Ideal.span {H} = 𝔔 * 𝔪)
    (h_step_hyp_60104 : 𝔪 ∣ Ideal.span {(m₀ : 𝓞 L)}) : H ∉ 𝔓 := by
  intro hH
  have hp : 𝔓.IsPrime := h_step_hyp_63464.1
  have hle : 𝔔 * 𝔪 ≤ 𝔓 := by
    rw [← h, Ideal.span_le, Set.singleton_subset_iff]
    exact hH
  rcases hp.mul_le.mp hle with h1 | h1
  · have h_ne_zero_hyp_604 : 𝔔 ≠ ⊥ := by
      rintro rfl
      rw [Ideal.absNorm_bot] at h_ideal_norm_ideal_hyp_16
      exact hQ.ne_zero h_ideal_norm_ideal_hyp_16.symm
    have heq : 𝔔 = 𝔓 := (h_prime_hyp_20.isMaximal h_ne_zero_hyp_604).eq_of_le hp.ne_top h1
    rw [heq, h_ideal_norm_ideal_hyp_8] at h_ideal_norm_ideal_hyp_16
    exact hPQ h_ideal_norm_ideal_hyp_16
  · exact artin_galois_prop_of_ideal_prime_lem_6 hP h_step_hyp_63464 hm h_eq_hyp_7688 (h1 (artin_galois_mem_of_ideal_lem_38 h_step_hyp_60104))

theorem core_arithmetic_mem_of_ideal_lem_10 {m₀ : ℕ} {𝔔 𝔪 : Ideal (𝓞 L)} {H : 𝓞 L}
    (h : Ideal.span {H} = 𝔔 * 𝔪) (h_step_hyp_60104 : 𝔪 ∣ Ideal.span {(m₀ : 𝓞 L)}) :
    ∀ x ∈ 𝔔, H ∣ (m₀ : 𝓞 L) * x := by
  intro x hx
  rw [← Ideal.mem_span_singleton, h, mul_comm 𝔔 𝔪]
  exact Ideal.mul_mem_mul (artin_galois_mem_of_ideal_lem_38 h_step_hyp_60104) hx

theorem core_arithmetic_le_of_ideal_lem_6 {m₀ : ℕ} (hm : 0 < m₀) {π H : 𝓞 L} {t : ℝ}
    (hq : Ideal.Quotient.mk (Ideal.span {(m₀ : 𝓞 L)}) π =
      Ideal.Quotient.mk (Ideal.span {(m₀ : 𝓞 L)}) H)
    (hh : house ((π - H : 𝓞 L) : L) ≤ m₀ * t) :
    ∃ w : 𝓞 L, π = H + m₀ * w ∧ house (w : L) ≤ t := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hq
  obtain ⟨w, hw⟩ := hq
  refine ⟨w, by rw [← hw]; ring, ?_⟩
  have hm' : (0 : ℝ) < m₀ := by exact_mod_cast hm
  have ht : 0 ≤ t := (mul_nonneg_iff_of_pos_left hm').mp ((house_nonneg _).trans hh)
  rw [AnalyticZeroFree.norm_le_lem_936 ht]
  intro φ
  have h2 := (AnalyticZeroFree.norm_le_lem_936 (by positivity)).mp hh φ
  rw [hw] at h2
  push_cast at h2
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h2
  exact le_of_mul_le_mul_left h2 hm'

end AnalyticZeroFree.CoreArithmeticNs198
