module

public import Proofs.ArtinGalois.AnalyticZeroFreeIdealNormIdealPart2
public import Proofs.WittSubspace.FieldInfPlaceIdealPart2

@[expose] public section

namespace AnalyticZeroFree

open NumberField

variable {L : Type*} [Field L] [NumberField L]

omit [NumberField L] in
theorem artin_galois_mem_of_ideal_lem_38 {𝔪 : Ideal (𝓞 L)} {m : ℕ}
    (h : 𝔪 ∣ Ideal.span {(m : 𝓞 L)}) : (m : 𝓞 L) ∈ 𝔪 :=
  Ideal.le_of_dvd h (Ideal.subset_span rfl)

theorem artin_galois_prop_of_ideal_prime_lem_6 {Q m : ℕ} (hQ : Q.Prime) {𝔓 : Ideal (𝓞 L)}
    (h_step_hyp_63464 : 𝔓 ∈ (Ideal.span {(Q : ℤ)}).primesOver (𝓞 L)) (hm : 0 < m) (h_le_hyp_11174 : m < Q) :
    (m : 𝓞 L) ∉ 𝔓 := by
  intro hmem
  have := h_step_hyp_63464.2
  have h := Ideal.over_def 𝔓 (Ideal.span {(Q : ℤ)})
  have hu : (m : ℤ) ∈ 𝔓.under ℤ := by
    rw [Ideal.under, Ideal.mem_comap, map_natCast]
    exact hmem
  rw [← h, Ideal.mem_span_singleton] at hu
  have := Int.le_of_dvd (by exact_mod_cast hm) hu
  omega

variable (L) in
theorem artin_galois_prop_of_galois_ideal_norm_lem [IsGalois ℚ L] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ P ∈ primeAbsDef_8 L, ∃ (𝔓 𝔪 : Ideal (𝓞 L)) (π : 𝓞 L),
      𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ Ideal.absNorm 𝔓 = P ∧
      Ideal.span {π} = 𝔓 * 𝔪 ∧ Ideal.absNorm 𝔪 ≤ ⌊C⌋₊ ∧
      𝔪 ∣ Ideal.span {((Nat.factorial ⌈C⌉₊ : ℕ) : 𝓞 L)} ∧
      ∀ σ : L →+* ℂ, c * (P : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ ‖σ (π : L)‖ ∧
        ‖σ (π : L)‖ ≤ C * (P : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  obtain ⟨c, C, hc, hC, h⟩ := AnalyticZeroFree.Field.ideal_norm_ideal_le_lem_4 L
  refine ⟨c, C, hc, hC, fun P hP => ?_⟩
  have hPp : P.Prime := hP.1
  have := prime_eq_lem_114 hPp
  obtain ⟨𝔓, h_step_hyp_63464⟩ : ((Ideal.span {(P : ℤ)}).primesOver (𝓞 L)).Nonempty :=
    Set.nonempty_coe_sort.mp inferInstance
  have hn := (ideal_norm_ideal_discr_dvd_lem hP h_step_hyp_63464).1
  obtain ⟨π, -, -, hσ, 𝔪, h_mem_hyp_2074, hnorm, hdvd⟩ := h 𝔓 (artin_galois_ne_of_ideal_prime_lem hPp h_step_hyp_63464)
  refine ⟨𝔓, 𝔪, π, h_step_hyp_63464, hn, h_mem_hyp_2074, Nat.le_floor hnorm, hdvd, fun σ => ?_⟩
  rw [← hn]
  exact hσ σ

end AnalyticZeroFree
