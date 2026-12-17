module

public import Proofs.Galois.GaloisNumberFieldPlaceEq26
public import Proofs.Measure.MeasureNumberFieldPlaceEq6

@[expose] public section

namespace aux_sym_9833

open NumberField

variable {L : Type*} [Field L] [NumberField L]

omit [NumberField L] in
theorem mem_of_ideal_lem_62 {𝔪 : Ideal (𝓞 L)} {m : ℕ}
    (h : 𝔪 ∣ Ideal.span {(m : 𝓞 L)}) : (m : 𝓞 L) ∈ 𝔪 :=
  Ideal.le_of_dvd h (Ideal.subset_span rfl)

theorem of_ideal_prime_lem_6 {Q m : ℕ} (hQ : Q.Prime) {𝔓 : Ideal (𝓞 L)}
    (h_step_56202 : 𝔓 ∈ (Ideal.span {(Q : ℤ)}).primesOver (𝓞 L)) (hm : 0 < m) (h_step_40041 : m < Q) :
    (m : 𝓞 L) ∉ 𝔓 := by
  intro hmem
  have := h_step_56202.2
  have h := Ideal.over_def 𝔓 (Ideal.span {(Q : ℤ)})
  have hu : (m : ℤ) ∈ 𝔓.under ℤ := by
    rw [Ideal.under, Ideal.mem_comap, map_natCast]
    exact hmem
  rw [← h, Ideal.mem_span_singleton] at hu
  have := Int.le_of_dvd (by exact_mod_cast hm) hu
  omega

variable (L) in
theorem finrank_ideal_le_of_galois_lem_4 [IsGalois ℚ L] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ P ∈ primeDef_167 L, ∃ (𝔓 𝔪 : Ideal (𝓞 L)) (π : 𝓞 L),
      𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ Ideal.absNorm 𝔓 = P ∧
      Ideal.span {π} = 𝔓 * 𝔪 ∧ Ideal.absNorm 𝔪 ≤ ⌊C⌋₊ ∧
      𝔪 ∣ Ideal.span {((Nat.factorial ⌈C⌉₊ : ℕ) : 𝓞 L)} ∧
      ∀ σ : L →+* ℂ, c * (P : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ ‖σ (π : L)‖ ∧
        ‖σ (π : L)‖ ≤ C * (P : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  obtain ⟨c, C, hc, hC, h⟩ := aux_sym_9833.Field.finrank_ideal_ne_zero_lem_2 L
  refine ⟨c, C, hc, hC, fun P hP => ?_⟩
  have hPp : P.Prime := hP.1
  have := of_prime_lem_68 hPp
  obtain ⟨𝔓, h_step_56202⟩ : ((Ideal.span {(P : ℤ)}).primesOver (𝓞 L)).Nonempty :=
    Set.nonempty_coe_sort.mp inferInstance
  have hn := (ideal_eq_lem_17 hP h_step_56202).1
  obtain ⟨π, -, -, hσ, 𝔪, h_step_26873, hnorm, hdvd⟩ := h 𝔓 (ne_of_ideal_prime_lem hPp h_step_56202)
  refine ⟨𝔓, 𝔪, π, h_step_56202, hn, h_step_26873, Nat.le_floor hnorm, hdvd, fun σ => ?_⟩
  rw [← hn]
  exact hσ σ

end aux_sym_9833
