module

public import Proofs.ArtinGalois.AbelianHeightsNs352ArtinGalois574

@[expose] public section

namespace Corollaries.AbelianHeightsNs352

open AbcStatement IsDedekindDomain NumberField WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma abelian_heights_eq_zero_of_prime_spectrum_val_lem_4 {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hint : IntegralAt v W) (h : v.valuation F W.Δ = 1) : minDiscOrd v W = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, by
    simp only [DivAt, h, not_le, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega⟩)

private lemma val_iff_of_prime_spectrum_lem_40 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (n : ℕ) :
    ¬ DivAt v x n ↔ -(n : ℤ) < WithZero.log (v.valuation F x) := by
  rw [DivAt, not_le, WithZero.lt_log_iff_exp_lt ((Valuation.ne_zero_iff _).2 hx)]

private lemma abs_exists_of_prime_spectrum_lem {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) (hint : IntegralAt v W) :
    {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)}.Nonempty := by
  refine ⟨(-WithZero.log (v.valuation F W.Δ)).toNat, W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, ?_⟩
  rw [val_iff_of_prime_spectrum_lem_40 hΔ]
  omega

theorem abs_exists_lem_296 : PrimeSpectrumValStruct12 := by
  intro F _ _ v W hΔ hint h
  rcases h with h | h
  · simp [condExp, abelian_heights_eq_zero_of_prime_spectrum_val_lem_4 hint h]
  by_cases hm : minDiscOrd v W = 0
  · simp [condExp, hm]
  obtain ⟨W', ⟨⟨C, rfl⟩, hint'⟩, h_step_hyp_55418⟩ : minDiscOrd v W ∈
      {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)} :=
    Nat.sInf_mem (abs_exists_of_prime_spectrum_lem hΔ hint)
  have hc₄ : ¬ DivAt v (C • W).c₄ 1 := by
    intro log_height_le_lem_26
    have hu : v.valuation F ((C.u⁻¹ : Fˣ) : F) ≠ 0 := (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
    have h_step_hyp_44362 : v.valuation F W.Δ ≠ 0 := (Valuation.ne_zero_iff _).2 hΔ
    rw [DivAt, variableChange_c₄, map_mul, map_pow, h, mul_one,
      ← WithZero.log_le_iff_le_exp (pow_ne_zero _ hu), WithZero.log_pow] at log_height_le_lem_26
    rw [variableChange_Δ, val_iff_of_prime_spectrum_lem_40 (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ),
      map_mul, map_pow, WithZero.log_mul (pow_ne_zero _ hu) h_step_hyp_44362, WithZero.log_pow] at h_step_hyp_55418
    have hle : minDiscOrd v W ≤ minDiscOrd v W - 1 := Nat.sInf_le
      ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, by
        rw [val_iff_of_prime_spectrum_lem_40 hΔ]
        simp only [nsmul_eq_mul] at log_height_le_lem_26 h_step_hyp_55418
        omega⟩
    omega
  have hex : ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) ∧ ¬ DivAt v W'.c₄ 1 :=
    ⟨C • W, ⟨⟨C, rfl⟩, hint'⟩, h_step_hyp_55418, hc₄⟩
  simp [condExp, hm, hex]

end Corollaries.AbelianHeightsNs352
