module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField9

@[expose] public section

namespace AuxNs3019.AuxNs4284

open aux_sym_4157 IsDedekindDomain NumberField WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma eq_zero_of_weierstrass_lem_7 {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hint : AuxNs5239 v W) (h : v.valuation F W.Δ = 1) : aux_sym_708 v W = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, by
    simp only [DivAtInternal, h, not_le, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega⟩)

private lemma log_iff_lem_5 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (n : ℕ) :
    ¬ DivAtInternal v x n ↔ -(n : ℤ) < WithZero.log (v.valuation F x) := by
  rw [DivAtInternal, not_le, WithZero.lt_log_iff_exp_lt ((Valuation.ne_zero_iff _).2 hx)]

private lemma exists_of_weierstrass_lem_2 {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) (hint : AuxNs5239 v W) :
    {n : ℕ | ∃ W', IsModelAtInternal v W W' ∧ ¬ DivAtInternal v W'.Δ (n + 1)}.Nonempty := by
  refine ⟨(-WithZero.log (v.valuation F W.Δ)).toNat, W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, ?_⟩
  rw [log_iff_lem_5 hΔ]
  omega

theorem aux_lem_17301 : weierstrassNumberFieldDef_14 := by
  intro F _ _ v W hΔ hint h
  rcases h with h | h
  · simp [aux_sym_164, eq_zero_of_weierstrass_lem_7 hint h]
  by_cases hm : aux_sym_708 v W = 0
  · simp [aux_sym_164, hm]
  obtain ⟨W', ⟨⟨C, rfl⟩, hint'⟩, h_step_49070⟩ : aux_sym_708 v W ∈
      {n : ℕ | ∃ W', IsModelAtInternal v W W' ∧ ¬ DivAtInternal v W'.Δ (n + 1)} :=
    Nat.sInf_mem (exists_of_weierstrass_lem_2 hΔ hint)
  have hc₄ : ¬ DivAtInternal v (C • W).c₄ 1 := by
    intro aux_sym_2075
    have hu : v.valuation F ((C.u⁻¹ : Fˣ) : F) ≠ 0 := (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
    have h_step_39194 : v.valuation F W.Δ ≠ 0 := (Valuation.ne_zero_iff _).2 hΔ
    rw [DivAtInternal, variableChange_c₄, map_mul, map_pow, h, mul_one,
      ← WithZero.log_le_iff_le_exp (pow_ne_zero _ hu), WithZero.log_pow] at aux_sym_2075
    rw [variableChange_Δ, log_iff_lem_5 (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ),
      map_mul, map_pow, WithZero.log_mul (pow_ne_zero _ hu) h_step_39194, WithZero.log_pow] at h_step_49070
    have hle : aux_sym_708 v W ≤ aux_sym_708 v W - 1 := Nat.sInf_le
      ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, by
        rw [log_iff_lem_5 hΔ]
        simp only [nsmul_eq_mul] at aux_sym_2075 h_step_49070
        omega⟩
    omega
  have hex : ∃ W', IsModelAtInternal v W W' ∧ ¬ DivAtInternal v W'.Δ (aux_sym_708 v W + 1) ∧ ¬ DivAtInternal v W'.c₄ 1 :=
    ⟨C • W, ⟨⟨C, rfl⟩, hint'⟩, h_step_49070, hc₄⟩
  simp [aux_sym_164, hm, hex]

end AuxNs3019.AuxNs4284
