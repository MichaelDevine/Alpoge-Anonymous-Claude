module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Measure.MeasurableMeasureIntegrable76

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.GaloisNumberFieldNs63

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_of_alg_hom_lem_33 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}
    (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105) (p : R.supp) {κ : Type} [Fintype κ]
    {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ} (h : (R.L' p).AlgHomExpLogStruct AuxStruct101.a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ)
    (hf : (R.L' p).flat AuxStruct101.a₀ (S k) τ j ≠ 0) : (R.L' p).expDef_32 j ≤ AuxStruct101.a₀ := by
  set E := R.L' p with hE
  have hη := E.g.fld_2681
  have hβ := E.g.fld_2271
  have hN := E.fld_1473
  have ha0 : 0 < AuxStruct101.a₀ := h.fld_1948
  set μ := E.expDef_32 j * Real.exp E.auxDef_5233 with hμ
  have h_step_21465 : μ ∈ E.aux_sym_3794 j := AuxNs5117.exp_mem_lem_8 E j
  have hμ0 : 0 < μ := mul_pos (mul_pos hβ (Real.exp_pos _)) (Real.exp_pos _)
  have hS : S k τ (Real.log (AuxStruct101.a₀ / μ)) ≠ 0 := by
    have h1 : 1 ≤ sInf ((fun ν => S k τ (Real.log (AuxStruct101.a₀ / ν))) '' E.aux_sym_3794 j) := by
      by_contra hlt
      push_neg at hlt
      exact hf (Nat.floor_eq_zero.mpr hlt)
    have hbdd : BddBelow ((fun ν => S k τ (Real.log (AuxStruct101.a₀ / ν))) '' E.aux_sym_3794 j) :=
      ⟨0, by rintro _ ⟨ν, -, rfl⟩; exact h.nonneg k τ _⟩
    have h2 : sInf ((fun ν => S k τ (Real.log (AuxStruct101.a₀ / ν))) '' E.aux_sym_3794 j) ≤ S k τ (Real.log (AuxStruct101.a₀ / μ)) :=
      csInf_le hbdd ⟨μ, h_step_21465, rfl⟩
    intro h0
    rw [h0] at h2
    linarith
  obtain ⟨-, hsupp⟩ := h.supp k τ _ hS
  have aux_sym_4200 : AuxStruct101.a₀ * Real.exp (-Real.log (AuxStruct101.a₀ / μ)) = μ := by
    have h_step_27332 : AuxStruct101.a₀ ≠ 0 := ha0.ne'
    have h_step_20868 : μ ≠ 0 := hμ0.ne'
    rw [Real.exp_neg, Real.exp_log (div_pos ha0 hμ0)]
    field_simp
  rw [aux_sym_4200] at hsupp
  have hk : j + 1 ≤ E.aux_sym_7328 - E.m₁ := by
    have h4 : Real.exp ((j : ℝ) * E.N₁ * E.g.η + E.auxDef_5233) ≤ Real.exp (((E.aux_sym_7328 - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := by
      have h3 : E.g.β * Real.exp ((j : ℝ) * E.N₁ * E.g.η + E.auxDef_5233) ≤
          E.g.β * Real.exp (((E.aux_sym_7328 - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := by
        rw [Real.exp_add, ← mul_assoc]
        exact hsupp
      exact le_of_mul_le_mul_left h3 hβ
    rw [Real.exp_le_exp] at h4
    have hl : E.auxDef_5233 = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
    rw [hl] at h4
    have h5 : ((j : ℝ) * E.N₁ + (E.N₁ - 1)) * E.g.η ≤ (((E.aux_sym_7328 - E.m₁ : ℕ) : ℝ) * E.N₁) * E.g.η := by
      linarith
    have aux_sym_10106 := le_of_mul_le_mul_right h5 hη
    by_contra hlt
    push_neg at hlt
    have h7 : ((E.aux_sym_7328 - E.m₁ : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    have hN' : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast hN
    nlinarith [mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ E.N₁)]
  have h_step_35353 : (j : ℝ) ≤ (E.aux_sym_7328 : ℝ) - 1 - E.m₁ := by
    have h_step_21241 : j + 1 + E.m₁ ≤ E.aux_sym_7328 := by omega
    have h_step_256 : ((j + 1 + E.m₁ : ℕ) : ℝ) ≤ E.aux_sym_7328 := by exact_mod_cast h_step_21241
    push_cast at h_step_256
    linarith
  have aux_sym_6804 : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have h_step_37646 : E.g.β = R.β := R.fld_551 p.1 p.2
  have hmono : E.expDef_32 j ≤ E.g.β * Real.exp (((E.aux_sym_7328 : ℝ) - 1 - E.m₁) * E.N₁ * E.g.η) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_35353 aux_sym_6804) hη.le)) hβ.le
  have htop : E.g.β * Real.exp (((E.aux_sym_7328 : ℝ) - 1 - E.m₁) * E.N₁ * E.g.η) < AuxStruct101.h * AuxStruct101.x := by
    rw [h_step_37646]
    exact R.exp_fld_5 p.1 p.2
  have ha : AuxStruct101.a₀ = AuxStruct101.h * AuxStruct101.x := rfl
  rw [ha]
  exact (hmono.trans_lt htop).le

end aux_sym_10207.GaloisNumberFieldNs63
