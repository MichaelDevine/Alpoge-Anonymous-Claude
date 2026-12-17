module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodExp9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs386

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem log_nnreal_le_lem_43 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → aux_sym_2427} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_27043 : ℝ}
    (κ : ℝ≥0),
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AuxNs149 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → AuxNs207.AuxStruct74 S S₁ h_step_27043 → κ * R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → κ * D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ κ → κ ≤ 100 → (∀ α j k, κ * P α j k ≤ 1) →
    ∀ s : AuxStruct23 w sc h η P q D R o ε,
      ∃ s' : AuxStruct23 w sc h η (nnrealDef_179 κ P) q (κ * D + S₁ ^ 6 * Real.log S) (κ * R + h_step_27043) (κ * o + h_step_27043)
          (κ * ε + o₁ sc),
        s'.y = s.y.smul κ ∧ ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) s.y lo U δ →
          aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_179 κ P)) s'.y lo (U - 10 * Real.log sc.T) (κ * δ + o₁ sc) := by
  obtain ⟨c, hc⟩ := aux_sym_10207.aux_sym_5838.aux_lem_23914
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_27043 κ hT he hSup hP aux_sym_1439 hz aux_sym_10234 hcard hr hR h_step_24792
    hD hq hlo h_step_15469 h_step_34771 hU h1 h_step_40367 h_step_48330 s
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.fld_2679
  have hS : (100 : ℝ) ≤ S := hr.fld_1307
  have h_step_9480 : (1 : ℝ) ≤ κ := by exact_mod_cast h1
  have h_step_21746 : (κ : ℝ) ≤ 100 := by exact_mod_cast h_step_40367
  have hR' : R ≤ S₁ / 2 := by
    rcases le_or_gt 0 R with h0 | h0
    · nlinarith
    · linarith
  have hD' : D ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with h0 | h0
    · nlinarith
    · have : (0 : ℝ) ≤ S / 10 ^ 10 := by positivity
      linarith
  have h_step_1921 : ∀ α, (nnrealDef_179 κ P α).AuxNs149 m k₀ k₁ := by
    intro α
    obtain ⟨h_step_48525, h2', h_step_54981, h_step_6129⟩ := hP α
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k a b hab
      show κ * P α b k ≤ κ * P α a k
      exact mul_le_mul_of_nonneg_left (h_step_48525 k hab) (by positivity)
    · intro j k
      exact h_step_48330 α j k
    · intro j k hj
      show κ * P α j k = 0
      rw [h_step_54981 j k hj, mul_zero]
    · intro j k aux_sym_8036
      refine h_step_6129 j k fun h0 => aux_sym_8036 ?_
      show κ * P α j k = 0
      rw [h0, mul_zero]
  have h_step_41720 : (κ : ℝ) ≤ S₁ := by linarith
  have h_step_30688 : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h_step_28278 : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    have hle := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [h_step_28278] at hle
    have h_step_34214 : (101 : ℝ) ≤ (10 : ℝ) ^ (50 : ℕ) := by norm_num
    linarith
  exact hc κ hT he hSup hP aux_sym_1439 hz aux_sym_10234 hcard hr hR' h_step_24792 hD' hq hlo h_step_15469 hU h_step_1921 h_step_41720 h_step_30688 h_step_34771 s

end aux_sym_10207.AuxNs200.AuxNs386
