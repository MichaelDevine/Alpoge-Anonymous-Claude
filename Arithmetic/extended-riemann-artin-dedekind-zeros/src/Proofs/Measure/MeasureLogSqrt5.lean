module
public import Proofs.Measure.MeasureLogSqrt22

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs4777
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

def logSqrtCardDef (c₁ c₂ : ℝ) (c : ℕ) : Prop :=
  ∀ Θ : ℝ, 10 ^ 9 ≤ Θ →
    ∀ (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
      (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U δ zc : ℝ),
    m ≤ sc.n → AuxNs6111 η f → (∀ ℓ k, f ℓ k ≤ m) →
    (∀ s ≤ m, e s ≤ e' s) → e' 0 = e 0 →
    Θ ^ c₂ ≤ 2 ^ G → (∀ s < m, e s + G + 1 ≤ e (s + 1)) →
    (m + 1) * Real.log 5 + c * Real.log sc.T ≤ ((e 0 : ℝ) - 1) * Real.log 2 →
    (∀ s ≤ m, (m : ℝ) ^ 2 * e' s ≤ Θ) → ρ ≤ Θ → 0 ≤ E → E ≤ Θ → ε ≤ Θ ^ (-c₂) →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2 →
    (∀ s ≤ m, Real.log (2 ^ e' s) ≤ sc.T ^ (1 / 2000 : ℝ)) →
    (∀ s ≤ m, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (2 ^ e s)) →
    2 * sc.n * Real.log sc.Y + c * Real.log sc.T ≤ lo → lo ≤ 3 * Θ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 ≤ δ →
    2 * sc.T ^ (1 / 2000 : ℝ) + Θ ^ 3 ≤ U →
    0 ≤ zc → zc ≤ lo → AuxNs2680 w sc h η m 0 (logDef_54 η) lo (U + 30 * Real.log sc.T) zc →
    aux_sym_6649 c Θ sc h η (Fintype.card Λ * (m + 1)) → (Fintype.card Λ * (m + 1) : ℝ) * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : sqrtCardDef_2 w sc h η m f e E ρ o ε,
      ∃ S' : sqrtCardDef_2 w sc h η m f e' (E + 1 / Θ) (Θ ^ 3) (2 * o + sc.T⁻¹) (Θ ^ (-c₁)),
        aux_sym_7357.AuxNs6750 sc (nnrealDef_224 h η m f) S.y lo U δ →
          aux_sym_7357.AuxNs6750 sc (nnrealDef_224 h η m f) S'.y lo (U - Θ ^ 3) (2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η))

theorem aux_lem_4694 {c₁ c₂ c₂' : ℝ} {c : ℕ} (hc : c₂ ≤ c₂') (hG : logSqrtCardDef c₁ c₂ c) : logSqrtCardDef c₁ c₂' c := by
  intro Θ hΘ w sc h η m Λ _ _ _ f e e' G E ρ o ε lo U δ zc a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 aux_sym_6807 h_step_28555 h_step_54587 h_step_1329 h_step_6252
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  exact hG Θ hΘ w sc h η m Λ f e e' G E ρ o ε lo U δ zc a1 a2 a3 aux_sym_6438 aux_sym_6135
    ((Real.rpow_le_rpow_of_exponent_le h_step_36657 hc).trans aux_sym_1912) a7 aux_sym_10581 aux_sym_6807 h_step_28555 h_step_54587 h_step_1329
    (h_step_6252.trans (Real.rpow_le_rpow_of_exponent_le h_step_36657 (neg_le_neg hc)))

theorem aux_le_lem_1557 (hG : logSqrtCardDef_3) (c₁ : ℝ) : ∃ (c₂ : ℝ) (c : ℕ), 0 ≤ c₂ ∧ logSqrtCardDef c₁ c₂ c := by
  obtain ⟨c₂, c, h⟩ := hG c₁
  exact ⟨max c₂ 0, c, le_max_right _ _, aux_lem_4694 (le_max_left _ _) h⟩

def logDef_103 (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (cS : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ sc.n → ∀ lo U : ℝ, ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    AuxNs2680 w sc h η m 0 (logDef_54 η) lo U (m * Real.log 5 + cS * Real.log sc.T)

def auxDef_4550 (e₀ E : ℕ) : ℕ → ℕ := fun s => if s = 0 then e₀ else E

end aux_sym_10207.AuxNs4777
