module

public import Proofs.General.Nnreal36
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodLogLe9
public import Proofs.Measure.MeasurableMeasureIntegrableMem7
public import Proofs.Measure.MeasurableMeasureIntegrable100

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs386

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem log_sqrt_le_lem_69 : ∃ c : ℕ, ∀ {h₀ : ℕ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → aux_sym_2427} {q : σ × Fin (2 ^ h₀) → ℕ} [∀ x, NeZero (q x)]
    {D R o ε S S₁ h_step_27043 : ℝ},
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AuxNs149 m k₀ k₁) → 0 < h → 0 < η → k₀ ≤ k₁ →
    (∀ x, zc ≤ Real.log (q x)) → (∀ x, Real.log (q x) ≤ z) → 1 ≤ z →
    2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → AuxNs207.AuxStruct74 S S₁ h_step_27043 → R ≤ S₁ / 2 →
    2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ x, Real.log (q x) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : AuxStruct23 w sc h η (nnrealDef_78 h₀ P) q D R o ε,
      ∃ s' : AuxStruct23 w sc h η (nnrealDef_14 h₀ P) q D R o (ε + Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) + o₁ sc),
        s'.y = s.y ∧ ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_78 h₀ P)) s.y lo U δ →
          aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_14 h₀ P)) s'.y lo (U - 5 * Real.log sc.T) (2 * δ + aux_sym_7357.auxDef_10536 sc) := by
  obtain ⟨c, hc⟩ := log_card_le_lem_5
  refine ⟨c, ?_⟩
  intro h₀ w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_27043 hT he hS hP hh hη hk aux_sym_1439 hz aux_sym_10234 hcard
    h_step_10213 hR hS₁ hD h_step_51167 hlo h_step_15469 h_step_34771 aux_sym_8118 hU s
  have h_step_32987 : (Fintype.card (σ × Fin (2 ^ h₀)) : ℝ) = 2 ^ h₀ * (Fintype.card σ : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hk' : (0 : ℝ) ≤ ((k₁ - k₀ : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hk
  have hX : (0 : ℝ) ≤ m * ((k₁ - k₀ : ℤ) * η) := by positivity
  have hsum : ∑ x : σ × Fin (2 ^ h₀),
      aux_sym_7357.nnrealDef_188 sc.n (aux_sym_9581 h η (nnrealDef_78 h₀ P) x) (aux_sym_9581 h η (nnrealDef_14 h₀ P) x) ≤
        (Fintype.card (σ × Fin (2 ^ h₀)) : ℝ) * Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), h_step_32987, Fintype.sum_prod_type]
    calc _ ≤ ∑ _α : σ, (m * ((k₁ - k₀ : ℤ) * η) : ℝ) :=
          Finset.sum_le_sum fun α _ => sum_le_lem_100 sc.n h₀ hP hh hη hk α
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
  have h_step_43696 : 1 ≤ Fintype.card (σ × Fin (2 ^ h₀)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos h_step_34771 (Nat.two_pow_pos _)
  obtain ⟨s', hs'⟩ := hc (nnrealDef_14 h₀ P) (Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀)) hT he hS
    (aux_lem_18409 h₀ hP) aux_sym_1439 hz aux_sym_10234 (by rw [h_step_32987]; exact hcard) h_step_10213 hR (by rw [h_step_32987]; exact hS₁) hD h_step_51167
    hlo h_step_15469 h_step_43696 aux_sym_8118 (Real.sqrt_nonneg _) (aux_lem_27489 h₀ hP) hsum s
  refine ⟨s', hs', fun δ hδ => ?_⟩
  rw [hs']
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1)
  refine aux_sym_7357.log_of_zmod_nnreal_lem_3 hT ?_ ?_ hU s.y ?_ hδ
  · rw [h_step_32987]
    have h0 : (0 : ℝ) ≤ 2 ^ h₀ * (Fintype.card σ : ℝ) := by positivity
    exact le_trans (le_mul_of_one_le_right h0 aux_sym_10234) hcard
  · intro x j μ
    simp only [aux_sym_9581, aux_sym_2427.aux_sym_3831]
    split_ifs
    · exact aux_le_lem_7369 h₀ P x j _
    · exact le_rfl
  · intro Q _ _ hQ x
    exact ⟨(hS _ (aux_lem_18409 h₀ hP x)).1 (Q x) (hQ x).1 (by linarith [(hQ x).2]),
      (hS _ (aux_lem_27489 h₀ hP x)).1 (Q x) (hQ x).1 (by linarith [(hQ x).2])⟩

end aux_sym_10207.AuxNs200.AuxNs386
