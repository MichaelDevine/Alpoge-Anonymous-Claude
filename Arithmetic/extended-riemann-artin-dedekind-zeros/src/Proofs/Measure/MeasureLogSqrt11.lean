module

public import Proofs.Measure.MeasureLogSqrtLt
public import Proofs.Measure.MeasureLogSqrtLe12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs200.AuxNs386

theorem aux_lem_19519 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U U' zc : ℝ} (h_step_27764 : U' ≤ U)
    (hS : AuxNs2680 w sc h η m k₀ k₁ lo U zc) : AuxNs2680 w sc h η m k₀ k₁ lo U' zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨fun Q _ a b => h1 Q a (b.trans h_step_27764), fun q _ a b => h2 q a (b.trans h_step_27764)⟩

theorem log_sqrt_le_lem_29 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → aux_sym_2427} {D R o ε S S₁ h_step_27043 : ℝ} (e j h₀ : ℕ),
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AuxNs149 m k₀ k₁) → 0 < h → 0 < η → k₀ ≤ k₁ →
    zc ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → AuxNs207.AuxStruct74 S S₁ h_step_27043 →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ S₁ →
    2 ^ h₀ * (10 ^ 5 * (Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + 1)) ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → 2 ^ h₀ * R ≤ S₁ / 16 →
    2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 →
    e * Real.log 2 + (30 * h₀ + 60) * Real.log sc.T ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + (c + 30) * Real.log sc.T ≤ U - (30 * h₀ + 5) * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + h_step_27043) ≤ S₁ / 8 →
    sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 → 2 * j * h₀ ≤ e →
    ∀ s : AuxStruct23 w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : AuxStruct23 w sc h η (nnrealDef_14 h₀ P) (fun _ => 2 ^ (e - 2 * j * h₀)) (2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S))
          (2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + h_step_27043))
          (2 ^ h₀ * (o + 70 * h_step_27043))
          (2 ^ h₀ * (ε + 4 * o₁ sc) + Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) + o₁ sc),
        ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) s.y lo U δ →
          aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_14 h₀ P)) s'.y lo (U - (30 * h₀ + 5) * Real.log sc.T)
            (2 ^ (h₀ + 1) * (δ + 4 * o₁ sc) + aux_sym_7357.auxDef_10536 sc) := by
  obtain ⟨c₁, hI⟩ := log_sqrt_le_lem_65
  obtain ⟨c₂, h_step_29834⟩ := log_sqrt_le_lem_69
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P D R o ε S S₁ h_step_27043 e j h₀ hT he hS hP hh hη hk aux_sym_1439 h_step_7548 aux_sym_10234 h_step_14040 h_step_10213
    h_step_13127 hsq h_step_12023 hR hD hU hUT hlo h_step_8231 hcard h_step_28467 h_step_56185 hj1 hj2 h_step_52762 s
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have aux_sym_5406 : ∀ c' ≤ max c₁ c₂, sc.e ≤ (sc.T ^ c')⁻¹ := fun c' hc' =>
    he.trans (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ aux_sym_9572 hc'))
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_946 : 0 ≤ (h₀ : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_step_8625
  have h_step_11388 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm1 : (c₁ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have aux_sym_3668 : (c₂ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have h_step_11548 : lo + (c₁ + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T := by
    linarith [mul_le_mul_of_nonneg_right hm1 h_step_8625]
  have h_step_21650 : lo + (c₂ + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T := by
    linarith [mul_le_mul_of_nonneg_right aux_sym_3668 h_step_8625]
  have hcz : 0 ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_step_7959 : Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) = ((e - 2 * j * h₀ : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have h_step_12378 : ((e - 2 * j * h₀ : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e (2 * j * h₀)
  have hlq : Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rw [h_step_7959]; exact mul_le_mul_of_nonneg_right h_step_12378 h_step_11388
  obtain ⟨s₁, hA₁⟩ := hI e j h₀ hT (aux_sym_5406 c₁ (le_max_left _ _)) hS hP aux_sym_1439 h_step_7548 aux_sym_10234 h_step_14040 h_step_10213 h_step_13127 hsq h_step_12023 hR hD
    (by linarith) h_step_11548 h_step_8231 hcard h_step_28467 h_step_56185 hj1 hj2 h_step_52762 s
  have h2p : (0 : ℝ) < 2 ^ h₀ := by positivity
  have h_step_22545 : (2 : ℝ) ^ h₀ ≤ 2 ^ (h₀ + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  have h_step_31900 : 2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_assoc] at h_step_14040 ⊢; exact (mul_le_mul_of_nonneg_right h_step_22545 hcz).trans h_step_14040
  have h_step_18985 : 2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ S₁ := by
    rw [mul_assoc] at h_step_13127 ⊢; exact (mul_le_mul_of_nonneg_right h_step_22545 hcz).trans h_step_13127
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := h_step_10213.fld_2679
  have hδr : h_step_27043 ≤ 1 := h_step_10213.fld_2776
  have h_step_47383 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have h_step_27875 : 0 ≤ Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) h_step_47383
  have hRh : 2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + h_step_27043) ≤ S₁ / 2 := by
    linarith
  have h_step_39816 : 2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 10 := by
    have : (0 : ℝ) ≤ S := by linarith [h_step_10213.fld_1307]
    linarith
  have hSup := aux_lem_19519 (show U - 30 * h₀ * Real.log sc.T + 30 * Real.log sc.T ≤ U + 30 * Real.log sc.T by
    have : (0 : ℝ) ≤ 30 * h₀ * Real.log sc.T := by positivity
    linarith) hS
  obtain ⟨s₂, -, hA₂⟩ := h_step_29834 (q := fun _ => 2 ^ (e - 2 * j * h₀)) (U := U - 30 * h₀ * Real.log sc.T) hT
    (aux_sym_5406 c₂ (le_max_right _ _)) hSup hP hh hη hk (fun _ => aux_sym_1439) (fun _ => hlq.trans h_step_7548) aux_sym_10234 h_step_31900 h_step_10213 hRh h_step_18985
    h_step_39816 (fun _ => by nlinarith) h_step_21650 h_step_8231 hcard (by linarith) (by nlinarith) s₁
  refine ⟨s₂, fun δ hδ => ?_⟩
  have key := hA₂ _ (hA₁ δ hδ)
  have e1 : U - 30 * h₀ * Real.log sc.T - 5 * Real.log sc.T = U - (30 * h₀ + 5) * Real.log sc.T := by ring
  have e2 : 2 * (2 ^ h₀ * (δ + 4 * o₁ sc)) + aux_sym_7357.auxDef_10536 sc = 2 ^ (h₀ + 1) * (δ + 4 * o₁ sc) + aux_sym_7357.auxDef_10536 sc := by
    ring
  rw [e1, e2] at key
  exact key

end aux_sym_10207.AuxNs200
