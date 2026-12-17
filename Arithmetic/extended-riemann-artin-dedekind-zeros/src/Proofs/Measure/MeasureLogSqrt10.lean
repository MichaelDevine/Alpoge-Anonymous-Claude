module
public import Proofs.Measure.MeasureDistLog7
public import Proofs.Measure.MeasureLogSqrt13
public import Proofs.Measure.MeasureDistLog
public import Proofs.Measure.MeasureZmodLog19
public import Proofs.Measure.MeasureLogNnreal12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

def logSqrtCardDef_13 : Prop :=
  ∃ (c : ℕ) (C C₁ C₂ C₃ C₄ : ℝ), ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e aux_sym_1409 S₁ h_step_27043 z : ℝ} {R₀ : ℕ} {Θ h_step_38513 US zc : ℝ} {q₂ : ℕ} [NeZero q₂] {ε : ℝ},
    aux_sym_25 h η β r k₀ → aux_sym_7357.auxDef_12108 sc →
    ∀ s : AuxNs259.AuxNs5245 w sc h η β r Φ q q₁ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    AuxNs207.AuxStruct74 aux_sym_1409 S₁ h_step_27043 → Real.log q ≤ z → 1 ≤ z →
    aux_sym_9400 h * aux_sym_3513 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (aux_sym_637 β r + 1) + C * Real.sqrt (aux_sym_637 β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * aux_sym_3513 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (aux_sym_637 β r + 1) ≤ S₁ → aux_sym_3513 β r * (aux_sym_637 β r + 1) ^ 2 * D ≤ aux_sym_1409 / 10 ^ 10 →
    0 ≤ R → 1 ≤ S₁ →
    AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc δ δ₁ o e Λ → 2 * U ≤ sc.T ^ (1 / 1000 : ℝ) →
    zc ≤ Real.log q₂ → 4 ^ aux_sym_637 β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    Real.log (∏ _x : aux_sym_4585 Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : aux_sym_4585 Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (AuxNs243 (auxDef_9483 h q' R₀ (aux_decl_291 (β := β) s.y)) (R₀ / (aux_sym_9400 h * aux_sym_3513 β r) + C₁ * (Real.sqrt (aux_sym_637 β r + 1) * o + h_step_27043 + 1))
      ((∑ l, (nnrealDef_89 β r l : ℝ)) * D + C₁ * aux_sym_9400 h * aux_sym_3513 β r * (aux_sym_637 β r + 1) * (ν + o + 1) ^ 2 +
        C₁ * R₀ * Real.log (2 * R₀) / (aux_sym_9400 h * aux_sym_3513 β r) + C₁ * (aux_sym_637 β r + 1) ^ 2 * S₁ ^ 6 * Real.log aux_sym_1409)
      (C₁ * (Real.sqrt (aux_sym_637 β r + 1) * o + h_step_27043 + 1 / (aux_sym_9400 h * aux_sym_3513 β r)))) ∧
    AuxNs462 (auxDef_9483 h q' R₀ (aux_decl_291 (β := β) s.y)) S 2 (2 / (aux_sym_9400 h * aux_sym_3513 β r)) ∧
    (aux_sym_7357.AuxNs6750 sc (fun x : aux_sym_4585 Φ β r => (auxDef_6766 (β := β) h η h_step_51540 x).aux_sym_3831 h η)
      (auxDef_9483 h q' R₀ (aux_decl_291 (β := β) s.y)) lo (U - C₂ * Real.log sc.T - 2 * aux_sym_637 β r)
      (δ + C₂ * aux_sym_7357.aux_decl_302 sc 7 + C₂ * η * Real.sqrt (r * Θ) + C₂ * Real.sqrt (aux_sym_637 β r + 1) * o + C₂ * h_step_27043)) ∧
    (h_step_38513 ≤ Real.log q → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (q' : ℝ) → ∀ J : ∀ α : Φ × Fin (r + 1), w.AuxNs3805 sc q ((h_step_51540 α).aux_sym_3831 h η),
      aux_sym_7087 s.y (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
      ∀ J' : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc q' ((auxDef_6766 (β := β) h η h_step_51540 x).aux_sym_3831 h η),
        aux_sym_7087 (auxDef_9483 h q' R₀ (aux_decl_291 (β := β) s.y)) (AuxStruct302.aux_decl_151 fun x => (J' x).toAuxStruct96.toAuxStruct302)
          ((C₃ * ε + C₃ * aux_sym_7357.aux_decl_302 sc 7 + C₃ * η * Real.sqrt (r * Θ) + C₃ * Real.sqrt (aux_sym_637 β r + 1) * o + C₃ * h_step_27043) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) + C₃ * (Real.sqrt (aux_sym_637 β r + 1) * (o + h_step_27043) + 1 / (aux_sym_9400 h * aux_sym_3513 β r) + aux_sym_7357.aux_decl_302 sc 7))) ∧
    (∀ ζ : ∀ x : aux_sym_4585 Φ β r, ZmodDistLogStruct2 w sc q₂ ((auxDef_1082 (β := β) h η k₀ x).aux_sym_3831 h η), (∀ x, aux_sym_7357.ZmodNnrealStruct (ζ x)) →
      Le zmodDef_292 (auxDef_9483 h q' R₀ (aux_decl_291 (β := β) s.y)) (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)
        ((8 * δ₁ + C₄ * aux_sym_7357.aux_decl_302 sc 8 + C₄ * η * Real.sqrt (r * Θ) + C₄ * Real.sqrt (aux_sym_637 β r + 1) * o + C₄ * h_step_27043 +
          C₄ * (aux_sym_637 β r + 1) * (e + Λ * aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))))

theorem aux_lem_22584 : logSqrtCardDef_13 := by
  obtain ⟨C₁, h₁⟩ := aux_lem_25992
  obtain ⟨c₂, C₂, h₂⟩ := aux_lem_25205
  obtain ⟨c₃, C₃, h₃⟩ := aux_lem_10717
  obtain ⟨c₄, C₄, h₄⟩ := aux_lem_31190
  refine ⟨max c₂ (max c₃ c₄), max (max C₁ C₂) (max C₃ C₄), C₁, C₂, C₃, C₄, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e aux_sym_1409 S₁ h_step_27043 z R₀ Θ h_step_38513 US zc q₂ _ ε
    hN hT s hq h_step_5398 h_step_5876 hz aux_sym_10234 hR₀ h_step_52922 hS₁ hD h_step_12408 hS1 h_step_51115 aux_sym_3777 aux_sym_1439 hq₂ h_step_15235 h_step_36126 h_step_6243
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have hA : 0 ≤ (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) :=
    add_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hS1))
  have hB : (0 : ℝ) ≤ aux_sym_637 β r + 1 := by positivity
  have ha : 0 ≤ aux_sym_9400 h * aux_sym_3513 β r := by
    have := hN.h_pos
    unfold aux_sym_9400
    positivity
  have key : ∀ aux_sym_1212 : ℝ, aux_sym_1212 ≤ max (max C₁ C₂) (max C₃ C₄) →
      sc.T ^ aux_sym_1212 ≤ (q' : ℝ) ∧ aux_sym_9400 h * aux_sym_3513 β r * (aux_sym_1212 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (aux_sym_637 β r + 1) +
          aux_sym_1212 * Real.sqrt (aux_sym_637 β r + 1) * (o + 1)) + 2 ≤ R₀ ∧
        aux_sym_1212 * aux_sym_3513 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (aux_sym_637 β r + 1) ≤ S₁ := by
    intro aux_sym_1212 h_step_38903
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_38903 hA) hB
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h_step_38903 (Nat.cast_nonneg (aux_sym_3513 β r))) hA) hB
    refine ⟨le_trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 h_step_38903) h_step_5398, le_trans ?_ hR₀, le_trans ?_ hS₁⟩
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_38903 (Real.sqrt_nonneg (aux_sym_637 β r + 1)))
      (by linarith [h_step_51115.fld_2075] : (0 : ℝ) ≤ o + 1)
    · linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) ha]
    · exact h3
  have k₁ := key C₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  have k₂ := key C₂ (le_trans (le_max_right _ _) (le_max_left _ _))
  have k₃ := key C₃ (le_trans (le_max_left _ _) (le_max_right _ _))
  have k₄ := key C₄ (le_trans (le_max_right _ _) (le_max_right _ _))
  have h_step_13140 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ aux_sym_9572) h_step_51115.env.aux_sym_10381
  have h_step_8279 : (sc.T : ℝ) ^ c₄ ≤ sc.T ^ (max c₂ (max c₃ c₄)) :=
    pow_le_pow_right₀ aux_sym_9572 (le_trans (le_max_right c₃ c₄) (le_max_right c₂ _))
  have h_step_5746 : 4 ^ aux_sym_637 β r * sc.T ^ c₄ * (q₂ : ℝ) ≤ q₁ := le_trans (by gcongr) hq₂
  exact ⟨h₁ hN hT h_step_13140 s hq k₁.1 h_step_5876 hz aux_sym_10234 k₁.2.1 h_step_52922 k₁.2.2 hD h_step_12408 h_step_51115.fld_2075,
    of_log_prod_lem hN.h_pos hN.fld_2639 R₀ _ h_step_36126,
    h₂ hN hT s hq k₂.1 h_step_5876 hz aux_sym_10234 k₂.2.1 h_step_52922 k₂.2.2 hD (h_step_51115.mono (le_max_left _ _)) aux_sym_3777,
    fun h_step_45477 h_step_9267 => h₃ (ε := ε) hN hT s hq k₃.1 h_step_5876 hz h_step_45477 aux_sym_10234 k₃.2.1 h_step_52922 k₃.2.2 hD
      (h_step_51115.mono (le_trans (le_max_left _ _) (le_max_right _ _))) h_step_9267,
    h₄ hN hT s hq k₄.1 h_step_5876 hz aux_sym_10234 k₄.2.1 h_step_52922 k₄.2.2 hD
      (h_step_51115.mono (le_trans (le_max_right _ _) (le_max_right _ _))) aux_sym_1439 h_step_5746 h_step_15235 h_step_36126 h_step_6243⟩

end aux_sym_10207.AuxNs200
