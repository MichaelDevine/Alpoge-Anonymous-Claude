module
public import Proofs.Measure.MeasureZmodFilter22
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodDist24
public import Proofs.Measure.MeasureZmodDistLe18

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem log_nnreal_ne_zero_lem_12 : ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {aux_sym_8744 : aux_sym_6503} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {p g g' top : σ → ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}, lam ≤ 1 → aux_sym_7357.auxDef_12108 sc → sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, aux_sym_9833.AuxNs5949 sc.n (p α) ∧ aux_sym_9833.AuxNs5949 sc.n (g α) ∧ aux_sym_9833.AuxNs5949 sc.n (g' α) ∧ aux_sym_9833.AuxNs5949 sc.n (top α)) →
    (∀ α, aux_sym_8744.AuxNs4445 (p α) ∧ aux_sym_8744.AuxNs4445 (g α) ∧ aux_sym_8744.AuxNs4445 (g' α) ∧ aux_sym_8744.AuxNs4445 (top α)) →
    (∀ α j μ, g α j μ = 0 ∨ g α j μ = 1) → (∀ α j μ, g' α j μ = 0 ∨ g' α j μ = 1) →
    (∀ α j μ, top α j μ = 0 ∨ top α j μ = 1) →
    (∀ α j μ, g α j μ ≤ g' α j μ) → (∀ α j μ, p α j μ ≤ lam) → (∀ α j μ, g' α j μ ≠ 0 → p α j μ = lam) →
    (∀ α j μ, p α j μ + (1 - lam) * g' α j μ ≤ top α j μ) →
    (∀ α (a : ℕ → ℝ → ℝ≥0), aux_sym_9833.AuxNs5949 sc.n a → aux_sym_8744.AuxNs4445 a → (∀ j μ, a j μ ≤ top α j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.AuxNs3805 sc Q a)) ∧
      (∃ ζ : ZmodDistLogStruct2 w sc (q α) a, aux_sym_7357.ZmodNnrealStruct ζ) ∧ (∃ ζ : ZmodDistLogStruct2 w sc (q' α) a, aux_sym_7357.ZmodNnrealStruct ζ)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, Real.log (q α) ≤ sc.T ^ (1 / 2000 : ℝ)) →
    ∀ (ζ₁ : ∀ α, ZmodDistLogStruct2 w sc (q α) (p α + (1 - lam) • g' α)) (ζ₂ : ∀ α, ZmodDistLogStruct2 w sc (q' α) (g α))
      (ζ : ∀ α, ZmodDistLogStruct2 w sc (q α) (p α + (1 - lam) • g α)),
    (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ₁ α)) → (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ₂ α)) → (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
    AuxNs207.aux_sym_7087 (AuxNs207.push (zmodNnrealDef_37 lam (1 - lam) (AuxStruct302.aux_decl_151 fun α => (ζ₁ α).toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (ζ₂ α).toAuxStruct302)))
      (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (aux_sym_7357.aux_decl_302 sc 5 * √(Fintype.card σ)) := by
  intro w sc aux_sym_8744 σ _ _ q q' _ _ p g g' top lam aux_sym_6910 hT h_step_4520 _ hst h_step_41141 hg hg' h_step_36036 hgg' hp h_step_38245 htop hsup
    h_step_55426 h_step_38262 ζ₁ ζ₂ ζ hζ₁ hζ₂ hζ
  have h_step_1806 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have h_step_7688 := AuxNs3855.sum_of_zmod_dist_lem_3 (w := w) lam (1 - lam) (F := fun α => (ζ₁ α).toAuxStruct302)
    (G := fun α => (ζ₂ α).toAuxStruct302) (H := fun α => (ζ α).toAuxStruct302) (e := fun _ => aux_sym_7357.aux_decl_302 sc 5) (fun _ => h_step_1806)
    (fun α _ _ h_step_24688 => AuxNs3855.zmod_dist_le_of_log_lem_6 aux_sym_6910 hT h_step_4520 (hst α) (h_step_41141 α) (hg α) (hg' α) (h_step_36036 α)
      (hgg' α) (hp α) (h_step_38245 α) (htop α) (hsup α) (h_step_55426 α) (h_step_38262 α) (hζ₁ α) (hζ₂ α) (hζ α) h_step_24688)
  intro X hX
  refine (h_step_7688 X hX).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq h_step_1806]
  ring

end aux_sym_10207.AuxNs77
