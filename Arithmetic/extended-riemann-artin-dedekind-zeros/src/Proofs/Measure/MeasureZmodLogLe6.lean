module

public import Proofs.Measure.MeasureZmodLog4
public import Proofs.General.AuxModule151
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodDist23
public import Proofs.Measure.MeasureZmodDistEq
public import Proofs.Measure.MeasureZmodLog10
public import Proofs.Measure.MeasureZmodDistLe45
public import Proofs.Measure.MeasurableMeasureIntegrableLe46
public import Proofs.Measure.MeasureZmodLog12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

omit [Fintype σ] [DecidableEq σ] in
private theorem aux_lem_18408 {T : ℝ} (hT : 1 ≤ T) (Q : σ → ℕ) [∀ α, NeZero (Q α)] (k : ℕ) :
    ∃ Q' : σ → ℕ, (∀ α, NeZero (Q' α)) ∧ (∀ α, (Q α : ℝ) * T ^ k ≤ Q' α) ∧
      ∀ α, Real.log (Q' α) ≤ Real.log (Q α) + k * Real.log T + 1 := by
  have h1 : ∀ α, (1 : ℝ) ≤ Q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine ⟨fun α => ⌈(Q α : ℝ) * T ^ k⌉₊, fun α => ⟨?_⟩, fun α =>
    (aux_sym_10207.MeasurableMeasureNs90.log_le_lem_67 (h1 α) hT k).1, fun α =>
    (aux_sym_10207.MeasurableMeasureNs90.log_le_lem_67 (h1 α) hT k).2⟩
  have := (aux_sym_10207.MeasurableMeasureNs90.log_le_lem_67 (h1 α) hT k).1
  have hp : (0 : ℝ) < ⌈(Q α : ℝ) * T ^ k⌉₊ :=
    lt_of_lt_of_le (mul_pos (by linarith [h1 α]) (by positivity)) this
  exact_mod_cast hp.ne'

private theorem aux_le_lem_3190 (hT : auxDef_12108 sc) : 3 * aux_decl_302 sc 1 + 2 * aux_decl_302 sc 3 ≤ aux_decl_302 sc 4 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  unfold aux_decl_302
  have h_step_28134 : sc.T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 3)) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h5 : (5 : ℝ) ≤ sc.T ^ (2 / 81 : ℝ) := by
    have h_step_42554 : (5 : ℝ) ≤ ((10 : ℝ) ^ 5000) ^ (2 / 81 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      calc (5 : ℝ) ≤ 10 ^ (1 : ℝ) := by norm_num
        _ ≤ 10 ^ (((5000 : ℕ) : ℝ) * (2 / 81 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h_step_42554.trans (Real.rpow_le_rpow (by positivity) hT.1 (by norm_num))
  have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 4)) = sc.T ^ (2 / 81 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := by
    rw [← Real.rpow_add aux_sym_4786]
    norm_num
  rw [hsplit]
  have hp : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := Real.rpow_nonneg aux_sym_4786.le _
  nlinarith

theorem log_of_zmod_nnreal_lem_10 (hT : auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {θ : ℝ≥0} (hθ : θ ≤ 1) (h_step_54337 : (sc.T)⁻¹ ≤ θ)
    (hp : ∀ α m μ, p α m μ ≤ 1) {q' : σ → ℕ} [∀ α, NeZero (q' α)]
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (h_step_51167 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (y : AuxStruct302 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q α) (p α)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (hcell : ∀ α, ∃ ζ : ZmodDistLogStruct2 w sc (q' α) (fun m μ => p α m μ - θ), ZmodNnrealStruct ζ)
    (h : AuxNs6750 sc p y lo U δ) :
    AuxNs6750 sc (fun α m μ => min (p α m μ) θ) (zmod_nnreal_aux_2 θ q' y) lo (U - 10 * Real.log sc.T)
      (δ + aux_decl_302 sc 4) := by
  intro Q _ hQq h_step_37700 aux_sym_5531
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_8625 : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le aux_sym_4786]
    have := Real.exp_one_lt_d9
    linarith [sc.aux_sym_5686]
  have h_step_47979 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hpos : ∀ (X : σ → ℕ) [∀ α, NeZero (X α)] (α : σ), (0 : ℝ) < X α := fun X _ α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have aux_sym_10764 : ∀ (X X' : σ → ℕ) (k : ℕ), (∀ α, (X α : ℝ) * sc.T ^ k ≤ X' α) → ∀ α, (X α : ℝ) ≤ X' α :=
    fun X X' k h α => le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ aux_sym_9572)) (h α)
  obtain ⟨Q₀, h_step_48101, h_step_46566, h_step_20372⟩ := aux_lem_18408 aux_sym_9572 Q 4
  obtain ⟨Q₁, h_step_14445, h_step_1727, h_step_52880⟩ := aux_lem_18408 aux_sym_9572 Q₀ 10
  obtain ⟨Q₂, h_step_25039, h_step_54000, h_step_35469⟩ := aux_lem_18408 aux_sym_9572 Q₁ 10
  have h_step_2841 := aux_sym_10764 _ _ _ h_step_46566
  have h_step_26284 := aux_sym_10764 _ _ _ h_step_1727
  have h_step_13767 := aux_sym_10764 _ _ _ h_step_54000
  have h_step_28002 : ∀ α, Real.log (Q α) ≤ U - 10 * Real.log sc.T := fun α => (h_step_37700 α).2
  have h_step_18149 : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    push_cast at h_step_20372; linarith [h_step_20372 α, h_step_28002 α]
  have h_step_44418 : ∀ α, Real.log (Q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    push_cast at h_step_20372 h_step_52880 h_step_35469; linarith [h_step_20372 α, h_step_52880 α, h_step_35469 α, h_step_28002 α]
  have h_step_35428 : ∀ α, Real.log (Q₁ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos Q₁ α) (h_step_13767 α)).trans (h_step_44418 α)
  have h_step_47849 : ∀ α, Real.log (Q₀ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos Q₀ α) (h_step_26284 α)).trans (h_step_35428 α)
  have h_step_44408 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (h_step_37700 α).1.trans (Real.log_le_log (hpos Q α) (h_step_2841 α))
  have h_step_31825 : ∀ α, lo ≤ Real.log (Q₁ α) := fun α =>
    (h_step_44408 α).trans (Real.log_le_log (hpos Q₀ α) (h_step_26284 α))
  have h_step_49560 : ∀ α, lo ≤ Real.log (Q₂ α) := fun α =>
    (h_step_31825 α).trans (Real.log_le_log (hpos Q₁ α) (h_step_13767 α))
  have h_step_40118 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (hQq α).trans (h_step_2841 α)
  have h_step_32244 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₁ α := fun α => (h_step_40118 α).trans (h_step_26284 α)
  have h_step_47736 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₂ α := fun α => (h_step_32244 α).trans (h_step_13767 α)
  have h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_step_28002 α]
  have h_step_183 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_step_47849 α]
  have h_step_22898 : ∀ α, Real.log (Q₁ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_step_35428 α]
  have h_step_24580 : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_step_44418 α]
  have aux_sym_10952 := hex Q hQq (fun α => ⟨(h_step_37700 α).1, by linarith [h_step_28002 α]⟩)
  have E₀ := hex Q₀ h_step_40118 (fun α => ⟨h_step_44408 α, h_step_47849 α⟩)
  have E₁ := hex Q₁ h_step_32244 (fun α => ⟨h_step_31825 α, h_step_35428 α⟩)
  have E₂ := hex Q₂ h_step_47736 (fun α => ⟨h_step_49560 α, h_step_44418 α⟩)
  let h_step_32999 : ∀ α, w.AuxNs3805 sc (Q₀ α) (p α) := fun α => Classical.choice (E₀ α).1
  let h_step_36343 : ∀ α, w.AuxNs3805 sc (Q₀ α) (fun m μ => min (p α m μ) θ) := fun α => Classical.choice (E₀ α).2.1
  choose ζ hζ using fun α => eq_of_log_nnreal_lem_2 hT (h_step_183 α) (h_step_32999 α)
  choose h_step_49150 h_step_6966 using fun α => eq_of_log_nnreal_lem_2 hT (h_step_183 α) (h_step_36343 α)
  choose h_step_33576 h_step_38405 using fun α => eq_of_log_nnreal_lem_2 hT (h_step_183 α) (Classical.choice (E₀ α).2.2.1)
  choose h_step_44586 h_step_25168 using fun α => eq_of_log_nnreal_lem_2 hT (h_step_49029 α) (Classical.choice (aux_sym_10952 α).2.2.1)
  choose h_step_39718 h_step_22581 using fun α => eq_of_log_nnreal_lem_2 hT (h_step_183 α) (Classical.choice (E₀ α).2.2.2.1)
  choose h_step_14729 h_step_43173 using fun α => eq_of_log_nnreal_lem_2 hT (h_step_183 α) (Classical.choice (E₀ α).2.2.2.2.1)
  choose h_step_43552 h_step_45621 using fun α => eq_of_log_nnreal_lem_2 hT (h_step_183 α) (Classical.choice (E₀ α).2.2.2.2.2)
  have h_step_42453 := log_nnreal_le_lem_21 h_step_54337 hθ hT hσ ζ h_step_49150 h_step_44586 h_step_33576 (fun α => (hζ α).2) (fun α => (h_step_6966 α).2)
    (fun α => (h_step_25168 α).2) (fun α => (h_step_38405 α).2) h_step_39718 h_step_14729 h_step_43552 (fun α => (h_step_22581 α).2) (fun α => (h_step_43173 α).2)
    (fun α => (h_step_45621 α).2) h_step_46566 h_step_1727 h_step_22898 (fun α => ⟨(E₁ α).1, (E₁ α).2.1, (E₁ α).2.2.1⟩)
    (fun α => ⟨(E₁ α).2.2.2.1, (E₁ α).2.2.2.2.1, (E₁ α).2.2.2.2.2⟩) Q₂ h_step_54000 h_step_24580 (fun α => (E₂ α).2.1)
  have h_step_3229 : (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) = AuxStruct302.aux_decl_151 fun α => (h_step_32999 α).toAuxStruct96.toAuxStruct302 := by
    congr 1; funext α; exact (hζ α).1
  have em : (AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302) = AuxStruct302.aux_decl_151 fun α => (h_step_36343 α).toAuxStruct96.toAuxStruct302 := by
    congr 1; funext α; exact (h_step_6966 α).1
  rw [h_step_3229, em] at h_step_42453
  have hST : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_step_183 α
      _ = (Fintype.card σ : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hσ (Real.rpow_nonneg aux_sym_4786.le _)
      _ = sc.T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_add aux_sym_4786]; norm_num
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h_step_26114 : (Fintype.card σ : ℝ) ≤ sc.T := hσ.trans h_step_47979
    have aux_sym_9278 : sc.T ≤ sc.T ^ 3 := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 3 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      have : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
      rw [this]; nlinarith [sc.aux_sym_5686]
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have h_step_46539 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    (hq α).trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ aux_sym_9572)) (hQq α))
  have h_step_56123 : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (Nat.cast_nonneg _)) (hQq α)
  have hJ₀ := h Q₀ h_step_40118 (fun α => ⟨h_step_44408 α, h_step_18149 α⟩) h_step_32999
  have hle := aux_sym_10207.MeasureZmodNs10.card_of_zmod_log_lem_3 hT hσ h_step_183 h_step_32999 y hST hτ1 hq h_step_46539 θ hJ₀
  have h_step_22545 := aux_lem_9056 hle h_step_42453
  have hb := aux_sym_10207.AuxNs6586.aux_sym_3816 hT (M := (Fintype.card σ : ℝ)) (by positivity) hσ (by positivity) le_rfl
    aux_sym_4786.le le_rfl
  have hA : 0 ≤ (Fintype.card σ : ℝ) * (70 * sc.e + 40 * aux_sym_2300 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by linarith [sc.aux_sym_1729])
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have hB : 0 ≤ (Fintype.card σ : ℝ) * (50 * sc.e + 4 * aux_sym_2300 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by linarith [sc.aux_sym_1729])
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have h₀ : Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (h_step_36343 α).toAuxStruct96.toAuxStruct302) (zmod_nnreal_aux_2 θ q' y)
      ((δ + aux_decl_302 sc 1 + 2 * aux_decl_302 sc 3) * √(Fintype.card σ)) := aux_lem_29511 h_step_22545 (by nlinarith)
  have hd := aux_sym_10207.aux_sym_7357.aux_lem_32676 hT hσ (zmod_nnreal_aux_2 θ q' y) h_step_183 h_step_36343 h₀ h_step_56123 h_step_46566 aux_sym_5531
  refine aux_lem_29511 hd ?_
  have := aux_le_lem_3190 hT
  have h_step_35520 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  nlinarith

end aux_sym_10207.aux_sym_7357
