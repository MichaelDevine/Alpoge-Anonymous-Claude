module

public import Proofs.Measure.MeasureExpLog5
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.General.LogNnrealDefs4
public import Proofs.Measure.MeasureLogSqrtLe11
public import Proofs.Measure.MeasureDistExpNeZero
public import Proofs.General.SqrtNnrealLe7
public import Proofs.Measure.MeasureZmodDistLe28
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasureExpNnrealLt
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Finset.LogFinsetCardNonempty

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

set_option maxHeartbeats 800000 in
theorem log_sqrt_le_lem_68 (hS : aux_sym_9833.expNnrealDef_4) : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : aux_sym_6449 Pl h_step_43816 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.aux_sym_4055 a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R'' : ℕ}
    (hH : AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    aux_sym_6649 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → aux_decl_575 a ν Hn wi →
    (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' → (R'' : ℝ) ≤ sc.G ^ 7 →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (q α) ∧ zc + c * Real.log sc.T ≤ Real.log (e.aux_sym_4055 a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.aux_sym_4055 a q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.aux_sym_4055 a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ Fintype.card σ →
    ∀ (ζ : ∀ α, ZmodDistLogStruct2 w sc (q α) (aux_sym_9581 h η (auxDef_10359 A f) α))
      (ζ' : ∀ α, ZmodDistLogStruct2 w sc (e.aux_sym_4055 a q α) (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) α)),
    (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) → (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ' α)) →
      aux_sym_7087 (e.nnrealDef_8 hH.inj wi t R'' hH.aux_sym_1605 (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302)
        (Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) + o₁ sc) := by
  obtain ⟨c₁, hA⟩ := AuxNs994.log_sqrt_le_lem_91 hS
  obtain ⟨c₂, hN⟩ := AuxNs994.log_sqrt_le_lem_58 hS
  refine ⟨c₁ + 8 * c₂ + 1000, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_step_43816 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE h_step_23726 h_step_22233
    hSup h_step_26073 hR1 h_step_2433 hfl h_step_12873 hlo h_step_51167 h_step_35865 h_step_44159 h_step_40692 hUT hM1 ζ ζ' hζ hζ'
  have hT := hE.aux_sym_4140
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have down : ∀ c' : ℕ, c' ≤ c₁ + 8 * c₂ + 1000 →
      aux_sym_6649 c' Θ sc h η (Fintype.card σ) ∧ sc.T ^ c' ≤ (t : ℝ) ∧
      (∀ α, zc + c' * Real.log sc.T ≤ Real.log (q α) ∧ zc + c' * Real.log sc.T ≤ Real.log (e.aux_sym_4055 a q α) ∧
        Real.log (q α) ≤ z ∧ Real.log (e.aux_sym_4055 a q α) ≤ z) ∧
      (∀ α, ((m : ℝ) + 1) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (q α) ∧
        ((m : ℝ) + 1) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (e.aux_sym_4055 a q α)) ∧
      (∀ α, 20 * Θ + c' * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) := by
    intro c' hc'
    have aux_sym_446 : (c' : ℝ) * Real.log sc.T ≤ ((c₁ + 8 * c₂ + 1000 : ℕ) : ℝ) * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc') h_step_8625
    refine ⟨aux_sym_6649.mono hc' hE, (pow_le_pow_right₀ aux_sym_9572 hc').trans h_step_23726, fun α => ?_, fun α => ?_, fun α => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hfl α
      exact ⟨by linarith, by linarith, h3, h4⟩
    · obtain ⟨h1, h2⟩ := h_step_35865 α
      exact ⟨by linarith, by linarith⟩
    · linarith [h_step_40692 α]
  obtain ⟨aux_sym_4735, h_step_50869, h_step_7483, h_step_9962, h_step_29283⟩ := down c₁ (by omega)
  have h_step_51502 := hA hH aux_sym_4735 h_step_50869 h_step_22233 hSup h_step_26073 hR1 h_step_2433 h_step_7483 h_step_12873 hlo h_step_51167 h_step_9962 h_step_44159 h_step_29283 hUT ζ hζ
  obtain ⟨aux_sym_2947, h_step_49059, h_step_10845, h_step_34637, h_step_10483⟩ := down c₂ (by omega)
  have aux_sym_3331 := hN hH aux_sym_2947 h_step_49059 h_step_22233 hSup h_step_26073 hR1 h_step_2433 h_step_10845 h_step_12873 hlo h_step_51167 h_step_34637 h_step_44159 h_step_10483 hUT hM1 ζ hζ
  have h_step_45105 : (2 : ℝ) ≤ Real.log sc.T := by
    have he1 := Real.exp_one_lt_d9
    have aux_sym_5187 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h_step_9279 : Real.exp 2 ≤ sc.T := by
      have : Real.exp 2 ≤ 9 := by rw [aux_sym_5187]; nlinarith [Real.exp_pos 1]
      exact this.trans (le_trans (by norm_num : (9 : ℝ) ≤ 10) ((le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)).trans hT.1))
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) h_step_9279
  have h_step_8675 : (2 : ℝ) ≤ Θ := h_step_45105.trans hE.aux_sym_10458
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_41210 := hE.fld_1300
  have h_step_38948 : (1 : ℝ) ≤ Hn := by
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, by have := hH.aux_sym_4204; omega⟩
    exact le_trans (by exact_mod_cast h1) h2
  have h_step_38067 : 0 ≤ Real.log Hn := Real.log_nonneg h_step_38948
  have h_step_25833 : 0 < η := hE.fld_2681
  have h_step_21851 : η ≤ 1 := hE.fld_1681.trans (Real.rpow_le_one_of_one_le_of_nonpos h_step_36657 (neg_nonpos.2 (Nat.cast_nonneg _)))
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_47700 : 0 ≤ ϖ := hH.fld_717
  have aux_sym_7333 : (0 : ℝ) ≤ (Fintype.card σ : ℝ) := Nat.cast_nonneg _
  have h_step_25517 : ∀ α, (e.aux_sym_4055 a q α : ℝ) ≤ 2 * q α := fun α => by
    exact_mod_cast SqrtNnrealNs3.aux_le_lem_3902 e hH.aux_sym_3161 q α
  have h_step_27044 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_step_39482 : ∀ α, (1 : ℝ) ≤ e.aux_sym_4055 a q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (e.aux_sym_4055 a q α))
  obtain ⟨Q, h_step_49587⟩ : ∃ Q : σ → ℕ, Q = fun α => ⌈max (Real.exp lo) ((e.aux_sym_4055 a q α : ℝ) * sc.T ^ 10)⌉₊ := ⟨_, rfl⟩
  have h_step_21920 : ∀ α, 1 ≤ max (Real.exp lo) ((e.aux_sym_4055 a q α : ℝ) * sc.T ^ 10) := fun α =>
    le_max_of_le_right (one_le_mul_of_one_le_of_one_le (h_step_39482 α) (one_le_pow₀ aux_sym_9572))
  have h_step_30814 : ∀ α, max (Real.exp lo) ((e.aux_sym_4055 a q α : ℝ) * sc.T ^ 10) ≤ Q α := fun α => by
    rw [h_step_49587]; exact Nat.le_ceil _
  have h_step_56087 : ∀ α, (Q α : ℝ) < max (Real.exp lo) ((e.aux_sym_4055 a q α : ℝ) * sc.T ^ 10) + 1 := fun α => by
    rw [h_step_49587]; exact Nat.ceil_lt_add_one (by linarith [h_step_21920 α])
  have h_step_18664 : ∀ α, (0 : ℝ) < Q α := fun α => by linarith [h_step_21920 α, h_step_30814 α]
  haveI : ∀ α, NeZero (Q α) := fun α => ⟨fun h0 => by have := h_step_18664 α; rw [h0, Nat.cast_zero] at this; linarith⟩
  have hQ : ∀ α, (e.aux_sym_4055 a q α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => (le_max_right _ _).trans (h_step_30814 α)
  have h_step_18382 : ∀ α, lo ≤ Real.log (Q α) := fun α => by
    calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (Q α) := Real.log_le_log (Real.exp_pos lo) ((le_max_left _ _).trans (h_step_30814 α))
  have h_step_7095 : ∀ α, Real.log (Q α) ≤ U - Real.log Hn - 20 * Real.log sc.T := fun α => by
    have aux_sym_7560 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have h_step_2231 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have aux_sym_8407 : 2 * Real.exp lo ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      calc 2 * Real.exp lo = Real.exp (Real.log 2 + lo) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have aux_sym_6691 : 2 * ((e.aux_sym_4055 a q α : ℝ) * sc.T ^ 10) ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      calc 2 * ((e.aux_sym_4055 a q α : ℝ) * sc.T ^ 10) ≤ 4 * (q α : ℝ) * sc.T ^ 10 := by
            nlinarith [h_step_25517 α, pow_pos aux_sym_4786 10]
        _ = Real.exp (Real.log 4 + Real.log (q α) + Real.log (sc.T ^ 10)) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (h_step_27044 α),
              Real.exp_log (pow_pos aux_sym_4786 10)]
        _ ≤ _ := by
            apply Real.exp_le_exp.2
            rw [Real.log_pow]
            push_cast
            linarith [h_step_51167 α]
    have aux_sym_9087 : 2 * max (Real.exp lo) ((e.aux_sym_4055 a q α : ℝ) * sc.T ^ 10) ≤
        Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]; exact max_le aux_sym_8407 aux_sym_6691
    have aux_sym_5404 : (Q α : ℝ) ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      linarith [h_step_56087 α, h_step_21920 α]
    calc Real.log (Q α) ≤ Real.log (Real.exp (U - Real.log Hn - 20 * Real.log sc.T)) :=
          Real.log_le_log (h_step_18664 α) aux_sym_5404
      _ = _ := Real.log_exp _
  have h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    linarith [h_step_7095 α]
  have aux_sym_3377 : ∀ α, w.AuxNs3805 sc (Q α) (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) α) := fun α =>
    Classical.choice ((hSup (nnrealDef_75 e h η lam A f α) (of_nnreal_lem_446 hH α)).1 (Q α) (h_step_18382 α)
      (by linarith [h_step_7095 α]))
  have h_step_33341 : ∀ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) α)
      (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) α) ≤ Θ := fun α => by
    have h_step_40752 : 1 ≤ sc.Y := by linarith [sc.aux_le_lem_6323]
    have hs : ∀ j μ, (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) α) j μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun j μ hj =>
      ⟨((aux_sym_3377 α).supp j μ hj).1, lt_of_lt_of_le ((aux_sym_3377 α).supp j μ hj).2 sc.aux_le_lem_5434⟩
    exact (log_le_of_measurable_nnreal_lem_2 (aux_sym_3377 α).aux_sym_3831.1 (aux_sym_3377 α).le_one h_step_40752 hs).trans hE.log_fld_55
  have hgp : ∀ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) α)
      (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) α) ≤ Θ ^ 2 := fun α => (h_step_33341 α).trans (by nlinarith)
  have h_step_51441 : (∑ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) α)
      (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) α)) ≤ Θ ^ 2 * (Fintype.card σ : ℝ) := by
    calc _ ≤ ∑ _α : σ, Θ ^ 2 := Finset.sum_le_sum fun α _ => hgp α
      _ = Θ ^ 2 * (Fintype.card σ : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsG : Real.sqrt (∑ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) α)
      (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) α)) ≤ Θ * Real.sqrt (Fintype.card σ : ℝ) := by
    calc _ ≤ Real.sqrt (Θ ^ 2 * (Fintype.card σ : ℝ)) := Real.sqrt_le_sqrt h_step_51441
      _ = Θ * Real.sqrt (Fintype.card σ : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg Θ), Real.sqrt_sq (by linarith)]
  have aux_sym_5406 : ∀ n : ℕ, n ≠ 0 → n ≤ c₁ + 8 * c₂ + 1000 → Θ ≤ sc.T ^ ((n : ℝ)⁻¹) := fun n hn hnc =>
    SqrtNnrealNs3.aux_le_lem_9654 h_step_36657 hn hnc h_step_41210
  have aux_sym_7601 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := aux_sym_5406 1000 (by norm_num) (by omega); rw [one_div]; exact_mod_cast this
  have h_step_24167 : Θ ≤ sc.T ^ (1 / 8 : ℝ) := by
    have := aux_sym_5406 8 (by norm_num) (by omega); rw [one_div]; exact_mod_cast this
  have hP1 : (1 : ℝ) ≤ Θ ^ c₂ := one_le_pow₀ h_step_36657
  have h_step_18568 : Θ ^ c₂ ≤ sc.T ^ (1 / 8 : ℝ) := by
    have h_step_21241 : (Θ ^ c₂) ^ 8 ≤ sc.T := by
      rw [← pow_mul]; exact (pow_le_pow_right₀ h_step_36657 (by omega)).trans h_step_41210
    have := SqrtNnrealNs3.aux_le_lem_9654 (c := 8) (n := 8) hP1 (by norm_num) le_rfl h_step_21241
    rw [one_div]; exact_mod_cast this
  have h_step_17156 : (6 : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by
    have aux_sym_10106 : (6 : ℝ) ^ 16 ≤ sc.T :=
      ((pow_le_pow_left₀ (by norm_num) (by norm_num : (6 : ℝ) ≤ 10) 16).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 16 ≤ 5000))).trans hT.1
    have := SqrtNnrealNs3.aux_le_lem_9654 (c := 16) (n := 16) (by norm_num : (1 : ℝ) ≤ 6) (by norm_num) le_rfl aux_sym_10106
    rw [one_div]; exact_mod_cast this
  have h_step_35520 : Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by
    have h_step_22220 : (Fintype.card σ : ℝ) ≤ (sc.T ^ (1 / 16 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
      exact hE.aux_sym_2731.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
    calc Real.sqrt (Fintype.card σ : ℝ) ≤ Real.sqrt ((sc.T ^ (1 / 16 : ℝ)) ^ 2) := Real.sqrt_le_sqrt h_step_22220
      _ = sc.T ^ (1 / 16 : ℝ) := Real.sqrt_sq (by positivity)
  have aux_sym_2708 : sc.T ^ (1 / 8 : ℝ) * sc.T ^ (1 / 16 : ℝ) * sc.T ^ (1 / 16 : ℝ) = sc.T ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add aux_sym_4786, ← Real.rpow_add aux_sym_4786]; norm_num
  have aux_sym_10464 : sc.T ^ (1 / 4 : ℝ) * sc.T ^ (1 / 4 : ℝ) = sc.T ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add aux_sym_4786]; norm_num
  have h_step_43377 : (2 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have : sc.T ^ (1 / 16 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    linarith
  have h_step_6475 : 0 < o₁ sc := Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_6791 : o₁ sc ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have hce : aux_sym_7357.auxDef_10536 sc ≤ o₁ sc := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_15648 : 0 ≤ aux_sym_7357.auxDef_10536 sc := (Real.rpow_pos_of_pos aux_sym_4786 _).le
  have h_step_26114 : (Fintype.card σ : ℝ) / sc.T ≤ o₁ sc ^ 2 := by
    have h1 : (Fintype.card σ : ℝ) / sc.T ≤ sc.T ^ (1 / 1000 - 1 : ℝ) := by
      rw [Real.rpow_sub aux_sym_4786, Real.rpow_one]
      exact div_le_div_of_nonneg_right hE.aux_sym_2731 aux_sym_4786.le
    have h2 : o₁ sc ^ 2 = sc.T ^ (-((1 / 3 : ℝ) ^ 5) * 2) := by
      unfold o₁ aux_sym_7357.aux_decl_302; rw [Real.rpow_mul aux_sym_4786.le, Real.rpow_two]
    rw [h2]; exact h1.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  have h_step_17836 : ϖ ≤ 4 := by
    have h_step_35628 : 0 < J := by linarith [hH.aux_sym_1946]
    have hl : Real.log J ≤ J := (Real.log_le_sub_one_of_pos h_step_35628).trans (by linarith)
    have h_step_42554 : ϖ ^ 2 ≤ 10 := by
      rw [hH.log_fld_52, div_le_iff₀ h_step_35628]; nlinarith
    nlinarith only [h_step_42554, hH.fld_717]
  set s := Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) with hs
  have hs0 : 0 ≤ s := add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h_step_25833.le _)) (Real.sqrt_nonneg _)
  have h_step_6837 : s ≤ 4 := by
    have a1 : Real.sqrt ϖ ≤ 2 := (Real.sqrt_le_sqrt h_step_17836).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num))
    have a2 : η ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one h_step_25833.le h_step_21851 (by norm_num)
    have a3 : Real.sqrt (o₁ sc) ≤ 1 := (Real.sqrt_le_sqrt h_step_6791).trans_eq Real.sqrt_one
    linarith
  have h_step_26966 : ϖ ≤ s ^ 2 := by
    have : ϖ = Real.sqrt ϖ ^ 2 := (Real.sq_sqrt hH.fld_717).symm
    have h0 : Real.sqrt ϖ ≤ s := by
      have := Real.rpow_nonneg h_step_25833.le (1 / 4 : ℝ); have := Real.sqrt_nonneg (o₁ sc); linarith
    nlinarith only [this, h0, Real.sqrt_nonneg ϖ]
  have h_step_50033 : Real.sqrt η ≤ s ^ 2 := by
    have h4 : Real.sqrt η = (η ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_25833.le, Real.sqrt_eq_rpow]; norm_num
    have h0 : η ^ (1 / 4 : ℝ) ≤ s := by
      have := Real.sqrt_nonneg ϖ; have := Real.sqrt_nonneg (o₁ sc); linarith
    rw [h4]; nlinarith only [h0, Real.rpow_nonneg h_step_25833.le (1 / 4 : ℝ)]
  have aux_sym_10391 : o₁ sc ≤ s ^ 2 := by
    have : o₁ sc = Real.sqrt (o₁ sc) ^ 2 := (Real.sq_sqrt h_step_6475.le).symm
    have h0 : Real.sqrt (o₁ sc) ≤ s := by
      have := Real.sqrt_nonneg ϖ; have := Real.rpow_nonneg h_step_25833.le (1 / 4 : ℝ); linarith
    nlinarith only [this, h0, Real.sqrt_nonneg (o₁ sc)]
  set e₀ := Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ) with h_step_43766
  have h_step_54353 : 0 ≤ ϖ + Real.sqrt η + o₁ sc := add_nonneg (add_nonneg h_step_47700 (Real.sqrt_nonneg _)) h_step_6475.le
  have h_step_47883 : 0 ≤ e₀ := mul_nonneg (mul_nonneg (by linarith) h_step_54353) (Real.sqrt_nonneg _)
  have h_step_47168 : e₀ ≤ 3 * Θ ^ c₂ * s ^ 2 * Real.sqrt (Fintype.card σ : ℝ) := by
    rw [h_step_43766]
    have : ϖ + Real.sqrt η + o₁ sc ≤ 3 * s ^ 2 := by linarith
    calc Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)
        ≤ Θ ^ c₂ * (3 * s ^ 2) * Real.sqrt (Fintype.card σ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by linarith)) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have h_step_22552 : e₀ ≤ sc.T ^ (1 / 4 : ℝ) := by
    have : ϖ + Real.sqrt η + o₁ sc ≤ 6 := by
      have : Real.sqrt η ≤ 1 := (Real.sqrt_le_sqrt h_step_21851).trans_eq Real.sqrt_one
      linarith
    rw [h_step_43766, ← aux_sym_2708]
    calc Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)
        ≤ sc.T ^ (1 / 8 : ℝ) * 6 * sc.T ^ (1 / 16 : ℝ) :=
          mul_le_mul (mul_le_mul h_step_18568 this h_step_54353 (by positivity)) h_step_35520 (Real.sqrt_nonneg _) (by positivity)
      _ ≤ _ := by gcongr
  have hy : ∀ X : aux_sym_1797 → ∀ α, ZMod (e.aux_sym_4055 a q α), AuxNs2909 X →
      aux_sym_2804 ((e.nnrealDef_8 hH.inj wi t R'' hH.aux_sym_1605 (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)).Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    have h1 := aux_sym_3331 X hX
    have h3 : Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
      rw [← aux_sym_2708]
      have h_step_47774 : (1 : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by linarith
      calc Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 8 : ℝ) * sc.T ^ (1 / 16 : ℝ) := by gcongr
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h_step_47774
    rw [← aux_sym_10464]
    have h4 := mul_le_mul_of_nonneg_right h_step_43377 (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ))
    linarith [hsG]
  have h_step_42453 := aux_sym_7357.card_sum_of_zmod_lem_2 (p := aux_sym_9581 h η (nnrealDef_75 e h η lam A f)) hT hE.aux_sym_2731 (aux_sym_2733 := Θ) h_step_36657 aux_sym_7601
    hgp (e.nnrealDef_8 hH.inj wi t R'' hH.aux_sym_1605 (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) h_step_51502 hy h_step_47883 h_step_22552 aux_sym_3331 hQ
    (fun α => ⟨h_step_18382 α, h_step_7095 α⟩) h_step_49029 aux_sym_3377 hζ'
  refine fun X hX => (h_step_42453 X hX).trans ?_
  have hδ : Θ * Real.sqrt η + 3 * o₁ sc + aux_sym_7357.auxDef_10536 sc ≤ 5 * Θ * s ^ 2 := by
    have : Θ * Real.sqrt η ≤ Θ * s ^ 2 := mul_le_mul_of_nonneg_left h_step_50033 (by linarith)
    have : o₁ sc ≤ Θ * s ^ 2 := le_trans aux_sym_10391 (le_mul_of_one_le_left (sq_nonneg s) h_step_36657)
    linarith
  have hc : (Θ ^ c₂) ^ 2 * Θ ^ 10 ≤ Θ ^ (2 * (c₁ + 8 * c₂ + 1000)) := by
    rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ h_step_36657 (by omega)
  exact SqrtNnrealNs3.aux_le_lem_8524 h_step_8675 hP1 hs0 h_step_6837 aux_sym_7333 h_step_6475.le h_step_47883 h_step_47168 hsG hδ h_step_26114 hc

end aux_sym_10207.aux_sym_5838
