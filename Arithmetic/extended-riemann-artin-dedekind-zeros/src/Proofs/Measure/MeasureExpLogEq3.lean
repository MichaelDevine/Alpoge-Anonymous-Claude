module

public import Proofs.Measure.MeasureLogSqrtDefs
public import Proofs.General.ExpLogSqrt9
public import Proofs.General.LogNnrealLe3
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureExpLogEq4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.MeasureExpNs2

theorem log_eq_lem_40 (k : ℕ) : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
  push_cast
  exact Real.log_pow 2 k

theorem aux_le_lem_10432 {T : ℝ} (hT : 0 < T) {a b n k : ℕ} (hab : a + 2 * n ≤ b)
    (hk : (k : ℝ) * Real.log T ≤ n) : ((2 ^ a : ℕ) : ℝ) * T ^ k ≤ ((2 ^ b : ℕ) : ℝ) := by
  have aux_sym_7560 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : T ^ k ≤ (2 : ℝ) ^ (2 * n) := by
    rw [← Real.log_le_log_iff (pow_pos hT k) (by positivity : (0 : ℝ) < 2 ^ (2 * n)), Real.log_pow,
      Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_7560 hn]
  push_cast
  calc (2 : ℝ) ^ a * T ^ k ≤ 2 ^ a * 2 ^ (2 * n) := by gcongr
    _ = 2 ^ (a + 2 * n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem aux_le_lem_10590 {T Θ t τ : ℝ} (hΘ : 1 ≤ Θ) (aux_sym_7601 : Θ ^ 4 ≤ T) (aux_sym_9449 : 0 ≤ t) (htT : t ≤ T)
    (h_step_31128 : 0 ≤ τ) (hτ : τ ≤ Θ ^ 4 * (T ^ 4)⁻¹) : aux_sym_9833.aux_sym_406 τ t ≤ 2 * T⁻¹ := by
  have hT : 1 ≤ T := le_trans (one_le_pow₀ hΘ) aux_sym_7601
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_9666 : T ≠ 0 := aux_sym_4786.ne'
  have h_step_23845 : 0 < Θ := by linarith
  have ha : 0 < T / Θ := div_pos aux_sym_4786 h_step_23845
  have h1 : τ ≤ ((T / Θ) ^ 4)⁻¹ := by
    rw [div_pow, inv_div, div_eq_mul_inv]
    exact hτ
  have aux_sym_4030 : τ ^ ((3 : ℝ) / 4) ≤ ((T / Θ) ^ 3)⁻¹ := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (((T / Θ) ^ 4)⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_step_31128 h1 (by norm_num)
      _ = ((T / Θ) ^ 3)⁻¹ := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (T / Θ) 4, ← Real.rpow_mul ha.le,
          show ((4 : ℕ) : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : ((T / Θ) ^ 3)⁻¹ ≤ (T ^ 2)⁻¹ := by
    rw [div_pow, inv_div, div_le_iff₀ (by positivity)]
    have e1 : (T ^ 2)⁻¹ * T ^ 3 = T := by
      field_simp
    rw [e1]
    nlinarith [pow_le_pow_right₀ hΘ (show 3 ≤ 4 by norm_num)]
  have h3 : τ * t ≤ (T ^ 2)⁻¹ := by
    calc τ * t ≤ Θ ^ 4 * (T ^ 4)⁻¹ * T := mul_le_mul hτ htT aux_sym_9449 (by positivity)
      _ ≤ T * (T ^ 4)⁻¹ * T := by gcongr
      _ = (T ^ 2)⁻¹ := by
        field_simp
  have h4 : 3 * τ ^ ((3 : ℝ) / 4) + τ * t ≤ (2 * T⁻¹) ^ 2 := by
    have e2 : (2 * T⁻¹) ^ 2 = 4 * (T ^ 2)⁻¹ := by
      rw [mul_pow, inv_pow]
      norm_num
    rw [e2]
    linarith
  unfold aux_sym_9833.aux_sym_406
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * t) ≤ Real.sqrt ((2 * T⁻¹) ^ 2) := Real.sqrt_le_sqrt h4
    _ = 2 * T⁻¹ := Real.sqrt_sq (by positivity)

theorem aux_le_lem_5412 {sc : aux_sym_9833.AuxStruct286} {k : ℕ} (hk : k ≤ 9) : aux_sym_7357.aux_decl_302 sc k ≤ aux_sym_7357.aux_decl_302 sc 9 := by
  unfold aux_sym_7357.aux_decl_302
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [sc.aux_sym_5686])
  rw [neg_le_neg_iff]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk

end aux_sym_10207.AuxNs200.AuxNs1625.MeasureExpNs2

namespace aux_sym_10207.AuxNs200.AuxNs1625

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838
set_option maxHeartbeats 800000 in
theorem exp_log_le_lem_22 (hH : expNnrealDef_4) : ∃ h_step_15061 C₀ : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_step_41925 Θ : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ : ℤ} {σ : Type} [Fintype σ]
      [DecidableEq σ] [Nonempty σ] {K P' P : σ → aux_sym_2427} {e ex e₂ e₃ : ℕ} {D R o ε U δ δ₁ : ℝ}
      (θ : ℝ≥0) (u : AuxStruct302 w (Box fun _ : σ => 2 ^ e)),
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η (2 * Fintype.card σ) → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ h_step_41925 →
    m ≤ sc.n → (∀ α, (K α).AuxNs149 m k₀ (logDef_79 η)) → (∀ α, (P' α).AuxNs149 m k₀ (logDef_79 η)) →
    (∀ α, (P α).AuxNs149 m k₀ (logDef_79 η)) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → (e : ℝ) * Real.log 2 ≤ h_step_41925 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → 0 ≤ ε → ε ≤ 1 →
    3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 → ex + 2 * sc.n ≤ e → e₂ + 2 * sc.n ≤ e →
    e₃ + 4 * sc.n ≤ ex → e₃ + 4 * sc.n ≤ e₂ → m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e₃ * Real.log 2 →
    (∀ J : ∀ α, w.AuxNs3805 sc (2 ^ e) (aux_sym_9581 h η K α),
      aux_sym_7087 u (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (ε * Real.sqrt (Fintype.card σ))) →
    AuxNs243 u R D o → aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η K) u (3 * sc.n * Real.log sc.Y) U δ →
    (∀ ζ : ∀ α, ZmodDistLogStruct2 w sc (2 ^ e₂) (aux_sym_9581 h η P' α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      Le zmodDef_292 u (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (δ₁ * Real.sqrt (Fintype.card σ))) →
    AuxNs462 u (sc.T ^ (1 / 1000 : ℝ)) 2 (sc.T)⁻¹ →
    Nonempty (LogSqrtNnrealStruct w sc h η σ θ K P e ex e₃ (D + h) (Θ ^ 3) (o + sc.T ^ (-(9 / 10 : ℝ))) (ε + η)
      (sc.T ^ (1 / 1000 : ℝ)) 22 (sc.T)⁻¹ (3 * sc.n * Real.log sc.Y) (U - Θ) (2 * δ + η) (2 * δ₁ + η)) := by
  obtain ⟨cs, hsa⟩ := zmod_log_le_lem_16
  obtain ⟨h_step_17228, hF⟩ := aux_le_lem_7664 (cs + 1000)
  obtain ⟨h_step_42208, h_step_23669, hsup⟩ := exp_log_le_lem_86 hH
  refine ⟨max h_step_17228 h_step_42208, max h_step_23669 (cs + 1000), fun ce hce => ?_⟩
  obtain ⟨cf, hcf⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨aux_sym_1945, hcu⟩ := hsup ce (le_of_max_le_right hce)
  refine ⟨cf + aux_sym_1945 + (cs + 1000), ?_⟩
  intro B x h_step_41925 Θ w sc h η m k₀ σ _ _ _ K P' P e ex e₂ e₃ D R o ε U δ δ₁ θ u hx hst hk₀ hX hm hK hP' hP
    h_step_37396 h_step_14488 hKP h_step_28376 aux_sym_8118 aux_sym_3777 h_step_12408 hR hD0 hD h_step_6475 ho he aux_sym_6035 hδ h_step_10635 hδ₁ hε0 hε hlo hex he₂ h_step_37920 h_step_37250 aux_sym_1439
    h_step_42453 aux_sym_8683 h_step_40959 aux_sym_10764 aux_sym_3024
  obtain ⟨h_step_50137, aux_sym_7719, -, -, -, -, h_step_10213, h_step_53678, h_step_2355, h_step_6216⟩ :=
    hcf hx (AuxNs3481.mono hx (by omega) (le_max_right _ _) le_rfl hst)
  have h_step_40882 := AuxNs3481.mono (c' := aux_sym_1945) (C₀' := h_step_23669) hx (by omega) (le_max_left _ _) le_rfl hst
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_16016 : (100 : ℝ) ≤ Θ := hst.step.ge
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans h_step_6216
  have aux_sym_8602 : (0 : ℝ) < h := by linarith
  have h_step_14704 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have hlh : ((cs + 1000 : ℕ) : ℝ) * Real.log sc.T ≤ Real.log h := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h_step_6216
  push_cast at hlh
  have h_step_17450 : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul aux_sym_8602.ne' aux_sym_4786.ne'
  have h_step_2540 : 0 ≤ Real.log h := Real.log_nonneg h_step_23650
  have h_step_51383 : Real.log (h * sc.T) ≤ Θ := hst.step.hT
  have h_step_35424 : (0 : ℝ) ≤ cs := Nat.cast_nonneg cs
  have h_step_33251 : Real.log h + Real.log sc.T ≤ Θ := h_step_17450 ▸ h_step_51383
  have h_step_35979 : 1000 * Real.log sc.T ≤ Θ := by linarith [mul_nonneg h_step_35424 h_step_14704]
  have aux_sym_6924 : ((cs : ℝ) + 1000) * Real.log sc.T ≤ sc.n := by
    have hc := hst.log_fld_44
    have h1 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [h_step_17450]; linarith
    have h2 : 0 ≤ Real.log (h * sc.T) := by linarith
    push_cast at hc
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cs + 1000),
      mul_nonneg (by positivity : (0 : ℝ) ≤ cf + aux_sym_1945) h2]
  have h_step_29614 : ((10 : ℕ) : ℝ) * Real.log sc.T ≤ sc.n := by push_cast; linarith [mul_nonneg h_step_35424 h_step_14704]
  have h_step_18113 : (cs : ℝ) * Real.log sc.T ≤ sc.n := by linarith
  have h_step_26633 : Θ ^ (cs + 1000) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    h_step_2355.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  have htT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have aux_sym_9449 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_21966 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := (pow_le_pow_right₀ h_step_36657 (by omega)).trans h_step_26633
  have h_step_51837 : Θ ^ 4 ≤ sc.T := ((pow_le_pow_right₀ h_step_36657 (by omega)).trans h_step_26633).trans htT
  have h_step_40774 : Θ ^ 3 ≤ sc.T := h_step_21966.trans htT
  have h_step_8675 : 100 * Θ ≤ Θ ^ 2 := by linarith [mul_le_mul_of_nonneg_right h_step_16016 h_step_23845.le]
  have h_step_7507 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by linarith [mul_le_mul_of_nonneg_right h_step_16016 (sq_nonneg Θ)]
  have aux_sym_7601 : Θ ≤ sc.T := by linarith
  have h_step_25833 : 0 < η := hst.step.aux_sym_10092
  have h_step_16228 : Θ⁻¹ ≤ η := (inv_le_comm₀ h_step_25833 h_step_23845).mp hst.step.eta
  have h_step_4308 : 0 ≤ aux_sym_7357.aux_decl_302 sc 9 := Real.rpow_nonneg aux_sym_4786.le _
  have hE : 100 * aux_sym_7357.aux_decl_302 sc 9 ≤ η := by
    have : 100 ≤ Θ ^ (cs + 1000) := h_step_16016.trans (le_self_pow₀ h_step_36657 (by omega))
    linarith [mul_le_mul_of_nonneg_right this h_step_4308]
  have h_step_10087 : (0 : ℝ) ≤ (sc.T)⁻¹ := by positivity
  have hTi : 10000 * (sc.T)⁻¹ ≤ η := by
    have : 10000 * (sc.T)⁻¹ ≤ Θ⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ aux_sym_4786, inv_mul_eq_div, le_div_iff₀ h_step_23845]
      linarith
    linarith
  have hN1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h_step_5841 : 2 * (Fintype.card σ : ℝ) ≤ Θ := by exact_mod_cast hst.step.names
  have h_step_38040 : (e : ℝ) * Real.log 2 ≤ Θ := he.trans hst.fld_583
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_24669 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_step_16731 : (0 : ℝ) ≤ (e : ℝ) * Real.log 2 := by positivity
  have h_step_55190 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.step.aux_sym_4386
  have h_step_19380 : (θ : ℝ) ≤ 1 := by exact_mod_cast h_step_14488
  have he'' : sc.e ≤ (sc.T ^ cs)⁻¹ :=
    aux_sym_7719.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
  have h_step_49911 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  obtain ⟨h_step_1605, -⟩ := hcu hx h_step_40882 hk₀ hX hm h_step_49911
  have h_step_31304 : 2 * (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (e : ℝ) * Real.log 2 + 1 ≤ 2 * Θ := by linarith
    linarith [mul_le_mul h_step_5841 h1 (by positivity) h_step_23845.le]
  have h_step_41408 : 3 * sc.n * Real.log sc.Y + 30 * Real.log sc.T ≤ U := by linarith
  have h_step_6272 : ∀ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ (e : ℝ) * Real.log 2 + 1 := fun _ => by
    rw [MeasureExpNs2.log_eq_lem_40]; linarith
  have h_step_48496 : (1 : ℝ) ≤ (e : ℝ) * Real.log 2 + 1 := by linarith
  have h_step_647 : ∀ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U := fun _ => by
    rw [MeasureExpNs2.log_eq_lem_40]; linarith
  have h_step_51289 : ∀ _α : σ, (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ Real.log ((2 ^ e₃ : ℕ) : ℝ) :=
    fun _ => by rw [MeasureExpNs2.log_eq_lem_40]; exact aux_sym_1439
  have h_step_25956 : ∀ _α : σ, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ =>
    MeasureExpNs2.aux_le_lem_10432 aux_sym_4786 hex h_step_29614
  have h_step_5460 : ∀ _α : σ, ((2 ^ e₂ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ =>
    MeasureExpNs2.aux_le_lem_10432 aux_sym_4786 he₂ h_step_29614
  have h_step_47897 : ∀ _α : σ, ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ ex : ℕ) : ℝ) := fun _ =>
    MeasureExpNs2.aux_le_lem_10432 aux_sym_4786 (by omega) h_step_29614
  have h_step_48227 : ∀ _α : σ, ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e₂ : ℕ) : ℝ) := fun _ =>
    MeasureExpNs2.aux_le_lem_10432 aux_sym_4786 (by omega) h_step_29614
  have h_step_17606 : ∀ _α : σ, ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ cs ≤ ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) := fun _ =>
    MeasureExpNs2.aux_le_lem_10432 aux_sym_4786 le_rfl h_step_18113
  have hc0 : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr aux_sym_4786
  have h_step_49662 : ∀ _α : σ, ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := fun _ => by
    push_cast
    gcongr
    exact Nat.le_ceil _
  have h_step_24219 : ∀ _α : σ, Real.log ((2 ^ e * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun _ => by
    have hc1 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
      have := Nat.ceil_lt_add_one aux_sym_4786.le
      linarith
    have hlc : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
      rw [← Real.log_mul (by norm_num) aux_sym_4786.ne']
      exact Real.log_le_log hc0 hc1
    push_cast
    rw [Real.log_mul (by positivity) (pow_pos hc0 10).ne', Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h_step_19362 : ∀ _α : σ, 3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ e : ℕ) : ℝ) := fun _ => by
    rw [MeasureExpNs2.log_eq_lem_40]; exact hlo
  have h_step_46361 : (ex : ℝ) ≤ e := by exact_mod_cast (show ex ≤ e by omega)
  have h_step_40473 : (ex : ℝ) * Real.log 2 ≤ (e : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right h_step_46361 aux_sym_7560.le
  have aux_sym_6804 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hNe : 2 * (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ Θ * Θ := mul_le_mul h_step_5841 h_step_38040 h_step_16731 h_step_23845.le
  have h_step_22122 : ∑ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [MeasureExpNs2.log_eq_lem_40, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_nonneg aux_sym_6804 h_step_16731]
  have f32 : ∑ _α : σ, Real.log ((2 ^ ex : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [MeasureExpNs2.log_eq_lem_40, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_nonneg aux_sym_6804 h_step_16731, mul_le_mul_of_nonneg_left h_step_40473 aux_sym_6804]
  have h_step_32889 : Real.log ((∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) * ∏ _α : σ, ((2 ^ ex : ℕ) : ℝ)) ≤ Θ ^ 2 := by
    simp only [Finset.prod_const, Finset.card_univ]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, MeasureExpNs2.log_eq_lem_40,
      MeasureExpNs2.log_eq_lem_40]
    linarith [mul_le_mul_of_nonneg_left h_step_40473 aux_sym_6804]
  have hrange : R + 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹)) + 20 ≤ Θ ^ 3 := by
    have hlg : Real.log (Θ / (sc.T)⁻¹) = Real.log Θ + Real.log sc.T := by
      rw [div_inv_eq_mul, Real.log_mul h_step_23845.ne' aux_sym_4786.ne']
    have h_step_38994 : Real.log Θ ≤ Real.log sc.T := Real.log_le_log h_step_23845 aux_sym_7601
    have h_step_28520 : 0 ≤ Real.log Θ := Real.log_nonneg h_step_36657
    have h_step_54337 : (0 : ℝ) ≤ θ := θ.2
    have hA : ((θ : ℝ) + 2) * (1 + Real.log (Θ / (sc.T)⁻¹)) ≤ 3 * (1 + Θ / 500) := by
      rw [hlg]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have hB : 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹)) ≤ 200 * Θ * (3 * (1 + Θ / 500)) := by
      calc 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹))
          = 200 * Θ * (((θ : ℝ) + 2) * (1 + Real.log (Θ / (sc.T)⁻¹))) := by ring
        _ ≤ 200 * Θ * (3 * (1 + Θ / 500)) := mul_le_mul_of_nonneg_left hA (by positivity)
    linarith
  have h_step_27233 : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have aux_sym_2979 : (10 : ℝ) ^ 6 ≤ sc.T := by linarith
    have h_step_986 : 10 ^ 4 * Θ ≤ sc.T := by linarith
    have aux_sym_10464 : 10 ^ 9 * Θ ≤ sc.T ^ 2 := by linarith [mul_le_mul aux_sym_2979 h_step_986 (by positivity) aux_sym_4786.le]
    linarith [mul_le_mul_of_nonneg_left aux_sym_10464 aux_sym_8602.le]
  have hp2 : ∀ k : ℕ, NeZero (2 ^ k) := fun k => ⟨by positivity⟩
  have h_step_17208 : NeZero (2 ^ e * ⌈sc.T⌉₊ ^ 10) :=
    ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by positivity) (pow_pos (Nat.ceil_pos.mpr aux_sym_4786) _))⟩
  obtain ⟨st, hy, h_step_47818, h_step_17066⟩ := hsa (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀)
    (lo := 3 * sc.n * Real.log sc.Y) (U := U) (zc := (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n)
    (z := (e : ℝ) * Real.log 2 + 1) (σ := σ) (K := K) (P' := P') (P := P)
    (q := fun _ => 2 ^ e) (qx := fun _ => 2 ^ ex) (q₁ := fun _ => 2 ^ e₂) (q₁' := fun _ => 2 ^ (e₃ + 2 * sc.n))
    (q₃ := fun _ => 2 ^ e₃) (Q := fun _ => 2 ^ e * ⌈sc.T⌉₊ ^ 10) (R := R) (D := D) (o := o) (ε := ε) (δ := δ)
    (δ₁ := δ₁) (S := sc.T ^ (1 / 1000 : ℝ)) (Λ := 2) (e₀ := (sc.T)⁻¹) (aux_sym_4890 := h * sc.T ^ 2) (S₁ := sc.T)
    (h_step_27043 := (sc.T)⁻¹) (s := Θ) θ u h_step_50137 he'' h_step_1605 hK hP' hP h_step_37396 h_step_14488 hKP h_step_28376 h_step_31304 h_step_49911 h_step_41408 h_step_6272 h_step_48496 h_step_647 h_step_51289
    h_step_25956 h_step_5460 h_step_47897 h_step_48227 h_step_17606 h_step_49662 h_step_24219 h_step_42453 h_step_19362 aux_sym_8683 h_step_40959 aux_sym_10764 aux_sym_3024 h_step_22122 f32 h_step_10213 h_step_36657 aux_sym_7601 h_step_32889 (hR.trans aux_sym_7601)
    (hrange.trans h_step_40774) h_step_27233
  have h_step_39816 : D + 20 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    have hl : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
      rw [Real.log_mul aux_sym_8602.ne' (by positivity), Real.log_pow]
      push_cast
      linarith
    have h_step_17229 : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_step_23650 (one_le_pow₀ aux_sym_9572))
    have h_step_21241 : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ aux_sym_9572 (by omega)).trans h_step_6216
    have h7 : 40 * sc.T ^ 7 ≤ sc.T ^ 8 := by
      have := mul_le_mul_of_nonneg_right (show (40 : ℝ) ≤ sc.T by linarith) (pow_pos aux_sym_4786 7).le
      linarith [this]
    linarith [mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 20 * sc.T ^ 6),
      mul_le_mul_of_nonneg_left aux_sym_7601 (by positivity : (0 : ℝ) ≤ 40 * sc.T ^ 6)]
  have h_step_49727 : o + (20 + 4 * (θ : ℝ)) * (sc.T)⁻¹ ≤ o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have h1 : sc.T ^ (-(9 / 10 : ℝ)) = sc.T ^ (1 / 10 : ℝ) * (sc.T)⁻¹ := by
      rw [show (-(9 / 10 : ℝ)) = 1 / 10 + (-1) by norm_num, Real.rpow_add aux_sym_4786, Real.rpow_neg_one]
    have h2 : Θ ≤ sc.T ^ (1 / 10 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 / 1000 : ℝ) ≤ 1 / 10 by norm_num)
      linarith
    rw [h1]
    linarith [mul_le_mul_of_nonneg_right h2 h_step_10087,
      mul_le_mul_of_nonneg_right (show 20 + 4 * (θ : ℝ) ≤ Θ by linarith) h_step_10087]
  have h_step_38142 : ε + aux_sym_7357.auxDef_10536 sc ≤ ε + η := by
    have := MeasureExpNs2.aux_le_lem_5412 (sc := sc) (k := 3) (by norm_num)
    unfold aux_sym_7357.auxDef_10536
    linarith
  obtain ⟨st', hy'⟩ := AuxStruct23.mono h_step_39816 hrange h_step_49727 h_step_38142 st
  have hr0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have hr1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN1
  refine ⟨⟨st', ?_, ?_, ?_⟩⟩
  · rw [hy', hy]
    exact AuxNs207.aux_lem_29905 _ (AuxNs207.aux_lem_4921 (aux_sym_7357.of_zmod_log_lem_11 h_step_14488 aux_sym_3024 h_step_22122 f32) (by norm_num) le_rfl)
  · intro aux_sym_10384 _ h_step_17065 h_step_42729 J
    rw [hy']
    refine AuxNs207.aux_lem_29511 (h_step_47818 aux_sym_10384 h_step_17065 (fun i => ⟨(h_step_42729 i).1, (h_step_42729 i).2.trans (by linarith)⟩) J) ?_
    rw [Fintype.card_sum]
    push_cast
    have hs : Real.sqrt ((Fintype.card σ : ℝ) + Fintype.card σ) ≤ 3 / 2 * Real.sqrt (Fintype.card σ) := by
      rw [show (3 / 2 : ℝ) * Real.sqrt (Fintype.card σ) = Real.sqrt ((3 / 2) ^ 2 * Fintype.card σ) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h4 := MeasureExpNs2.aux_le_lem_5412 (sc := sc) (k := 4) (by norm_num)
    have h_step_31637 : 0 ≤ aux_sym_7357.aux_decl_302 sc 4 := Real.rpow_nonneg aux_sym_4786.le _
    calc (δ + aux_sym_7357.aux_decl_302 sc 4) * Real.sqrt ((Fintype.card σ : ℝ) + Fintype.card σ)
        ≤ (δ + aux_sym_7357.aux_decl_302 sc 4) * (3 / 2 * Real.sqrt (Fintype.card σ)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ (2 * δ + η) * Real.sqrt (Fintype.card σ) := by
          linarith [mul_le_mul_of_nonneg_right
            (show 3 / 2 * δ + 3 / 2 * aux_sym_7357.aux_decl_302 sc 4 ≤ 2 * δ + η by linarith) hr0]
  · intro h_step_42203 hζ
    rw [hy']
    refine AuxNs207.aux_lem_29511 (h_step_17066 h_step_42203 hζ) ?_
    have h_step_26773 : (Fintype.card σ : ℝ) ≤ Θ ^ 4 := by
      linarith [mul_le_mul_of_nonneg_right h_step_36657 (by positivity : (0 : ℝ) ≤ Θ ^ 3)]
    have aux_sym_2708 : (0 : ℝ) < sc.T ^ 4 := by positivity
    have aux_sym_6640 : aux_sym_406 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * (sc.T)⁻¹ := by
      refine MeasureExpNs2.aux_le_lem_10590 h_step_36657 h_step_51837 aux_sym_9449 htT (by positivity) ?_
      calc (sc.T ^ 9)⁻¹ ≤ (sc.T ^ 4)⁻¹ := inv_anti₀ aux_sym_2708 (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
        _ ≤ Θ ^ 4 * (sc.T ^ 4)⁻¹ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ h_step_36657)
    have aux_sym_969 : aux_sym_406 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * (sc.T)⁻¹ :=
      MeasureExpNs2.aux_le_lem_10590 h_step_36657 h_step_51837 aux_sym_9449 htT (by positivity)
        (mul_le_mul_of_nonneg_right h_step_26773 (by positivity))
    have h3 := MeasureExpNs2.aux_le_lem_5412 (sc := sc) (k := 3) (by norm_num)
    have h2 := MeasureExpNs2.aux_le_lem_5412 (sc := sc) (k := 2) (by norm_num)
    have h_step_38790 : 0 ≤ aux_sym_7357.aux_decl_302 sc 3 := Real.rpow_nonneg aux_sym_4786.le _
    linarith [mul_le_mul_of_nonneg_right h3 hr0, mul_le_mul_of_nonneg_right h2 hr0,
      mul_le_mul_of_nonneg_left hr1 h_step_4308, mul_le_mul_of_nonneg_left hr1 h_step_10087,
      mul_le_mul_of_nonneg_right (show 55 * (sc.T)⁻¹ + 8 * aux_sym_7357.aux_decl_302 sc 9 ≤ η by linarith) hr0]

end aux_sym_10207.AuxNs200.AuxNs1625
