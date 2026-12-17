module

public import Proofs.General.LogNnrealLe3
public import Proofs.General.ExpLogSqrt9
public import Proofs.Measure.MeasureZmodLogEq2
public import Proofs.Metric.DistLogSqrtLe4
public import Proofs.Measure.MeasureExpLogEq4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

set_option maxHeartbeats 800000 in
theorem log_sqrt_le_lem_85 (hH : expNnrealDef_4) : ∃ h_step_15061 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_41925 Θ : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → aux_sym_2427} {m : ℕ} {f : σ → ℕ} {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η (Fintype.card σ) →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n →
    (∀ α, (f α : ℝ) * Real.log 2 ≤ h_step_41925) → 0 ≤ ε → ε ≤ 1 → (∀ α, (P α).AuxNs149 m 0 (AuxNs5455.logDef_54 η)) →
    (∀ α, 5 * sc.n ≤ f α) → Θ ^ 2 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (100 * Real.log sc.T) ^ 2 ≤ sc.n →
    AuxStruct23 w sc h η P (fun α => 2 ^ f α) D R o ε →
    Nonempty (AuxStruct23 w sc h η (fun p : Fin N × σ => P p.2) (fun p : Fin N × σ => 2 ^ f p.2) (N * D + h)
      (sc.n * Real.sqrt (N * Fintype.card σ)) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε + η)) := by
  obtain ⟨cm, aux_sym_10576⟩ := aux_sym_5838.log_sqrt_le_lem_4
  obtain ⟨h_step_47002, C₁, aux_sym_10149, -, Hn⟩ := log_sqrt_le_lem_86 hH
  obtain ⟨h_step_53793, C₂, aux_sym_4240⟩ := log_le_lem_850 hH
  obtain ⟨h_step_40920, aux_sym_9083⟩ := aux_le_lem_7664 (cm + 200)
  refine ⟨max h_step_47002 (max h_step_53793 h_step_40920), max C₁ (max C₂ (cm + 200)), 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, h_step_28628⟩ := Hn ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, h_step_778⟩ := aux_sym_4240 ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, h_step_35067⟩ := aux_sym_9083 ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ (cm + 201)), ?_⟩
  intro B x h_step_41925 Θ w sc h η σ _ _ _ P m f D R o ε N hx hS h_step_12408 h_step_11209 hD0 h_step_39816 h_step_6475 h_step_52891 hmn hf hε0 aux_sym_3785 hP aux_sym_875 h_step_48188 h_step_38920
    h_step_25519 s
  have hc1 : c₁ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_left c₁ c₂).trans (le_max_left _ _)
  have aux_sym_514 : c₂ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_right c₁ c₂).trans (le_max_left _ _)
  have hc3 : c₃ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_left c₃ _).trans (le_max_right _ _)
  have h_step_8279 : cm + 201 ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_right c₃ _).trans (le_max_right _ _)
  have aux_sym_9197 : C₁ ≤ max C₁ (max C₂ (cm + 200)) := le_max_left _ _
  have aux_sym_2752 : C₂ ≤ max C₁ (max C₂ (cm + 200)) := (le_max_left _ _).trans (le_max_right _ _)
  have aux_sym_2909 : cm + 200 ≤ max C₁ (max C₂ (cm + 200)) := (le_max_right _ _).trans (le_max_right _ _)
  have hSn := AuxNs3481.mono hx hc1 aux_sym_9197 le_rfl hS
  have h_step_54115 := AuxNs3481.mono hx aux_sym_514 aux_sym_2752 le_rfl hS
  have h_step_24276 := AuxNs3481.mono hx hc3 aux_sym_2909 le_rfl hS
  obtain ⟨aux_sym_4140, he, -, -, -, env, rat, h_step_1806, aux_sym_7601, h_step_6216⟩ := h_step_35067 hx h_step_24276
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_14704 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_15791 : Real.log sc.T ≤ h_step_41925 := env.aux_sym_10458
  have h_step_16016 : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_step_17000 : (100 : ℝ) ≤ h_step_41925 := hS.fld_1884
  have h_step_5602 : h_step_41925 ≤ Θ := hS.fld_583
  have h_step_45788 : (Fintype.card σ : ℝ) ≤ Θ := hS.step.names
  have hn2 : 2 ≤ sc.n := hS.step.fld_2754
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_51316 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
  have h_step_8394 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
  have hV : Θ ^ (cm + 200) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    aux_sym_7601.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  have h_step_43910 : Θ ^ (cm + 200) ≤ sc.T := hV.trans h_step_51316
  have h_step_49754 : Θ ^ 6 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ h_step_36657 (by omega)
  have h_step_8675 : Θ ^ 2 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ h_step_36657 (by omega)
  have h_step_37268 : 2 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have h_step_42554 : (10 : ℝ) ^ 10 * Θ ≤ Θ ^ 6 := by
    have h5 : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) h_step_16016 5
    have aux_sym_10106 := mul_le_mul_of_nonneg_right h5 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have h_step_34892 : ((cm : ℝ) + 130) * Θ ≤ Θ ^ (cm + 200) := by
    have h1 : ((cm + 130 : ℕ) : ℝ) < (2 : ℝ) ^ (cm + 130) := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (cm + 130) ≤ Θ ^ (cm + 130) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h3 : Θ ^ (cm + 130) * Θ ≤ Θ ^ (cm + 200) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ h_step_36657 (by omega)
    push_cast at h1
    have h4 := mul_le_mul_of_nonneg_right (h1.le.trans h2) (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hV4 : 4 * Θ ^ (cm + 200) ≤ sc.T := by
    have h1 : Θ ^ (cm + 200 + 1) ≤ Θ ^ (max (max c₁ c₂) (max c₃ (cm + 201))) := pow_le_pow_right₀ h_step_36657 h_step_8279
    have h2 := hS.step.pow_le
    rw [pow_succ] at h1
    have h3 := mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ Θ) (by positivity : (0 : ℝ) ≤ Θ ^ (cm + 200))
    linarith
  have aux_sym_8118 : ((cm : ℝ) + 100) * h_step_41925 + 30 * Real.log sc.T ≤ Θ ^ (cm + 200) := by
    have := mul_le_mul_of_nonneg_left h_step_5602 (by positivity : (0 : ℝ) ≤ (cm : ℝ) + 130)
    linarith
  obtain ⟨sup, aux_sym_1439⟩ := h_step_778 (w := w) (U := ((cm : ℝ) + 100) * h_step_41925 + 30 * Real.log sc.T) hx h_step_54115 hmn (by linarith)
  have hlq : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) = f α * Real.log 2 := fun α => by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h_step_50983 : ∀ α, 5 * (sc.n : ℝ) * Real.log 2 ≤ Real.log ((2 ^ f α : ℕ) : ℝ) := fun α => by
    rw [hlq]
    have : (5 * sc.n : ℝ) ≤ f α := by exact_mod_cast aux_sym_875 α
    exact mul_le_mul_of_nonneg_right this (Real.log_nonneg (by norm_num))
  have hqz : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) ≤ h_step_41925 := fun α => by rw [hlq]; exact hf α
  have h_step_42165 : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) ≤ Θ := fun α => (hqz α).trans h_step_5602
  have h_step_40464 : (Fintype.card σ : ℝ) * h_step_41925 ≤ Θ ^ 2 := by
    have := mul_le_mul h_step_45788 h_step_5602 (by linarith) (by linarith)
    linarith
  have h_step_22632 : (Fintype.card σ : ℝ) * h_step_41925 ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_40464.trans (h_step_8675.trans hV)
  have h_step_23329 : sc.T ≤ sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left aux_sym_9572 aux_sym_4786.le
    linarith
  have aux_sym_6142 : (10 : ℝ) ^ 10 * Θ ≤ sc.T := h_step_42554.trans (h_step_49754.trans h_step_43910)
  have aux_sym_8602 : 0 < h := lt_of_lt_of_le (pow_pos aux_sym_4786 _) h_step_6216
  have h_step_48966 : D ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (aux_sym_6142.trans h_step_23329) aux_sym_8602.le
    have := mul_le_mul_of_nonneg_right h_step_39816 (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
    linarith
  have aux_sym_3331 : (N : ℝ) ≤ sc.T := h_step_38920.trans h_step_8394
  have h_step_45173 : N * D ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul aux_sym_3331 h_step_39816 hD0 aux_sym_4786.le
    have h2 := mul_le_mul_of_nonneg_left aux_sym_6142 (mul_nonneg aux_sym_4786.le aux_sym_8602.le)
    have h3 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
    linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have aux_sym_7610 : 0 ≤ (cm : ℝ) * h_step_41925 := by positivity
  have h_step_8150 := mul_le_mul_of_nonneg_left h_step_15791 (Nat.cast_nonneg cm : (0 : ℝ) ≤ cm)
  have h_step_55190 : (sc.n : ℝ) * Real.log sc.Y ≤ h_step_41925 := hS.aux_sym_4386
  have h_step_36714 : R ^ 2 ≤ N := (pow_le_pow_left₀ h_step_12408 h_step_11209 2).trans h_step_48188
  have hσ1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hb1 : 1 ≤ Real.sqrt (Fintype.card σ) := Real.one_le_sqrt.mpr hσ1
  have h_step_31800 : 1 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o := by
    have := one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg (sc.n : ℝ)] :
      (1 : ℝ) ≤ Real.sqrt sc.n + ε + 1) hb1
    linarith
  have h_step_14260 := h_step_28628 (q := fun α => 2 ^ f α) hx hSn hmn hP h_step_42165 h_step_6475 h_step_52891 hε0 s
  have aux_sym_7719 : sc.e ≤ (sc.T ^ cm)⁻¹ := he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
  obtain ⟨s', -, -⟩ := aux_sym_10576 (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0) (k₁ := AuxNs5455.logDef_54 η)
    (lo := 3 * sc.n * Real.log sc.Y) (U := ((cm : ℝ) + 100) * h_step_41925) (zc := 5 * sc.n * Real.log 2) (z := h_step_41925)
    (σ := σ) (P := P) (q := fun α => 2 ^ f α) (D := D) (R := R) (o := o) (ε := ε) (S := h * sc.T ^ 2)
    (S₁ := sc.T) (h_step_27043 := sc.T⁻¹) N (ν := (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ)) aux_sym_4140 aux_sym_7719 sup hP h_step_50983
    hqz (by linarith) h_step_22632 rat (by linarith) (h_step_22632.trans h_step_51316) h_step_48966
    (fun α => by have := hqz α; linarith) (by linarith) aux_sym_1439 (by linarith) (by exact_mod_cast hN1) aux_sym_3331
    h_step_45173 h_step_36714 h_step_31800 (by exact_mod_cast hσ1) s h_step_14260
  have h_step_39578 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (by positivity) aux_sym_4786.ne']
    linarith [hS.hT]
  have hD' : N * D + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ N * D + h := by
    have aux_sym_10106 : sc.T ^ 6 ≤ sc.T ^ (cm + 200) := pow_le_pow_right₀ aux_sym_9572 (by omega)
    have h7 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * sc.T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h_step_21241 : sc.T ^ 5 * sc.T = sc.T ^ 6 := by ring
    linarith
  have h_step_41457 : o ≤ 1 := h_step_52891.trans (Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num))
  have hR' : 10 * Real.sqrt N * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o + 1) *
      Real.log sc.T ≤ sc.n * Real.sqrt (N * Fintype.card σ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg N)]
    have h_step_17702 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hn2
    have aux_sym_2090 : Real.sqrt sc.n ^ 2 = sc.n := Real.sq_sqrt (by positivity)
    have ha0 : 0 ≤ Real.sqrt sc.n := Real.sqrt_nonneg _
    have aux_sym_4153 : 1 ≤ Real.sqrt sc.n := Real.one_le_sqrt.mpr (by linarith)
    have h_step_4123 : 100 * Real.log sc.T ≤ Real.sqrt sc.n := (le_abs_self _).trans (Real.abs_le_sqrt h_step_25519)
    have aux_sym_989 : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
    have aux_sym_6804 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    have h_step_31990 := mul_le_mul_of_nonneg_right aux_sym_3785 aux_sym_989
    have h_step_37846 : (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o + 1 ≤
        (Real.sqrt sc.n + 4) * Real.sqrt (Fintype.card σ) := by linarith
    have aux_sym_6640 := mul_le_mul_of_nonneg_left h_step_4123 ha0
    have aux_sym_969 := mul_le_mul_of_nonneg_left aux_sym_4153 ha0
    have h_step_2030 : 10 * (Real.sqrt sc.n + 4) * Real.log sc.T ≤ sc.n := by linarith
    have h1 := mul_le_mul_of_nonneg_right h_step_37846 h_step_14704
    have h2 := mul_le_mul_of_nonneg_left h_step_2030 aux_sym_989
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 10)) aux_sym_6804
    have h4 := mul_le_mul_of_nonneg_left h2 aux_sym_6804
    linarith
  have ho' : Real.sqrt N * o + 1 / sc.T ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have : 1 / sc.T ≤ sc.T ^ (-(9 / 10 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    linarith
  have hε' : ε + aux_sym_5838.o₁ sc ≤ ε + η := by
    have h_step_34948 : aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 9 := by
      unfold aux_sym_7357.aux_decl_302
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have h0 : 0 ≤ aux_sym_7357.aux_decl_302 sc 9 := by unfold aux_sym_7357.aux_decl_302; positivity
    have h1 : (1 : ℝ) ≤ Θ ^ (cm + 200) := one_le_pow₀ h_step_36657
    have h2 := mul_le_mul_of_nonneg_right h1 h0
    unfold aux_sym_5838.o₁
    linarith
  obtain ⟨s'', -⟩ := AuxStruct23.mono hD' hR' ho' hε' s'
  exact ⟨s''⟩

end aux_sym_10207.AuxNs200.AuxNs1625
