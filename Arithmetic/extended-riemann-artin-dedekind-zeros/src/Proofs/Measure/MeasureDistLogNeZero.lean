module

public import Proofs.Measure.MeasureZmodDistLe15

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs5434

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.aux_sym_5838

set_option maxHeartbeats 800000 in
theorem dist_log_ne_zero_lem_10 (hS : expNnrealDef_4) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : aux_sym_6449 Pl h_step_43816 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.aux_sym_4055 a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {D R o ε S S₁ h_step_27043 : ℝ}
    (hH : AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    aux_sym_6649 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (e.aux_sym_4055 a q α) ∧ Real.log (q α) ≤ z ∧ Real.log (e.aux_sym_4055 a q α) ≤ z) →
    1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ : ℝ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    AuxNs207.AuxStruct74 S S₁ h_step_27043 → h_step_27043 ≤ (sc.T)⁻¹ → R ≤ S₁ / 2 → (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 →
    Real.log S₁ ≤ Θ → 1 ≤ Fintype.card σ →
    (∀ v v', (a : ℤ) * (ν v - ν v') + 1 ≠ 0) → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.aux_sym_4055 a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (s : AuxStruct23 w sc h η (auxDef_10359 A f) q D R o ε) (R' : ℕ),
      (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤ R' →
      (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6) →
    ∀ (X₀ : aux_sym_1797 → Box q), AuxNs2909 X₀ → ∀ (aux_sym_9820 : Fin k → w.A.M.F) (hz : ∀ v, aux_sym_10033.AuxNs2652 (aux_sym_9820 v) R'),
      (∀ v, dist (aux_sym_9820 v) (t • (e.auxDef_15 (ν v) s.y).Y X₀) ≤ t * (o + 3 * h_step_27043) + 4) →
      (∀ v, aux_sym_2804 (aux_sym_9820 v) ≤ t * (Real.sqrt (AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (auxDef_10359 A f))) +
          (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ))) ∧
      lam * (Real.sqrt (AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (nnrealDef_75 e h η lam A f))) -
          (ε + Θ ^ c₀ * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc))) * Real.sqrt (Fintype.card σ : ℝ)) ≤
        aux_sym_2804 ((auxDef_7061 hH.inj aux_sym_9820 R' hz).aux_sym_228.aux_sym_347 ((1 : ℚ), 0)) := by
  obtain ⟨aux_sym_2016, hI⟩ := log_sqrt_le_lem_68 hS
  refine ⟨aux_sym_2016 + 2, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_step_43816 h_step_46639 h_step_12119 h_step_20186 h_step_47322 e f A q iq a h_step_41683 k ν Hn J ϖ lam t D R o ε S S₁ h_step_27043
    hH h_step_31412 h_step_23726 hSup hlo h_step_51167 hqz aux_sym_10234 h_step_12873 h_step_22233 h_step_51072 h_step_11209 h_step_43533 h_step_12771 hδr hRS aux_sym_3059 h_step_48966 h_step_32828 hM1 aux_sym_2202 h_step_6475 ho hε0 aux_sym_3785
    h_step_3077 h_step_44159 h_step_3475 hU s R' h_step_17547 h_step_3500 X₀ h_step_36059 aux_sym_9820 hzI h_step_43703
  classical
  have hT : aux_sym_7357.auxDef_12108 sc := hH.aux_sym_4140
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_31917 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_13241 : sc.T ≤ sc.T ^ c := le_self_pow₀ aux_sym_9572 (by omega)
  have ht : sc.T ≤ (t : ℝ) := h_step_13241.trans h_step_23726
  have aux_sym_9449 : (0 : ℝ) < t := by linarith
  have h_step_47576 : (0 : ℝ≥0) < t := by exact_mod_cast aux_sym_9449
  have aux_sym_6142 : 0 < k := by have := hH.aux_sym_4204; omega
  have h_step_47676 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have h_step_35520 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt h_step_47676
  have h_step_13022 : Real.sqrt (Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt (by positivity)
  set s2 : ℝ := sc.T ^ (-(1 / 2 : ℝ)) with aux_sym_4074
  have h_step_46333 : 0 ≤ s2 := by positivity
  have h_step_10190 : s2 ^ 2 = sc.T⁻¹ := by
    rw [aux_sym_4074, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num [Real.rpow_neg_one]
  have h_step_40367 : 100 * s2 ≤ o₁ sc := MeasureZmodNs31.aux_le_lem_335 hT
  have h_step_25750 : 0 ≤ o₁ sc := by unfold o₁ aux_sym_7357.aux_decl_302; positivity
  have h_step_21457 : o₁ sc ≤ 1 := by
    unfold o₁ aux_sym_7357.aux_decl_302; exact Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have h_step_51317 : o₁ sc ≤ Real.sqrt (o₁ sc) := by
    have h1 := Real.sqrt_le_sqrt h_step_21457
    rw [Real.sqrt_one] at h1
    calc o₁ sc = Real.sqrt (o₁ sc) * Real.sqrt (o₁ sc) := (Real.mul_self_sqrt h_step_25750).symm
      _ ≤ Real.sqrt (o₁ sc) * 1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (o₁ sc) := mul_one _
  have habs : 300 * sc.T⁻¹ ≤ o₁ sc := aux_le_lem_780 hT le_rfl
  have h_step_28799 : 0 ≤ sc.T⁻¹ := by positivity
  have h_step_7440 : (t : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ aux_sym_4786 ht
  have h_step_15727 : 0 ≤ (t : ℝ)⁻¹ := by positivity
  have h_step_36891 : (t : ℝ) * (t : ℝ)⁻¹ = 1 := mul_inv_cancel₀ aux_sym_9449.ne'
  have h_step_26114 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) aux_sym_10234) h_step_12873
  have h_step_51316 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_35982 : (Fintype.card σ : ℝ) ≤ sc.T := h_step_26114.trans h_step_51316
  have h_step_46265 : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ 1 := by
    have h1 : (Real.sqrt (Fintype.card σ : ℝ) * s2) ^ 2 ≤ 1 := by
      rw [mul_pow, h_step_13022, h_step_10190, ← div_eq_mul_inv, div_le_one aux_sym_4786]; exact h_step_35982
    by_contra hc
    push_neg at hc
    have h2 := mul_lt_mul'' hc hc zero_le_one zero_le_one
    rw [sq] at h1
    linarith
  have h_step_18141 : (Fintype.card σ : ℝ) * sc.T⁻¹ ≤ Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    have h1 : (Fintype.card σ : ℝ) * sc.T⁻¹ = (Real.sqrt (Fintype.card σ : ℝ) * s2) ^ 2 := by
      rw [mul_pow, h_step_13022, h_step_10190]
    rw [h1, sq]
    exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) h_step_46333) h_step_46265
  have h_step_5132 := MeasureZmodNs31.sqrt_le_of_log_lem_2 hH.aux_sym_1946 hH.log_fld_52 hH.fld_717
  have hPl := MeasureZmodNs31.card_le_lem_106 e
  have h_step_36396 : Real.sqrt (2 * Fintype.card Pl : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_le_sqrt hPl

  have h_step_6455 := fun v => MeasureZmodNs31.sqrt_card_le_of_dist_lem hH ht h_step_47676 ho hδr s X₀ h_step_36059 aux_sym_9820 h_step_43703 v
  have h_step_8519 := hH.nodes ⟨0, aux_sym_6142⟩
  set wi : ℤ := ν ⟨0, aux_sym_6142⟩ with hwi
  have h_step_25225 : 0 ≤ wi := by have := h_step_8519.1; omega
  have h_step_4826 : (wi : ℝ) ≤ Hn := h_step_8519.2
  have h_step_12313 : (1 : ℝ) ≤ Hn := le_trans (by exact_mod_cast h_step_8519.1) h_step_4826
  have h_step_26073 : aux_decl_575 a ν Hn wi := ⟨h_step_25225, h_step_4826, fun v => aux_sym_2202 _ v⟩
  have h_step_23650 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ aux_sym_9572) h_step_31412.aux_sym_10381
  have h_step_36435 : h * sc.T ≤ sc.G :=
    le_trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572) (by omega)) h_step_31412.fld_2759
  have h_step_41943 : sc.T ≤ sc.G := le_trans (le_mul_of_one_le_left aux_sym_4786.le h_step_23650) h_step_36435
  have h_step_41708 : h ≤ sc.G := le_trans (le_mul_of_one_le_right (by linarith) aux_sym_9572) h_step_36435
  have h_step_25335 : (t : ℝ) ≤ sc.G := hH.aux_sym_3801.trans h_step_41708
  have h_step_46964 : (10 : ℝ) ≤ sc.G :=
    le_trans (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 5000 ≠ 0)) hT.1) h_step_41943
  have aux_sym_7114 : (1000 : ℝ) ≤ sc.G ^ 3 := by
    calc (1000 : ℝ) = 10 ^ 3 := by norm_num
      _ ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) h_step_46964 3
  have aux_sym_6163 : 1000 * sc.G ^ 2 ≤ sc.G ^ 5 := by
    have : sc.G ^ 5 = sc.G ^ 2 * sc.G ^ 3 := by ring
    rw [this, mul_comm (1000 : ℝ)]; exact mul_le_mul_of_nonneg_left aux_sym_7114 (sq_nonneg _)
  set R'' : ℕ := ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 with hR''
  have h_step_56035 : 0 ≤ (t : ℝ) * sc.G ^ 5 := by positivity
  have h_step_22417 : (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' := by
    rw [hR'']; push_cast; linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have h_step_53106 : (R'' : ℝ) ≤ t * sc.G ^ 5 + 3 := by
    rw [hR'']; push_cast; linarith [Nat.ceil_lt_add_one h_step_56035]
  have h_step_12666 : (R'' : ℝ) ≤ sc.G ^ 7 := by
    have aux_sym_10106 : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 := by
      have := mul_le_mul_of_nonneg_right h_step_25335 (by positivity : (0 : ℝ) ≤ sc.G ^ 5)
      calc (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 := this
        _ = sc.G ^ 6 := by ring
    have h_step_19826 : (1 : ℝ) ≤ sc.G ^ 6 := one_le_pow₀ (by linarith)
    have h7 : sc.G ^ 7 = sc.G * sc.G ^ 6 := by ring
    have h_step_21241 : 10 * sc.G ^ 6 ≤ sc.G * sc.G ^ 6 := mul_le_mul_of_nonneg_right h_step_46964 (by positivity)
    linarith
  have h_step_42586 : sc.G ^ 5 ≤ (R'' : ℝ) / t := by
    rw [le_div_iff₀ aux_sym_9449]; linarith
  have h_step_47157 : (3 : ℝ) ≤ Real.log sc.T := by
    have h1 := Real.log_le_log (by positivity) hT.1
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    have h3 := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have h_step_7507 : (3 : ℝ) ≤ Θ := h_step_47157.trans h_step_31412.aux_sym_10458
  have aux_sym_7601 : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) h_step_31412.fld_1300
  have h_step_3108 : Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T :=
    (MeasureZmodNs31.sqrt_le_lem_88 h_step_47676).trans h_step_35982
  have h_step_41537 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) * z := one_le_mul_of_one_le_of_one_le h_step_47676 aux_sym_10234
  have h_step_3398 : Real.sqrt ((Fintype.card σ : ℝ) * z) ≤ sc.T :=
    (MeasureZmodNs31.sqrt_le_lem_88 h_step_41537).trans (h_step_12873.trans h_step_51316)
  have h_step_47383 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have h_step_14193 : R ≤ Θ * Real.sqrt (Fintype.card σ : ℝ) := by
    rwa [div_le_iff₀ (by linarith)] at h_step_11209
  have h_step_34892 : R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 := by
    have a1 : Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T * sc.T :=
      mul_le_mul aux_sym_7601 h_step_3108 (Real.sqrt_nonneg _) aux_sym_4786.le
    have a2 : Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ sc.T * sc.T :=
      mul_le_mul h_step_3398 (h_step_32828.trans aux_sym_7601) h_step_47383 aux_sym_4786.le
    have a3 : sc.T * sc.T ≤ sc.G ^ 2 := by rw [sq]; exact mul_le_mul h_step_41943 h_step_41943 aux_sym_4786.le (by linarith)
    have aux_sym_6438 : (1 : ℝ) ≤ sc.G ^ 2 := one_le_pow₀ (by linarith)
    linarith
  have h_step_671 : (R' : ℝ) ≤ R'' := by
    have := mul_le_mul_of_nonneg_left h_step_34892 aux_sym_9449.le
    linarith
  have h_step_996 : R' ≤ R'' := by exact_mod_cast h_step_671

  have h_step_17170 : R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ (R' : ℝ) / t := by
    rw [le_div_iff₀ aux_sym_9449]; linarith
  have hyR : ∀ v, AuxNs5581 (e.auxDef_15 (ν v) s.y) ((R' : ℝ) / t) (o + 3 * h_step_27043) := fun v =>
    aux_sym_10207.AuxNs200.MeasureNnrealNs5.aux_lem_6665 (aux_lem_11380 (log_sqrt_lem_7 e (ν v) h_step_12771 (fun α => (hqz α).2.1) aux_sym_10234 aux_sym_3059 hRS h_step_48966 s.rat)) h_step_17170
  set o' : ℝ := o + 3 * h_step_27043 + (Fintype.card σ + 3) / sc.T with ho'
  have h_step_47324 : o + 3 * h_step_27043 ≤ o' := by rw [ho']; have : 0 ≤ ((Fintype.card σ : ℝ) + 3) / sc.T := by positivity
                                                      linarith
  have h_step_45509 : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) h_step_12771.fld_2679
  have aux_sym_6035 : 0 ≤ h_step_27043 := le_trans (by positivity) h_step_12771.fld_1423
  have h_step_15523 : ((Fintype.card σ : ℝ) + 3) / sc.T ≤ o' := by rw [ho']; linarith
  have hy : ∀ v, AuxNs5581 (e.auxDef_15 (ν v) s.y) ((R' : ℝ) / t) o' := fun v => MeasureZmodNs31.aux_lem_21213 (hyR v) h_step_47324
  have h_step_54421 : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (R'' : ℝ) / t := by
    have aux_sym_8407 : sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left (h_step_35982.trans h_step_41943) (by linarith)
    have aux_sym_6691 : Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ sc.G * sc.G :=
      mul_le_mul (h_step_3108.trans h_step_41943) ((by linarith [Real.log_le_sub_one_of_pos aux_sym_4786] : Real.log sc.T ≤ sc.T).trans h_step_41943)
        h_step_31917 (by linarith)
    have aux_sym_6438 : (1 : ℝ) ≤ sc.G ^ 2 := one_le_pow₀ (by linarith)
    linarith
  have hy' : ∀ v, AuxNs5581 (e.auxDef_15 (ν v) (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)) ((R'' : ℝ) / t) o' := fun v =>
    MeasureZmodNs31.aux_lem_21213 (aux_sym_10207.AuxNs200.MeasureNnrealNs5.aux_lem_6665 (log_sqrt_of_nnreal_lem e s.ζ s.good (ν v) hT h_step_26114) h_step_54421) h_step_15523
  obtain ⟨X, hX, -⟩ := aux_lem_9289 (Box (e.aux_sym_4055 a q)) h_step_36059.1
  have h_step_25519 := of_nnreal_lem_377 hH.inj hH.aux_sym_1605 wi aux_sym_6142 h_step_26073.2.2 h_step_47576 h_step_996 hy hy' s.aux_sym_3679 X hX
  have hcell : ∀ α, ∃ ζ : ZmodDistLogStruct2 w sc (e.aux_sym_4055 a q α) ((nnrealDef_75 e h η lam A f α).aux_sym_3831 h η), aux_sym_7357.ZmodNnrealStruct ζ := by
    intro α
    refine (hSup _ (of_nnreal_lem_446 hH α)).2 (e.aux_sym_4055 a q α) ?_ ?_
    · have := (hqz α).1
      have : 0 ≤ (c : ℝ) * Real.log sc.T := by positivity
      linarith
    · have h1 := (hqz α).2.2
      have h2 := h_step_3475 α
      have h3 : 0 ≤ Real.log (q α) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      have h4 : 0 ≤ Real.log Hn := Real.log_nonneg h_step_12313
      have h5 : 0 ≤ (c : ℝ) * Real.log sc.T := by positivity
      linarith
  choose ζ' hζ' using hcell
  have h_step_51065 : (aux_sym_2016 : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : aux_sym_2016 + 1 ≤ c)
  have h_step_44317 : (aux_sym_2016 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by linarith) h_step_31917
  have h_step_22709 : ∀ α, zc + aux_sym_2016 * Real.log sc.T ≤ Real.log (q α) ∧ zc + aux_sym_2016 * Real.log sc.T ≤ Real.log (e.aux_sym_4055 a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.aux_sym_4055 a q α) ≤ z := by
    intro α
    have aux_sym_2439 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_step_2069 : (0 : ℝ) < e.aux_sym_4055 a q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hqa : Real.log (e.aux_sym_4055 a q α) ≤ Real.log 2 + Real.log (q α) := by
      rw [← Real.log_mul (by norm_num) aux_sym_2439.ne']
      exact Real.log_le_log h_step_2069 (by exact_mod_cast MeasureZmodNs31.aux_le_lem_3902 e hH.aux_sym_3161 q α)
    have aux_sym_7560 : Real.log 2 ≤ Real.log sc.T := by linarith [Real.log_two_lt_d9, h_step_47157]
    have h1 := (hqz α).1
    have h2 : ((aux_sym_2016 : ℝ) + 1) * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right h_step_51065 h_step_31917
    exact ⟨by linarith, by linarith, (hqz α).2.1, (hqz α).2.2⟩
  have h_step_25746 : ∀ α, ((m : ℝ) + 1) * Real.log 5 + aux_sym_2016 * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + aux_sym_2016 * Real.log sc.T ≤ Real.log (e.aux_sym_4055 a q α) := fun α =>
    ⟨by linarith [(h_step_3077 α).1], by linarith [(h_step_3077 α).2]⟩
  have h_step_32321 : ∀ α, 20 * Θ + aux_sym_2016 * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [h_step_3475 α]
  have h_step_10048 : sc.T ^ aux_sym_2016 ≤ (t : ℝ) := le_trans (pow_le_pow_right₀ aux_sym_9572 (by omega)) h_step_23726
  have h_step_36807 : aux_sym_6649 aux_sym_2016 Θ sc h η (Fintype.card σ) := aux_sym_6649.mono (by omega) h_step_31412
  have hId := hI hH h_step_36807 h_step_10048 h_step_22233 hSup h_step_26073 h_step_22417 h_step_12666 h_step_22709 h_step_12873 hlo h_step_51167 h_step_25746 h_step_44159 h_step_32321 hU hM1 s.ζ ζ' s.good hζ' X hX

  have h_step_50534 : AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (nnrealDef_75 e h η lam A f)) =
      ∑ α, integralNnrealFinsetDef sc.n ((nnrealDef_75 e h η lam A f α).aux_sym_3831 h η) ((nnrealDef_75 e h η lam A f α).aux_sym_3831 h η) := rfl
  have h_step_50468 : Real.sqrt (AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (nnrealDef_75 e h η lam A f))) ≤
      aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y X) + Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    have h1 := (abs_le.1 (MeasureZmodNs31.card_sum_le_of_zmod_lem_9 hζ' hX)).1
    apply MeasureZmodNs31.sqrt_le_lem_65 (aux_sym_6881 _) (by positivity)
    rw [mul_pow, h_step_13022, h_step_10190, h_step_50534]
    have : (Fintype.card σ : ℝ) * (1 / sc.T) = Fintype.card σ * sc.T⁻¹ := by ring
    linarith
  set pt : ℤ × ℤ := ((a : ℤ) * wi + 1, (a : ℤ)) with h_step_23029
  have aux_sym_4153 : 1 ≤ a := hH.aux_sym_1605.1
  have h_step_37209 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : ((a : ℤ) : ℚ) = 0 := by simpa [h_step_23029] using congrArg Prod.snd h0
    have h2 : (a : ℤ) = 0 := by exact_mod_cast h1
    omega
  have h_step_10567 : aux_sym_2804 ((e.nnrealDef_8 hH.inj wi t R' hH.aux_sym_1605 s.y).Y X) ≤
      aux_sym_2804 ((aux_sym_5632 hH.inj pt t R' (fun v => e.auxDef_15 (ν v) s.y)).Y fun o => e.ex a wi (X o)) + Real.sqrt (2 * Fintype.card Pl) * ϖ :=
    aux_sym_10207.aux_sym_5838.ZmodLogNs.sqrt_card_le_of_log_lem hH.aux_sym_1605 hH.aux_sym_3161 h_step_25225 h_step_4826 h_step_12313 hH.aux_sym_1946 hH.aux_sym_10411 hH.log_fld_52
    hH.fld_717 hH.inj t R' s.y X hX
  have h_step_31574 := aux_eq_lem_7095 (aux_sym_5632 hH.inj pt t R' (fun v => e.auxDef_15 (ν v) s.y)) (fun o => e.ex a wi (X o)) X₀
    (aux_lem_24513 (e.aux_lem_5235 hH.aux_sym_1605 wi) X hX) h_step_36059
  have h_step_30410 : ((k : ℝ) * t) * aux_sym_2804 ((aux_sym_5632 hH.inj pt t R' (fun v => e.auxDef_15 (ν v) s.y)).Y X₀) ≤
      aux_sym_2804 ((nnrealDef_29 hH.inj t R' (fun v => e.auxDef_15 (ν v) s.y) X₀).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    change ((k : ℝ) * t) * aux_sym_2804 (((k : ℝ≥0) * t)⁻¹ •
      ((nnrealDef_29 hH.inj t R' (fun v => e.auxDef_15 (ν v) s.y) X₀).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_2728) ≤ _
    rw [aux_eq_lem_14871]
    have aux_sym_7550 : ((k : ℝ) * t) ≠ 0 := by positivity
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ aux_sym_7550, one_mul]
    exact aux_sym_6440.aux_le_lem_2853 (aux_eq_lem_4943 w.A) _
  have h_step_12338 : ∀ v, dist (aux_sym_9820 v) (aux_sym_10033.aux_decl_664 R' (t • (e.auxDef_15 (ν v) s.y).Y X₀)) ≤ 3 * (t * (o + 3 * h_step_27043)) + 5 := by
    intro v
    obtain ⟨u, hu, hdu⟩ := hyR v X₀ h_step_36059
    have h1 := aux_sym_10207.AuxNs1306.MeasureMatrixNs26.dist_le_of_nnreal_lem_56 h_step_47576 hu hdu
    have h2 := h_step_43703 v
    linarith [dist_triangle (aux_sym_9820 v) (t • (e.auxDef_15 (ν v) s.y).Y X₀) (aux_sym_10033.aux_decl_664 R' (t • (e.auxDef_15 (ν v) s.y).Y X₀))]
  have hdist : dist ((auxDef_7061 hH.inj aux_sym_9820 R' hzI).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((nnrealDef_29 hH.inj t R' (fun v => e.auxDef_15 (ν v) s.y) X₀).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤
      ∑ v, dist (aux_sym_9820 v) (aux_sym_10033.aux_decl_664 R' (t • (e.auxDef_15 (ν v) s.y).Y X₀)) :=
    aux_sym_10033.dist_sum_le_lem_20 (auxDef_7061 hH.inj aux_sym_9820 R' hzI) (nnrealDef_29 hH.inj t R' (fun v => e.auxDef_15 (ν v) s.y) X₀) rfl _ h_step_37209
  have hsum : ∑ v, dist (aux_sym_9820 v) (aux_sym_10033.aux_decl_664 R' (t • (e.auxDef_15 (ν v) s.y).Y X₀)) ≤ k * (3 * (t * (o + 3 * h_step_27043)) + 5) := by
    refine (Finset.sum_le_sum fun v _ => h_step_12338 v).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfeq : aux_sym_2804 ((auxDef_7061 hH.inj aux_sym_9820 R' hzI).aux_sym_228.aux_sym_347 ((1 : ℚ), 0)) =
      aux_sym_2804 ((auxDef_7061 hH.inj aux_sym_9820 R' hzI).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    rw [(auxDef_7061 hH.inj aux_sym_9820 R' hzI).aux_sym_228.aux_eq_lem_11738 (p := ((1 : ℚ), 0)) (by simp),
      (auxDef_7061 hH.inj aux_sym_9820 R' hzI).aux_sym_228.aux_eq_lem_11738 (p := ((pt.1 : ℚ), (pt.2 : ℚ))) h_step_37209]
  have h_step_23817 := MeasureZmodNs31.dist_le_lem_198 ((nnrealDef_29 hH.inj t R' (fun v => e.auxDef_15 (ν v) s.y) X₀).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)))
    ((auxDef_7061 hH.inj aux_sym_9820 R' hzI).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)))
  rw [dist_comm] at h_step_23817
  have hc1 := MeasureZmodNs31.dist_le_lem_198 ((e.nnrealDef_8 hH.inj wi t R'' hH.aux_sym_1605 (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)).Y X)
    ((e.nnrealDef_8 hH.inj wi t R' hH.aux_sym_1605 s.y).Y X)
  rw [dist_comm] at hc1
  have aux_sym_514 := MeasureZmodNs31.dist_le_lem_198 ((AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y X)
    ((e.nnrealDef_8 hH.inj wi t R'' hH.aux_sym_1605 (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)).Y X)
  rw [dist_comm] at aux_sym_514

  have h_step_17208 : 0 ≤ (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) := by
    have : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hH.fld_2681.le _
    positivity
  have h_step_35554 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have f1 : Real.sqrt (2 * Fintype.card Pl) * ϖ ≤ Real.sqrt (Fintype.card σ : ℝ) * ϖ :=
    mul_le_mul_of_nonneg_right h_step_36396 hH.fld_717
  have f2 : Real.sqrt (Fintype.card σ : ℝ) * ϖ ≤ Real.sqrt (Fintype.card σ : ℝ) * (2 * Real.sqrt ϖ) :=
    mul_le_mul_of_nonneg_left h_step_5132 h_step_35554
  have aux_sym_3321 : sc.T⁻¹ ≤ (Fintype.card σ : ℝ) * sc.T⁻¹ := le_mul_of_one_le_left h_step_28799 h_step_47676
  have aux_sym_2616 : ((Fintype.card σ : ℝ) + 3) / sc.T = (Fintype.card σ : ℝ) * sc.T⁻¹ + 3 * sc.T⁻¹ := by
    rw [div_eq_mul_inv]; ring
  have aux_sym_9157 : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ Real.sqrt (Fintype.card σ : ℝ) * (o₁ sc / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) h_step_35554
  have aux_sym_3991 : Real.sqrt (Fintype.card σ : ℝ) * o₁ sc ≤ Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt (o₁ sc) :=
    mul_le_mul_of_nonneg_left h_step_51317 h_step_35554
  have aux_sym_2362 : Real.sqrt (o₁ sc) ≤ Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt (o₁ sc) :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) h_step_35520
  have aux_sym_6272 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) * η ^ (1 / 4 : ℝ) :=
    mul_nonneg h_step_35554 (Real.rpow_nonneg hH.fld_2681.le _)
  have h_step_41210 : (1 : ℝ) ≤ Θ ^ aux_sym_2016 := one_le_pow₀ (by linarith)
  have aux_sym_1203 : Θ ^ aux_sym_2016 + 2 ≤ Θ ^ (aux_sym_2016 + 2) := by
    have h_step_16562 : 9 ≤ Θ ^ 2 := by have := mul_le_mul h_step_7507 h_step_7507 (by norm_num) (by linarith); rw [sq]; linarith
    have := mul_le_mul_of_nonneg_left h_step_16562 (by linarith : (0 : ℝ) ≤ Θ ^ aux_sym_2016)
    rw [pow_add]; linarith
  have aux_sym_8625 := mul_le_mul_of_nonneg_right aux_sym_1203 h_step_17208
  have aux_sym_3508 : (10 : ℝ) / t = 10 * (t : ℝ)⁻¹ := div_eq_mul_inv _ _
  have h_step_8512 := h_step_25519
  have hId' := hId
  have hC : Real.sqrt (AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (nnrealDef_75 e h η lam A f))) -
      (ε + Θ ^ (aux_sym_2016 + 2) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc))) * Real.sqrt (Fintype.card σ : ℝ) ≤
      aux_sym_2804 ((aux_sym_5632 hH.inj pt t R' (fun v => e.auxDef_15 (ν v) s.y)).Y X₀) - (3 * (o + 3 * h_step_27043) + 5 * (t : ℝ)⁻¹) := by
    rw [ho'] at h_step_8512
    rw [aux_sym_3508] at h_step_8512
    rw [aux_sym_2616] at h_step_8512
    linarith only [h_step_50468, aux_sym_514, hId', hc1, h_step_8512, h_step_10567, h_step_31574, f1, f2, aux_sym_3321, h_step_18141, aux_sym_9157, aux_sym_3991, aux_sym_2362, aux_sym_6272, aux_sym_8625, ho, hδr, h_step_7440,
      habs, h_step_40367, h_step_51317, h_step_28799, h_step_46333, h_step_25750]
  have h_step_41741 : 0 ≤ lam := by rw [hH.aux_sym_2466]; positivity
  have hfin := mul_le_mul_of_nonneg_left hC h_step_41741
  have h_step_33329 : ∀ N : ℝ, lam * N = (k : ℝ) * t * N := fun N => by rw [hH.aux_sym_2466]
  have aux_sym_2961 := h_step_33329 (aux_sym_2804 ((aux_sym_5632 hH.inj pt t R' (fun v => e.auxDef_15 (ν v) s.y)).Y X₀))
  have aux_sym_7560 : lam * (3 * (o + 3 * h_step_27043) + 5 * (t : ℝ)⁻¹) = (k : ℝ) * (3 * (t * (o + 3 * h_step_27043)) + 5) := by
    rw [hH.aux_sym_2466]; linear_combination (5 * (k : ℝ)) * h_step_36891
  refine ⟨h_step_6455, ?_⟩
  linarith only [hfin, aux_sym_2961, aux_sym_7560, hfeq, h_step_23817, hdist, hsum, h_step_30410]

end aux_sym_10207.aux_sym_5838.AuxNs5434
