module

public import Proofs.Measure.MeasureLogSqrtDefs
public import Proofs.General.LogNnrealLe3
public import Proofs.General.ExpLogSqrt9
public import Proofs.Measure.MeasureLogSqrt11
public import Proofs.Measure.MeasureExpLogEq4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.ExpLogNs5

theorem aux_lem_26937 {T : ℝ} (hT : 1 ≤ T) :
    (T ^ (1 / 10 ^ 5 : ℝ)) ^ (100000 : ℕ) = T ∧ T ^ (1 / 1000 : ℝ) = (T ^ (1 / 10 ^ 5 : ℝ)) ^ (100 : ℕ) ∧
      T ^ (-(9 / 10 : ℝ)) = ((T ^ (1 / 10 ^ 5 : ℝ)) ^ (90000 : ℕ))⁻¹ := by
  have aux_sym_4786 : 0 ≤ T := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786, ← Real.rpow_neg aux_sym_4786]; norm_num

theorem aux_le_lem_5231 {η : ℝ} (hη : 0 < η) (h_step_21851 : η ≤ 1 / 100) : (AuxNs5455.logDef_54 η : ℝ) * η ≤ 1 := by
  unfold AuxNs5455.logDef_54
  have h1 := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have h2 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h3 : (⌈Real.log 1.8 / η⌉ : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right h1.le hη.le
  have h4 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
  linarith

theorem aux_le_lem_1498 {η : ℝ} (hη : 0 < η) : 0 ≤ AuxNs5455.logDef_54 η := by
  unfold AuxNs5455.logDef_54
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem aux_le_lem_465 {T : ℝ} (hT : 1 ≤ T) :
    T ^ 10 ≤ (2 : ℝ) ^ ⌈10 * Real.logb 2 T⌉₊ ∧ (2 : ℝ) ^ ⌈10 * Real.logb 2 T⌉₊ ≤ 2 * T ^ 10 ∧
      (⌈10 * Real.logb 2 T⌉₊ : ℝ) < 10 * Real.logb 2 T + 1 := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_17229 : 0 ≤ 10 * Real.logb 2 T := by
    have := Real.logb_nonneg (b := 2) (by norm_num) hT
    linarith
  set j := ⌈10 * Real.logb 2 T⌉₊ with hj
  have hj1 : 10 * Real.logb 2 T ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < 10 * Real.logb 2 T + 1 := Nat.ceil_lt_add_one h_step_17229
  have aux_sym_5406 : (2 : ℝ) ^ (10 * Real.logb 2 T) = T ^ 10 := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) aux_sym_4786]
    norm_cast
  have h_step_39101 : (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
  refine ⟨?_, ?_, hj2⟩
  · rw [h_step_39101, ← aux_sym_5406]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hj1
  · rw [h_step_39101]
    calc (2 : ℝ) ^ (j : ℝ) ≤ (2 : ℝ) ^ (10 * Real.logb 2 T + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hj2.le
      _ = 2 * T ^ 10 := by rw [Real.rpow_add (by norm_num), aux_sym_5406, Real.rpow_one]; ring

end aux_sym_10207.AuxNs200.AuxNs1625.ExpLogNs5

namespace aux_sym_10207.AuxNs200.AuxNs1625

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs200.AuxNs386

set_option maxHeartbeats 800000 in
theorem log_sqrt_le_lem_88 (hH : expNnrealDef_4) : ∃ h_step_15061 C₀ : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_41925 Θ : ℝ}
    {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m h₀ e : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → aux_sym_2427} {D R o ε U : ℝ},
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η (2 ^ (h₀ + 1) * Fintype.card σ) →
    (∀ α, (P α).AuxNs149 m 0 (AuxNs5455.logDef_54 η)) → m ≤ sc.n →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (e : ℝ) * Real.log 2 ≤ h_step_41925 → 7 * sc.n ≤ e → 100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    ∀ s : AuxStruct23 w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ e' : ℕ, e' ≤ e ∧ e ≤ e' + sc.n ∧
        ∃ s' : AuxStruct23 w sc h η (nnrealDef_14 h₀ P) (fun _ => 2 ^ e') (2 ^ h₀ * (D + h)) (Θ ^ 4)
            (Θ * o + sc.T ^ (-(9 / 10 : ℝ))) (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)),
          ∀ δ : ℝ, 0 ≤ δ → aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) s.y (3 * sc.n * Real.log sc.Y) U δ →
            aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_14 h₀ P)) s'.y (3 * sc.n * Real.log sc.Y) (U - Θ)
              (2 ^ (h₀ + 1) * (δ + η)) := by
  obtain ⟨cS, h_step_16026⟩ := log_sqrt_le_lem_29
  obtain ⟨h_step_33860, aux_sym_4221, hW⟩ := log_le_lem_850 hH
  obtain ⟨h_step_17228, hF⟩ := aux_le_lem_7664 (max aux_sym_4221 (max cS 10))
  refine ⟨max h_step_17228 h_step_33860, max aux_sym_4221 (max cS 10), fun ce hce => ?_⟩
  obtain ⟨cF, hF'⟩ := hF ce (le_trans (le_max_left _ _) hce)
  obtain ⟨aux_sym_3954, hW'⟩ := hW ce (le_trans (le_max_right _ _) hce)
  refine ⟨max cF (max aux_sym_3954 cS), ?_⟩
  intro B x h_step_41925 Θ w sc h η m h₀ e σ _ _ _ P D R o ε U hx hst h_step_1921 hmn aux_sym_8118 aux_sym_3777 h_step_12408 h_step_11209 hD0 h_step_39816 h_step_6475 h_step_6791 hε0 aux_sym_3785
    h_step_7548 h_step_40939 h_step_13461 s
  have h_step_46387 := hst.mono hx (le_max_left cF (max aux_sym_3954 cS)) le_rfl le_rfl
  have h_step_24471 := hst.mono hx ((le_max_left aux_sym_3954 cS).trans (le_max_right cF (max aux_sym_3954 cS)))
    (le_max_left aux_sym_4221 (max cS 10)) le_rfl
  obtain ⟨h_step_50137, heC, h_step_6216, h_step_51151, h_step_40926, -, h_step_50180, h_step_39226, h_step_52051, h_step_11929⟩ := hF' hx h_step_46387
  clear hF hF'
  have aux_sym_8951 : (10 : ℝ) ^ 5000 ≤ sc.T := h_step_50137.1
  have h_step_44386 : (10 : ℝ) ^ 20 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) aux_sym_8951
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_44386
  clear aux_sym_8951
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_13491 : 10 ≤ max aux_sym_4221 (max cS 10) := (le_max_right cS 10).trans (le_max_right _ _)
  have hCS : cS ≤ max aux_sym_4221 (max cS 10) := (le_max_left cS 10).trans (le_max_right _ _)
  have h_step_30416 : sc.T ^ 10 ≤ h := (pow_le_pow_right₀ aux_sym_9572 h_step_13491).trans h_step_11929
  have h_step_23650 : 1 ≤ h := (one_le_pow₀ aux_sym_9572).trans h_step_30416
  have aux_sym_8602 : 0 < h := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hst.step.ge
  have h_step_23845 : 0 < Θ := by linarith
  have h_step_25833 : 0 < η := hst.fld_2681
  have h_step_21851 : η ≤ 1 / 10000 := hst.step.aux_sym_6187
  have hM : (2 : ℝ) ^ (h₀ + 1) * Fintype.card σ ≤ Θ := by exact_mod_cast hst.step.names
  have hK : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have aux_sym_4153 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  have haK : 2 * ((2 : ℝ) ^ h₀ * Fintype.card σ) ≤ Θ := by rw [pow_succ] at hM; linarith
  have aux_sym_2090 : 2 * (2 : ℝ) ^ h₀ ≤ Θ := by
    linarith [mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ 2 ^ h₀)]
  have h_step_2986 : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) h3
  have h_step_26010 : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul aux_sym_8602.ne' aux_sym_4786.ne'
  have h_step_32202 : 0 ≤ Real.log h := Real.log_nonneg h_step_23650
  have h_step_27748 : sc.T ≤ sc.Y := h_step_6216.trans (h_step_51151.trans h_step_40926)
  have h_step_8188 : 1 ≤ Real.log sc.Y := h_step_2986.trans (Real.log_le_log aux_sym_4786 h_step_27748)
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_step_55190 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.aux_sym_4386.trans hst.fld_583
  have h_step_4250 : (sc.n : ℝ) ≤ Θ := by linarith [mul_le_mul_of_nonneg_left h_step_8188 aux_sym_1930]
  have h_step_17450 : Real.log (h * sc.T) ≤ Θ := hst.hT.trans hst.fld_583
  have h_step_24731 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg _
  have h_step_25519 : 100 * ((h₀ : ℝ) + 1) * Real.log sc.T ≤ sc.n :=
    (mul_le_mul_of_nonneg_left (by rw [h_step_26010]; linarith) (by positivity)).trans h_step_13461
  have h_step_48325 : Real.log sc.T ≤ Θ / 100 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ h₀ + 1) (by linarith : (0 : ℝ) ≤ Real.log sc.T)]
  have h_step_39578 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [Real.log_mul aux_sym_8602.ne' (by positivity), Real.log_pow]
    push_cast
    linarith
  have h_step_3328 : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_step_23650 (one_le_pow₀ aux_sym_9572))
  have hz : (e : ℝ) * Real.log 2 ≤ Θ := h_step_7548.trans hst.fld_583
  have hn2 : 2 ≤ sc.n := hst.step.fld_2754
  have h_step_11388 := Real.log_two_gt_d9
  have aux_sym_10234 : 1 ≤ (e : ℝ) * Real.log 2 := by
    have : (14 : ℝ) ≤ e := by exact_mod_cast (show 14 ≤ e by omega)
    linarith [mul_le_mul this h_step_11388.le (by norm_num) (by positivity)]
  obtain ⟨h_step_3563, h_step_51316, h_step_33508⟩ := ExpLogNs5.aux_lem_26937 aux_sym_9572
  set t := sc.T ^ (1 / 10 ^ 5 : ℝ) with ht
  have h_step_11765 : Θ ^ 10 ≤ t := (pow_le_pow_right₀ (by linarith) h_step_13491).trans h_step_52051
  have h_step_14467 : Θ ≤ t := (le_self_pow₀ (by linarith) (by norm_num)).trans h_step_11765
  have h_step_49754 : Θ ^ 6 ≤ t := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans h_step_11765
  have h_step_32704 : (10 : ℝ) ^ 20 ≤ t :=
    le_trans (by norm_num : (10 : ℝ) ^ 20 ≤ 100 ^ 10) ((pow_le_pow_left₀ (by norm_num) hΘ 10).trans h_step_11765)
  have aux_sym_799 : (1 : ℝ) ≤ t := le_trans (by norm_num) h_step_32704
  have h_step_14963 : t ^ 2 ≤ sc.T := by rw [← h_step_3563]; exact pow_le_pow_right₀ aux_sym_799 (by norm_num)
  have h_step_15981 : (100 : ℝ) ≤ t := le_trans (by norm_num) h_step_32704
  have aux_sym_9449 : (0 : ℝ) ≤ t := by linarith
  have htT : 100 * t ≤ sc.T := by linarith [mul_le_mul_of_nonneg_right h_step_15981 aux_sym_9449]
  have aux_sym_4050 : t ^ 2 ≤ t ^ 100 := pow_le_pow_right₀ aux_sym_799 (by norm_num)
  have h_step_34892 : 10 ^ 6 * Θ ≤ t ^ 100 := by
    linarith [mul_le_mul_of_nonneg_right (le_trans (by norm_num) h_step_32704 : (10 : ℝ) ^ 6 ≤ t) aux_sym_9449]
  have aux_sym_2116 : t ≤ t ^ 100 := le_self_pow₀ aux_sym_799 (by norm_num)
  have h_step_13368 : 100 * t ^ 100 ≤ sc.T := by
    rw [← h_step_3563]
    calc 100 * t ^ 100 ≤ t * t ^ 100 := mul_le_mul_of_nonneg_right h_step_15981 (pow_nonneg aux_sym_9449 100)
      _ = t ^ 101 := by ring
      _ ≤ t ^ 100000 := pow_le_pow_right₀ aux_sym_799 (by norm_num)
  rw [h_step_51316] at aux_sym_8118 aux_sym_3777
  obtain ⟨hj1, hj2, h_step_16832⟩ := ExpLogNs5.aux_le_lem_465 aux_sym_9572
  set j := ⌈10 * Real.logb 2 sc.T⌉₊ with h_step_49728
  have hjn : 2 * (j : ℝ) * h₀ ≤ sc.n := by
    have hlb : Real.logb 2 sc.T ≤ 1.45 * Real.log sc.T := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left h_step_11388.le (by linarith : (0 : ℝ) ≤ 1.45 * Real.log sc.T)]
    have h_step_3397 : (j : ℝ) ≤ 14.5 * Real.log sc.T + 1 := by linarith
    have h2 : 2 * (j : ℝ) * h₀ ≤ 2 * (14.5 * Real.log sc.T + 1) * h₀ := by gcongr
    linarith [mul_le_mul_of_nonneg_left h_step_2986 h_step_24731, mul_nonneg h_step_24731 (by linarith : (0 : ℝ) ≤ Real.log sc.T)]
  have h_step_15324 : 2 * j * h₀ ≤ sc.n := by exact_mod_cast hjn
  have h_step_51734 : 2 * j * h₀ ≤ e := by omega
  have aux_sym_1439 : 5 * (sc.n : ℝ) * Real.log 2 ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) := by
    have h5 : 5 * sc.n ≤ e - 2 * j * h₀ := by omega
    have h_step_13911 : 5 * (sc.n : ℝ) ≤ ((e - 2 * j * h₀ : ℕ) : ℝ) := by exact_mod_cast h5
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    linarith [mul_le_mul_of_nonneg_right h_step_13911 (by linarith : (0 : ℝ) ≤ Real.log 2)]
  have h_step_37809 : 0 ≤ aux_sym_7357.aux_decl_302 sc 9 := by unfold aux_sym_7357.aux_decl_302; positivity
  have h_step_37015 : (5 : ℝ) ≤ Θ ^ (max aux_sym_4221 (max cS 10)) :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have h_step_913 : 5 * aux_sym_7357.aux_decl_302 sc 9 ≤ η := le_trans (mul_le_mul_of_nonneg_right h_step_37015 h_step_37809) h_step_39226
  have h_step_46436 : o₁ sc ≤ aux_sym_7357.aux_decl_302 sc 9 := by
    unfold o₁ aux_sym_7357.aux_decl_302; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hcle : aux_sym_7357.auxDef_10536 sc ≤ aux_sym_7357.aux_decl_302 sc 9 := by
    unfold aux_sym_7357.auxDef_10536 aux_sym_7357.aux_decl_302; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_3572 : 0 ≤ o₁ sc := by unfold o₁ aux_sym_7357.aux_decl_302; positivity
  have hc0 : 0 ≤ aux_sym_7357.auxDef_10536 sc := by unfold aux_sym_7357.auxDef_10536 aux_sym_7357.aux_decl_302; positivity
  have h_step_2775 : (2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2) ≤ Θ ^ 2 := by
    linarith [mul_le_mul (by linarith : (2 : ℝ) ^ h₀ * Fintype.card σ ≤ Θ) hz (by linarith) h_step_23845.le]
  have hsq : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) ≤ Θ := by
    calc Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) ≤ Real.sqrt (Θ ^ 2) :=
          Real.sqrt_le_sqrt h_step_2775
      _ = Θ := Real.sqrt_sq h_step_23845.le
  have h_step_27875 := Real.sqrt_nonneg ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2))
  have h_step_49399 : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T ≤ Θ ^ 2 / 100 := by
    linarith [mul_le_mul hsq h_step_48325 (by linarith) h_step_23845.le]
  have h_step_47183 : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ aux_sym_9572
  have h_step_28799 : 0 ≤ sc.T⁻¹ := inv_nonneg.2 aux_sym_4786.le
  have hrange : (2 : ℝ) ^ h₀ * (R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) *
      Real.log sc.T + sc.T⁻¹) ≤ 26 * Θ ^ 3 := by
    have aux_sym_7472 : R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T +
        sc.T⁻¹ ≤ 52 * Θ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ Θ) h_step_23845.le]
    have h_step_5343 : 0 ≤ R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) *
        Real.log sc.T + sc.T⁻¹ := by positivity
    linarith [mul_le_mul aux_sym_2090 aux_sym_7472 h_step_5343 (by linarith)]
  have h_step_13809 : U + 30 * Real.log sc.T ≤ sc.T / 4 := by linarith [pow_nonneg aux_sym_9449 100]
  obtain ⟨hSup, h_step_8231⟩ := hW' (w := w) (U := U + 30 * Real.log sc.T) hx h_step_24471 hmn h_step_13809
  have h_step_35285 : (cS : ℝ) * Real.log sc.T ≤ Θ := by
    have h1 : (cS : ℝ) ≤ (max cF (max aux_sym_3954 cS) : ℕ) := by
      exact_mod_cast (le_max_right aux_sym_3954 cS).trans (le_max_right _ _)
    have h2 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [h_step_26010]; linarith
    have h3 := hst.log_fld_44
    linarith [mul_le_mul h1 h2 (by linarith) (Nat.cast_nonneg _)]
  have h_step_2784 : 10 ^ 5 * Θ ^ 3 ≤ Θ ^ 6 := by
    have h3 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
    linarith [mul_le_mul_of_nonneg_right h3 (pow_nonneg h_step_23845.le 3), pow_nonneg h_step_23845.le 3]
  have h_step_7507 : 26 * Θ ^ 3 ≤ Θ ^ 6 := by linarith [pow_nonneg h_step_23845.le 3]
  have h_step_19774 : Θ ^ 2 ≤ t := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans h_step_49754
  have aux_sym_7601 : Θ ≤ sc.T := by linarith
  have h_step_6786 : 2 * 10 ^ 14 * sc.T ^ 8 ≤ sc.T ^ 12 := by
    have h5 : 2 * 10 ^ 14 ≤ sc.T ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_44386 4)
    linarith [mul_le_mul_of_nonneg_right h5 (pow_nonneg aux_sym_4786.le 8)]
  have h_step_30886 : sc.T ^ 2 * sc.T ^ 10 ≤ sc.T ^ 2 * h := mul_le_mul_of_nonneg_left h_step_30416 (by positivity)
  have h_step_12536 : sc.T ^ 12 ≤ h * sc.T ^ 2 := by linarith
  have h_step_5135 : sc.T * sc.T ^ 7 = sc.T ^ 8 := by ring
  have h_step_43681 : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by linarith
  have h_step_6398 : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ 2 * sc.T ^ 7 := by
    linarith [mul_le_mul_of_nonneg_left h_step_43681 (pow_nonneg aux_sym_4786.le 6)]
  have h_step_23726 : 10 ^ 11 * t ≤ sc.T ^ 2 := by linarith [mul_le_mul_of_nonneg_right h_step_44386 aux_sym_4786.le]
  have h_step_27286 : 10 ^ 13 * sc.T ^ 8 ≤ h * sc.T ^ 2 := by linarith [pow_nonneg aux_sym_4786.le 8]
  have aux_sym_8526 : (t ^ 90000)⁻¹ = t ^ 10000 * sc.T⁻¹ := by
    rw [← h_step_3563]
    field_simp
  have h_step_48093 : 70 * Θ ≤ t ^ 10000 := by
    have : t ^ 2 ≤ t ^ 10000 := pow_le_pow_right₀ aux_sym_799 (by norm_num)
    linarith [mul_le_mul_of_nonneg_right (by linarith : (70 : ℝ) ≤ t) aux_sym_9449]
  have h_step_40692 : 6 * Θ ≤ U := by linarith
  have aux_sym_8119 := h_step_16026 (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0) (k₁ := AuxNs5455.logDef_54 η)
    (lo := 3 * sc.n * Real.log sc.Y) (U := U) (zc := 5 * sc.n * Real.log 2) (z := e * Real.log 2)
    (P := P) (D := D) (R := R) (o := o) (ε := ε) (S := h * sc.T ^ 2) (S₁ := sc.T) (h_step_27043 := sc.T⁻¹) e j h₀
    h_step_50137 (heC.trans (inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 hCS))) hSup h_step_1921 aux_sym_8602 h_step_25833
    (ExpLogNs5.aux_le_lem_1498 h_step_25833) aux_sym_1439 le_rfl aux_sym_10234
    (by rw [h_step_51316]; linarith [mul_le_mul hM hz (by linarith) h_step_23845.le])
    h_step_50180
    (by linarith [mul_le_mul hM hz (by linarith) h_step_23845.le])
    (by
      have aux_sym_7472 : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T + 1 ≤ Θ ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hΘ h_step_23845.le]
      have h_step_5343 : 0 ≤ Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T + 1 := by
        positivity
      linarith [mul_le_mul aux_sym_2090 (mul_le_mul_of_nonneg_left aux_sym_7472 (by norm_num : (0 : ℝ) ≤ 10 ^ 5))
                (by positivity) (by linarith)])
    (by linarith [mul_le_mul_of_nonneg_right aux_sym_9572 (pow_nonneg aux_sym_4786.le 7), pow_nonneg aux_sym_4786.le 7])
    (by linarith [mul_le_mul aux_sym_2090 h_step_11209 h_step_12408 (by linarith)])
    (by
      have hA : D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h * Θ + 100 * sc.T ^ 7 := by linarith
      have h_step_37854 : 0 ≤ D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) := by positivity
      have hB1 := mul_le_mul_of_nonneg_left h_step_19774 aux_sym_8602.le
      have aux_sym_4104 := mul_le_mul_of_nonneg_left h_step_23726 aux_sym_8602.le
      have aux_sym_8842 : Θ * sc.T ^ 7 ≤ sc.T ^ 8 := by linarith [mul_le_mul_of_nonneg_right aux_sym_7601 (pow_nonneg aux_sym_4786.le 7)]
      linarith [mul_le_mul aux_sym_2090 hA h_step_37854 (by linarith)])
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 60 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    (by rw [h_step_51316]; linarith [pow_nonneg aux_sym_9449 100])
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 5 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    h_step_8231 Fintype.card_pos
    (by rw [h_step_51316]; linarith)
    (by linarith)
    hj1 hj2 h_step_51734
  obtain ⟨s0, hs0⟩ := aux_sym_8119 s
  have aux_sym_9278 : (100 : ℝ) ≤ sc.T ^ 3 := le_trans (by linarith) (le_self_pow₀ aux_sym_9572 (by norm_num))
  have h_step_46433 : D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    linarith [mul_le_mul_of_nonneg_right aux_sym_9278 (pow_nonneg aux_sym_4786.le 7)]
  obtain ⟨s1, hy⟩ := AuxStruct23.mono (D' := 2 ^ h₀ * (D + h)) (R' := Θ ^ 4) (o' := Θ * o + sc.T ^ (-(9 / 10 : ℝ)))
    (ε' := 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀))
    (mul_le_mul_of_nonneg_left h_step_46433 (by positivity))
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : (26 : ℝ) ≤ Θ) (pow_nonneg h_step_23845.le 3)])
    (by
      rw [h_step_33508, aux_sym_8526]
      have h_step_45903 : (2 : ℝ) ^ h₀ ≤ Θ := by linarith
      have h1 := mul_le_mul_of_nonneg_right h_step_45903 h_step_6475
      have h2 := mul_le_mul_of_nonneg_right h_step_45903 h_step_28799
      have h3 := mul_le_mul_of_nonneg_right h_step_48093 h_step_28799
      linarith)
    (by
      have aux_sym_6200 := ExpLogNs5.aux_le_lem_5231 h_step_25833 (by linarith)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
      have h_step_28164 : (m : ℝ) * (((AuxNs5455.logDef_54 η - 0 : ℤ) : ℝ) * η) ≤ sc.n := by
        push_cast
        rw [sub_zero]
        linarith [mul_le_mul_of_nonneg_left aux_sym_6200 hm0]
      have h_step_54948 : Real.sqrt (m * (((AuxNs5455.logDef_54 η - 0 : ℤ) : ℝ) * η) / 2 ^ h₀) ≤ Real.sqrt (sc.n / 2 ^ h₀) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h_step_28164 (by positivity))
      have h_step_1806 : (2 : ℝ) ^ h₀ * (4 * o₁ sc) + o₁ sc ≤ 2 ^ h₀ * η := by
        linarith [mul_le_mul_of_nonneg_right aux_sym_4153 h_step_3572,
                mul_le_mul_of_nonneg_left (by linarith : 5 * o₁ sc ≤ η) (by positivity : (0 : ℝ) ≤ 2 ^ h₀)]
      linarith)
    s0
  refine ⟨e - 2 * j * h₀, Nat.sub_le _ _, by omega, s1, fun δ hδ hA => ?_⟩
  rw [hy]
  have hb1 : (1 : ℝ) ≤ 2 ^ (h₀ + 1) := one_le_pow₀ (by norm_num)
  exact of_nnreal_lem_6
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 5 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    (by linarith [mul_le_mul_of_nonneg_right hb1 h_step_37809,
                mul_le_mul_of_nonneg_left (by linarith : 4 * o₁ sc + aux_sym_7357.aux_decl_302 sc 9 ≤ η) (by positivity : (0 : ℝ) ≤ 2 ^ (h₀ + 1))])
    (hs0 δ hA)

end aux_sym_10207.AuxNs200.AuxNs1625
