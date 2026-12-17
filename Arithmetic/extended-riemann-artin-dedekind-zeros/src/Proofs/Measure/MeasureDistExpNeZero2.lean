module

public import Proofs.Measure.MeasureExpLog5
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.General.LogNnrealDefs4
public import Proofs.Measure.MeasureZmodDist26
public import Proofs.Measure.MeasureExpSqrtLe
public import Proofs.Measure.MeasureDistLogNeZero
public import Proofs.General.ExpLogSqrtLe4
public import Proofs.Measure.MeasureDistLogLe12
public import Proofs.Measure.MeasurePolyZmodEq7
public import Proofs.Measure.MeasureNnrealFinsetLe2
public import Proofs.Measure.MeasureZmodLog15
public import Proofs.Measure.MeasureMatrixDet24
import Proofs.Measure.MeasurableMeasureIntegralEq38

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

set_option maxHeartbeats 800000 in
theorem log_sqrt_ne_zero_lem_2 (hS : aux_sym_9833.expNnrealDef_4) : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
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
    AuxNs207.AuxStruct74 S S₁ h_step_27043 → h_step_27043 ≤ (sc.T)⁻¹ → R + 600 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + logSqrtNnrealDef sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 →
    Real.log S₁ ≤ Θ → 1 ≤ Fintype.card σ → (∀ v v', (a : ℤ) * (ν v - ν v') + 1 ≠ 0) →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.aux_sym_4055 a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : AuxStruct23 w sc h η (auxDef_10359 A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ), aux_decl_575 a ν Hn wi ∧
        (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤ R' ∧
        (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6) ∧
        AuxNs243 (e.nnrealDef_8 hH.inj wi t R' hH.aux_sym_1605 s.y) (R + 600 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁)
          (D + logSqrtNnrealDef sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S)
          (o + 50 * h_step_27043 + 10 / t) := by
  classical
  obtain ⟨aux_sym_6769, h_step_39847⟩ := AuxNs5434.zmod_dist_le_lem_36 hS
  obtain ⟨cN, h_step_2645⟩ := AuxNs5434.dist_log_ne_zero_lem_10 hS
  obtain ⟨aux_sym_5538, h_step_43374⟩ := AuxNs5434.zmod_dist_ne_zero_lem_7
  obtain ⟨h_step_24890, h_step_46287⟩ := AuxNs5434.exp_log_le_lem_73 aux_sym_5538 aux_sym_6769 cN
  refine ⟨max (max aux_sym_6769 cN) (max h_step_24890 1), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_step_43816 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t D R o ε S S₁ h_step_27043
    hH h_step_31412 h_step_23726 hSup h_step_15378 h_step_51167 hfl aux_sym_10234 h_step_12873 h_step_22233 h_step_51072 h_step_11209 h_step_43533 hr hδr hRS aux_sym_3059 hD0 h_step_48966 h_step_32828 hM1 aux_sym_10268 h_step_6475 h_step_6791 hε0 aux_sym_3785
    h_step_48617 h_step_35865 h_step_44159 h_step_4520 aux_sym_8118 s
  set c := max (max aux_sym_6769 cN) (max h_step_24890 1) with hc
  have h_step_43568 : aux_sym_6769 ≤ c := le_trans (le_max_left _ _) (le_max_left _ _)
  have h_step_7475 : cN ≤ c := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcU : h_step_24890 ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  letI : Fintype h_step_43816 := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  haveI : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hH.aux_sym_4140.1
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h_step_8625 : 100 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le aux_sym_4786]
    refine le_trans ?_ hT
    have h3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc Real.exp 100 = Real.exp 1 ^ 100 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 100 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 100
      _ ≤ 10 ^ 100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h_step_36657 : 1 ≤ Θ := by linarith [h_step_31412.aux_sym_10458]
  have h_step_39800 : 1 ≤ sc.T ^ c := one_le_pow₀ aux_sym_9572
  have aux_sym_799 : (1 : ℝ) ≤ t := le_trans h_step_39800 h_step_23726
  have aux_sym_9449 : (0 : ℝ) < t := by linarith
  have aux_sym_8602 : 0 ≤ h := by linarith [h_step_31412.aux_sym_10381]
  have h_step_18254 : lam = k * (t : ℝ) := hH.aux_sym_2466
  have aux_sym_9068 : 3 ≤ k := hH.aux_sym_4204
  have aux_sym_6142 : 0 < k := by omega
  have h_step_17156 : 16 * h ≤ k * (t : ℝ) := h_step_18254 ▸ hH.aux_sym_6560
  have aux_sym_6035 : 0 ≤ h_step_27043 := le_trans (one_div_nonneg.2 (by linarith [hr.fld_2679])) hr.fld_1423
  have h_step_47870 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le (by linarith [hr.fld_2679])]
    linarith [Real.exp_one_lt_d9, hr.fld_2679]
  have hS0 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.fld_1307])
  have aux_sym_10642 : (0 : ℕ) < k := aux_sym_6142
  have h_step_12313 : 1 ≤ Hn := by
    have h1 := hH.nodes ⟨0, aux_sym_10642⟩
    have : (1 : ℝ) ≤ ν ⟨0, aux_sym_10642⟩ := by exact_mod_cast h1.1
    linarith [h1.2]
  have h_step_44402 : 0 ≤ o₁ sc := by unfold o₁ aux_sym_7357.aux_decl_302; positivity
  have h_step_7018 : o₁ sc ≤ 1 := by
    unfold o₁ aux_sym_7357.aux_decl_302
    exact Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (neg_nonpos.2 (by positivity))
  have hA1 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.aux_sym_10029
  have hA2 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.aux_sym_4136
  have h_step_12383 : 0 ≤ ∑ π, ((aux_sym_2427.aux_decl_583 (f (e.up π))).wt η m k₀ k₁ - (aux_sym_2427.aux_decl_583 (f (e.lo π))).wt η m k₀ k₁) := by
    refine Finset.sum_nonneg fun π _ => sub_nonneg.2 ?_
    unfold aux_sym_2427.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun aux_sym_2730 _ => ?_
    have hd : 0 ≤ Real.exp ((aux_sym_2730 + 1) * η) - Real.exp (aux_sym_2730 * η) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith [hH.fld_2681]))
    refine mul_le_mul_of_nonneg_right ?_ hd
    have aux_sym_7039 := (hH.aux_sym_3472 π aux_sym_2730).1
    by_cases h1 : j < f (e.lo π) aux_sym_2730
    · have h2 : j < f (e.up π) aux_sym_2730 := lt_of_lt_of_le h1 aux_sym_7039
      simp [aux_sym_2427.aux_decl_583, h1, h2]
    · simp [aux_sym_2427.aux_decl_583, h1]
  have aux_sym_4153 : 1 ≤ a := hH.aux_sym_1605.1
  have h_step_44155 : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast aux_sym_4153)
  have h_step_27875 : 0 ≤ Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ := by positivity
  have h_step_15425 : 0 ≤ logSqrtNnrealDef sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t := by
    unfold logSqrtNnrealDef
    refine add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) aux_sym_8602) h_step_12383) h_step_44155) ?_
    have h_step_41741 : 0 ≤ lam := by rw [h_step_18254]; positivity
    have : 0 ≤ Real.sqrt (k * lam * h * ϖ) := Real.sqrt_nonneg _
    have aux_sym_10106 : 0 ≤ sc.T ^ (-(1 / 300 : ℝ)) := by positivity
    have h_step_41210 : 0 ≤ Θ ^ c := by positivity
    have h_step_52513 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hH.fld_2681.le _
    have : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
      mul_nonneg h_step_41741 (by positivity)
    positivity
  have h_step_19550 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hS0
  have h_step_33098 : R ≤ S₁ / 2 := by linarith
  have h_step_10266 : D ≤ S / 10 ^ 10 := by linarith
  have h_step_12408 : 0 ≤ R := by
    obtain ⟨X₁, -, -, hX₁, -⟩ := aux_lem_31689 (Box q) ∅
    obtain ⟨y', hy', -⟩ := s.rat X₁ hX₁
    exact aux_sym_4249.aux_sym_1256.aux_sym_740.aux_sym_189 hy'.range (aux_sym_4249.aux_sym_1256.aux_eq_lem_4943 _)
  have h_step_27694 : η ≤ 1 / 100 := by
    refine le_trans h_step_31412.fld_1681 ?_
    have : Θ ^ (-(c : ℝ)) ≤ Θ ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h_step_36657 (by have h_step_52498 : (1 : ℝ) ≤ c := (by exact_mod_cast hc1); linarith)
    rw [Real.rpow_neg_one] at this
    have : Θ⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [h_step_31412.aux_sym_10458])
    linarith
  obtain ⟨X₀, -, -, h_step_36059, -⟩ := aux_lem_31689 (Box q) ∅
  obtain ⟨D', aux_sym_5603, h_step_12883, hcmp⟩ := h_step_39847 c h_step_43568 hH h_step_31412 h_step_23726 hSup (fun α => (h_step_35865 α).1) h_step_44159 h_step_4520 aux_sym_8118
    (fun α => (hfl α).2.1) h_step_51072 h_step_22233 h_step_43533 s X₀ h_step_36059
  obtain ⟨b, R₀, hb1, h_step_25814, h_step_13195, h_step_42408, h_step_8758, hfin⟩ := h_step_46287 c hcU (D := D) h_step_8625 h_step_31412.aux_sym_10458 h_step_31412.fld_1300 h_step_31412.aux_sym_10381 h_step_23726
    hH.aux_sym_3801 h_step_17156 aux_sym_9068 hH.aux_sym_5500 h_step_31412.fld_2507 h_step_31412.fld_1681 hH.aux_sym_1946 hH.aux_sym_5265 hH.fld_717 hH.log_fld_52 h_step_48617 h_step_6475 h_step_6791 aux_sym_6035 hδr hε0 aux_sym_3785
    hM1 h_step_12873 aux_sym_10234 h_step_51072 h_step_22233 h_step_12408 h_step_11209 h_step_47870 h_step_32828 h_step_12313 h_step_43533 h_step_44402 h_step_7018 hA1 hA2 h_step_12383 aux_sym_4153 hH.aux_sym_3161
  have hR' : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * h_step_27043) + 4 ≤ R₀ := by
    have ho' : o ≤ 1 := le_trans h_step_6791 (Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num))
    have aux_sym_5513 : h_step_27043 ≤ 1 / 10 := le_trans hδr (by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT))
    have hto : (t : ℝ) * (o + 3 * h_step_27043) ≤ (t : ℝ) * (13 / 10) := mul_le_mul_of_nonneg_left (by linarith) aux_sym_9449.le
    have key : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * h_step_27043) + 4 =
        (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 5) + ((t : ℝ) * (o + 3 * h_step_27043) + 4 - 5 * t) := by
      ring
    have h_step_42554 : (10 : ℝ) ≤ sc.T :=
      le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT
    have h_step_6817 : (10 : ℝ) ≤ t := le_trans (le_trans h_step_42554 (le_self_pow₀ aux_sym_9572 (by omega))) h_step_23726
    rw [key]
    linarith
  obtain ⟨aux_sym_9820, hz, h_step_26555, hDz, h_step_24935, h_step_25907⟩ := AuxNs5434.dist_log_le_of_sqrt_lem e aux_sym_6142 hH.inj aux_sym_799 hr (fun α => (hfl α).2.1) aux_sym_10234 aux_sym_3059 h_step_33098
    h_step_10266 s.rat hR' X₀ h_step_36059
  obtain ⟨h_step_2350, aux_sym_600⟩ := h_step_2645 c h_step_7475 hH h_step_31412 h_step_23726 hSup h_step_15378 h_step_51167 hfl aux_sym_10234 h_step_12873 h_step_22233 h_step_51072 h_step_11209 h_step_43533 hr hδr h_step_33098 aux_sym_3059 h_step_10266 h_step_32828 hM1
    aux_sym_10268 h_step_6475 h_step_6791 hε0 aux_sym_3785 h_step_35865 h_step_44159 h_step_4520 aux_sym_8118 s R₀ h_step_13195 h_step_42408 X₀ h_step_36059 aux_sym_9820 hz h_step_24935
  obtain ⟨aux_sym_4939, aux_sym_7803, aux_sym_7114, aux_sym_4670⟩ := AuxNs5434.sqrt_card_le_of_nnreal_lem_2 hH h_step_27694
  have aux_sym_969 : 2 ≤ k := by omega
  have h_step_41099 : (5 : ℝ) ≤ R₀ := by
    have hX : 0 ≤ R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5 := by linarith [h_step_27875]
    have h1 : (1 : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤
        (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) :=
      mul_le_mul_of_nonneg_right aux_sym_799 hX
    linarith
  have h_step_27509 : 1 ≤ R₀ := by
    have : (1 : ℝ) ≤ R₀ := by linarith
    exact_mod_cast this
  let F : aux_sym_4778.AuxNs5834 w.A k :=
    { E := matrixDetDef_37 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hH.inj) aux_sym_9820 R₀ hz h_step_26555
        (Finset.univ.sup fun v => aux_sym_109 (aux_sym_439 (ν v)))
        (fun v => Finset.le_sup (f := fun v => aux_sym_109 (aux_sym_439 (ν v))) (Finset.mem_univ v))
      node := ν
      inj := hH.inj
      fld_1395 := fun _ => rfl
      aux_sym_7579 := R₀
      fld_2981 := h_step_27509
      aux_sym_3438 := fun _ => rfl
      two_le := aux_sym_969 }
  have h_step_2415 : ∀ v, aux_sym_10033.aux_sym_1536 (F.E.g v) = ((ν v : ℚ), (1 : ℚ)) := by
    intro v
    show (-(aux_sym_9362 ℚ (aux_sym_439 (ν v)) 0 1), aux_sym_9362 ℚ (aux_sym_439 (ν v)) 0 0) = _
    rw [eq_of_matrix_lem_73, eq_of_matrix_lem_73]
    simp [aux_sym_439]
  have h_step_39287 : 2 ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
    apply Nat.le_floor
    have h2 : ((2 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have h4 : (2 : ℝ) ^ (100 : ℝ) = 2 ^ (100 : ℕ) := by norm_cast
      rw [h4]
      exact le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 100)
        (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 5000)) hT)
    have h3 : ((2 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) = 2 := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h3] at h2
    exact_mod_cast h2
  have h_step_45179 : 0 ≤ AuxNs5434.nnrealDef_210 aux_sym_6769 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T := by
    unfold AuxNs5434.nnrealDef_210
    have h_step_47700 := hH.fld_717
    have a1 : 0 ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) * h * t * ϖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) aux_sym_8602) (NNReal.coe_nonneg t)) h_step_47700
    have a2 : 0 ≤ (Fintype.card σ : ℝ) * (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    have a3 : 0 ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ^ 2 * (t : ℝ) ^ 2 / sc.T := div_nonneg (by positivity) aux_sym_4786.le
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)) (by linarith [sq_nonneg h])
  have h_step_40312 : 0 ≤ ((t : ℝ) * (o + 3 * h_step_27043) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (AuxNs5434.nnrealDef_210 aux_sym_6769 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) := by
    have h_step_47700 := hH.fld_717
    have aux_sym_8407 : 0 ≤ (t : ℝ) * (o + 3 * h_step_27043) := mul_nonneg aux_sym_9449.le (by linarith)
    have aux_sym_6691 : 0 ≤ (t : ℝ) * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) := by
      have := div_nonneg (by norm_num : (0 : ℝ) ≤ 20) aux_sym_4786.le
      exact mul_nonneg (mul_nonneg aux_sym_9449.le (by linarith)) (Real.sqrt_nonneg _)
    have aux_sym_5404 : 0 ≤ Real.sqrt (AuxNs5434.nnrealDef_210 aux_sym_6769 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hdist : ∀ v, dist (F.E.z v) (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.aux_sym_228.aux_sym_347 (aux_sym_10033.aux_sym_1536 (F.E.g v))) ≤ ((t : ℝ) * (o + 3 * h_step_27043) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (AuxNs5434.nnrealDef_210 aux_sym_6769 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) := by
    intro v
    rw [h_step_2415 v]
    have h0 := dist_triangle (aux_sym_9820 v) (t • (e.auxDef_15 (ν v) s.y).Y X₀)
      (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.aux_sym_228.aux_sym_347 ((ν v : ℚ), (1 : ℚ)))
    have h1 := h_step_24935 v
    have h2 := hcmp v
    show dist (aux_sym_9820 v) _ ≤ _
    linarith
  have h_step_3871 : 1 ≤ ⌈Hn⌉₊ := by
    have : (1 : ℝ) ≤ (⌈Hn⌉₊ : ℝ) := le_trans h_step_12313 (Nat.le_ceil Hn)
    exact_mod_cast this
  have h_step_40627 : ∀ v, |F.node v| ≤ ((⌈Hn⌉₊ : ℕ) : ℤ) := by
    intro v
    have h1 := hH.nodes v
    have h2 : ((ν v : ℤ) : ℝ) ≤ ((⌈Hn⌉₊ : ℕ) : ℝ) := le_trans h1.2 (Nat.le_ceil Hn)
    show |ν v| ≤ _
    rw [abs_of_nonneg (by linarith [h1.1] : (0 : ℤ) ≤ ν v)]
    exact_mod_cast h2
  obtain ⟨aux_sym_5312, hw⟩ := h_step_43374 w.A w.d k F a ⌈Hn⌉₊ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ D' b (AuxNs5434.nnrealDef_210 aux_sym_6769 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) ((t : ℝ) * (o + 3 * h_step_27043) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (AuxNs5434.nnrealDef_210 aux_sym_6769 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) aux_sym_4153 h_step_3871 h_step_40627
    (fun w' v => aux_sym_10268 w' v) h_step_39287 hb1 (dvd_mul_of_dvd_right h_step_25814 2) (fun v => by rw [h_step_2415 v]; exact aux_sym_5603 v)
    h_step_40312 h_step_45179 hdist h_step_12883
  have h_step_46061 := AuxNs5434.aux_le_lem_3408 F (ϱ := (t : ℝ) * (Real.sqrt (AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (auxDef_10359 A f))) + (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ))) h_step_2350
  have h_step_33768 : ∑ v, w.d.D (aux_sym_9820 v) ≤ k * t * (D + S₁ ^ 6 * Real.log S) := by
    calc ∑ v, w.d.D (aux_sym_9820 v) ≤ ∑ _v : Fin k, (t : ℝ) * (D + S₁ ^ 6 * Real.log S) :=
          Finset.sum_le_sum fun v _ => hDz v
      _ = k * t * (D + S₁ ^ 6 * Real.log S) := by simp [Finset.sum_const, Finset.card_univ]; ring
  have h_step_30417 := hfin (∑ v, w.d.D (aux_sym_9820 v)) F.aux_sym_10325 (aux_sym_2804 (F.E.aux_sym_228.aux_sym_347 ((1 : ℚ), 0))) (AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (auxDef_10359 A f))) (AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (nnrealDef_75 e h η lam A f)))
    (S₁ ^ 6 * Real.log S) h_step_33768 h_step_46061 (aux_sym_6881 _) (by rw [← h_step_18254]; exact aux_sym_600) aux_sym_4939 aux_sym_7803 aux_sym_7114 (by rw [← h_step_18254]; exact aux_sym_4670)
  have aux_sym_7550 : (0 : ℝ) < k * t := mul_pos (by exact_mod_cast aux_sym_6142) aux_sym_9449
  have h_step_40688 : w.d.D (F.E.aux_sym_347 (((F.aux_sym_283 a aux_sym_5312).1 : ℚ), ((F.aux_sym_283 a aux_sym_5312).2 : ℚ))) / (k * t) ≤
      D + S₁ ^ 6 * Real.log S + logSqrtNnrealDef sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t := by
    refine le_trans ((div_le_div_iff_of_pos_right aux_sym_7550).2 hw) (le_trans h_step_30417 (le_of_eq ?_))
    unfold logSqrtNnrealDef
    rw [h_step_18254]
    ring
  have hcop : IsCoprime ((a : ℤ) * ν aux_sym_5312 + 1) (a : ℤ) := ⟨1, -ν aux_sym_5312, by ring⟩
  have h_step_40179 : ∀ v, aux_sym_439 (ν v) 0 0 * ((a : ℤ) * ν aux_sym_5312 + 1) + aux_sym_439 (ν v) 0 1 * (a : ℤ) ≠ 0 := by
    intro v hc
    apply aux_sym_10268 aux_sym_5312 v
    simp [aux_sym_439] at hc
    linear_combination hc
  have h_step_34955 : (auxDef_7061 hH.inj aux_sym_9820 R₀ hz).aux_sym_228.aux_sym_347 ((((a : ℤ) * ν aux_sym_5312 + 1 : ℤ) : ℚ), ((a : ℤ) : ℚ)) =
      F.E.aux_sym_347 (((F.aux_sym_283 a aux_sym_5312).1 : ℚ), ((F.aux_sym_283 a aux_sym_5312).2 : ℚ)) :=
    aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ (of_matrix_det_lem_11 (aux_sym_9587 := fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v))
      (aux_lem_11125 hH.inj) (p := ((a : ℤ) * ν aux_sym_5312 + 1, (a : ℤ))) hcop h_step_40179 aux_sym_9820 R₀ hz)
  have h_step_5293 : auxDef_4804 ν ((a : ℤ) * ν aux_sym_5312 + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.mp hcop, fun v hc => aux_sym_10268 aux_sym_5312 v ?_⟩
    dsimp only at hc
    linear_combination hc
  have h_step_18398 := h_step_25907 ((a : ℤ) * ν aux_sym_5312 + 1, (a : ℤ)) h_step_5293
  have h_step_44942 : AuxNs243 (aux_sym_5632 hH.inj ((a : ℤ) * ν aux_sym_5312 + 1, (a : ℤ)) t R₀ fun v => e.auxDef_15 (ν v) s.y)
      (R + 300 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁)
      (D + S₁ ^ 6 * Real.log S + logSqrtNnrealDef sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t) (o + 3 * h_step_27043 + 10 / t) :=
    aux_lem_32701 h_step_18398 (by linarith [h_step_8758])
      ((congrArg (fun x => w.d.D x / ((k : ℝ) * t)) h_step_34955).trans_le h_step_40688) le_rfl
  have aux_sym_7634 := AuxNs5434.log_sqrt_of_nnreal_lem_2 e hH.aux_sym_1605 hH.aux_sym_3161 hH.inj (ν aux_sym_5312) hr (fun α => (hfl α).2.2) aux_sym_10234 aux_sym_3059 hM1
    (by linarith [hRS, hr.fld_2679]) (by linarith [h_step_48966, h_step_19550, hr.fld_1307]) h_step_44942
  refine ⟨ν aux_sym_5312, R₀, ⟨by linarith [(hH.nodes aux_sym_5312).1], (hH.nodes aux_sym_5312).2, fun v => aux_sym_10268 aux_sym_5312 v⟩, h_step_13195, h_step_42408, ?_⟩
  exact aux_lem_32701 aux_sym_7634 (by linarith) (by linarith [h_step_19550]) (by linarith [aux_sym_6035])

end aux_sym_10207.aux_sym_5838
