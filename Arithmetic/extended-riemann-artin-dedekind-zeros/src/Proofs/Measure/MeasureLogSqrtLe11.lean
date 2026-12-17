module

public import Proofs.Measure.MeasureExpLog5
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.General.LogNnrealDefs4
public import Proofs.Measure.MeasureLogSqrtLe2
public import Proofs.Measure.MeasureDistExp
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasureLogNnreal11
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureNnreal4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs994

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

private theorem aux_lem_312 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {M t : ℝ} (h_step_41843 : 0 ≤ M)
    (hM : M ≤ sc.T ^ (1 / 1000 : ℝ) + 3) (ht : sc.T ≤ t) :
    aux_sym_7357.aux_decl_302 sc 1 + 100 * (M / sc.T) + 100 / t ≤ o₁ sc := by
  have aux_sym_4786 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) aux_sym_4786
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_4786
  set s := sc.T ^ ((1 / 3 : ℝ) ^ 5) with hs
  have h_step_30092 : 0 < s := Real.rpow_pos_of_pos h_step_41466 _
  have h_step_29588 : sc.T = s ^ (243 : ℕ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le]; norm_num
  have h_step_2075 : aux_sym_7357.aux_decl_302 sc 1 = s⁻¹ ^ (81 : ℕ) := by
    rw [inv_pow, hs, ← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le, ← Real.rpow_neg h_step_41466.le, aux_sym_7357.aux_decl_302]; norm_num
  have ho : o₁ sc = s⁻¹ := by
    rw [o₁, aux_sym_7357.aux_decl_302, Real.rpow_neg h_step_41466.le]
  have h_step_37202 : 10 ≤ s := by
    by_contra hlt
    push Not at hlt
    have h1 : s ^ 243 < (10 : ℝ) ^ 243 := pow_lt_pow_left₀ hlt h_step_30092.le (by norm_num)
    have h2 : (10 : ℝ) ^ 243 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 : sc.T < 10 ^ 5000 := by rw [h_step_29588]; exact h1.trans_le h2
    exact absurd aux_sym_4786 (not_le.mpr h3)
  have hMs : M ≤ 2 * s := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ s := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    linarith
  set u := s⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr h_step_30092
  have hu1 : u ≤ 1 / 10 := by
    rw [hu, one_div]; exact inv_anti₀ (by norm_num) h_step_37202
  have aux_sym_10045 : s * u = 1 := mul_inv_cancel₀ h_step_30092.ne'
  have h_step_73 : sc.T⁻¹ = u ^ 243 := by rw [h_step_29588, hu, inv_pow]
  have h_step_26114 : M / sc.T ≤ 2 * u ^ 242 := by
    rw [div_eq_mul_inv, h_step_73]
    calc M * u ^ 243 ≤ (2 * s) * u ^ 243 := by gcongr
      _ = 2 * ((s * u) * u ^ 242) := by ring
      _ = 2 * u ^ 242 := by rw [aux_sym_10045, one_mul]
  have htT : 100 / t ≤ 100 * u ^ 243 := by
    rw [← h_step_73, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) h_step_41466 ht
  have hu2 : u ^ 2 ≤ 1 / 100 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 / 1000 := by nlinarith
  have a1 : u ^ 80 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have a2 : u ^ 241 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have a3 : u ^ 242 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have e1 : u ^ 81 = u * u ^ 80 := by ring
  have e2 : u ^ 242 = u * u ^ 241 := by ring
  have aux_sym_7858 : u ^ 243 = u * u ^ 242 := by ring
  have aux_sym_8407 : u * u ^ 80 ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (a1.trans hu2) hu0.le
  have aux_sym_6691 : u * u ^ 241 ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (a2.trans hu3) hu0.le
  have aux_sym_5404 : u * u ^ 242 ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (a3.trans hu3) hu0.le
  rw [h_step_2075, ho]
  nlinarith

theorem log_sqrt_le_lem_91 (hS : aux_sym_9833.expNnrealDef_4) : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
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
    ∀ (ζ : ∀ α, ZmodDistLogStruct2 w sc (q α) (aux_sym_9581 h η (auxDef_10359 A f) α)), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_75 e h η lam A f))
        (e.nnrealDef_8 hH.inj wi t R'' hH.aux_sym_1605 (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) lo
        (U - Real.log Hn - 20 * Real.log sc.T) (Θ * Real.sqrt η + 3 * o₁ sc) := by
  obtain ⟨c₀, aux_sym_8976⟩ := log_sqrt_le_lem_15
  refine ⟨c₀ + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_step_43816 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE h_step_23726 h_step_22233 hSup
    h_step_26073 hR1 h_step_2433 hq h_step_12873 hlo h_step_51167 h_step_972 h_step_44159 h_step_4520 hUT ζ hζ
  have h_step_4308 : aux_sym_6649 c₀ Θ sc h η (Fintype.card σ) := aux_sym_6649.mono (Nat.le_succ c₀) hE
  have h_step_50137 : aux_sym_7357.auxDef_12108 sc := hE.aux_sym_4140
  have aux_sym_4786 : (10 : ℝ) ^ 5000 ≤ sc.T := h_step_50137.1
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) aux_sym_4786
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_4786
  have h_step_53901 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) aux_sym_4786
  clear aux_sym_4786
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have aux_sym_9449 : sc.T ^ c₀ ≤ (t : ℝ) := (pow_le_pow_right₀ aux_sym_9572 (Nat.le_succ c₀)).trans h_step_23726
  have htT : sc.T ≤ (t : ℝ) := by
    have := pow_le_pow_right₀ aux_sym_9572 (Nat.succ_le_succ (Nat.zero_le c₀))
    rw [pow_one] at this
    exact this.trans h_step_23726
  have h_step_12154 : (0 : ℝ) < t := lt_of_lt_of_le h_step_41466 htT
  have hz : ∀ α, Real.log (q α) ≤ z := fun α => (hq α).2.2.1
  have hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hE.aux_sym_2731
  have hG : sc.T ≤ sc.G := sc.aux_sym_10381
  have hrange : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (R'' : ℝ) / t := by
    have h_step_26114 : (Fintype.card σ : ℝ) ≤ sc.G := by
      refine hM.trans (le_trans ?_ hG)
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
        _ = sc.T := Real.rpow_one _
    have h_step_46964 : 10 ≤ sc.G := le_trans h_step_53901 hG
    have aux_sym_7114 : (10 : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) h_step_46964 3
    have h5 : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ sc.G ^ 5 := by
      have h_step_41509 : (0 : ℝ) ≤ sc.G := le_trans (by norm_num) h_step_46964
      have h_step_6722 : sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left h_step_26114 h_step_41509
      have h_step_35702 : (10 : ℝ) * 10 ≤ sc.G * sc.G := mul_le_mul h_step_46964 h_step_46964 (by norm_num) h_step_41509
      have h_step_13124 : Real.sqrt (Fintype.card σ) ≤ sc.G :=
        Real.sqrt_le_iff.mpr ⟨h_step_41509, by nlinarith⟩
      have h_step_46111 : Real.log sc.T ≤ sc.G := by
        have := Real.log_le_sub_one_of_pos h_step_41466
        linarith
      have h_step_14821 : 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ 60 * (sc.G * sc.G) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h_step_13124 h_step_46111 h_step_8625 h_step_41509) (by norm_num)
      have aux_sym_6163 : (sc.G * sc.G) * 10 ^ 3 ≤ (sc.G * sc.G) * sc.G ^ 3 :=
        mul_le_mul_of_nonneg_left aux_sym_7114 (mul_nonneg h_step_41509 h_step_41509)
      have : sc.G ^ 5 = (sc.G * sc.G) * sc.G ^ 3 := by ring
      linarith only [h_step_6722, h_step_35702, h_step_14821, aux_sym_6163, this]
    refine h5.trans ?_
    rw [le_div_iff₀ h_step_12154]
    nlinarith
  have aux_sym_9320 : ∀ v, AuxNs5581 (e.auxDef_15 (ν v) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) ((R'' : ℝ) / t)
      (((Fintype.card σ : ℝ) + 3) / sc.T) := fun v =>
    aux_sym_10207.AuxNs200.MeasureNnrealNs5.aux_lem_6665 (log_sqrt_of_nnreal_lem e ζ hζ (ν v) h_step_50137 hM) hrange
  have h_step_40959 : aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (auxDef_10359 A f)) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) lo U (aux_sym_7357.aux_decl_302 sc 1) := by
    intro Q _ hQq h_step_18382 aux_sym_4195
    have key : ∀ α, Le (aux_sym_7357.zmodDef_178 (Q α) (q α)) (aux_sym_4195 α).toAuxStruct96.toAuxStruct302 (ζ α).toAuxStruct302 (aux_sym_7357.aux_decl_302 sc 1) := by
      intro α
      have hc0 : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr h_step_41466
      have h_step_17208 : Q α ≠ 0 := NeZero.ne _
      have : NeZero (Q α * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero h_step_17208 (pow_ne_zero _ hc0.ne')⟩
      have h_step_52582 : (1 : ℝ) ≤ ⌈sc.T⌉₊ := by exact_mod_cast hc0
      have h_step_29780 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
        have := Nat.ceil_lt_add_one h_step_41466.le
        linarith
      have h_step_18664 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero h_step_17208
      have h_step_44939 : Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) = Real.log (Q α) + 10 * Real.log ⌈sc.T⌉₊ := by
        push_cast
        rw [Real.log_mul h_step_18664.ne' (by positivity), Real.log_pow]
        norm_num
      have h_step_55529 : 0 ≤ Real.log (⌈sc.T⌉₊ : ℝ) := Real.log_nonneg h_step_52582
      have h_step_47768 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
        rw [← Real.log_mul (by norm_num) h_step_41466.ne']
        exact Real.log_le_log (by linarith) h_step_29780
      have h_step_11388 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
      have h_step_23057 := h_step_18382 α
      have h_step_14052 : Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ U + 30 * Real.log sc.T := by
        rw [h_step_44939]; nlinarith
      have h_step_43926 : lo ≤ Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
        rw [h_step_44939]; nlinarith
      have h_step_18401 := ((hSup (auxDef_10359 A f α) (hH.ok α)).1 (Q α * ⌈sc.T⌉₊ ^ 10) h_step_43926 h_step_14052).some
      have h_step_11471 : (Q α : ℝ) * sc.T ^ 10 ≤ ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
        push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_step_41466.le (Nat.le_ceil _) 10) h_step_18664.le
      exact aux_sym_7357.of_log_lem_28 (fun _ _ => le_rfl) (aux_sym_4195 α) (aux_sym_4195 α) h_step_11471 (h_step_14052.trans hUT) h_step_18401 (hζ α) (hQq α)
        (by linarith [h_step_23057.2]) h_step_50137
    have hpi := aux_sym_10207.AuxNs207.sqrt_sum_lem_2 key
    have hsq : Real.sqrt (∑ _α : σ, aux_sym_7357.aux_decl_302 sc 1 ^ 2) = aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card σ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (show (0 : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 1 from Real.rpow_nonneg h_step_41466.le _), mul_comm]
    rw [hsq] at hpi
    exact hpi
  have h_step_54397 := aux_sym_8976 (R' := R'') (o' := ((Fintype.card σ : ℝ) + 3) / sc.T) (δ := aux_sym_7357.aux_decl_302 sc 1) hH h_step_4308 aux_sym_9449 h_step_22233 hSup h_step_26073 hz
    h_step_12873 hlo hUT h_step_51167 (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) aux_sym_9320 h_step_40959
  refine of_nnreal_lem_6 le_rfl ?_ h_step_54397
  have := aux_lem_312 h_step_50137 (M := (Fintype.card σ : ℝ) + 3) (by positivity) (by linarith [hM]) htT
  linarith

end aux_sym_10207.aux_sym_5838.AuxNs994
