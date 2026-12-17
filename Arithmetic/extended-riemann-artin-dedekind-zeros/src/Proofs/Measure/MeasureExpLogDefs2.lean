module
public import Proofs.Measure.MeasureLogNnreal17
public import Proofs.Measure.MeasureLogSqrtLe6
public import Proofs.Measure.MeasureZmodDist5
public import Proofs.Measure.MeasureLogNnrealEq
public import Proofs.Measure.MeasureExpLogEq4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs5455
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838
open aux_sym_10207.AuxNs5455.MeasureLogNs12

structure ExpLogSqrtStruct2 (c : ℕ) (Θ : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] (f : Λ → ℤ → ℕ) (θ : ℝ≥0) {k : ℕ} (ν : Fin k → ℤ) (Hn J ϖ lam : ℝ) (t : ℝ≥0)
    (lo U zc z S₀ S₁ h_step_27043 h_step_37746 h_step_30203 h_step_30160 h_step_47098 h_step_4971 : ℝ) : Prop where
  ne : Nonempty Λ
  env : aux_sym_6649 c Θ sc h η (Fintype.card (Λ × Fin (m + 1)))
  fld_360 : sc.T ^ c ≤ (t : ℝ)
  aux_sym_8401 : AuxNs2680 w sc h η m 0 (logDef_54 η) lo (U + 30 * Real.log sc.T) zc
  aux_sym_3054 : AuxNs6111 η f
  aux_sym_1246 : ∀ ℓ k, f ℓ k ≤ m
  ratio : Real.exp (logDef_54 η * η) ≤ 1.9
  fld_2609 : 2 * h / lam ≤ θ
  aux_sym_1580 : θ ≤ 1 / 8
  aux_sym_4204 : 3 ≤ k
  aux_sym_5500 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  inj : Function.Injective ν
  nodes : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn
  log_fld_39 : Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ)
  aux_sym_2130 : 0 < t
  aux_sym_2466 : lam = k * (t : ℝ)
  aux_sym_6560 : 16 * h ≤ lam
  aux_sym_3801 : (t : ℝ) ≤ h
  aux_sym_1946 : 4 ≤ J
  aux_sym_5265 : J ≤ sc.T
  log_fld_52 : ϖ ^ 2 = 10 * Real.log J / J
  fld_717 : 0 ≤ ϖ
  fld_788 : k * Θ ^ c * ϖ ≤ 1
  m_le_n : m ≤ sc.n
  fld_1283 : 0 ≤ zc
  aux_sym_4154 : zc ≤ lo
  floor : zc + c * Real.log sc.T + Real.log 2 ≤ h_step_37746 * Real.log 2
  log_fld_65 : (m + 1) * Real.log 5 + c * Real.log sc.T ≤ h_step_37746 * Real.log 2
  ceil : h_step_30203 * Real.log 2 ≤ z
  fld_935 : 1 ≤ z
  aux_sym_7790 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ)
  aux_sym_2600 : (m : ℝ) ≤ Θ
  fld_1827 : z ≤ Θ
  log_fld_59 : Real.log (2 * Hn) ≤ Θ
  rat : AuxNs207.AuxStruct74 S₀ S₁ h_step_27043
  fld_2335 : h_step_27043 ≤ sc.T⁻¹
  fld_2274 : h_step_30160 ≤ S₁ / 2
  fld_2817 : h_step_30160 + 6 ≤ sc.G ^ 5
  sqrt_card_fld : h_step_30160 / Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ
  card_fld_9 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁
  log_fld_57 : Real.log S₁ ≤ Θ
  fld_247 : h_step_47098 ≤ sc.T ^ (-(1 / 2 : ℝ))
  fld_1340 : h_step_4971 ≤ 1
  lo_le : lo ≤ 3 * Θ
  aux_sym_2393 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)

def logSqrtNnrealDef_3 (c : ℕ) (sc : AuxStruct286) (h η : ℝ) (M k : ℕ) (Θ lam ε ϖ : ℝ) (t : ℝ≥0) (S₀ S₁ : ℝ) : ℝ :=
  M * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
    (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) + 200 * S₁ ^ 6 * Real.log S₀

set_option maxHeartbeats 800000 in
theorem log_sqrt_exists_lem (hH : aux_sym_9833.expNnrealDef_4) (hL : logSqrtNnrealDef_2 hH) : ∃ c : ℕ, ∀ {Θ : ℝ} {w : AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {Λ : Type}
    [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ} {θ : ℝ≥0} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    {lo U zc z S₀ S₁ h_step_27043 h_step_37746 h_step_30203 h_step_30160 h_step_47098 h_step_4971 : ℝ},
    ExpLogSqrtStruct2 c Θ w sc h η m f θ ν Hn J ϖ lam t lo U zc z S₀ S₁ h_step_27043 h_step_37746 h_step_30203 h_step_30160 h_step_47098 h_step_4971 →
    logNnrealDef_7 w sc h η m f θ Hn J h_step_37746 h_step_30203 lo U (S₀ / 10 ^ 10) h_step_30160 h_step_47098 h_step_4971
      (logSqrtNnrealDef_3 c sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam h_step_4971 ϖ t S₀ S₁)
      (2000 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁) (100 * h_step_27043 + 30 / t)
      (Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) (Real.log Hn + 50 * Real.log sc.T)
      (100 * h_step_47098 + 5 * o₁ sc + 100 / t + Θ * Real.sqrt η) (Real.log Hn + (70 + c) * Real.log sc.T + 20 * Θ) := by
  obtain ⟨c, hc⟩ := hL
  refine ⟨c + 1, ?_⟩
  intro Θ w sc h η m Λ _ _ f θ k ν Hn J ϖ lam t lo U zc z S₀ S₁ h_step_27043 h_step_37746 h_step_30203 h_step_30160 h_step_47098 h_step_4971 aux_sym_7415
  intro s e A D R o ε Uc hs aux_sym_2136 aux_sym_3898 aux_sym_5455 hA1 hA2 hD h_step_36227 hR ho ho' hε hε' hUc h_step_4520 st
  haveI := aux_sym_7415.ne
  have env := aux_sym_7415.env
  have hη : 0 < η := env.fld_2681
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) env.aux_sym_4140.1
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_42554 : (2 : ℝ) ≤ 10 ^ 5000 :=
    le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0))
  have aux_sym_10464 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (le_trans h_step_42554 env.aux_sym_4140.1)
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) aux_sym_7415.rat.fld_2679
  have hδr : 0 ≤ h_step_27043 := le_trans (one_div_nonneg.mpr hS₁) aux_sym_7415.rat.fld_1423
  have h_step_47383 : 0 ≤ Real.log S₁ := Real.log_nonneg (le_trans (by norm_num) aux_sym_7415.rat.fld_2679)
  have hΘ : 1 ≤ Θ := le_trans aux_sym_7415.fld_935 aux_sym_7415.fld_1827
  have ht : (0 : ℝ) < t := NNReal.coe_pos.mpr aux_sym_7415.aux_sym_2130
  have hh : 0 < h := lt_of_lt_of_le ht aux_sym_7415.aux_sym_3801
  have aux_sym_6910 : 0 ≤ lam := by linarith [aux_sym_7415.aux_sym_6560]
  have h_step_14040 : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg c) h_step_8625
  have aux_sym_5406 : Θ ^ c ≤ Θ ^ (c + 1) := pow_le_pow_right₀ hΘ (Nat.le_succ c)
  have h_step_38062 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hη.le _
  have hY : 0 ≤ Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) :=
    add_nonneg (add_nonneg (Real.sqrt_nonneg ϖ) h_step_38062) (Real.sqrt_nonneg _)
  have h_step_38948 : 0 ≤ Real.log Hn := by
    have aux_sym_6589 := aux_sym_7415.nodes ⟨0, by have := aux_sym_7415.aux_sym_4204; omega⟩
    have h1 : (1 : ℝ) ≤ (ν ⟨0, by have := aux_sym_7415.aux_sym_4204; omega⟩ : ℝ) := by exact_mod_cast aux_sym_6589.1
    exact Real.log_nonneg (le_trans h1 aux_sym_6589.2)
  have hfl := aux_sym_7415.floor
  have h_step_35865 := aux_sym_7415.log_fld_65
  have h_step_34429 := h_step_4520
  push_cast at hfl h_step_35865 h_step_34429
  have hm : ∀ α : Λ × Fin (m + 1), h_step_37746 ≤ (e α.2 : ℝ) ∧ (e α.2 : ℝ) + 1 ≤ h_step_30203 := fun α =>
    aux_sym_5455 α.2 (Nat.lt_succ_iff.mp α.2.isLt)
  have hb : ∀ α : Λ × Fin (m + 1), h_step_37746 * Real.log 2 ≤ e α.2 * Real.log 2 ∧
      e α.2 * Real.log 2 + Real.log 2 ≤ h_step_30203 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hm α).1 aux_sym_7560.le, by
      have := mul_le_mul_of_nonneg_right (hm α).2 aux_sym_7560.le
      linarith⟩
  have hlm : ∀ α : Λ × Fin (m + 1), h_step_37746 - 1 ≤ (auxDef_1222 e s α.2 : ℝ) ∧ (auxDef_1222 e s α.2 : ℝ) ≤ h_step_30203 := by
    intro α
    have hα := hm α
    unfold auxDef_1222
    simp only [Function.update_apply]
    split_ifs with h1 h2
    · rw [h1] at hα
      push_cast [Nat.cast_sub aux_sym_2136]
      constructor <;> linarith [hα.1, hα.2]
    · have h3 := aux_sym_5455 (s + 1) (by omega)
      push_cast
      exact ⟨by linarith only [h3.1, h3.2], by linarith only [h3.1, h3.2]⟩
    · exact ⟨by linarith only [hα.1, hα.2], by linarith only [hα.1, hα.2]⟩
  have hba : ∀ α : Λ × Fin (m + 1), (h_step_37746 - 1) * Real.log 2 ≤ auxDef_1222 e s α.2 * Real.log 2 ∧
      auxDef_1222 e s α.2 * Real.log 2 ≤ h_step_30203 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hlm α).1 aux_sym_7560.le, mul_le_mul_of_nonneg_right (hlm α).2 aux_sym_7560.le⟩
  obtain ⟨h_step_34073, hqa⟩ := aux_eq_lem_7860 (Λ := Λ) s hs aux_sym_2136
  haveI : ∀ α, NeZero ((auxDef_9629 m s hs Λ).aux_sym_4055 2 (aux_sym_7643 m e) α) := fun α => by
    rw [hqa]
    infer_instance
  have hlq : ∀ α : Λ × Fin (m + 1), Real.log ((aux_sym_7643 m e α : ℕ) : ℝ) = e α.2 * Real.log 2 := fun α =>
    log_eq_lem_40 _
  have h_step_7084 : ∀ α : Λ × Fin (m + 1), Real.log (((auxDef_9629 m s hs Λ).aux_sym_4055 2 (aux_sym_7643 m e) α : ℕ) : ℝ) =
      auxDef_1222 e s α.2 * Real.log 2 := fun α => by
    rw [hqa]
    exact log_eq_lem_40 _
  have hA : (A : ℝ) ≤ 1 := by exact_mod_cast hA2
  have h_step_2684 : AuxNs327 sc h η m 0 (logDef_54 η) (auxDef_9629 m s hs Λ) (auxDef_13315 m f) A (aux_sym_7643 m e) 2 ν Hn J ϖ lam t :=
    { aux_sym_4140 := env.aux_sym_4140
      fld_2681 := hη
      aux_sym_10029 := by
        rw [← NNReal.coe_le_coe]
        have : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
        rw [this]
        linarith [NNReal.coe_nonneg θ]
      aux_sym_4136 := hA2
      aux_sym_1246 := fun α j => by
        unfold auxDef_13315
        have := aux_sym_7415.aux_sym_1246 α.1 j
        omega
      aux_sym_2600 := aux_sym_7415.m_le_n
      aux_sym_3472 := fun π j => aux_lem_28537 s hs f π j
      ok := fun α => of_nnreal_lem_13 hη hA2 aux_sym_7415.aux_sym_3054 aux_sym_7415.aux_sym_1246 α
      fld_864 := le_refl 0
      ratio := aux_sym_7415.ratio
      aux_sym_1605 := h_step_34073
      aux_sym_4335 := fun α => ⟨e α.2, rfl⟩
      aux_sym_3161 := le_refl 2
      aux_sym_4204 := aux_sym_7415.aux_sym_4204
      aux_sym_5500 := aux_sym_7415.aux_sym_5500
      inj := aux_sym_7415.inj
      nodes := aux_sym_7415.nodes
      log_fld_39 := aux_sym_7415.log_fld_39
      aux_sym_2130 := aux_sym_7415.aux_sym_2130
      aux_sym_2466 := aux_sym_7415.aux_sym_2466
      aux_sym_6560 := aux_sym_7415.aux_sym_6560
      aux_sym_3801 := aux_sym_7415.aux_sym_3801
      aux_sym_10411 := fun π => by
        obtain ⟨hu, hl⟩ := aux_eq_lem_802 (Λ := Λ) s hs π
        rw [hu, hl]
        simpa [aux_sym_7643] using aux_sym_3898
      aux_sym_1946 := aux_sym_7415.aux_sym_1946
      aux_sym_5265 := aux_sym_7415.aux_sym_5265
      fld_717 := aux_sym_7415.fld_717
      log_fld_52 := aux_sym_7415.log_fld_52 }
  have h_step_17229 : 0 ≤ auxDef_11608 η m f s := Finset.sum_nonneg fun ℓ _ => aux_le_lem_7761 _ hη _ _ _
  have aux_sym_2961 : 0 ≤ auxDef_11608 η m f (s + 1) := Finset.sum_nonneg fun ℓ _ => aux_le_lem_7761 _ hη _ _ _
  have hsum : (∑ π : Λ, ((aux_sym_2427.aux_decl_583 (auxDef_13315 m f ((auxDef_9629 m s hs Λ).up π))).wt η m 0 (logDef_54 η) -
      (aux_sym_2427.aux_decl_583 (auxDef_13315 m f ((auxDef_9629 m s hs Λ).lo π))).wt η m 0 (logDef_54 η))) =
      auxDef_11608 η m f (s + 1) - auxDef_11608 η m f s := by
    unfold auxDef_11608
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    obtain ⟨hu, hl⟩ := aux_eq_lem_802 (Λ := Λ) s hs ℓ
    rw [hu, hl]
    rfl
  have hX : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t +
        Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) ≤
      (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ (c + 1) * (lam * (h_step_4971 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t +
        Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) := by
    have hr : 0 ≤ (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) :=
      mul_nonneg (by linarith only [aux_sym_6910, hh]) (Real.rpow_nonneg (by linarith only [aux_sym_9572]) _)
    have hx0 : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
        (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by
      have := mul_nonneg aux_sym_6910 (add_nonneg (add_nonneg (add_nonneg hε (Real.sqrt_nonneg ϖ)) h_step_38062) (Real.sqrt_nonneg (o₁ sc)))
      have := Real.sqrt_nonneg (k * lam * h * ϖ)
      linarith
    have h_step_55359 : lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) ≤ lam * (h_step_4971 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
      mul_le_mul_of_nonneg_left (by linarith) aux_sym_6910
    have hc0 : (0 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := Nat.cast_nonneg _
    exact mul_le_mul (mul_le_mul_of_nonneg_left aux_sym_5406 hc0) (by linarith) hx0
      (mul_nonneg hc0 (le_trans (pow_nonneg (by linarith) _) aux_sym_5406))
  have h_step_19628 : D + logSqrtNnrealDef sc h η m 0 (logDef_54 η) (auxDef_9629 m s hs Λ) (auxDef_13315 m f) A 2 k c Θ lam ε ϖ t +
        200 * S₁ ^ 6 * Real.log S₀ ≤
      D + A * h * (auxDef_11608 η m f (s + 1) - auxDef_11608 η m f s) * Real.log 2 +
        logSqrtNnrealDef_3 (c + 1) sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam h_step_4971 ϖ t S₀ S₁ := by
    unfold logSqrtNnrealDef logSqrtNnrealDef_3
    rw [hsum]
    push_cast
    linarith [hX]
  have h_step_51502 : (A : ℝ) * h * (auxDef_11608 η m f (s + 1) - auxDef_11608 η m f s) * Real.log 2 ≤
      h * auxDef_11608 η m f (s + 1) * Real.log 2 := by
    have h_step_7740 : (A : ℝ) * (auxDef_11608 η m f (s + 1) - auxDef_11608 η m f s) ≤ auxDef_11608 η m f (s + 1) := by
      nlinarith [mul_nonneg (NNReal.coe_nonneg A) h_step_17229, mul_le_mul_of_nonneg_right hA aux_sym_2961]
    have := mul_le_mul_of_nonneg_left h_step_7740 (mul_nonneg hh.le aux_sym_7560.le)
    nlinarith [this]
  have h_step_10213 : R ≤ h_step_30160 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2000) (Real.sqrt_nonneg
      ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * z))) h_step_47383
    linarith
  have h_step_11209 : R / Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ :=
    le_trans (div_le_div_of_nonneg_right h_step_10213 (Real.sqrt_nonneg _)) aux_sym_7415.sqrt_card_fld
  have hto : 0 ≤ 30 / (t : ℝ) := div_nonneg (by norm_num) ht.le
  have h7 : ∀ α : Λ × Fin (m + 1), zc + c * Real.log sc.T + Real.log 2 ≤ Real.log ((aux_sym_7643 m e α : ℕ) : ℝ) :=
    fun α => by rw [hlq α]; linarith [(hb α).1]
  have h_step_21241 : ∀ α : Λ × Fin (m + 1), Real.log ((aux_sym_7643 m e α : ℕ) : ℝ) ≤ z :=
    fun α => by rw [hlq α]; linarith [(hb α).2, aux_sym_7415.ceil]
  have h_step_256 : ∀ α : Λ × Fin (m + 1), Real.log (((auxDef_9629 m s hs Λ).aux_sym_4055 2 (aux_sym_7643 m e) α : ℕ) : ℝ) ≤ z :=
    fun α => by rw [h_step_7084 α]; linarith [(hba α).2, aux_sym_7415.ceil]
  have h21 : D + logSqrtNnrealDef sc h η m 0 (logDef_54 η) (auxDef_9629 m s hs Λ) (auxDef_13315 m f) A 2 k c Θ lam ε ϖ t +
      200 * S₁ ^ 6 * Real.log S₀ ≤ S₀ / 10 ^ 10 := by linarith [h_step_19628, h_step_36227, h_step_51502]
  have h_step_27729 : ∀ α : Λ × Fin (m + 1), Real.log ((aux_sym_7643 m e α : ℕ) : ℝ) + Real.log Hn + 70 * Real.log sc.T ≤ Uc :=
    fun α => by rw [hlq α]; linarith [(hb α).2]
  have h_step_19903 : lo + (c + 60) * Real.log sc.T + Real.log Hn ≤ Uc := by
    have h0 := aux_sym_5455 0 (Nat.zero_le m)
    have he0 : (0 : ℝ) ≤ e 0 := Nat.cast_nonneg _
    have := mul_nonneg (show (0 : ℝ) ≤ h_step_30203 by linarith [h0.2]) aux_sym_7560.le
    linarith [aux_sym_7415.lo_le]
  have h32 : (k : ℝ) * Θ ^ c * ϖ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aux_sym_5406 (Nat.cast_nonneg k))
      aux_sym_7415.fld_717) aux_sym_7415.fld_788
  have h_step_32283 : ∀ α : Λ × Fin (m + 1), ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log ((aux_sym_7643 m e α : ℕ) : ℝ) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤
        Real.log (((auxDef_9629 m s hs Λ).aux_sym_4055 2 (aux_sym_7643 m e) α : ℕ) : ℝ) :=
    fun α => ⟨by rw [hlq α]; linarith [(hb α).1], by rw [h_step_7084 α]; linarith [(hba α).1]⟩
  have h_step_18467 : ∀ α : Λ × Fin (m + 1), 20 * Θ + c * Real.log sc.T ≤ Uc - Real.log ((aux_sym_7643 m e α : ℕ) : ℝ) - Real.log Hn :=
    fun α => by rw [hlq α]; linarith [(hb α).2]
  have hsup : AuxNs2680 w sc h η m 0 (logDef_54 η) lo (Uc + 30 * Real.log sc.T) zc := AuxNs2680.mono (by linarith) aux_sym_7415.aux_sym_8401
  have htc : sc.T ^ c ≤ (t : ℝ) := le_trans (pow_le_pow_right₀ aux_sym_9572 (Nat.le_succ c)) aux_sym_7415.fld_360
  have h_step_32195 : aux_sym_6649 c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) := aux_sym_6649.mono (Nat.le_succ c) env
  obtain ⟨wi, R', q'', _, -, s', -, h_step_40959⟩ := hc h_step_2684 h_step_32195 htc hsup aux_sym_7415.fld_2609 aux_sym_7415.aux_sym_1580 aux_sym_7415.fld_1283 h7 h_step_21241 h_step_256
    aux_sym_7415.fld_935 aux_sym_7415.aux_sym_7790 aux_sym_7415.aux_sym_2600 aux_sym_7415.fld_1827 h_step_11209 aux_sym_7415.log_fld_59 aux_sym_7415.rat aux_sym_7415.fld_2335
    (by linarith [aux_sym_7415.fld_2274]) aux_sym_7415.card_fld_9 hD h21 ho (by linarith [aux_sym_7415.fld_247]) hε
    (le_trans hε' aux_sym_7415.fld_1340) h_step_27729 h_step_19903 aux_sym_7415.aux_sym_4154 (by linarith [aux_sym_7415.aux_sym_2393]) (by linarith [aux_sym_7415.fld_2817]) aux_sym_7415.log_fld_57
    Fintype.card_pos h32 h_step_32283 aux_sym_7415.lo_le h_step_18467 st
  obtain ⟨s₂, hs₂⟩ := AuxStruct23.mono
    (D' := D + A * h * (auxDef_11608 η m f (s + 1) - auxDef_11608 η m f s) * Real.log 2 +
      logSqrtNnrealDef_3 (c + 1) sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam h_step_4971 ϖ t S₀ S₁)
    (R' := R + 2000 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁)
    (o' := o + (100 * h_step_27043 + 30 / t))
    (ε' := ε + (Θ ^ (c + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc)) h_step_19628 le_rfl (by linarith)
    (by nlinarith [mul_le_mul_of_nonneg_right aux_sym_5406 hY]) s'
  obtain ⟨s₃, hs₃⟩ := exists_of_nnreal_lem_2 hqa s₂ (aux_sym_9581 h η (nnrealDef_179 (A - 2 * θ) (auxDef_4878 m f)))
  refine ⟨s₃, fun δ hδ => hs₃ _ _ _ ?_⟩
  rw [hs₂]
  exact of_nnreal_lem_6 (by linarith) (by linarith [aux_sym_7415.fld_247]) (h_step_40959 δ hδ)

structure LogCardStruct (c : ℕ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (lo U zc z S₀ S₁ h_step_27043 h_step_37746 h_step_30203 h_step_30160 : ℝ) : Prop where
  fld_2681 : 0 < η
  fld_312 : 0 ≤ lo
  aux_sym_4154 : zc ≤ lo
  aux_sym_4140 : aux_sym_7357.auxDef_12108 sc
  aux_sym_2272 : sc.e ≤ (sc.T ^ c)⁻¹
  aux_sym_8401 : AuxNs2680 w sc h η m 0 (logDef_54 η) lo (U + 30 * Real.log sc.T) zc
  aux_sym_3054 : AuxNs6111 η f
  aux_sym_1246 : ∀ ℓ k, f ℓ k ≤ m
  floor : zc ≤ h_step_37746 * Real.log 2
  ceil : h_step_30203 * Real.log 2 ≤ z
  fld_935 : 1 ≤ z
  aux_sym_7790 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ)
  rat : AuxNs207.AuxStruct74 S₀ S₁ h_step_27043
  fld_2274 : h_step_30160 ≤ S₁ / 2
  card_fld_9 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁
  aux_sym_2393 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)

theorem log_exists_lem : ∃ c : ℕ, ∀ {w : AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {lo U zc z S₀ S₁ h_step_27043 h_step_37746 h_step_30203 h_step_30160 h_step_47098 : ℝ},
    LogCardStruct c w sc h η m f lo U zc z S₀ S₁ h_step_27043 h_step_37746 h_step_30203 h_step_30160 →
    logNnrealDef_3 w sc h η m f h_step_37746 h_step_30203 lo U (S₀ / 10 ^ 10) h_step_30160 h_step_47098 (S₁ ^ 6 * Real.log S₀) h_step_27043 (2 * h_step_27043) (o₁ sc)
      (10 * Real.log sc.T) (o₁ sc) (lo + (c + 30) * Real.log sc.T) := by
  obtain ⟨c, hc⟩ := aux_sym_10207.aux_sym_5838.log_card_le_lem_29
  refine ⟨c, ?_⟩
  intro w sc h η m Λ _ _ _ f lo U zc z S₀ S₁ h_step_27043 h_step_37746 h_step_30203 h_step_30160 h_step_47098 aux_sym_7415
  intro e₀ e A D R o ε Uc aux_sym_5455 he₀ hA hD h_step_36227 hR ho ho' hUc h_step_4520 st
  have hη : 0 < η := aux_sym_7415.fld_2681
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_7415.aux_sym_4140.1
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_11691 : 0 ≤ Real.log S₀ := Real.log_nonneg (le_trans (by norm_num) aux_sym_7415.rat.fld_1307)
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) aux_sym_7415.rat.fld_2679
  have hδr : 0 ≤ h_step_27043 := le_trans (one_div_nonneg.mpr hS₁) aux_sym_7415.rat.fld_1423
  have h_step_13652 : 0 ≤ S₁ ^ 6 * Real.log S₀ := mul_nonneg (pow_nonneg hS₁ 6) h_step_11691
  have h_step_14040 : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg c) h_step_8625
  have hlo := aux_sym_7415.fld_312
  have h_step_39741 : 0 ≤ h_step_30203 := by
    have h0 := aux_sym_5455 0 (Nat.zero_le m)
    have : (0 : ℝ) ≤ e 0 := Nat.cast_nonneg _
    linarith [h0.2]
  have h_step_4012 : 0 ≤ h_step_30203 * Real.log 2 := mul_nonneg h_step_39741 aux_sym_7560.le
  have h_step_28834 : lo + (c + 30) * Real.log sc.T ≤ Uc := by linarith
  have hm : ∀ α : Λ × Fin (m + 1), h_step_37746 ≤ (e α.2 : ℝ) ∧ (e α.2 : ℝ) + 1 ≤ h_step_30203 := fun α =>
    aux_sym_5455 α.2 (Nat.lt_succ_iff.mp α.2.isLt)
  have hu : ∀ α : Λ × Fin (m + 1), h_step_37746 ≤ ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) ∧
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) + 1 ≤ h_step_30203 := by
    intro α
    rw [Function.update_apply]
    split_ifs
    · exact he₀
    · exact hm α
  have hb : ∀ α : Λ × Fin (m + 1), h_step_37746 * Real.log 2 ≤ e α.2 * Real.log 2 ∧
      e α.2 * Real.log 2 + Real.log 2 ≤ h_step_30203 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hm α).1 aux_sym_7560.le, by
      have := mul_le_mul_of_nonneg_right (hm α).2 aux_sym_7560.le
      linarith⟩
  have hb₂ : ∀ α : Λ × Fin (m + 1), h_step_37746 * Real.log 2 ≤ ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ∧
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 + Real.log 2 ≤ h_step_30203 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hu α).1 aux_sym_7560.le, by
      have := mul_le_mul_of_nonneg_right (hu α).2 aux_sym_7560.le
      linarith⟩
  have hlq : ∀ α : Λ × Fin (m + 1), Real.log ((aux_sym_7643 m e α : ℕ) : ℝ) = e α.2 * Real.log 2 := fun α =>
    log_eq_lem_40 _
  have h_step_15093 : ∀ α : Λ × Fin (m + 1), Real.log ((aux_sym_7643 m (Function.update e 0 e₀) α : ℕ) : ℝ) =
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 := fun α => log_eq_lem_40 _
  have hq : auxDef_8175 (nnrealDef_179 A (auxDef_4878 m f)) (aux_sym_7643 m e) (aux_sym_7643 m (Function.update e 0 e₀)) =
      aux_sym_7643 m (Function.update e 0 e₀) := by
    funext α
    unfold auxDef_8175
    split_ifs with hz
    · rfl
    · have h0 : (α.2 : ℕ) ≠ 0 := fun h0 => hz (of_nnreal_lem_345 aux_sym_7415.aux_sym_1246 A α h0)
      simp only [aux_sym_7643, Function.update_of_ne h0]
  haveI : ∀ α, NeZero (auxDef_8175 (nnrealDef_179 A (auxDef_4878 m f)) (aux_sym_7643 m e) (aux_sym_7643 m (Function.update e 0 e₀)) α) :=
    fun α => by
      unfold auxDef_8175
      split_ifs <;> infer_instance
  obtain ⟨s', -, h_step_40959⟩ := hc (k₀ := 0) (k₁ := logDef_54 η) (U := Uc) (S := S₀) (σ := Λ × Fin (m + 1))
    (P := nnrealDef_179 A (auxDef_4878 m f)) (q := aux_sym_7643 m e) (aux_sym_7643 m (Function.update e 0 e₀)) aux_sym_7415.aux_sym_4140 aux_sym_7415.aux_sym_2272
    (AuxNs2680.mono (by linarith) aux_sym_7415.aux_sym_8401) (fun α => of_nnreal_lem_13 hη hA aux_sym_7415.aux_sym_3054 aux_sym_7415.aux_sym_1246 α)
    (fun α => by rw [hlq α]; linarith [(hb α).1, aux_sym_7415.floor])
    (fun α => by rw [hlq α]; linarith [(hb α).2, aux_sym_7415.ceil]) aux_sym_7415.fld_935 aux_sym_7415.aux_sym_7790 aux_sym_7415.rat
    (by linarith [aux_sym_7415.fld_2274]) aux_sym_7415.card_fld_9 (by linarith)
    (fun α => by rw [hlq α]; linarith [(hb α).2]) h_step_28834 aux_sym_7415.aux_sym_4154 (by linarith [aux_sym_7415.aux_sym_2393])
    (fun α => ⟨by rw [h_step_15093 α]; linarith [(hb₂ α).1, aux_sym_7415.floor], by rw [h_step_15093 α]; linarith [(hb₂ α).2, aux_sym_7415.ceil]⟩)
    (fun α => by rw [h_step_15093 α]; linarith [(hb₂ α).2]) Fintype.card_pos st
  obtain ⟨st', hst'⟩ := exists_of_nnreal_lem_2 hq s' (aux_sym_9581 h η (nnrealDef_179 A (auxDef_4878 m f)))
  exact ⟨st', fun δ hδ => hst' _ _ _ (h_step_40959 δ hδ)⟩

end aux_sym_10207.AuxNs5455
