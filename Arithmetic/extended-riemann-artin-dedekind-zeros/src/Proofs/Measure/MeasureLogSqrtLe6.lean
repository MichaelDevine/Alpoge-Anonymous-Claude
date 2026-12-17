module

public import Proofs.Measure.MeasureExpLog5
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.General.LogNnrealDefs4
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureExpLog6
public import Proofs.Measure.MeasureDistLogLe3
public import Proofs.Measure.MeasureExpLog10
public import Proofs.Measure.MeasureExpNnrealLt
public import Proofs.Measure.MeasureExpLogEq4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

section Aux

variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

theorem MeasureLogNs9.aux_le_lem_2456 {e : aux_sym_6449 Pl h_step_43816 σ} {q : σ → ℕ} (hq : ∀ α, ∃ j : ℕ, q α = 2 ^ j) (α : σ)
    (aux_sym_8036 : e.aux_sym_4055 2 q α ≠ 0) :
    (∃ j : ℕ, e.aux_sym_4055 2 q α = 2 ^ j) ∧ e.aux_sym_4055 2 q α ≤ 2 * q α ∧ q α ≤ 2 * e.aux_sym_4055 2 q α := by
  obtain ⟨j, hj⟩ := hq α
  unfold aux_sym_6449.aux_sym_4055 at aux_sym_8036 ⊢
  rcases hs : e.symm α with ⟨π, i⟩ | x
  · simp only [hs] at aux_sym_8036 ⊢
    split_ifs at aux_sym_8036 ⊢ with hi
    · exact ⟨⟨j + 1, by rw [hj, pow_succ, mul_comm]⟩, le_rfl, by omega⟩
    · rcases j with _ | j
      · simp [hj] at aux_sym_8036
      · refine ⟨⟨j, by rw [hj, pow_succ, Nat.mul_div_cancel _ two_pos]⟩, by omega, ?_⟩
        rw [hj, pow_succ, Nat.mul_div_cancel _ two_pos]
        exact le_of_eq (mul_comm _ _)
  · simp only [hs] at aux_sym_8036 ⊢
    exact ⟨⟨j, hj⟩, by omega, by omega⟩

end Aux

def logSqrtNnrealDef_2 (hS : aux_sym_9833.expNnrealDef_4) : Prop :=
  ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : aux_sym_6449 Pl h_step_43816 σ} {f : σ → ℤ → ℕ} {A θ : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (e.aux_sym_4055 2 q α)] {D R o ε S S₁ h_step_27043 : ℝ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : AuxNs327 sc h η m k₀ k₁ e f A q 2 ν Hn J ϖ lam t),
    aux_sym_6649 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → 2 * h / lam ≤ θ → θ ≤ 1 / 8 →
    0 ≤ zc → (∀ α, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) →
    (∀ α, Real.log (e.aux_sym_4055 2 q α) ≤ z) →
    1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    AuxNs207.AuxStruct74 S S₁ h_step_27043 → h_step_27043 ≤ (sc.T)⁻¹ → R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + logSqrtNnrealDef sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, Real.log (q α) + Real.log Hn + 70 * Real.log sc.T ≤ U) → lo + (c + 60) * Real.log sc.T + Real.log Hn ≤ U → zc ≤ lo →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 → Real.log S₁ ≤ Θ →
    1 ≤ Fintype.card σ → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.aux_sym_4055 2 q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    ∀ s : AuxStruct23 w sc h η (auxDef_10359 A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ) (q'' : σ → ℕ) (_ : ∀ α, NeZero (q'' α)), aux_decl_575 2 ν Hn wi ∧
        ∃ s' : AuxStruct23 w sc h η (auxDef_10359 (A - 2 * θ) f) (e.aux_sym_4055 2 q)
            (D + logSqrtNnrealDef sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S)
            (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 100 * h_step_27043 + 30 / t)
            (ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc),
          s'.y = zmod_nnreal_aux_2 (A - 2 * θ) q'' (aux_sym_1960 θ (e.nnrealDef_8 hH.inj wi t R' hH.aux_sym_1605 s.y)) ∧
          ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (auxDef_10359 A f)) s.y lo U δ →
            aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (auxDef_10359 (A - 2 * θ) f)) s'.y lo
              (U - Real.log Hn - 50 * Real.log sc.T) (δ + 100 * o + 5 * o₁ sc + 100 / t + Θ * Real.sqrt η)

theorem aux_lem_33094 (hS : aux_sym_9833.expNnrealDef_4) : logSqrtNnrealDef_2 hS := by
  obtain ⟨cS, hSt⟩ := log_sqrt_le_lem_33 hS
  obtain ⟨aux_sym_6769, h_step_5210⟩ := log_sqrt_le_lem_92
  obtain ⟨aux_sym_3979, h_step_45409⟩ := log_sqrt_le_lem_52
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = cS + aux_sym_6769 + aux_sym_3979 + 30 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_step_43816 _ _ _ _ e f A θ q _ _ D R o ε S S₁ h_step_27043 k ν Hn J ϖ lam t hH
    hE h_step_23726 hSup hθ h_step_17857 aux_sym_1439 hfl hqz h_step_22363 hz h_step_22632 h_step_22233 h_step_51072 h_step_11209 h_step_43533 h_step_10213 hδr h_step_46481 h_step_7117 hD h_step_48966 h_step_6475 ho hε0 aux_sym_3785
    h_step_1994 hlo h_step_15469 hUT hG h_step_32828 hσ h_step_21676 h_step_35865 h_step_44159 h_step_55542 s
  have h_step_13127 : cS ≤ c := by omega
  have hT := hE.aux_sym_4140.1
  have h_step_42554 : (10 : ℝ) ≤ sc.T := (le_self_pow₀ (by norm_num) (by norm_num)).trans hT
  clear hT
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_41466 : (0 : ℝ) < sc.T := by linarith
  have h_step_14704 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have hL2 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have aux_sym_7560 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_35407 : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_step_14704
  have h_step_36657 : 1 ≤ Θ := hz.trans h_step_51072
  have h_step_40651 : (cS : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_13127) h_step_14704
  have h_step_12313 : (1 : ℝ) ≤ Hn := by
    have hk : 0 < k := by have := hH.aux_sym_4204; omega
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, hk⟩
    have h_step_48525 : (1 : ℝ) ≤ (ν ⟨0, hk⟩ : ℝ) := by exact_mod_cast h1
    linarith
  have h_step_167 : 0 ≤ Real.log Hn := Real.log_nonneg h_step_12313
  have hS1 : (1 : ℝ) ≤ S := by linarith [h_step_10213.fld_1307]
  have h_step_28603 : (1 : ℝ) ≤ S₁ := by linarith [h_step_10213.fld_2679]
  have h_step_34078 : 0 ≤ Real.log S := Real.log_nonneg hS1
  have h_step_47383 : 0 ≤ Real.log S₁ := Real.log_nonneg h_step_28603
  have aux_sym_10652 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_step_34078
  have hsq : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ := mul_nonneg (Real.sqrt_nonneg _) h_step_47383
  have aux_sym_6035 : 0 ≤ h_step_27043 := (one_div_pos.mpr (by linarith)).le.trans h_step_10213.fld_1423
  have h_step_35038 : 10 / (t : ℝ) ≤ 30 / t := div_le_div_of_nonneg_right (by norm_num) (NNReal.coe_nonneg t)
  have aux_sym_8602 : 0 ≤ h := le_trans (NNReal.coe_nonneg t) hH.aux_sym_3801
  have h_step_41741 : 0 ≤ lam := by linarith [hH.aux_sym_6560]
  have hlc : logSqrtNnrealDef sc h η m k₀ k₁ e f A 2 k cS Θ lam ε ϖ t ≤ logSqrtNnrealDef sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t :=
    le_of_nnreal_lem_49 h_step_13127 h_step_36657 h_step_41741 hε0 hH.fld_717 aux_sym_8602
  have h_step_41210 : Θ ^ cS ≤ Θ ^ c := pow_le_pow_right₀ h_step_36657 h_step_13127
  have h_step_11680 : (aux_sym_6769 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show aux_sym_6769 ≤ c by omega)) h_step_14704
  have h_step_28880 : (aux_sym_3979 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show aux_sym_3979 ≤ c by omega)) h_step_14704
  have h_step_39412 : Θ ^ cS * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) ≤
      Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
    mul_le_mul_of_nonneg_right h_step_41210
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hH.fld_2681.le _)) (Real.sqrt_nonneg _))
  have hab := aux_le_lem_780 hE.aux_sym_4140 hδr
  have h_step_27044 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_step_39482 : ∀ α, (0 : ℝ) < e.aux_sym_4055 2 q α := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (e.aux_sym_4055 2 q α))
  have hqa : ∀ α, Real.log (e.aux_sym_4055 2 q α) ≤ Real.log (q α) + Real.log 2 ∧
      Real.log (q α) ≤ Real.log (e.aux_sym_4055 2 q α) + Real.log 2 := by
    intro α
    obtain ⟨-, h1, h2⟩ := MeasureLogNs9.aux_le_lem_2456 hH.aux_sym_4335 α (NeZero.ne (e.aux_sym_4055 2 q α))
    have h_step_48525 : ((e.aux_sym_4055 2 q α : ℕ) : ℝ) ≤ 2 * q α := by exact_mod_cast h1
    have h2' : ((q α : ℕ) : ℝ) ≤ 2 * e.aux_sym_4055 2 q α := by exact_mod_cast h2
    have a1 := Real.log_le_log (h_step_39482 α) h_step_48525
    have a2 := Real.log_le_log (h_step_27044 α) h2'
    rw [Real.log_mul (by norm_num) (h_step_27044 α).ne'] at a1
    rw [Real.log_mul (by norm_num) (h_step_39482 α).ne'] at a2
    constructor <;> linarith
  have h_step_26664 : ∀ n : ℕ, n + 20 ≤ c → ∀ α, ∃ d : ℕ, d ∣ e.aux_sym_4055 2 q α ∧ NeZero d ∧
      (d : ℝ) * sc.T ^ n ≤ e.aux_sym_4055 2 q α ∧ (e.aux_sym_4055 2 q α : ℝ) ≤ 2 * sc.T ^ n * d ∧ zc ≤ Real.log d := by
    intro n hn α
    have hnc : ((n : ℝ) + 20) * Real.log sc.T ≤ c * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_step_14704
    have h5 : 0 ≤ ((m : ℝ) + 1) * Real.log 5 := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    have hY : (1 : ℝ) ≤ sc.T ^ n := one_le_pow₀ aux_sym_9572
    have h_step_11863 : sc.T ^ n ≤ (e.aux_sym_4055 2 q α : ℝ) := by
      rw [← Real.log_le_log_iff (pow_pos h_step_41466 n) (h_step_39482 α), Real.log_pow]
      linarith [(h_step_35865 α).2]
    obtain ⟨p2, -, -⟩ := MeasureLogNs9.aux_le_lem_2456 hH.aux_sym_4335 α (NeZero.ne (e.aux_sym_4055 2 q α))
    obtain ⟨d, hd, ⟨i, hi⟩, h1, h2⟩ := aux_le_lem_10684 p2 hY h_step_11863
    have h_step_21006 : (0 : ℝ) < d := by rw [hi]; positivity
    refine ⟨d, hd, ⟨by rw [hi]; positivity⟩, by rw [mul_comm]; exact h1, h2, ?_⟩
    have a := Real.log_le_log (h_step_39482 α) h2
    rw [Real.log_mul (mul_pos two_pos (pow_pos h_step_41466 n)).ne' h_step_21006.ne',
      Real.log_mul two_ne_zero (pow_pos h_step_41466 n).ne', Real.log_pow] at a
    linarith [(hqa α).2, hfl α]
  choose aux_sym_4257 h_step_13762 h_step_13283 h_step_55415 h_step_19611 h_step_23096 using h_step_26664 aux_sym_6769 (by omega)
  choose aux_sym_1492 h_step_54934 h_step_19644 h_step_33094 h_step_55732 h_step_7571 using h_step_26664 4 (by omega)
  have h_step_38125 : aux_sym_6649 cS Θ sc h η (Fintype.card σ) := aux_sym_6649.mono h_step_13127 hE
  have h_step_11771 : sc.T ^ cS ≤ (t : ℝ) := (pow_le_pow_right₀ aux_sym_9572 h_step_13127).trans h_step_23726
  have h_step_39558 : ∀ α, zc + (cS : ℝ) * Real.log sc.T + Real.log 2 ≤ Real.log (q α) := fun α => by
    linarith [hfl α]
  have h_step_51888 : R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 := by linarith
  have h_step_2053 : D + logSqrtNnrealDef sc h η m k₀ k₁ e f A 2 k cS Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤
      S / 10 ^ 10 := by linarith
  have h_step_45422 : lo + 60 * Real.log sc.T + Real.log Hn ≤ U := by linarith
  have h_step_4099 : ∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U := fun α => by linarith [h_step_1994 α]
  have h_step_54437 : R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 := by linarith
  have h_step_28241 : (k : ℝ) * Θ ^ cS * ϖ ≤ 1 := by
    have : (k : ℝ) * Θ ^ cS * ϖ ≤ (k : ℝ) * Θ ^ c * ϖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_41210 (by positivity)) hH.fld_717
    linarith
  have h_step_5370 : ∀ α, ((m : ℝ) + 1) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (e.aux_sym_4055 2 q α) :=
    fun α => ⟨by linarith [(h_step_35865 α).1], by linarith [(h_step_35865 α).2]⟩
  have h_step_44904 : ∀ α, 20 * Θ + cS * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [h_step_55542 α]
  obtain ⟨wi, R', h_step_26073, -, -, s₁, hy1, hA1⟩ := hSt hH h_step_38125 h_step_11771 hSup h_step_39558 h_step_22363 hqz hz h_step_22632 h_step_22233 h_step_51072 h_step_11209
    h_step_43533 h_step_10213 hδr h_step_51888 h_step_7117 hD h_step_2053 h_step_6475 ho hε0 aux_sym_3785 h_step_4099 h_step_45422 hUT h_step_54437 h_step_32828 hσ h_step_28241 h_step_5370 h_step_44159 h_step_44904 s
  have hUle : U - Real.log Hn - 20 * Real.log sc.T + 30 * Real.log sc.T ≤ U + 30 * Real.log sc.T := by
    linarith
  obtain ⟨s₂, hy2, hA2⟩ := h_step_5210 (U := U - Real.log Hn - 20 * Real.log sc.T) (P := nnrealDef_75 e h η lam A f)
    θ aux_sym_4257 hE.aux_sym_4140 (aux_sym_6649.mono (by omega) hE).aux_sym_2272 (AuxNs2680.mono hUle hSup) (of_nnreal_lem_446 hH)
    (fun α => by linarith [(hqa α).2, hfl α]) h_step_22363 hz h_step_22632 h_step_10213 (by linarith) h_step_7117 (by linarith)
    (fun α => by linarith [(hqa α).1, h_step_1994 α]) (by linarith) h_step_15469 (by linarith)
    (by have h_step_21241 : (θ : ℝ) ≤ 1 / 8 := by exact_mod_cast h_step_17857
        exact_mod_cast (show (θ : ℝ) ≤ 1      by linarith))
    (fun α => ⟨h_step_13762 α, h_step_55415 α, h_step_23096 α⟩) hσ aux_sym_1439 s₁
  have h_step_25218 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.aux_sym_10029
  have h_step_14683 : (θ : ℝ) ≤ 1 / 8 := by exact_mod_cast h_step_17857
  have h_step_35167 : 2 * θ ≤ A := by
    have h_step_27763 : ((2 * θ : ℝ≥0) : ℝ) ≤ (A : ℝ) := by push_cast; linarith
    exact_mod_cast h_step_27763
  have h_step_47183 : (sc.T)⁻¹ ≤ 1 / 4 := by
    calc (sc.T)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 1 / 4 := by norm_num
  have h_step_50027 : (sc.T)⁻¹ ≤ ((A - 2 * θ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sub h_step_35167]; push_cast; linarith
  have h_step_49483 : A - 2 * θ ≤ 1 := tsub_le_self.trans hH.aux_sym_4136
  have h_step_47569 : ∀ α, (2 * sc.T ^ 4 * aux_sym_1492 α : ℝ) ≤ 2 * sc.T ^ 10 * aux_sym_1492 α := fun α =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
      (by norm_num)) (Nat.cast_nonneg _)
  obtain ⟨s₃, h_step_40754, aux_sym_5044⟩ := h_step_45409 (U := U - Real.log Hn - 20 * Real.log sc.T - 10 * Real.log sc.T)
    (P := nnrealDef_34 θ (nnrealDef_75 e h η lam A f)) (A - 2 * θ) aux_sym_1492
    hE.aux_sym_4140 (aux_sym_6649.mono (by omega) hE).aux_sym_2272 (AuxNs2680.mono (by linarith) hSup)
    (fun α => of_nnreal_lem_263 θ (of_nnreal_lem_446 hH) α)
    (fun α => by linarith [(hqa α).2, hfl α]) h_step_22363 hz h_step_22632 h_step_10213 (by linarith) h_step_7117 (by linarith)
    (fun α => by linarith [(hqa α).1, h_step_1994 α]) (by linarith) h_step_15469 (by linarith)
    h_step_50027 h_step_49483 h_step_54934 (fun α => ⟨h_step_33094 α, (h_step_55732 α).trans (h_step_47569 α)⟩) h_step_7571 hσ (by linarith) s₂
  have h_step_21175 := eq_of_nnreal_lem_355 hH hθ h_step_35167
  obtain ⟨s₄, h_step_8918⟩ := AuxStruct23.aux_eq_lem_14791 h_step_21175 s₃
  obtain ⟨s₅, h_step_12382⟩ := AuxStruct23.mono
    (D' := D + logSqrtNnrealDef sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S)
    (R' := R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o' := o + 100 * h_step_27043 + 30 / t)
    (ε' := ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc)
    (by linarith) (by linarith) (by linarith) (by linarith) s₄
  refine ⟨wi, R', aux_sym_1492, h_step_19644, h_step_26073, s₅, ?_, ?_⟩
  · rw [h_step_12382, h_step_8918, h_step_40754, hy2, hy1]
  · intro δ hδ
    have a3 := aux_sym_5044 _ (hA2 _ (hA1 δ hδ))
    rw [h_step_12382, h_step_8918]
    generalize s₃.y = Y at a3 ⊢
    rw [h_step_21175] at a3
    exact of_nnreal_lem_6 (by linarith) (by linarith) a3

end aux_sym_10207.aux_sym_5838
