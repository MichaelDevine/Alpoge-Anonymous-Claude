module

public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureExpLog20

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureExpNs4

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

def logDef_78 : Prop :=
  ∀ C' : ℝ, ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {q₁ aux_sym_4692 q₂ : ℕ} [NeZero q₁] [NeZero aux_sym_4692] [NeZero q₂],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * aux_sym_4692 ≤ q₁ → (q₂ : ℝ) * sc.T ^ 10 ≤ aux_sym_4692 → zc ≤ Real.log q₁ →
    zc ≤ Real.log q₂ → Real.log q₁ ≤ z →
    ∃ Q₂ Q aux_sym_3342 : ℕ, 0 < Q₂ ∧ 0 < Q ∧ 0 < aux_sym_3342 ∧
      4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342 ∧ h * sc.T ^ 2 * Q₂ ≤ Q ∧ sc.T ^ C' * aux_sym_4692 ≤ Q ∧
      10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q ∧ 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ ∧
      h_step_38513 ≤ Real.log aux_sym_3342 ∧ Real.log aux_sym_3342 + Real.log h + 40 * Real.log sc.T ≤ US ∧ Real.log aux_sym_3342 ≤ US ∧
      2 * Real.log aux_sym_3342 ≤ sc.T ^ (1 / 1000 : ℝ) ∧ zc ≤ Real.log aux_sym_4692 ∧ h_step_38513 ≤ Real.log Q ∧ zc ≤ Real.log Q₂ ∧
      h_step_38513 ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ US ∧ (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ ∧
      ∀ [NeZero aux_sym_3342], Nonempty (∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η))

private theorem exp_le_of_log_lem_5 {T Θ : ℝ} (hT : 1 ≤ T) (h_step_8625 : Real.log T ≤ Θ) (k : ℕ) :
    T ^ k ≤ Real.exp (k * Θ) := by
  rw [← Real.exp_log (by linarith : (0 : ℝ) < T), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h_step_8625 k.cast_nonneg)

private theorem exp_log_le_lem_71 {x : ℝ} (hx : 0 ≤ x) :
    0 < ⌈Real.exp x⌉₊ ∧ Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) ∧ (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) ∧
      x ≤ Real.log ⌈Real.exp x⌉₊ ∧ Real.log ⌈Real.exp x⌉₊ ≤ x + 1 := by
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hlo : Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) := Nat.le_ceil _
  have hhi : (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) := by
    have h := Nat.ceil_lt_add_one (Real.exp_pos x).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_add]
    nlinarith
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := lt_of_lt_of_le (Real.exp_pos x) hlo
  refine ⟨by exact_mod_cast hpos, hlo, hhi, ?_, ?_⟩
  · exact (Real.le_log_iff_exp_le hpos).mpr hlo
  · exact (Real.log_le_iff_le_exp hpos).mpr hhi

private theorem le_of_exp_log_lem_3 {T u Θ h τ Y Q : ℝ} {n : ℕ} (hT : 1 ≤ T) (h_step_8625 : Real.log T ≤ Θ)
    (hY : Y ^ n ≤ Real.exp Θ) (hh : 0 < h) (h_step_45416 : h ≤ Real.exp u) (hτ : h⁻¹ ≤ τ) (hu : 100 ≤ u)
    (h_step_32386 : 100 * Θ ≤ u) (hQ : Real.exp (3 * u) ≤ Q) : 10 * Y ^ n * T ^ 2 ≤ τ * Q := by
  have h_step_14704 : 0 ≤ Real.log T := Real.log_nonneg hT
  have h_step_23845 : 0 ≤ Θ := le_trans h_step_14704 h_step_8625
  have hT' := exp_le_of_log_lem_5 hT h_step_8625 2
  have h_step_42554 : (10 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (10 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hA : 10 * Y ^ n * T ^ 2 ≤ Real.exp (2 * u) := by
    calc 10 * Y ^ n * T ^ 2 ≤ 10 * Real.exp Θ * T ^ 2 := by gcongr
      _ ≤ Real.exp 3 * Real.exp Θ * Real.exp ((2 : ℕ) * Θ) := by gcongr
      _ = Real.exp (3 + Θ + (2 : ℕ) * Θ) := by simp only [Real.exp_add]
      _ ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have hinv : Real.exp (-u) ≤ h⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hh h_step_45416
  have h_step_17208 : 0 ≤ Q := le_trans (Real.exp_pos _).le hQ
  calc 10 * Y ^ n * T ^ 2 ≤ Real.exp (2 * u) := hA
    _ = Real.exp (-u) * Real.exp (3 * u) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ h⁻¹ * Q := by gcongr
    _ ≤ τ * Q := mul_le_mul_of_nonneg_right hτ h_step_17208

private theorem exp_le_lem_284 (k : ℕ) : (4 : ℝ) ^ k ≤ Real.exp (2 * k) := by
  have h1 := Real.add_one_le_exp (1 : ℝ)
  have e2 : (4 : ℝ) ≤ Real.exp 2 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul (by linarith) (by linarith) (by norm_num) (Real.exp_pos 1).le
  calc (4 : ℝ) ^ k ≤ Real.exp 2 ^ k := pow_le_pow_left₀ (by norm_num) e2 k
    _ = Real.exp (2 * k) := by rw [← Real.exp_nat_mul, mul_comm]

private theorem exp_le_of_log_lem_12 {T u Θ Q : ℝ} {r' : ℕ} (hT : 1 ≤ T) (h_step_8625 : Real.log T ≤ Θ) (hu : 100 ≤ u)
    (h_step_32386 : 100 * Θ ≤ u) (hr' : (r' : ℝ) ≤ Θ) (h_step_17208 : 0 ≤ Q) (hQ : Q ≤ Real.exp (6 * u + 1)) :
    (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * Q ≤ Real.exp (8 * u) := by
  have h4 := exp_le_lem_284 r'
  have hr1 : (r' : ℝ) + 1 ≤ Real.exp r' := by linarith [Real.add_one_le_exp (r' : ℝ)]
  have hT' := exp_le_of_log_lem_5 hT h_step_8625 10
  calc (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * Q
      ≤ Real.exp (2 * r') * Real.exp r' * Real.exp ((10 : ℕ) * Θ) * Real.exp (6 * u + 1) := by
        gcongr
    _ = Real.exp (2 * r' + r' + (10 : ℕ) * Θ + (6 * u + 1)) := by simp only [Real.exp_add]
    _ ≤ Real.exp (8 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)

private theorem exp_le_of_log_lem_11 {T u Θ h Q : ℝ} (hT : 1 ≤ T) (h_step_8625 : Real.log T ≤ Θ) (hu : 100 ≤ u)
    (h_step_32386 : 100 * Θ ≤ u) (h_step_45416 : h ≤ Real.exp u) (h_step_17208 : 0 ≤ Q) (hQ : Q ≤ Real.exp (3 * u + 1)) :
    h * T ^ 2 * Q ≤ Real.exp (6 * u) := by
  have hT' := exp_le_of_log_lem_5 hT h_step_8625 2
  calc h * T ^ 2 * Q ≤ Real.exp u * Real.exp ((2 : ℕ) * Θ) * Real.exp (3 * u + 1) := by gcongr
    _ = Real.exp (u + (2 : ℕ) * Θ + (3 * u + 1)) := by simp only [Real.exp_add]
    _ ≤ Real.exp (6 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)

set_option maxHeartbeats 800000 in
private theorem log_le_lem_60 {T u Θ h τ Y z U US h_step_38513 zc C' : ℝ} {n r' q₁ aux_sym_4692 q₂ : ℕ}
    (hT : 1 ≤ T) (hu : 100 ≤ u) (h_step_32386 : 100 * Θ ≤ u) (h_step_8625 : Real.log T ≤ Θ) (hr' : (r' : ℝ) ≤ Θ)
    (hz : z ≤ Θ) (h_step_23366 : h_step_38513 ≤ u) (h_step_32202 : Real.log h ≤ u) (hh : 0 < h) (hτ : h⁻¹ ≤ τ)
    (hY : Y ^ n ≤ Real.exp Θ) (hC : C' * Real.log T ≤ u) (hU : z + 20 * Real.log T + u ^ 2 ≤ U)
    (hUS : U + 30 * Real.log T ≤ US) (h_step_14865 : u ^ 4 = T ^ (1 / 1000 : ℝ)) (hq₁ : 1 ≤ q₁)
    (h_step_22870 : (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * aux_sym_4692 ≤ q₁) (h_step_45263 : (q₂ : ℝ) * T ^ 10 ≤ aux_sym_4692)
    (h_step_43736 : zc ≤ Real.log q₂) (hq₂ : 1 ≤ q₂) (h_step_43306 : Real.log q₁ ≤ z) :
    ∃ Q₂ Q aux_sym_3342 : ℕ, 0 < Q₂ ∧ 0 < Q ∧ 0 < aux_sym_3342 ∧
      4 ^ r' * (r' + 1) * T ^ 10 * Q ≤ aux_sym_3342 ∧ h * T ^ 2 * Q₂ ≤ Q ∧ T ^ C' * aux_sym_4692 ≤ Q ∧
      10 * Y ^ n * T ^ 2 ≤ τ * Q ∧ 10 * Y ^ n * T ^ 2 ≤ τ * Q₂ ∧
      h_step_38513 ≤ Real.log aux_sym_3342 ∧ Real.log aux_sym_3342 + Real.log h + 40 * Real.log T ≤ US ∧ Real.log aux_sym_3342 ≤ US ∧
      2 * Real.log aux_sym_3342 ≤ T ^ (1 / 1000 : ℝ) ∧ zc ≤ Real.log aux_sym_4692 ∧ h_step_38513 ≤ Real.log Q ∧ zc ≤ Real.log Q₂ ∧
      h_step_38513 ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ US ∧ (q₂ : ℝ) * T ^ 10 ≤ Q₂ := by
  have h_step_14704 : 0 ≤ Real.log T := Real.log_nonneg hT
  have h_step_26166 : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  have h_step_18726 : 0 ≤ z := le_trans (Real.log_nonneg h_step_26166) h_step_43306
  have h_step_23845 : 0 ≤ Θ := le_trans h_step_18726 hz
  have h_step_53901 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ hT
  have h_step_31270 : (1 : ℝ) ≤ (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ r' := one_le_pow₀ (by norm_num)
    have hr1 : (1 : ℝ) ≤ r' + 1 := by linarith [(r'.cast_nonneg : (0 : ℝ) ≤ r')]
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have h_step_29981 : (0 : ℝ) ≤ aux_sym_4692 := Nat.cast_nonneg _
  have h_step_43226 : (aux_sym_4692 : ℝ) ≤ q₁ := le_trans (le_mul_of_one_le_left h_step_29981 h_step_31270) h_step_22870
  have h_step_53922 : (q₁ : ℝ) ≤ Real.exp z := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < q₁)]; exact Real.exp_le_exp.mpr h_step_43306
  have h_step_3165 : (1 : ℝ) ≤ q₂ := by exact_mod_cast hq₂
  have h_step_26721 : (q₂ : ℝ) ≤ aux_sym_4692 := le_trans (le_mul_of_one_le_right (by linarith) h_step_53901) h_step_45263
  have he : ∀ a b : ℝ, a ≤ b → Real.exp a ≤ Real.exp b := fun a b h => Real.exp_le_exp.mpr h
  have h_step_45416 : h ≤ Real.exp u := by rw [← Real.exp_log hh]; exact he _ _ h_step_32202
  obtain ⟨h_step_11263, h_step_50756, h_step_52998, h_step_15234, h_step_46765⟩ := exp_log_le_lem_71 (x := 3 * u) (by linarith)
  obtain ⟨h_step_17208, h_step_18382, h_step_6071, h_step_6961, h_step_31920⟩ := exp_log_le_lem_71 (x := 6 * u) (by linarith)
  obtain ⟨h_step_37854, h_step_4378, h_step_4148, h_step_4218, h_step_21734⟩ := exp_log_le_lem_71 (x := 8 * u) (by linarith)
  have hu2 : 10 * u ≤ u ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u) (by linarith : (0 : ℝ) ≤ u - 10)]
  have h_step_44109 : u ^ 2 ≤ US := by linarith
  refine ⟨⌈Real.exp (3 * u)⌉₊, ⌈Real.exp (6 * u)⌉₊, ⌈Real.exp (8 * u)⌉₊, h_step_11263, h_step_17208, h_step_37854, ?_, ?_, ?_, ?_, ?_,
    by linarith, ?_, by linarith, ?_, ?_, by linarith, ?_, by linarith, by linarith, ?_⟩
  · exact le_trans (exp_le_of_log_lem_12 hT h_step_8625 hu h_step_32386 hr' (Nat.cast_nonneg _) h_step_6071) h_step_4378
  · exact le_trans (exp_le_of_log_lem_11 hT h_step_8625 hu h_step_32386 h_step_45416 (Nat.cast_nonneg _) h_step_52998) h_step_18382
  · have h_step_45494 : T ^ C' ≤ Real.exp u := by
      rw [Real.rpow_def_of_pos (by linarith)]
      exact he _ _ (by linarith [mul_comm (Real.log T) C'])
    calc T ^ C' * (aux_sym_4692 : ℝ) ≤ Real.exp u * Real.exp z := by
          gcongr
          exact le_trans h_step_43226 h_step_53922
      _ = Real.exp (u + z) := by rw [Real.exp_add]
      _ ≤ Real.exp (6 * u) := he _ _ (by linarith)
      _ ≤ _ := h_step_18382
  · have h_step_11471 : Real.exp (3 * u) ≤ (⌈Real.exp (6 * u)⌉₊ : ℝ) := le_trans (he _ _ (by linarith)) h_step_18382
    exact le_of_exp_log_lem_3 hT h_step_8625 hY hh h_step_45416 hτ hu h_step_32386 h_step_11471
  · exact le_of_exp_log_lem_3 hT h_step_8625 hY hh h_step_45416 hτ hu h_step_32386 h_step_50756
  · linarith
  · have h_step_52528 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hu3 : 20 * u ≤ u ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u) (by linarith : (0 : ℝ) ≤ u - 20)]
    rw [← h_step_14865]
    linarith
  · exact le_trans h_step_43736 (Real.log_le_log (by linarith) h_step_26721)
  · have hl : Real.log q₂ ≤ z :=
      le_trans (Real.log_le_log (by linarith) (le_trans h_step_26721 h_step_43226)) h_step_43306
    linarith
  · calc (q₂ : ℝ) * T ^ 10 ≤ aux_sym_4692 := h_step_45263
      _ ≤ Real.exp z := le_trans h_step_43226 h_step_53922
      _ ≤ Real.exp (3 * u) := he _ _ (by linarith)
      _ ≤ _ := h_step_50756

theorem aux_lem_27711 : logDef_78 := by
  intro C'
  refine ⟨max 16000 ⌈C'⌉₊, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc q₁ aux_sym_4692 q₂ _ _ _ hN hR h_step_22870 h_step_45263 h_step_44040 h_step_43736 h_step_43306
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_8625 : Real.log sc.T ≤ Θ := hR.env.aux_sym_10458
  have h_step_11013 : (100 : ℝ) ≤ Real.log sc.T := by
    have h1 : Real.log ((10 : ℝ) ^ 5000) ≤ Real.log sc.T :=
      Real.log_le_log (by positivity) hR.env.aux_sym_4140.1
    have h2 : Real.log ((10 : ℝ) ^ 5000) = 5000 * Real.log 10 := by
      rw [Real.log_pow]; norm_num
    have h3 : (1 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have h_step_16016 : (100 : ℝ) ≤ Θ := le_trans h_step_11013 h_step_8625
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  set u : ℝ := sc.T ^ (1 / 4000 : ℝ) with h_step_24134
  have h_step_26633 : Θ ^ 4 ≤ u := by
    have hc : 16000 ≤ max 16000 ⌈C'⌉₊ := le_max_left _ _
    have h2 : Θ ^ (16000 : ℕ) ≤ sc.T :=
      le_trans (pow_le_pow_right₀ (by linarith) hc) hR.env.fld_1300
    have h3 : (Θ ^ (16000 : ℕ)) ^ (1 / 4000 : ℝ) = Θ ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_23845]; norm_num
    calc Θ ^ 4 = (Θ ^ (16000 : ℕ)) ^ (1 / 4000 : ℝ) := h3.symm
      _ ≤ u := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have h_step_8675 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_54183 : 100 * Θ ≤ Θ ^ 2 := by nlinarith [mul_nonneg h_step_23845 (sub_nonneg.mpr h_step_16016)]
  have h_step_47965 : (100 : ℝ) ≤ u := by nlinarith
  have hu2 : u ^ 2 = sc.T ^ (1 / 2000 : ℝ) := by
    rw [h_step_24134, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have h_step_14865 : u ^ 4 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_step_24134, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have hh : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hR.env.aux_sym_10381
  have aux_sym_8602 : (0 : ℝ) < h := by linarith
  have hC : C' * Real.log sc.T ≤ u := by
    have h_step_43568 : C' ≤ ((max 16000 ⌈C'⌉₊ : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil C') (by exact_mod_cast le_max_right _ _)
    have aux_sym_5417 : ((max 16000 ⌈C'⌉₊ : ℕ) : ℝ) * Real.log sc.T ≤ Real.log h := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hR.env.aux_sym_10381
    have h_step_14704 : 0 ≤ Real.log sc.T := by linarith
    nlinarith [hR.aux_sym_1510]
  have hY : sc.Y ^ sc.n ≤ Real.exp Θ := by
    rcases eq_or_ne sc.Y 0 with h0 | h0
    · rw [h0, zero_pow (by have := sc.aux_sym_1418; omega)]; exact (Real.exp_pos _).le
    · calc sc.Y ^ sc.n ≤ |sc.Y| ^ sc.n := by rw [← abs_pow]; exact le_abs_self _
        _ = Real.exp (sc.n * Real.log sc.Y) := by
          rw [Real.exp_nat_mul, ← Real.log_abs, Real.exp_log (abs_pos.mpr h0)]
        _ ≤ Real.exp Θ := Real.exp_le_exp.mpr hR.env.log_fld_55
  have hU : z + 20 * Real.log sc.T + u ^ 2 ≤ U := by rw [hu2]; exact hR.aux_sym_9825
  have h_step_23366 : h_step_38513 ≤ u := le_trans hR.fld_2373 (by linarith)
  obtain ⟨Q₂, Q, aux_sym_3342, hQ₂, hQ, h_step_31429, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554, h_step_11541, h12, h13, h_step_24143, h_step_8262⟩ :=
    log_le_lem_60 (Y := sc.Y) (n := sc.n) (τ := sc.τ) (C' := C') aux_sym_9572 (by linarith) (by nlinarith) h_step_8625 hR.fld_2346 hR.aux_sym_7790 h_step_23366
      (le_trans hR.aux_sym_1510 (by rw [h_step_24134])) aux_sym_8602 hR.env.fld_2017 hY hC hU hR.log_fld_14 h_step_14865
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)) h_step_22870 h_step_45263 h_step_43736 (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₂)) h_step_43306
  refine ⟨Q₂, Q, aux_sym_3342, hQ₂, hQ, h_step_31429, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554, h_step_11541, h12, h13, h_step_24143, h_step_8262, ?_⟩
  intro _
  exact ⟨fun x => Classical.choice ((hR.aux_sym_8401 (auxDef_11121 (β := β) h η k₀ x)
    (aux_lem_5028 hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 aux_sym_3342 aux_sym_10106 h_step_21241)⟩

end aux_sym_10207.AuxNs200.MeasureExpNs4
