module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodDist35

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

theorem aux_sym_4207 (sc : AuxStruct286) (k : ℕ) : 0 ≤ aux_sym_7357.aux_decl_302 sc k := by
  unfold aux_sym_7357.aux_decl_302
  exact Real.rpow_nonneg (by linarith [sc.aux_sym_5686]) _

theorem aux_le_lem_10249 (sc : AuxStruct286) : aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 5 := by
  unfold aux_sym_7357.aux_decl_302
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.aux_sym_5686]) (by norm_num)

theorem aux_le_lem_8989 (sc : AuxStruct286) : sc.T ^ (1 / 2000 : ℝ) * aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  unfold aux_sym_7357.aux_decl_302
  rw [← Real.rpow_add aux_sym_4786, ← Real.rpow_mul_natCast aux_sym_4786.le]
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem aux_le_lem_4476 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) {τ hh : ℝ} (h_step_31128 : 0 ≤ τ) (hτ : τ ≤ sc.T ^ (-2 : ℝ))
    (aux_sym_8602 : 0 ≤ hh) (h_step_36435 : hh ≤ sc.T) : aux_sym_406 τ hh ≤ aux_sym_7357.aux_decl_302 sc 5 := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := aux_sym_9897.1
  have h_step_19816 : (16 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  clear hT
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-(3 : ℝ) / 2) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-2 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_step_31128 hτ (by norm_num)
      _ = sc.T ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_mul aux_sym_4786.le]; norm_num
  have h2 : τ * hh ≤ sc.T ^ (-2 : ℝ) * sc.T := mul_le_mul hτ h_step_36435 aux_sym_8602 (by positivity)
  have h3 : sc.T ^ (-2 : ℝ) * sc.T = sc.T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add_one aux_sym_4786.ne']; norm_num
  have h4 : sc.T ^ (-(3 : ℝ) / 2) ≤ sc.T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h_step_17156 : (4 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : (16 : ℝ) ^ (1 / 2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h_step_19816 (by norm_num)
    have e : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have h5 : 4 * sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-(1 : ℝ) / 2) := by
    have e : sc.T ^ (-(1 : ℝ) / 2) = sc.T ^ (1 / 2 : ℝ) * sc.T ^ (-1 : ℝ) := by
      rw [← Real.rpow_add aux_sym_4786]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h_step_17156 (by positivity)
  have aux_sym_10106 : sc.T ^ (-(1 : ℝ) / 2) ≤ aux_sym_7357.aux_decl_302 sc 5 ^ 2 := by
    unfold aux_sym_7357.aux_decl_302
    rw [← Real.rpow_mul_natCast aux_sym_4786.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h7 : 3 * τ ^ ((3 : ℝ) / 4) + τ * hh ≤ aux_sym_7357.aux_decl_302 sc 5 ^ 2 := by linarith
  unfold aux_sym_406
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * hh) ≤ Real.sqrt (aux_sym_7357.aux_decl_302 sc 5 ^ 2) := Real.sqrt_le_sqrt h7
    _ = aux_sym_7357.aux_decl_302 sc 5 := Real.sqrt_sq (aux_sym_4207 sc 5)

theorem aux_le_lem_5287 {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 2000 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 2000 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have h2 : Θ ^ (2000 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have h_step_23845 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (2000 : ℕ)) ^ (1 / 2000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_23845]; norm_num
      _ ≤ T ^ (1 / 2000 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)

theorem aux_le_lem_4449 {c : ℕ} (hc : 2000 ≤ c) {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ} (hN : aux_sym_25 h η β r k₀)
    (hR : AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0) :
    (aux_sym_3513 β r : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.aux_sym_4140.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one aux_sym_9572
  have hr : (2 * r : ℝ) ≤ aux_sym_637 β r := by
    have hβ := hN.fld_2271
    have hβ' := hN.fld_1526
    have h_step_14821 : 60 * (r : ℝ) / β ≤ aux_sym_637 β r := Nat.le_ceil _
    have : 2 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ hβ]; have : (0 : ℝ) ≤ r := Nat.cast_nonneg _; nlinarith
    linarith
  have hρ : (aux_sym_3513 β r : ℝ) = aux_sym_637 β r + 2 * r := by unfold aux_sym_3513; push_cast; ring
  have hΘ : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := aux_le_lem_5287 aux_sym_9572 hc hR.env.fld_1300
  have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have : ((10 : ℝ) ^ 5000) ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have e : ((10 : ℝ) ^ 5000) ^ (1 / 2000 : ℝ) = (10 : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h_step_42554 : (2 : ℝ) ≤ (10 : ℝ) ^ (5 / 2 : ℝ) :=
      le_trans (by norm_num) (Real.self_le_rpow_of_one_le (by norm_num) (by norm_num))
    linarith
  clear hT
  have e : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add aux_sym_4786]; norm_num
  have h_step_4301 := hR.fld_2346
  have aux_sym_9449 : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
  rw [hρ, e]
  nlinarith

theorem aux_le_lem_10585 {x aux_sym_5273 T M : ℝ} (hx : 0 ≤ x) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (h : x ^ 2 ≤ aux_sym_5273 * T ^ (1 / 1000 : ℝ) * M) :
    x ≤ Real.sqrt |aux_sym_5273| * T ^ (1 / 2000 : ℝ) * Real.sqrt M := by
  have e : Real.sqrt (T ^ (1 / 1000 : ℝ)) = T ^ (1 / 2000 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT]; norm_num
  have h' : x ^ 2 ≤ |aux_sym_5273| * T ^ (1 / 1000 : ℝ) * M :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hM)
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (|aux_sym_5273| * T ^ (1 / 1000 : ℝ) * M) := Real.sqrt_le_sqrt h'
    _ = Real.sqrt |aux_sym_5273| * T ^ (1 / 2000 : ℝ) * Real.sqrt M := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (abs_nonneg _), e]

theorem aux_le_lem_8524 {A P S h_step_52082 δ ε t aux_sym_6595 aux_sym_8197 M aux_sym_5273 aux_sym_2308 aux_sym_2962 : ℝ}
    (hcone : A ^ 2 - A * δ - P * ε ≤ h_step_52082) (hS : S ^ 2 ≤ A ^ 2 + aux_sym_2962 * aux_sym_8197 ^ 2 * M)
    (h_step_37854 : 0 ≤ A) (hA : A ≤ Real.sqrt |aux_sym_5273| * t * Real.sqrt M) (hP0 : 0 ≤ P)
    (hP : P ≤ 3 * (Real.sqrt |aux_sym_5273| * t * Real.sqrt M)) (aux_sym_6035 : 0 ≤ δ) (hδ : δ ≤ 2 * aux_sym_6595 * Real.sqrt M + 12 * aux_sym_6595)
    (hε0 : 0 ≤ ε) (hε : ε ≤ |aux_sym_2308| * aux_sym_6595 * Real.sqrt M) (aux_sym_9449 : 0 ≤ t) (h_step_18935 : 0 ≤ aux_sym_6595) (hte : t * aux_sym_6595 ≤ aux_sym_8197 ^ 2)
    (aux_sym_7333 : 0 ≤ M) (hMs : Real.sqrt M ≤ M) :
    S ^ 2 - (|aux_sym_2962| + 14 * Real.sqrt |aux_sym_5273| + 3 * Real.sqrt |aux_sym_5273| * |aux_sym_2308|) * aux_sym_8197 ^ 2 * M ≤ h_step_52082 := by
  set q := Real.sqrt |aux_sym_5273| with hq
  set m := Real.sqrt M with hm
  have aux_sym_2439 : 0 ≤ q := Real.sqrt_nonneg _
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hmm : m * m = M := Real.mul_self_sqrt aux_sym_7333
  have h_step_32836 : A * δ ≤ 14 * q * aux_sym_8197 ^ 2 * M := by
    have s1 : A * δ ≤ (q * t * m) * (2 * aux_sym_6595 * m + 12 * aux_sym_6595) :=
      mul_le_mul hA hδ aux_sym_6035 (by positivity)
    have s2 : (q * t * m) * (2 * aux_sym_6595 * m + 12 * aux_sym_6595) = q * (t * aux_sym_6595) * (2 * (m * m) + 12 * m) := by ring
    have aux_sym_7098 : 2 * (m * m) + 12 * m ≤ 14 * M := by rw [hmm]; linarith
    have aux_sym_9858 : q * (t * aux_sym_6595) * (2 * (m * m) + 12 * m) ≤ q * (t * aux_sym_6595) * (14 * M) :=
      mul_le_mul_of_nonneg_left aux_sym_7098 (by positivity)
    have aux_sym_4813 : q * (t * aux_sym_6595) * (14 * M) ≤ q * aux_sym_8197 ^ 2 * (14 * M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hte aux_sym_2439) (by positivity)
    nlinarith
  have hPε : P * ε ≤ 3 * q * |aux_sym_2308| * aux_sym_8197 ^ 2 * M := by
    have s1 : P * ε ≤ (3 * (q * t * m)) * (|aux_sym_2308| * aux_sym_6595 * m) := mul_le_mul hP hε hε0 (by positivity)
    have s2 : (3 * (q * t * m)) * (|aux_sym_2308| * aux_sym_6595 * m) = 3 * q * |aux_sym_2308| * (t * aux_sym_6595) * (m * m) := by ring
    have aux_sym_7098 : 3 * q * |aux_sym_2308| * (t * aux_sym_6595) * (m * m) ≤ 3 * q * |aux_sym_2308| * aux_sym_8197 ^ 2 * (m * m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hte (by positivity)) (by positivity)
    rw [hmm] at s2 aux_sym_7098
    linarith
  have h_step_12645 : aux_sym_2962 * aux_sym_8197 ^ 2 * M ≤ |aux_sym_2962| * aux_sym_8197 ^ 2 * M := by
    have : 0 ≤ aux_sym_8197 ^ 2 * M := by positivity
    nlinarith [le_abs_self aux_sym_2962]
  nlinarith

end aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682
