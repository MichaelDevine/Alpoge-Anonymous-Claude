module
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Finset.ExpLogNnrealLe7

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs2130

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.Filter

open Classical

private theorem aux_lem_32969 {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hg : expDef_21 η m g) (a : σ₀) :
    (aux_sym_2427.aux_decl_583 (g a)).AuxNs149 m 0 (logDef_54 η) := by
  refine ⟨fun k i j hij => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · simp only [aux_sym_2427.aux_decl_583]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [aux_sym_2427.aux_decl_583]
    split_ifs <;> simp
  · have h1 : ¬ j < g a k := not_lt.2 (le_trans (hg.1 a k) hj)
    simp [aux_sym_2427.aux_decl_583, h1]
  · have hj : j < g a k := by
      by_contra h1
      exact aux_sym_8036 (by simp [aux_sym_2427.aux_decl_583, h1])
    obtain ⟨h_step_36794, h_step_39396⟩ := hg.2 a k (by omega)
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have hneg : (k : ℝ) * η < 0 := by nlinarith
      have := Real.exp_lt_exp.2 hneg
      rw [Real.exp_zero] at this
      linarith
    · have hle : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        exact h_step_39396
      have hlt : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      have hk : (k : ℝ) < Real.log 1.8 / η := by
        rw [lt_div_iff₀ hη]
        nlinarith
      exact Int.lt_ceil.2 hk

theorem log_card_le_lem_117 (hH : expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) (U : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → expDef_21 η m g → Real.log q ≤ Θ → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → aux_sym_7357.auxDef_12108 sc →
    ∀ Q₀ : ℕ, (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ →
      Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T →
    ∃ (Q₁ : ℕ) (_ : NeZero Q₁), (q : ℝ) * sc.T ^ 10 ≤ Q₁ ∧ (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ ∧
      3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ ∧ Real.log Q₁ ≤ U ∧
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (∀ a : σ₀, w.AuxNs3805 sc Q₁ ((aux_sym_2427.aux_decl_583 (g a)).aux_sym_3831 h η)) := by
  obtain ⟨h_step_15061, hce⟩ := aux_sym_6797.ExpLogNs2.log_le_lem_740 hH
  refine ⟨h_step_15061, fun ce h_step_9678 => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hce ce h_step_9678
  refine ⟨4, fun C hC => ⟨max c₁ 2000, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' U h_step_55044 h_step_49494 hr1 hrm hmn h_step_29959 hq hq' aux_sym_8118 aux_sym_3777 h_step_50137 Q₀ h_step_38679 h_step_36937 h_step_54957
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have aux_sym_514 : 2000 ≤ c := le_trans (le_max_right _ _) hc
  have h_step_14001 : (2000 : ℝ) ≤ c := by exact_mod_cast aux_sym_514
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_41466 : 0 < sc.T := by linarith
  have aux_sym_9303 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le h_step_41466]
    have := Real.exp_one_lt_d9
    linarith [sc.aux_sym_5686]
  have h_step_23650 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) h_step_55044.fld_2143
  have h_step_17128 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have h_step_40752 : 1 ≤ sc.Y := by
    have aux_sym_8036 : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have h1 := sc.ω.aux_sym_7409
      rw [hS, Finset.sum_empty] at h1
      norm_num at h1
    obtain ⟨P, hP⟩ := aux_sym_8036
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
    have h_step_43370 := (sc.aux_sym_7862 P hP).2
    have : ((P : ℕ) : ℝ) ≤ sc.Y := h_step_43370
    linarith
  have h_step_39069 : (1 : ℝ) ≤ q' :=
    le_trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_step_40752) (one_le_pow₀ h_step_17128)) hq'
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have h_step_35480 : (1 : ℝ) ≤ Q₀ := le_trans (one_le_mul_of_one_le_of_one_le h_step_39069 h_step_53901) h_step_38679
  have h_step_20239 : (0 : ℝ) < Q₀ := by linarith
  have h_step_52877 : 10 * Real.log sc.T ≤ Real.log Q₀ := by
    have h1 := Real.log_le_log (by positivity) h_step_38679
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have h2 := Real.log_nonneg h_step_39069
    push_cast at h1
    linarith
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast h_step_49494.fld_2754
  have h_step_9951 : 4 * (sc.n : ℝ) ≤ C * sc.n := mul_le_mul_of_nonneg_right hC aux_sym_1930
  have aux_sym_10160 : 2000 * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right h_step_14001 (by linarith)
  have h_step_47652 : 2005 * Real.log sc.T ≤ U := by linarith
  have hΘ : Θ ≤ U / 10 := by
    have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith [h_step_49494.ge]
    have aux_sym_9449 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    have htT : (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le]
      norm_num
    have aux_sym_5406 : (Θ ^ 2) ^ (1000 : ℕ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) := by
      rw [htT, ← pow_mul]
      exact le_trans (pow_le_pow_right₀ h_step_36657 aux_sym_514) h_step_49494.pow_le
    have hsq : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := le_of_pow_le_pow_left₀ (by norm_num) aux_sym_9449 aux_sym_5406
    have h_step_40367 : 100 * Θ ≤ Θ ^ 2 := by nlinarith [h_step_49494.ge]
    linarith
  have aux_sym_2568 : (1 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])) h_step_53901
  have h_step_53993 : (Q₀ : ℝ) ≤ (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by
    have e : (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = (Q₀ : ℝ) * (3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10) := by ring
    rw [e]
    exact le_mul_of_one_le_right h_step_20239.le aux_sym_2568
  have hb1 : (1 : ℝ) ≤ (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := le_trans h_step_35480 h_step_53993
  have hM1 : (1 : ℝ) ≤ max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := le_trans hb1 (le_max_right _ _)
  have h_step_22929 : max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) ≤ (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := Nat.le_ceil _
  have hcM : (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) ≤ 2 * max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10))
    linarith
  have hcpos : (0 : ℝ) < (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := by linarith
  have h_step_37051 : Real.log ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) + Real.log 2 ≤ U := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have hr1 : Real.log ((r : ℝ) + 1) ≤ r := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (r : ℝ) + 1)
      linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h_step_25094 : (r : ℝ) * Real.log 3 ≤ r * 2 := mul_le_mul_of_nonneg_left h3 hr0
    push_cast
    linarith
  have h_step_3601 : 0 < q → Real.log ((q : ℝ) * sc.T ^ 10) + Real.log 2 ≤ U := by
    intro aux_sym_2439
    have h_step_20504 : (0 : ℝ) < q := by exact_mod_cast aux_sym_2439
    rw [Real.log_mul h_step_20504.ne' (by positivity), Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    push_cast
    linarith
  have h_step_14570 : Real.log (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) ≤ U := by
    have h1 : Real.log (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) ≤ Real.log 2 + Real.log (max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log hcpos hcM
    rcases le_total ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) with hab | hab
    · have hm : Real.log (max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)) = Real.log ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := by rw [max_eq_right hab]
      linarith
    · have hm : Real.log (max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)) = Real.log ((q : ℝ) * sc.T ^ 10) := by rw [max_eq_left hab]
      have aux_sym_2439 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · rw [h0] at hab
          simp at hab
          linarith
        · exact h0
      linarith [h_step_3601 aux_sym_2439]
  have h_step_4391 : (Q₀ : ℝ) ≤ (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := le_trans h_step_53993 (le_trans (le_max_right _ _) h_step_22929)
  have h_step_19204 : Real.log Q₀ ≤ U := by linarith
  have htT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  haveI aux_sym_8036 : NeZero ⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ := ⟨by
    intro h0
    rw [h0] at hcpos
    simp at hcpos⟩
  have h_step_35208 : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ (q' : ℝ) := by
    refine le_trans ?_ hq'
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_step_40752 (by omega)) (by positivity)
  have h_step_7427 : (q' : ℝ) ≤ (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := by
    have : (q' : ℝ) ≤ (q' : ℝ) * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) h_step_53901
    linarith
  have h_step_20624 := hc₁ c hc1 Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q' h_step_55044 h_step_49494 hmn h_step_35208
  refine ⟨⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊, aux_sym_8036, le_trans (le_max_left _ _) h_step_22929, le_trans (le_max_right _ _) h_step_22929,
    le_trans h_step_36937 (Real.log_le_log h_step_20239 h_step_4391), h_step_14570, by linarith,
    ⟨fun a => Classical.choice ((h_step_20624 (aux_sym_2427.aux_decl_583 (g a)) (aux_lem_32969 h_step_49494.aux_sym_10092 h_step_29959 a)).2
      ⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ h_step_7427 (by linarith))⟩⟩

end aux_sym_10207.AuxNs259.AuxNs2130
