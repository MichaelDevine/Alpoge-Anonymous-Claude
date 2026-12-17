module
public import Proofs.MvPolynomial.MvpolyLogFinsetLe5
public import Proofs.MvPolynomial.MvpolyCoprimeFinsetLe
public import Proofs.MvPolynomial.MvpolyLe3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem log_le_lem_737 {a₀ y m : ℤ} (ha : a₀ ≠ 0) (hy : 0 < y)
    (hu : aux_sym_4107 a₀ y m * aux_sym_3369 a₀ y m = y.natAbs) (hc : aux_sym_3369 a₀ y m ∣ a₀.natAbs) :
    Real.log y - Real.log |(a₀ : ℝ)| ≤ aux_sym_17 (aux_sym_4107 a₀ y m : ℤ) := by
  have h_step_11081 : (0 : ℝ) < y := by exact_mod_cast hy
  have aux_sym_1276 : ∀ v : ℤ, ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := fun v => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hyR : ((aux_sym_4107 a₀ y m : ℕ) : ℝ) * (aux_sym_3369 a₀ y m : ℕ) = y := by
    rw [← Nat.cast_mul, hu, aux_sym_1276, abs_of_pos h_step_11081]
  have hc1 : aux_sym_3369 a₀ y m ≤ a₀.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hc
  have h_step_4347 : ((aux_sym_3369 a₀ y m : ℕ) : ℝ) ≤ |(a₀ : ℝ)| := by
    rw [← aux_sym_1276]
    exact_mod_cast hc1
  have hcpos : 0 < ((aux_sym_3369 a₀ y m : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (aux_sym_3369 a₀ y m) with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hyR
      exact absurd hyR h_step_11081.ne
    · exact_mod_cast h0
  have h_step_4220 : 0 < ((aux_sym_4107 a₀ y m : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (aux_sym_4107 a₀ y m) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hyR
      exact absurd hyR h_step_11081.ne
    · exact_mod_cast h0
  have hu1 : (1 : ℝ) ≤ ((aux_sym_4107 a₀ y m : ℕ) : ℝ) := by
    have : 0 < aux_sym_4107 a₀ y m := by exact_mod_cast h_step_4220
    exact_mod_cast this
  have hlu : aux_sym_17 (aux_sym_4107 a₀ y m : ℤ) = Real.log ((aux_sym_4107 a₀ y m : ℕ) : ℝ) := by
    rw [aux_sym_17, Int.cast_natCast, abs_of_pos h_step_4220, max_eq_right hu1]
  have h_step_18595 : Real.log y = Real.log ((aux_sym_4107 a₀ y m : ℕ) : ℝ) + Real.log ((aux_sym_3369 a₀ y m : ℕ) : ℝ) := by
    rw [← Real.log_mul h_step_4220.ne' hcpos.ne', hyR]
  have hlc : Real.log ((aux_sym_3369 a₀ y m : ℕ) : ℝ) ≤ Real.log |(a₀ : ℝ)| := Real.log_le_log hcpos h_step_4347
  rw [hlu]
  linarith

theorem log_le_lem_762 {a₀ y m : ℤ} (ha : a₀ ≠ 0) (hm : m ≠ 0) (hs : prodDef_27 a₀ y m ∣ m.natAbs)
    (hq : m.natAbs / prodDef_27 a₀ y m ∣ a₀.natAbs) :
    Real.log |(m : ℝ)| - Real.log |(a₀ : ℝ)| ≤ Real.log (prodDef_27 a₀ y m) := by
  have aux_sym_1276 : ∀ v : ℤ, ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := fun v => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hm0 : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have ha0 : 0 < a₀.natAbs := Int.natAbs_pos.mpr ha
  have h_step_30092 : 0 < prodDef_27 a₀ y m := Nat.pos_of_dvd_of_pos hs hm0
  have h_step_27044 : 0 < m.natAbs / prodDef_27 a₀ y m := Nat.pos_of_dvd_of_pos hq ha0
  have h_step_14299 : ((prodDef_27 a₀ y m : ℕ) : ℝ) * ((m.natAbs / prodDef_27 a₀ y m : ℕ) : ℝ) = |(m : ℝ)| := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hs, aux_sym_1276]
  have h_step_50870 : ((m.natAbs / prodDef_27 a₀ y m : ℕ) : ℝ) ≤ |(a₀ : ℝ)| := by
    rw [← aux_sym_1276]
    exact_mod_cast Nat.le_of_dvd ha0 hq
  have h_step_2664 : (0 : ℝ) < (prodDef_27 a₀ y m : ℕ) := by exact_mod_cast h_step_30092
  have h_step_38149 : (0 : ℝ) < ((m.natAbs / prodDef_27 a₀ y m : ℕ) : ℝ) := by exact_mod_cast h_step_27044
  have h1 : Real.log |(m : ℝ)| = Real.log ((prodDef_27 a₀ y m : ℕ) : ℝ) + Real.log ((m.natAbs / prodDef_27 a₀ y m : ℕ) : ℝ) := by
    rw [← h_step_14299, Real.log_mul h_step_2664.ne' h_step_38149.ne']
  have h2 : Real.log ((m.natAbs / prodDef_27 a₀ y m : ℕ) : ℝ) ≤ Real.log |(a₀ : ℝ)| := Real.log_le_log h_step_38149 h_step_50870
  linarith

set_option maxHeartbeats 400000 in
theorem aux_lem_27093 : auxDef_6262 := by
  intro hM hS hT hE hFG h_step_53597 n d k r K h e t₀ J₀ Q κ β _ hG hN hC F hF h_step_31313 x y hx hy hxy hxH h_step_8828 hm h_step_28764
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℤ, aux_sym_2598 F 1 0 = a₀ := ⟨_, rfl⟩
  obtain ⟨m, h_step_23904⟩ : ∃ m : ℤ, aux_sym_2598 F x y = m := ⟨_, rfl⟩
  have h_step_6813 : a₀ ≠ 0 := ha₀ ▸ h_step_31313
  have hm' : m ≠ 0 := h_step_23904 ▸ hm
  by_contra hcon
  push Not at hcon
  rw [h_step_23904] at hcon
  have hG' := hG
  obtain ⟨hh, ht₀, aux_sym_5082, aux_sym_1930, _, hhk, h_step_16872, hdk, hrk, h_step_52766, hdt, aux_sym_4352, _, h_step_44835, h_step_22398, _⟩ := hG'
  have aux_sym_6640 : 1 ≤ k := by omega
  have aux_sym_969 : 2 ≤ k := by omega
  have h_step_28154 : d ≤ k := by omega
  have h_step_55746 : r ^ 2 + 1 ≤ k := by linarith
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_step_53081 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have aux_sym_6142 : (0 : ℝ) < k := by linarith
  have h_step_5141 : ((K : ℝ) + e) ≤ k := by exact_mod_cast h_step_16872
  have h_step_11991 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast aux_sym_5082
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact h_step_31313 (by simp [aux_sym_2598])
  have aux_sym_9303 : 1 ≤ aux_sym_9593 F := le_of_mvpoly_lem_173 hF0
  obtain ⟨aux_sym_829, h_step_24465⟩ : ∃ aux_sym_829 : ℝ, aux_sym_829 = Real.log (aux_sym_9593 F) := ⟨_, rfl⟩
  have h_step_52467 : 0 ≤ aux_sym_829 := h_step_24465 ▸ Real.log_nonneg aux_sym_9303
  obtain ⟨H, h_step_46829⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← h_step_46829] at h_step_28764 hcon
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have h_step_39941 : H ≤ x := h_step_46829 ▸ min_le_left _ _
  have h_step_26561 : H ≤ y := h_step_46829 ▸ min_le_right _ _
  have h_step_6656 : 1 ≤ H := h_step_46829 ▸ le_min hx1 hy1
  have h_step_8519 : 0 < H := by linarith
  have h_step_29271 : (x : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (x : ℝ) ≤ ((d : ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h_step_46829, h2]
      nlinarith
    · rw [h_step_46829, h2]
      exact h1
  have h_step_4772 : (y : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (y : ℝ) ≤ ((d : ℝ) + 2) * x := by exact_mod_cast h_step_8828
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h_step_46829, h2]
      exact h1
    · rw [h_step_46829, h2]
      nlinarith
  obtain ⟨aux_sym_9436, h_step_15325⟩ : ∃ aux_sym_9436 : ℝ, aux_sym_9436 = Real.log H := ⟨_, rfl⟩
  rw [← h_step_15325] at h_step_28764 hcon
  unfold auxDef_4321 at h_step_28764
  push_cast at h_step_28764
  rw [← h_step_24465] at h_step_28764
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = ((k : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hcd] at h_step_28764
  have hc1 : 1 ≤ c := hcd ▸ one_le_pow₀ (by linarith)
  have hc0 : 0 ≤ c := by linarith
  have hcs : c * aux_sym_829 = (k : ℝ) * k * aux_sym_829 + 2 * k * aux_sym_829 + aux_sym_829 := by rw [hcd]; ring
  have h_step_54076 : c = (k : ℝ) * k + 2 * k + 1 := by rw [hcd]; ring
  have h_step_52073 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have h_step_17208 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h_step_21458 : (J₀ : ℝ) * 1 ≤ J₀ * c := mul_le_mul_of_nonneg_left hc1 h_step_52073
  have aux_sym_9943 : (Q : ℝ) * aux_sym_829 * 1 ≤ Q * aux_sym_829 * c := mul_le_mul_of_nonneg_left hc1 (mul_nonneg h_step_17208 h_step_52467)
  have hn1 : (0 : ℝ) ≤ Q * c := mul_nonneg h_step_17208 hc0
  have hn2 : (0 : ℝ) ≤ J₀ * c * aux_sym_829 := mul_nonneg (mul_nonneg h_step_52073 hc0) h_step_52467
  have hn3 : (0 : ℝ) ≤ Q * c * aux_sym_829 := mul_nonneg (mul_nonneg h_step_17208 hc0) h_step_52467
  have h_step_29335 : (0 : ℝ) ≤ c * aux_sym_829 := mul_nonneg hc0 h_step_52467
  have h_step_42187 : (0 : ℝ) ≤ J₀ * c := mul_nonneg h_step_52073 hc0
  have h_step_34892 : c * (1 + aux_sym_829) ≤ aux_sym_9436 := by linarith
  have hJ₀ : (J₀ : ℝ) ≤ aux_sym_9436 := by linarith
  have hQl : (Q : ℝ) * aux_sym_829 ≤ aux_sym_9436 := by linarith
  have h_step_18430 : 1 ≤ aux_sym_9436 := by linarith
  have h_step_18255 : 0 < aux_sym_9436 := by linarith
  have h_step_37074 : (0 : ℝ) ≤ (k : ℝ) * k * aux_sym_829 := by positivity
  have h_step_13257 : (k : ℝ) * k + 2 * k * aux_sym_829 ≤ aux_sym_9436 := by linarith
  have h_step_30500 : aux_sym_829 ≤ (k : ℝ) * aux_sym_829 := le_mul_of_one_le_left h_step_52467 (by exact_mod_cast aux_sym_6640)
  have h_step_42921 : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have h_step_38942 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
  have h_step_39531 : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H → aux_sym_17 v ≤ Real.log ((d : ℝ) + 2) + aux_sym_9436 := by
    intro v hv1 h_step_738
    have aux_sym_10642 : (0 : ℝ) < v := by linarith
    have h_step_49562 : v ≠ 0 := by exact_mod_cast aux_sym_10642.ne'
    have aux_sym_5488 : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [Liouville.log_eq_lem_35 h_step_49562, abs_of_pos aux_sym_10642, h_step_15325, ← Real.log_mul aux_sym_5488 h_step_8519.ne']
    exact Real.log_le_log aux_sym_10642 h_step_738
  have h_step_36486 : ∀ v : ℤ, H ≤ (v : ℝ) → aux_sym_9436 ≤ aux_sym_17 v := by
    intro v aux_sym_6589
    have aux_sym_10642 : (0 : ℝ) < v := by linarith
    have h_step_49562 : v ≠ 0 := by exact_mod_cast aux_sym_10642.ne'
    rw [Liouville.log_eq_lem_35 h_step_49562, abs_of_pos aux_sym_10642, h_step_15325]
    exact Real.log_le_log h_step_8519 aux_sym_6589
  have h_step_13788 := h_step_39531 x hx1 h_step_29271
  have h_step_18595 := h_step_39531 y hy1 h_step_4772
  have h_step_45971 := h_step_36486 x h_step_39941
  have h_step_44340 := h_step_36486 y h_step_26561
  obtain ⟨J, h_step_27322⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * aux_sym_9436 := ⟨_, rfl⟩
  have h_step_35628 : 0 < J := by
    rw [h_step_27322]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this h_step_18255
  have aux_sym_10873 : J / 4 = ((d : ℝ) + 2) * aux_sym_9436 := by rw [h_step_27322]; ring
  have h_step_55646 : aux_sym_9436 ≤ J := by
    have := mul_nonneg aux_sym_6653 h_step_18255.le
    rw [h_step_27322]; linarith
  obtain ⟨lam, h_step_4363⟩ : ∃ lam : ℝ, lam = aux_sym_9436 / J := ⟨_, rfl⟩
  obtain ⟨s, aux_sym_4289⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [aux_sym_4289]; positivity
  have h_step_41741 : 0 ≤ lam := by
    rw [h_step_4363]
    exact div_nonneg h_step_18255.le h_step_35628.le
  obtain ⟨w, h_step_40688⟩ : ∃ w : ℝ, w = s * aux_sym_9436 := ⟨_, rfl⟩
  have h_step_5573 : ((K : ℝ) + e) * w = aux_sym_9436 := by
    rw [h_step_40688, aux_sym_4289]
    field_simp
  have hw0 : 0 ≤ w := by rw [h_step_40688]; positivity
  have hwk : ((k : ℝ) + 2) * (1 + aux_sym_829) ≤ w := by
    have h1 : (k : ℝ) * (((k : ℝ) + 2) * (1 + aux_sym_829)) ≤ k * w := by
      have h2 : ((K : ℝ) + e) * w ≤ k * w := mul_le_mul_of_nonneg_right h_step_5141 hw0
      linarith
    exact le_of_mul_le_mul_left h1 aux_sym_6142
  have aux_sym_1538 : (1 : ℝ) ≤ d := by
    have : 3 ≤ d := by assumption
    exact_mod_cast (by omega : 1 ≤ d)
  obtain ⟨lm, h_step_14351⟩ : ∃ lm : ℝ, lm = Real.log |(m : ℝ)| := ⟨_, rfl⟩
  have h_step_26381 : aux_sym_17 m = lm := by rw [h_step_14351]; exact Liouville.log_eq_lem_35 hm'
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm'
    exact_mod_cast this
  have h_step_24082 : 0 ≤ lm := h_step_14351 ▸ Real.log_nonneg hm1
  have h_step_24461 : lm ≤ aux_sym_829 + d * Real.log ((d : ℝ) + 2) + d * aux_sym_9436 := by
    have h_step_54353 : (0 : ℝ) < ((d : ℝ) + 2) * H := by positivity
    have hxa : |(x : ℝ)| ≤ ((d : ℝ) + 2) * H := by rw [abs_of_pos (by linarith)]; exact h_step_29271
    have hya : |(y : ℝ)| ≤ ((d : ℝ) + 2) * H := by rw [abs_of_pos (by linarith)]; exact h_step_4772
    have h1 := le_of_mvpoly_lem_154 hF.1 hxa hya
    rw [h_step_23904] at h1
    have h2 := Real.log_le_log (lt_of_lt_of_le one_pos hm1) h1
    rw [Real.log_mul (lt_of_lt_of_le one_pos aux_sym_9303).ne' (pow_pos h_step_54353 _).ne', Real.log_pow,
      Real.log_mul (by positivity : (0 : ℝ) < (d : ℝ) + 2).ne' h_step_8519.ne'] at h2
    rw [h_step_14351, h_step_24465, h_step_15325]
    linarith
  have h_step_17347 : (d : ℝ) * ((d : ℝ) + 1) ≤ k * k := by
    have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    have h2 : (d : ℝ) ≤ k := by linarith
    exact mul_le_mul h2 this (by positivity) aux_sym_6142.le
  have h_step_25429 : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left h_step_42921 aux_sym_6653
  have h_step_10199 : lm ≤ ((d : ℝ) + 1) * aux_sym_9436 := by linarith
  have h_step_11931 : lm ≤ J / 4 := by rw [aux_sym_10873]; linarith
  have h_step_56112 : lm ≤ d * (1 + s) * aux_sym_9436 := by
    have h1 : (d : ℝ) * (((k : ℝ) + 2) * (1 + aux_sym_829)) ≤ d * w := mul_le_mul_of_nonneg_left hwk aux_sym_6653
    have h2 : (d : ℝ) * ((d : ℝ) + 1) ≤ d * ((k : ℝ) + 2) := by
      have : (d : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      exact mul_le_mul_of_nonneg_left this aux_sym_6653
    have h3 : (0 : ℝ) ≤ (d : ℝ) * k * aux_sym_829 := by positivity
    have h4 : aux_sym_829 ≤ d * aux_sym_829 := le_mul_of_one_le_left h_step_52467 aux_sym_1538
    have h5 : d * (1 + s) * aux_sym_9436 = d * aux_sym_9436 + d * w := by rw [h_step_40688]; ring
    rw [h5]
    linarith
  have aux_sym_6804 : 0 ≤ logSumDef_13 (n - 1) m := by
    unfold logSumDef_13
    exact Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg l)
  have h_step_26130 : 0 ≤ (d : ℝ) - κ - 2 * β := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg h_step_18255
    linarith
  have h_step_38061 : β ≤ d := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h_step_223 : (2 * n * ((d : ℝ) + 1) : ℝ) ≤ β * r := by exact_mod_cast h_step_44835
  have hnr : n ≤ r := by
    have h1 : (2 * (n : ℝ)) * ((d : ℝ) + 1) < (r : ℝ) * ((d : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_right h_step_38061 hr0.le
      linarith
    have h2 : 2 * (n : ℝ) < r := lt_of_mul_lt_mul_right h1 (by positivity)
    have h3 : 2 * n < r := by exact_mod_cast h2
    omega
  have h_step_14260 : (n : ℝ) / r * lm ≤ β / 2 * aux_sym_9436 := by
    have h1 : (n : ℝ) / r * lm ≤ (n : ℝ) / r * (((d : ℝ) + 1) * aux_sym_9436) :=
      mul_le_mul_of_nonneg_left h_step_10199 (by positivity)
    have h2 : (n : ℝ) / r * ((d : ℝ) + 1) ≤ β / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr0]
      linarith
    have h3 : (n : ℝ) / r * (((d : ℝ) + 1) * aux_sym_9436) = (n : ℝ) / r * ((d : ℝ) + 1) * aux_sym_9436 := by ring
    have h4 := mul_le_mul_of_nonneg_right h2 h_step_18255.le
    linarith
  obtain ⟨la, h_step_31482⟩ : ∃ la : ℝ, la = Real.log |(a₀ : ℝ)| := ⟨_, rfl⟩
  have aux_sym_4153 : (1 : ℝ) ≤ |(a₀ : ℝ)| := by
    have : (1 : ℤ) ≤ |a₀| := Int.one_le_abs h_step_6813
    exact_mod_cast this
  have h_step_4123 : |(a₀ : ℝ)| ≤ aux_sym_9593 F := by
    have h1 := le_of_mvpoly_lem_154 (X := 1) hF.1 (x := 1) (y := 0) (by simp) (by simp)
    rw [ha₀] at h1
    simpa using h1
  have h_step_16797 : 0 ≤ la := h_step_31482 ▸ Real.log_nonneg aux_sym_4153
  have h_step_31848 : la ≤ aux_sym_829 := by rw [h_step_31482, h_step_24465]; exact Real.log_le_log (lt_of_lt_of_le one_pos aux_sym_4153) h_step_4123
  have hla : 2 * (k : ℝ) * la ≤ aux_sym_9436 := by
    have h1 : (k : ℝ) * la ≤ k * aux_sym_829 := mul_le_mul_of_nonneg_left h_step_31848 aux_sym_6142.le
    have h2 : (0 : ℝ) ≤ (k : ℝ) * k := by positivity
    linarith
  obtain ⟨hu, hcd, h_step_43380, aux_sym_1714, _⟩ := hS a₀ y m h_step_6813 hy.ne' hm'
    (fun l j hl h1 h2 => by rw [← ha₀]; exact hM d F x y l j hF.1 hxy hl h1 (by rw [h_step_23904]; exact h2))
  obtain ⟨aux_sym_6587, h_step_29194⟩ : ∃ aux_sym_6587 : ℝ, aux_sym_6587 = aux_sym_17 ((aux_sym_4107 a₀ y m : ℕ) : ℤ) := ⟨_, rfl⟩
  have hlu : aux_sym_9436 - la ≤ aux_sym_6587 := by
    have h1 := log_le_lem_737 h_step_6813 hy hu hcd
    have h_step_52818 : aux_sym_9436 ≤ Real.log y := by rw [h_step_15325]; exact Real.log_le_log h_step_8519 h_step_26561
    rw [h_step_29194]
    rw [← h_step_31482] at h1
    linarith
  clear hu
  obtain ⟨G, h_step_43943⟩ : ∃ G : ℝ, G = ∑ i ∈ Finset.range (r ^ 2 + 1),
      ((i - (n - 1) : ℕ) : ℝ) * Real.log (prodDef_25 r i a₀ y m) := ⟨_, rfl⟩
  have h_step_52949 : lm - la ≤ Real.log (prodDef_27 a₀ y m) := by
    rw [h_step_14351, h_step_31482]
    exact log_le_lem_762 h_step_6813 hm' h_step_43380 aux_sym_1714
  have h_step_46039 : lm - la - (d - κ) * aux_sym_9436 + 3 / 2 * β * aux_sym_9436 ≤ G := by
    have h1 := hFG hT n r a₀ y m aux_sym_4352 hnr (by omega) hm'
    rw [← h_step_14351, ← h_step_43943] at h1
    linarith
  obtain ⟨h_step_29846, h_step_9689⟩ := aux_le_lem_9249 h_step_53597 hG h_step_18255 h_step_27322 h_step_4363 aux_sym_4289 h_step_16797 hla h_step_24082 h_step_56112 hlu h_step_46039
  obtain ⟨h_step_33313, h_step_17653⟩ := aux_le_lem_3393 hG h_step_18255 h_step_45971 h_step_44340 h_step_27322 h_step_4363 aux_sym_4289
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * aux_sym_9436 := le_mul_of_one_le_right (by linarith) h_step_18430
  have hxJ : aux_sym_17 x ≤ J / 4 := by rw [aux_sym_10873]; linarith
  have h_step_5562 : aux_sym_17 y ≤ J / 4 := by rw [aux_sym_10873]; linarith
  have h_step_24254 : aux_sym_17 (aux_sym_2598 F x y) ≤ J / 4 := by rw [h_step_23904, h_step_26381]; exact h_step_11931
  have hzJ : ∀ l, aux_sym_17 (mvpolyDef_198 r F x y l) ≤ J / 4 := le_of_mvpoly_lem_171 hM hS hT hE hF.1 h_step_31313 hy hxy hm aux_sym_4352 hxJ h_step_5562 h_step_24254
  have h_step_31738 : aux_sym_17 (1 : ℤ) ≤ J / 4 := by
    rw [Liouville.aux_eq_zero_lem_1788 (by norm_num)]
    linarith
  have h_step_27445 : ∀ j f, aux_sym_17 (eval (mvpolyDef_198 r F x y) (mvpolyDef_119 (r ^ 2 + 1) j f)) ≤ J / 4 := by
    intro j f
    rcases j with _ | j <;> rcases f with f | f
    · fin_cases f
      · simpa [mvpolyDef_119] using hzJ (Sum.inl 3)
      · simpa [mvpolyDef_119] using h_step_31738
    · simpa [mvpolyDef_119] using hzJ (Sum.inr (f, 0))
    · fin_cases f
      · simpa [mvpolyDef_119] using hzJ (Sum.inl 0)
      · simpa [mvpolyDef_119] using hzJ (Sum.inl 1)
    · simpa [mvpolyDef_119] using h_step_31738
  obtain ⟨D, hD0, h_step_44293, h_step_22190⟩ := hN F hF h_step_31313
  have aux_sym_7333 : x * y * m * D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hm') hD0
  have h_step_22661 : aux_sym_17 m ≤ J / 4 := by rw [h_step_26381]; exact h_step_11931
  have h_step_7713 : aux_sym_17 (x * y * m * D) ≤ k * J := by
    have h1 := Liouville.aux_le_lem_5133 (x * y * m) D
    have h2 := Liouville.aux_le_lem_5133 (x * y) m
    have h3 := Liouville.aux_le_lem_5133 x y
    have h_step_52335 : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_6640
    have h_step_3248 : (k : ℝ) * 1 ≤ k * k := mul_le_mul_of_nonneg_left h_step_52335 aux_sym_6142.le
    have h_step_40406 : aux_sym_17 D ≤ aux_sym_9436 := by
      rw [← h_step_24465] at h_step_44293
      linarith
    have h4 : (2 : ℝ) * J ≤ k * J := mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_969) h_step_35628.le
    linarith
  have h_step_1239 : ∑ f : auxDef_9974 (r ^ 2 + 1), ((auxDef_1303 (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 0 f : ℕ) : ℝ) *
      (aux_sym_17 (eval (mvpolyDef_198 r F x y) (mvpolyDef_119 (r ^ 2 + 1) 0 f)) / J) = (K * aux_sym_6587 + ((t₀ : ℝ) - 2) * G) / J := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hinr : ∀ i : Fin (r ^ 2 + 1), ((auxDef_1303 (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 0 (Sum.inr i) : ℕ) : ℝ) *
        (aux_sym_17 (eval (mvpolyDef_198 r F x y) (mvpolyDef_119 (r ^ 2 + 1) 0 (Sum.inr i))) / J) =
        ((t₀ : ℝ) - 2) / J * (((i - (n - 1) : ℕ) : ℝ) * Real.log (prodDef_25 r i a₀ y m)) := by
      intro i
      have hpos := eval_lt_of_mvpoly_lem hM hS hF.1 h_step_31313 hx hy hxy hm 0 (Sum.inr i)
      have aux_sym_398 : eval (mvpolyDef_198 r F x y) (mvpolyDef_119 (r ^ 2 + 1) 0 (Sum.inr i)) =
          (prodDef_25 r i a₀ y m : ℤ) := by
        simp [mvpolyDef_119, mvpolyDef_198, ha₀, h_step_23904]
      rw [aux_sym_398] at hpos ⊢
      have h_step_40546 : (0 : ℝ) < ((prodDef_25 r i a₀ y m : ℕ) : ℝ) := by exact_mod_cast hpos
      rw [Liouville.log_eq_lem_35 hpos.ne', Int.cast_natCast, abs_of_pos h_step_40546]
      simp only [auxDef_1303, Sum.elim_inr]
      push_cast [Nat.cast_sub (by omega : 2 ≤ t₀)]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hinr i), ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i => ((i - (n - 1) : ℕ) : ℝ) * Real.log (prodDef_25 r i a₀ y m)),
      ← h_step_43943]
    have h0 : eval (mvpolyDef_198 r F x y) (mvpolyDef_119 (r ^ 2 + 1) 0 (Sum.inl 0)) =
        (aux_sym_4107 a₀ y m : ℤ) := by
      simp [mvpolyDef_119, mvpolyDef_198, ha₀, h_step_23904]
    rw [h0, ← h_step_29194]
    simp only [auxDef_1303, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero,
      zero_mul, add_zero]
    ring
  have h_step_39682 : ∑ f : auxDef_9974 (r ^ 2 + 1), ((auxDef_1303 (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 1 f : ℕ) : ℝ) *
      (aux_sym_17 (eval (mvpolyDef_198 r F x y) (mvpolyDef_119 (r ^ 2 + 1) 1 f)) / J) =
      ((3 * h : ℕ) : ℝ) * (aux_sym_17 x / J) + ((3 * h : ℕ) : ℝ) * (aux_sym_17 y / J) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp [auxDef_1303, mvpolyDef_119, mvpolyDef_198]
  obtain ⟨τ, h_step_3369⟩ : ∃ τ : auxDef_7383 (r ^ 2 + 1) → ℝ, τ = fun l => aux_sym_17 (mvpolyDef_198 r F x y l) / J := ⟨_, rfl⟩
  have h_step_47702 : ∀ l, τ l * J = aux_sym_17 (mvpolyDef_198 r F x y l) := fun l => by rw [h_step_3369, div_mul_cancel₀ _ h_step_35628.ne']
  have h_step_31128 : ∀ l, 0 ≤ τ l := fun l => by
    rw [h_step_3369]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) h_step_35628.le
  have hgk : ∀ f : Fin (r ^ 2 + 1), ((f : ℕ) - (n - 1)) * (t₀ - 2) ≤ k := by
    intro f
    have h1 : (f : ℕ) - (n - 1) ≤ r ^ 2 := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ f.isLt)
    have h2 : t₀ - 2 ≤ K + e := by
      have h3 : t₀ - 1 ≤ d * (t₀ - 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    calc ((f : ℕ) - (n - 1)) * (t₀ - 2) ≤ r ^ 2 * (K + e) := Nat.mul_le_mul h1 h2
      _ ≤ (r ^ 2 + 1) * (K + e) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ k := h_step_52766
  obtain ⟨p, hp, h_step_41104, hkp, h_step_17180⟩ := hC J (mvpolyDef_198 r F x y) (mvpolyDef_196 F (r ^ 2 + 1)) (mvpolyDef_119 (r ^ 2 + 1))
    (auxDef_1303 (r ^ 2 + 1) (n - 1) K (3 * h) t₀) τ
    (auxDef_3299 (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / aux_sym_9436))) (lam * (4 * h * (1 + s))))
    (x * y * m * D) (by linarith)
    (fun l => ⟨(h_step_47702 l).ge, le_of_mul_le_mul_right (by rw [h_step_47702 l]; linarith [hzJ l]) h_step_35628⟩)
    (fun i => ⟨of_mvpoly_log_lem_4 hF.1 h_step_28154 h_step_55746 aux_sym_969 aux_sym_9303 (by rw [← h_step_24465]; linarith) i,
      eval_eq_zero_of_mvpoly_lem hM hS hT hE hF.1 h_step_31313 hy hxy hm aux_sym_4352 i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · refine ⟨fun f => ⟨aux_lem_7637 aux_sym_6640 h_step_35628.le 0 f, ?_, eval_lt_of_mvpoly_lem hM hS hF.1 h_step_31313 hx hy hxy hm 0 f,
          h_step_27445 0 f⟩, eval_of_mvpoly_lem_7 hS hT hE hxy hm aux_sym_4352 0, h_step_29846, le_of_le_of_eq h_step_9689 h_step_1239.symm⟩
        rcases f with f | f
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · exact hgk f
      · refine ⟨fun f => ⟨aux_lem_7637 aux_sym_6640 h_step_35628.le _ f, ?_, eval_lt_of_mvpoly_lem hM hS hF.1 h_step_31313 hx hy hxy hm _ f,
          h_step_27445 _ f⟩, eval_of_mvpoly_lem_7 hS hT hE hxy hm aux_sym_4352 _, h_step_33313, le_of_le_of_eq h_step_17653 h_step_39682.symm⟩
        rcases f with f | f
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · show 0 ≤ k
          omega
      · omega)
    aux_sym_7333 h_step_7713
  have h_step_1097 : ∀ l, τ l = aux_sym_17 (mvpolyDef_198 r F x y l) / J := fun l => by rw [h_step_3369]
  have aux_sym_2075 : ∀ a c : ℝ, a ≤ c * aux_sym_9436 → a / J ≤ c * lam := fun a c h => by
    rw [h_step_4363, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h h_step_35628.le
  have aux_sym_8119 : Real.log ((d : ℝ) + 2) ≤ s * aux_sym_9436 := by
    have : (0 : ℝ) ≤ ((k : ℝ) + 2) * aux_sym_829 := by positivity
    have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    rw [← h_step_40688]
    linarith
  have h_step_18726 : mvpolyDef_198 r F x y (Sum.inl 0) = x := rfl
  have aux_sym_10234 : mvpolyDef_198 r F x y (Sum.inl 1) = y := rfl
  have hz2 : mvpolyDef_198 r F x y (Sum.inl 2) = m := h_step_23904
  have h_step_2274 : τ (Sum.inl 0) ≤ (1 + s) * lam := by
    rw [h_step_1097, h_step_18726]
    exact aux_sym_2075 _ _ (by linarith)
  have h_step_41015 : τ (Sum.inl 1) ≤ (1 + s) * lam := by
    rw [h_step_1097, aux_sym_10234]
    exact aux_sym_2075 _ _ (by linarith)
  have h_step_43447 : τ (Sum.inl 2) ≤ lm / aux_sym_9436 * lam := by
    have h1 : lm / aux_sym_9436 * lam = lm / J := by
      rw [h_step_4363]
      field_simp
    rw [h_step_1097, hz2, h_step_26381, h1]
  have h_step_14580 : lm / aux_sym_9436 ≤ d * (1 + s) := by
    rw [div_le_iff₀ h_step_18255]
    linarith
  obtain ⟨P, hP, h_step_22978⟩ := h_step_22190 x y hx hy hxy hm p hp hkp (by rw [h_step_23904]; exact h_step_41104) lam s (lm / aux_sym_9436) τ h_step_41741 hs0 (div_nonneg h_step_24082 h_step_18255.le)
    h_step_14580 h_step_31128 h_step_2274 h_step_41015 h_step_43447
  exact h_step_22978 (h_step_17180 P hP)

end aux_sym_5167.AuxNs191
