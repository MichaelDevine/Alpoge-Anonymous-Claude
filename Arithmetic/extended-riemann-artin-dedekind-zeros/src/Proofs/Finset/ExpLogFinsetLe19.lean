module

public import Proofs.Topology.ZmodFilterLog6
public import Proofs.General.ExpLogLe23
public import Proofs.General.AuxLemmas1411

@[expose] public section

noncomputable section

namespace aux_sym_10207.Base.ExpLogNs4

open aux_sym_9833 ExpLogNs20

theorem log_le_lem_745 {ce c : ℕ} {B x h : ℝ} {sc : AuxStruct286} (hx : 1 ≤ x) (hc : c ≠ 0)
    (hS : AuxNs4777.LogStruct9 ce c B x sc h) :
    1 ≤ sc.T ∧ x ≤ sc.T ∧ sc.T ≤ h ∧ 1 ≤ h * sc.T ∧ 0 ≤ Real.log sc.Y ∧
      c * Real.log (h * sc.T) ≤ Real.log sc.Y ∧ Real.log sc.T ≤ Real.log (h * sc.T) ∧
      c * Real.log x ≤ Real.log sc.T ∧ (sc.n : ℝ) ≤ x + 1 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_14262 : x ≤ sc.T := (le_self_pow₀ hx hc).trans hS.aux_sym_5686
  have h_step_6216 : sc.T ≤ h := (le_self_pow₀ aux_sym_9572 hc).trans hS.fld_2143
  have h_step_17128 : 1 ≤ h * sc.T := by nlinarith
  have h_step_40926 : sc.lo ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have := sc.ω.aux_sym_7409
      rw [h0, Finset.sum_empty] at this
      norm_num at this
    exact (sc.aux_sym_7862 P hP).1.trans (sc.aux_sym_7862 P hP).2
  have h_step_11548 : 1 ≤ sc.lo := (one_le_pow₀ h_step_17128).trans hS.aux_sym_4805
  have hx0 : 0 < x := by linarith
  refine ⟨aux_sym_9572, h_step_14262, h_step_6216, h_step_17128, Real.log_nonneg (by linarith), ?_, Real.log_le_log aux_sym_4786 (by nlinarith), ?_, ?_⟩
  · rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by linarith) _) (hS.aux_sym_4805.trans h_step_40926)
  · rw [← Real.log_pow]; exact Real.log_le_log (pow_pos hx0 _) hS.aux_sym_5686
  · have h2 : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hS.aux_sym_9024
    linarith [Nat.ceil_lt_add_one hx0.le]

theorem aux_le_lem_2625 {ce c c₀ : ℕ} {B x h η h_step_7360 h_step_18415 M a : ℝ} {sc : AuxStruct286} (hS : AuxNs4777.LogStruct9 ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50) (hx : 16 ≤ x) (h_step_18414 : 1 ≤ Real.log x) (h_step_10439 : 0 < h_step_18415)
    (h_step_56169 : h_step_18415 ≤ M) (aux_sym_6595 : M * Real.log x + 3 ≤ x) (h_step_11120 : η⁻¹ ≤ x ^ |a|) (h_step_15775 : 0 ≤ h_step_7360)
    (h_step_45344 : h_step_7360 ≤ h_step_18415 * Real.log x) (h_step_50969 : c₀ ≤ c) (h_step_37971 : (c₀ : ℝ) + h_step_18415 + 1 ≤ c) (h_step_29570 : |a| + 1 ≤ c) :
    aux_sym_4585 c₀ sc (expDef_50 h η hh hη aux_sym_600 ⌈h_step_7360 / η⌉₊ ⌈Real.log 2 / η⌉₊) sc.T ∧
      (expDef_50 h η hh hη aux_sym_600 ⌈h_step_7360 / η⌉₊ ⌈Real.log 2 / η⌉₊).β⁻¹ ≤ sc.τ ∧
      ((expDef_50 h η hh hη aux_sym_600 ⌈h_step_7360 / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ c₀ ≤ sc.G := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h_step_34625 := Nat.cast_nonneg (α := ℝ) c₀
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at h_step_37971
    linarith
  have hS0 := aux_sym_10207.AuxNs200.AuxStruct21.aux_lem_30996 hx1 h_step_50969 hS
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_14262 : x ≤ sc.T := (le_self_pow₀ hx1 hc0).trans hS.aux_sym_5686
  have h_step_35508 : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.aux_sym_5686
  have hrp : ∀ {y z : ℝ}, y ≤ z → x ^ y ≤ x ^ z := fun h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_27117 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have h_step_45320 : 0 ≤ Real.log x := by linarith
  set kl : ℕ := ⌈h_step_7360 / η⌉₊ with aux_sym_8910
  set aux_sym_2565 : ℕ := ⌈Real.log 2 / η⌉₊ with h_step_22961
  have h_step_52572 : (kl : ℝ) ≤ h_step_7360 / η + 1 := (Nat.ceil_lt_add_one (div_nonneg h_step_15775 hη.le)).le
  have h_step_43956 : (aux_sym_2565 : ℝ) ≤ Real.log 2 / η + 1 := (Nat.ceil_lt_add_one (div_nonneg hL2.le hη.le)).le
  have h_step_18224 : (kl : ℝ) * η ≤ h_step_18415 * Real.log x + 1 / 50 := by
    have h2 := mul_le_mul_of_nonneg_right h_step_52572 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    linarith
  have h_step_51205 : (aux_sym_2565 : ℝ) * η ≤ Real.log 2 + 1 / 50 := by
    have h2 := mul_le_mul_of_nonneg_right h_step_43956 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    linarith
  have aux_sym_4200 : ∀ t : ℝ, t ≤ h_step_18415 * Real.log x + 1 → Real.exp t ≤ x ^ (h_step_18415 + 1) := by
    intro t ht
    calc Real.exp t ≤ Real.exp (h_step_18415 * Real.log x + 1) := Real.exp_le_exp.2 ht
      _ = x ^ h_step_18415 * Real.exp 1 := by rw [Real.exp_add, Real.rpow_def_of_pos hx0, mul_comm (Real.log x)]
      _ ≤ x ^ h_step_18415 * x :=
        mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_d9]) (Real.rpow_pos_of_pos hx0 _).le
      _ = x ^ (h_step_18415 + 1) := (Real.rpow_add_one hx0.ne' h_step_18415).symm
  have h_step_741 : x ^ (h_step_18415 + 1) ≤ sc.T := (hrp (by linarith)).trans h_step_35508
  have h_step_46770 : x ^ (h_step_18415 + 1) ≤ sc.T ^ (c - c₀) := by
    have h1 : x ^ (h_step_18415 + 1) ≤ x ^ ((c - c₀ : ℕ) : ℝ) := hrp (by push_cast [Nat.cast_sub h_step_50969]; linarith)
    rw [Real.rpow_natCast] at h1
    exact h1.trans (pow_le_pow_left₀ hx0.le h_step_14262 _)
  have h_step_51806 : Real.exp (kl * η) ≤ x ^ (h_step_18415 + 1) := aux_sym_4200 _ (by linarith)
  have h_step_3022 : h * Real.exp (-(kl * η)) ≤ h := by
    have : Real.exp (-((kl : ℝ) * η)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) kl) hη.le; linarith)
    nlinarith
  have h_step_45916 : 0 < h * Real.exp (-(kl * η)) := mul_pos hh (Real.exp_pos _)
  have h_step_49283 : sc.T ^ c₀ ≤ h * Real.exp (-(kl * η)) := by
    have h1 : sc.T ^ c₀ * sc.T ^ (c - c₀) = sc.T ^ c := by rw [← pow_add, Nat.add_sub_cancel' h_step_50969]
    have h2 : sc.T ^ c₀ * Real.exp (kl * η) ≤ h :=
      calc sc.T ^ c₀ * Real.exp (kl * η) ≤ sc.T ^ c₀ * sc.T ^ (c - c₀) :=
            mul_le_mul_of_nonneg_left (h_step_51806.trans h_step_46770) (pow_nonneg aux_sym_4786.le _)
        _ = sc.T ^ c := h1
        _ ≤ h := hS.fld_2143
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h2
  have h_step_45884 : (h * Real.exp (-(kl * η)) * sc.T) ^ c₀ ≤ (h * sc.T) ^ c₀ :=
    pow_le_pow_left₀ (mul_pos h_step_45916 aux_sym_4786).le (mul_le_mul_of_nonneg_right h_step_3022 aux_sym_4786.le) _
  have h_step_2236 : (((kl + aux_sym_2565 : ℕ) : ℝ)) ≤ sc.T := by
    have h3 : h_step_7360 / η ≤ h_step_18415 * Real.log x * x ^ |a| := by
      rw [div_eq_mul_inv]
      exact mul_le_mul h_step_45344 h_step_11120 (inv_nonneg.2 hη.le) (mul_nonneg h_step_10439.le h_step_45320)
    have h4 : Real.log 2 / η ≤ x ^ |a| := by
      rw [div_eq_mul_inv]
      have hi := inv_nonneg.2 hη.le
      have := mul_le_mul_of_nonneg_right h_step_27117.le hi
      linarith
    have h_step_38481 : 1 ≤ x ^ |a| := Real.one_le_rpow hx1 (abs_nonneg a)
    have h5 : x ^ |a| * x ≤ sc.T := by
      rw [← Real.rpow_add_one hx0.ne']; exact (hrp (by linarith)).trans h_step_35508
    have aux_sym_10106 : h_step_18415 * Real.log x * x ^ |a| ≤ M * Real.log x * x ^ |a| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_56169 h_step_45320) (by linarith)
    have h7 : (M * Real.log x + 3) * x ^ |a| ≤ x * x ^ |a| := mul_le_mul_of_nonneg_right aux_sym_6595 (by linarith)
    push_cast
    linarith
  have h_step_27655 : Real.exp (((kl + aux_sym_2565 : ℕ) : ℝ) * η) ≤ sc.T := (aux_sym_4200 _ (by push_cast; linarith)).trans h_step_741
  have h_step_37521 : (h * Real.exp (-(kl * η)))⁻¹ ≤ sc.τ := by
    rw [mul_inv, Real.exp_neg, inv_inv]
    calc h⁻¹ * Real.exp (kl * η) ≤ h⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_left (h_step_51806.trans h_step_741) (inv_nonneg.2 hh.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := hS.fld_2550
  refine ⟨?_, h_step_37521, h_step_45884.trans hS0.fld_2759⟩
  unfold aux_sym_4585
  exact ⟨h_step_2236, h_step_27655, h_step_49283, h_step_45884.trans hS0.aux_sym_4805, h_step_45884.trans hS0.fld_1990, hS0.fld_1650, hS0.thin, hS0.aux_sym_3345⟩

theorem aux_sym_3255 {A h_step_18415 aux_sym_2031 ℓ aux_sym_918 aux_sym_3199 aux_sym_4884 aux_sym_6486 aux_sym_8380 AuxNs5660 : ℝ} {k₁ u : ℕ} (hA : A = |aux_sym_2031| + 2 * h_step_18415 + 4) (h_step_10439 : 0 < h_step_18415)
    (h_step_6812 : 0 ≤ ℓ) (h_step_40582 : (A + 5) * Real.log 2 ≤ ℓ) (aux_sym_6640 : A ≤ k₁) (aux_sym_969 : (k₁ : ℝ) ≤ A + 1)
    (hu1 : ℓ ≤ u * Real.log 2) (hu2 : (u : ℝ) * Real.log 2 ≤ ℓ + Real.log 2)
    (hP1 : aux_sym_918 ≤ Real.exp ((1 + h_step_18415) * ℓ)) (hP2 : aux_sym_3199 ≤ Real.exp ((2 + 2 * h_step_18415) * ℓ))
    (h_step_8187 : aux_sym_4884 ≤ Real.exp (ℓ / 8)) (h_step_21208 : aux_sym_6486 ≤ Real.exp (ℓ / 8)) (aux_sym_4786 : aux_sym_8380 ≤ Real.exp (ℓ / 8))
    (h_step_53901 : AuxNs5660 ≤ Real.exp (ℓ / 8)) (h_step_40162 : 0 ≤ aux_sym_3199) (h_step_33051 : 0 ≤ aux_sym_4884) (h_step_45969 : 0 ≤ aux_sym_6486) (h_step_52411 : 0 ≤ aux_sym_8380) :
    ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 7) * ℓ ∧
      ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) = Real.exp (((k₁ : ℝ) + 3) * (u * Real.log 2)) ∧
      aux_sym_3199 * aux_sym_6486 * aux_sym_8380 ≤ ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) ∧
      aux_sym_918 * aux_sym_8380 ≤ ((2 ^ (k₁ * u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u) : ℕ) : ℝ) * AuxNs5660 ≤ ((2 ^ (k₁ * u + u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u + u) : ℕ) : ℝ) * AuxNs5660 ≤ ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * aux_sym_4884 * aux_sym_6486 * aux_sym_8380 ≤ ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_52531 : 0 ≤ (u : ℝ) * Real.log 2 := by positivity
  have aux_sym_5406 : ∀ j : ℕ, ((2 ^ j : ℕ) : ℝ) = Real.exp (j * Real.log 2) := fun j => by
    push_cast; exact exp_log_eq_lem_10 j
  have h_step_37854 : 0 ≤ A := by rw [hA]; linarith [abs_nonneg aux_sym_2031]
  have h_step_54914 : A * ℓ ≤ k₁ * (u * Real.log 2) := mul_le_mul aux_sym_6640 hu1 h_step_6812 (Nat.cast_nonneg _)
  have h_step_10265 : ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 7) * ℓ := by
    have h1 : ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 4) * (ℓ + Real.log 2) :=
      mul_le_mul (by linarith) hu2 h_step_52531 (by linarith)
    nlinarith
  have aux_sym_3331 : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) = Real.exp (((k₁ : ℝ) + 3) * (u * Real.log 2)) := by
    rw [aux_sym_5406]; congr 1; push_cast; ring
  have hE : ∀ (j : ℕ) (t : ℝ), t ≤ u * Real.log 2 →
      ((2 ^ j : ℕ) : ℝ) * Real.exp t ≤ ((2 ^ (j + u) : ℕ) : ℝ) := by
    intro j t ht
    rw [aux_sym_5406, aux_sym_5406, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  refine ⟨h_step_10265, aux_sym_3331, ?_, ?_, ?_, ?_, ?_⟩
  · rw [aux_sym_3331]
    have h1 : (2 + 2 * h_step_18415) * ℓ + ℓ / 8 + ℓ / 8 ≤ (A + 3) * ℓ := by rw [hA]; nlinarith [abs_nonneg aux_sym_2031]
    have h2 : (A + 3) * ℓ ≤ ((k₁ : ℝ) + 3) * (u * Real.log 2) := mul_le_mul (by linarith) hu1 h_step_6812 (by linarith)
    calc aux_sym_3199 * aux_sym_6486 * aux_sym_8380 ≤ Real.exp ((2 + 2 * h_step_18415) * ℓ) * Real.exp (ℓ / 8) * Real.exp (ℓ / 8) :=
          mul_le_mul (mul_le_mul hP2 h_step_21208 h_step_45969 (Real.exp_pos _).le) aux_sym_4786 h_step_52411 (by positivity)
      _ = Real.exp ((2 + 2 * h_step_18415) * ℓ + ℓ / 8 + ℓ / 8) := by simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · rw [aux_sym_5406]
    have h1 : (1 + h_step_18415) * ℓ + ℓ / 8 ≤ A * ℓ := by rw [hA]; nlinarith [abs_nonneg aux_sym_2031]
    calc aux_sym_918 * aux_sym_8380 ≤ Real.exp ((1 + h_step_18415) * ℓ) * Real.exp (ℓ / 8) :=
          mul_le_mul hP1 aux_sym_4786 h_step_52411 (Real.exp_pos _).le
      _ = Real.exp ((1 + h_step_18415) * ℓ + ℓ / 8) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast; linarith)
  · exact (mul_le_mul_of_nonneg_left h_step_53901 (by positivity)).trans (hE _ _ (by linarith))
  · exact (mul_le_mul_of_nonneg_left h_step_53901 (by positivity)).trans (hE _ _ (by linarith))
  · have e : k₁ * u + u + 2 * u = (k₁ * u + u + u) + u := by ring
    rw [e]
    have h2 : aux_sym_4884 * aux_sym_6486 * aux_sym_8380 ≤ Real.exp (ℓ / 8 + ℓ / 8 + ℓ / 8) := by
      rw [Real.exp_add, Real.exp_add]
      exact mul_le_mul (mul_le_mul h_step_8187 h_step_21208 h_step_45969 (Real.exp_pos _).le) aux_sym_4786 h_step_52411 (by positivity)
    calc ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * aux_sym_4884 * aux_sym_6486 * aux_sym_8380 =
          ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * (aux_sym_4884 * aux_sym_6486 * aux_sym_8380) := by ring
      _ ≤ ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * Real.exp (ℓ / 8 + ℓ / 8 + ℓ / 8) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := hE _ _ (by linarith)

theorem exp_le_lem_98 {A ℓ aux_sym_7106 aux_sym_4884 aux_sym_6486 H s h_step_18226 : ℝ} (h_step_37854 : 0 ≤ A) (h_step_6812 : 0 ≤ ℓ) (aux_sym_3331 : aux_sym_7106 ≤ Real.exp ((A + 7) * ℓ))
    (h_step_8187 : aux_sym_4884 ≤ Real.exp (ℓ / 8)) (h_step_21208 : aux_sym_6486 ≤ Real.exp (ℓ / 8)) (hH : H ≤ Real.exp h_step_18226)
    (h_step_33051 : 0 ≤ aux_sym_4884) (h_step_45969 : 0 ≤ aux_sym_6486) (h_step_8519 : 0 ≤ H) (hs : (A + 8) * ℓ ≤ s * h_step_18226) (h_step_22339 : h_step_18226 ≤ s * h_step_18226) :
    aux_sym_7106 * aux_sym_4884 * aux_sym_6486 * H ≤ Real.exp (3 * s * h_step_18226) := by
  have h1 : aux_sym_7106 * aux_sym_4884 * aux_sym_6486 * H ≤ Real.exp ((A + 7) * ℓ) * Real.exp (ℓ / 8) * Real.exp (ℓ / 8) * Real.exp h_step_18226 :=
    mul_le_mul (mul_le_mul (mul_le_mul aux_sym_3331 h_step_8187 h_step_33051 (Real.exp_pos _).le) h_step_21208 h_step_45969 (by positivity)) hH h_step_8519
      (by positivity)
  refine h1.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)

end aux_sym_10207.Base.ExpLogNs4
