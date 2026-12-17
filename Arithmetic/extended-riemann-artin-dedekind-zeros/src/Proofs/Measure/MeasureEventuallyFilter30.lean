module
public import Proofs.Measure.MeasureLogSqrt5
public import Proofs.Measure.MeasurePrimeExpLe2
public import Proofs.Metric.DistExpNnreal2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs4777
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

namespace AuxNs6625

theorem aux_lem_24654 {c c' ce : ℕ} {B x h : ℝ} {s : AuxStruct286} (hs : AuxNs1948 c B x s h) (hx : 1 ≤ x) (hcc : c' ≤ c)
    (hh : 1 ≤ h) (h0 : 0 < (s.T ^ ce)⁻¹) (h1 : (s.T ^ ce)⁻¹ ≤ 1 / s.T)
    (h2 : s.τ ≤ ((s.T ^ ce)⁻¹ / s.T) ^ 4) (h3 : (s.G / (s.T ^ ce)⁻¹) ^ 20 ≤ s.ω.Λ)
    (h_step_53543 : s.T * h⁻¹ ≤ s.τ) :
    LogStruct9 ce c' B x (s.aux_decl_525 (s.T ^ ce)⁻¹ h0 h1 h2 h3) h := by
  have aux_sym_9572 : (1 : ℝ) ≤ s.T := by linarith [s.aux_sym_5686]
  have aux_sym_4939 : (1 : ℝ) ≤ s.G := by linarith [s.aux_sym_5686, s.aux_sym_10381]
  have h_step_36435 : (1 : ℝ) ≤ h * s.T := one_le_mul_of_one_le_of_one_le hh aux_sym_9572
  have h_step_13241 : s.T ^ c' ≤ s.T ^ c := pow_le_pow_right₀ aux_sym_9572 hcc
  have h_step_41466 : 0 < s.T ^ c' := by positivity
  exact
    { aux_sym_5686 := (pow_le_pow_right₀ hx hcc).trans hs.aux_sym_5686
      aux_sym_9024 := hs.aux_sym_9024
      fld_2017 := hs.fld_2017
      fld_2143 := h_step_13241.trans hs.fld_2143
      aux_sym_4805 := (pow_le_pow_right₀ h_step_36435 hcc).trans hs.aux_sym_4805
      fld_1990 := (pow_le_pow_right₀ h_step_36435 hcc).trans hs.fld_1990
      fld_1650 := hs.fld_1650
      thin := fun P hP => by
        obtain ⟨ha, hb⟩ := hs.thin P hP
        refine ⟨ha, hb.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
        have hinv := inv_anti₀ h_step_41466 h_step_13241
        show (1 : ℝ) + (s.T ^ c)⁻¹ ≤ 1 + (s.T ^ c')⁻¹
        linarith
      aux_sym_3345 := hs.aux_sym_3345
      log_fld_51 := hs.log_fld_51
      fld_2759 := (pow_le_pow_right₀ h_step_36435 hcc).trans hs.fld_2759
      fld_1383 := (pow_le_pow_right₀ aux_sym_4939 hcc).trans hs.fld_1383
      aux_sym_3761 := rfl
      fld_2550 := h_step_53543 }

end AuxNs6625

theorem exp_log_le_lem_9 (hH : expNnrealDef_4) : ∃ h_step_47002 : ℕ, ∀ ce : ℕ, h_step_47002 ≤ ce → ∃ cS c₁ : ℕ,
    ∀ (aux_sym_10316 aux_sym_9789 K : ℕ), aux_sym_9789 ≤ ce → ∀ (ϑ h₀ a aux_sym_2996 : ℝ), 0 < ϑ → (K * aux_sym_9789 + 1 : ℝ) ≤ h₀ →
    ∀ aux_sym_5078 : ℕ, c₁ * (ce + aux_sym_10316 + aux_sym_9789 + cS + K + ⌈a⌉₊ + ⌈aux_sym_2996⌉₊ + ⌈h₀⌉₊ + 1) ≤ aux_sym_5078 →
    ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : AuxNs1686) (sc : AuxStruct286) (h : ℝ), AuxStruct10 aux_sym_5078 B x sc h → ∀ k₀ : ℤ, 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
    ∃ sc' : AuxStruct286, sc'.n = n ∧ sc'.T = sc.T ∧ sc'.Y = sc.Y ∧ sc'.e = (sc.T ^ ce)⁻¹ ∧ aux_sym_7357.auxDef_12108 sc' ∧
      (∀ c : ℕ, c ≤ aux_sym_10316 → LogStruct9 ce c B x sc' (h * Real.exp (-(k₀ * η)))) ∧
      x ^ aux_sym_5078 ≤ sc.T ∧ 0 < Real.log sc.Y ∧ Real.log sc.T ≤ Real.log sc.Y ∧ Real.log sc.Y ≤ B * Real.log x ∧
      (∀ c : ℕ, c ≤ aux_sym_9789 → ∀ Θ : ℝ, (n : ℝ) ^ 4 ≤ Θ → Θ ≤ x ^ K → ∀ M : ℕ, (M : ℝ) ≤ x ^ aux_sym_2996 →
        aux_sym_6649 c Θ sc' (h * Real.exp (-(k₀ * η))) η M) ∧
      logDef_103 w sc' (h * Real.exp (-(k₀ * η))) η cS ∧
      ∀ (q : ℕ) [NeZero q] (p : ℕ → ℝ → ℝ≥0), AuxNs5949 n p → ∀ J : w.AuxNs3805 sc q p,
        ∃ J' : w.AuxNs3805 sc' q p, J'.Y = J.Y := by
  obtain ⟨h_step_35748, hS⟩ := exp_log_le_lem_124 hH
  refine ⟨max h_step_35748 20, fun ce hce => ?_⟩
  have h_step_37108 : h_step_35748 ≤ ce := le_trans (le_max_left _ _) hce
  have h_step_12304 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  obtain ⟨cS, h_step_13127⟩ := hS ce h_step_37108
  refine ⟨cS, 2000, fun aux_sym_10316 aux_sym_9789 K h_step_34580 ϑ h₀ a aux_sym_2996 aux_sym_4395 hh₀ aux_sym_5078 h_step_36346 B => ?_⟩
  obtain ⟨h_step_43419, h_step_11649⟩ : ∃ t : ℝ, t = min ϑ (1 / 20) := ⟨_, rfl⟩
  have h_step_54480 : 0 < h_step_43419 := by rw [h_step_11649]; exact lt_min aux_sym_4395 (by norm_num)
  have h_step_54109 : h_step_43419 ≤ ϑ := by rw [h_step_11649]; exact min_le_left _ _
  have h_step_24228 : h_step_43419 ≤ 1 / 20 := by rw [h_step_11649]; exact min_le_right _ _
  have ev : ∀ᶠ x : ℝ in Filter.atTop, (10 : ℝ) ^ 5000 ≤ x ∧ (|B| + 1) * Real.log x ≤ x ^ h_step_43419 := by
    refine (Filter.eventually_ge_atTop _).and ?_
    have hB : 0 < |B| + 1 := by positivity
    have ho := (isLittleO_log_rpow_atTop h_step_54480).def (c := 1 / (|B| + 1)) (by positivity)
    filter_upwards [ho, Filter.eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    calc (|B| + 1) * Real.log x ≤ (|B| + 1) * (1 / (|B| + 1) * x ^ h_step_43419) := by gcongr
      _ = x ^ h_step_43419 := by field_simp
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨x₀, fun x hx η h_step_21851 h_step_29774 n hn1 hn2 w sc h hs k₀ hk₀ h_step_18159 => ?_⟩
  obtain ⟨h_step_25237, h_step_44548⟩ := hx₀ x hx
  have h_step_32942 : ∀ _u : Unit, (10 : ℝ) ^ 5000 ≤ x := fun _ => h_step_25237
  have h_step_160 : 50 ≤ x := le_trans (le_trans (by norm_num : (50 : ℝ) ≤ 10 ^ 2)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_step_25237
  clear h_step_25237
  have hx1 : 1 ≤ x := le_trans (by norm_num) h_step_160
  have hxpos : 0 < x := lt_of_lt_of_le one_pos hx1
  obtain ⟨c0, rfl⟩ : ∃ c0, aux_sym_5078 = c0 + 1 := ⟨aux_sym_5078 - 1, by omega⟩
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_41466 : 0 < sc.T := by linarith
  have h_step_14262 : x ^ (c0 + 1) ≤ sc.T := hs.aux_sym_5686
  have h_step_43264 : ∀ j : ℕ, j ≤ c0 + 1 → x ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ hx1 hj).trans h_step_14262
  have h_step_50072 : x ≤ sc.T := by simpa using h_step_43264 1 (by omega)
  have hxr : ∀ r : ℝ, r ≤ ((c0 + 1 : ℕ) : ℝ) / 1000 → x ^ r ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro r hr
    have h1 : (x ^ (c0 + 1)) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h_step_14262 (by norm_num)
    have h2 : (x ^ (c0 + 1)) ^ (1 / 1000 : ℝ) = x ^ (((c0 + 1 : ℕ) : ℝ) / 1000) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; ring_nf
    have h3 : x ^ r ≤ x ^ (((c0 + 1 : ℕ) : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le hx1 hr
    linarith
  have hh : sc.T ^ (c0 + 1) ≤ h := hs.fld_2143
  have h_step_36435 : sc.T ≤ h := le_trans (le_self_pow₀ aux_sym_9572 (by omega)) hh
  have h_step_23650 : 1 ≤ h := le_trans aux_sym_9572 h_step_36435
  have h_step_25833 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) h_step_21851
  have h_step_31925 : 0 ≤ (k₀ : ℝ) * η := mul_nonneg (by exact_mod_cast hk₀) h_step_25833.le
  have h_step_3671 : (k₀ : ℝ) * η ≤ 1 := (le_abs_self _).trans h_step_18159
  have h_step_34010 : Real.exp (-(k₀ * η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h_step_6984 : 1 / 3 ≤ Real.exp (-(k₀ * η)) := by
    have h1 : Real.exp (-1) ≤ Real.exp (-(k₀ * η)) := Real.exp_le_exp.2 (by linarith)
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) he1.le
    linarith
  have h_step_54169 : h / 3 ≤ h * Real.exp (-(k₀ * η)) := by
    have := mul_le_mul_of_nonneg_left h_step_6984 (le_trans zero_le_one h_step_23650)
    linarith
  have h_step_37216 : h * Real.exp (-(k₀ * η)) ≤ h := by
    have := mul_le_mul_of_nonneg_left h_step_34010 (le_trans zero_le_one h_step_23650)
    linarith
  have h_step_36031 : 1 ≤ h * Real.exp (-(k₀ * η)) := by linarith
  have aux_sym_1930 : 1 ≤ n := by
    have h0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hn1
    exact Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at h0)
  have h_step_14462 : (1 : ℝ) ≤ n := by exact_mod_cast aux_sym_1930
  have hnx : (n : ℝ) < x := lt_of_le_of_lt hn2 (by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < x) (by norm_num : (0.95 : ℝ) < 1))
  have hnlt : n < sc.n := by
    rw [hs.n_eq]
    have : (n : ℝ) < ⌈x⌉₊ := lt_of_lt_of_le hnx (Nat.le_ceil x)
    exact_mod_cast this
  have hnle : n ≤ sc.n := hnlt.le
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra aux_sym_8036
    rw [Finset.not_nonempty_iff_eq_empty] at aux_sym_8036
    have h1 := sc.ω.aux_sym_7409
    rw [aux_sym_8036, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h_step_7542 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.aux_sym_9979 P hP
  have h_step_344 := (sc.aux_sym_7862 P hP).1
  have h_step_43370 := (sc.aux_sym_7862 P hP).2
  have h_step_10118 : (7 : ℝ) ≤ sc.Y := by linarith
  have h_step_19834 : sc.T ≤ sc.lo := by
    have h1 : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) h_step_23650
    have h2 : h * sc.T ≤ (h * sc.T) ^ (c0 + 1) :=
      le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572) (by omega)
    linarith [hs.aux_sym_4805]
  have h_step_39010 : 0 < Real.log sc.Y := Real.log_pos (by linarith)
  have h_step_53398 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log h_step_41466 (by linarith)
  have h_step_51966 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_step_47462 : Real.log sc.Y ≤ x ^ h_step_43419 := by
    have : B * Real.log x ≤ (|B| + 1) * Real.log x :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) h_step_51966
    linarith [hs.log_fld_51]
  have h_step_808 : x ^ h_step_43419 ≤ n := le_trans (Real.rpow_le_rpow_of_exponent_le hx1 h_step_54109) hn1
  have h_step_3741 : Real.log sc.Y ≤ n := le_trans h_step_47462 h_step_808
  have aux_sym_1982 : (n : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (n : ℝ) * Real.log sc.Y ≤ x ^ (0.95 : ℝ) * x ^ h_step_43419 :=
      mul_le_mul hn2 h_step_47462 h_step_39010.le (by positivity)
    have h2 : x ^ (0.95 : ℝ) * x ^ h_step_43419 ≤ x ^ (1 : ℝ) := by
      rw [← Real.rpow_add hxpos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num at h_step_24228 ⊢; linarith)
    have h_step_9582 : (2000 : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2000 ≤ c0 + 1)
    have h3 := hxr 1 (by linarith)
    rw [Real.rpow_one] at h2 h3
    linarith
  have hD := hs.aux_decl_49 hx1 h_step_54169 h_step_37216 n aux_sym_1930 hnle
  have h0 : 0 < ((sc.auxDef_6434 n aux_sym_1930 hnle).auxDef_13189.T ^ ce)⁻¹ := inv_pos.2 (pow_pos h_step_41466 _)
  have h1 : ((sc.auxDef_6434 n aux_sym_1930 hnle).auxDef_13189.T ^ ce)⁻¹ ≤ 1 / (sc.auxDef_6434 n aux_sym_1930 hnle).auxDef_13189.T := by
    show (sc.T ^ ce)⁻¹ ≤ 1 / sc.T
    rw [one_div]; exact inv_anti₀ h_step_41466 (le_self_pow₀ aux_sym_9572 (by omega))
  have hee : sc.e ≤ (sc.T ^ ce)⁻¹ :=
    hs.aux_sym_2272.trans (inv_anti₀ (pow_pos h_step_41466 _) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
  have h2 : (sc.auxDef_6434 n aux_sym_1930 hnle).auxDef_13189.τ ≤
      (((sc.auxDef_6434 n aux_sym_1930 hnle).auxDef_13189.T ^ ce)⁻¹ / (sc.auxDef_6434 n aux_sym_1930 hnle).auxDef_13189.T) ^ 4 := by
    show sc.τ / 2 / 2 ≤ ((sc.T ^ ce)⁻¹ / sc.T) ^ 4
    have hτ := sc.fld_2523
    have h_step_31128 := sc.aux_sym_3445
    have h4 : (sc.e / sc.T) ^ 4 ≤ ((sc.T ^ ce)⁻¹ / sc.T) ^ 4 :=
      pow_le_pow_left₀ (div_nonneg sc.aux_sym_1729.le h_step_41466.le) (div_le_div_of_nonneg_right hee h_step_41466.le) 4
    linarith
  have h3 : ((sc.auxDef_6434 n aux_sym_1930 hnle).auxDef_13189.G / ((sc.auxDef_6434 n aux_sym_1930 hnle).auxDef_13189.T ^ ce)⁻¹) ^ 20 ≤
      (sc.auxDef_6434 n aux_sym_1930 hnle).auxDef_13189.ω.Λ := by
    show (sc.G / (sc.T ^ ce)⁻¹) ^ 20 ≤ sc.ω.Λ
    have h_step_13020 : sc.T ≤ sc.G := sc.aux_sym_10381
    have aux_sym_4939 : (1 : ℝ) ≤ sc.G := by linarith
    calc (sc.G / (sc.T ^ ce)⁻¹) ^ 20 = (sc.G * sc.T ^ ce) ^ 20 := by rw [div_inv_eq_mul]
      _ ≤ (sc.G * sc.G ^ ce) ^ 20 := by gcongr
      _ = sc.G ^ (20 * (ce + 1)) := by ring
      _ ≤ sc.G ^ (c0 + 1) := pow_le_pow_right₀ aux_sym_4939 (by omega)
      _ ≤ sc.ω.Λ := hs.fld_1383
  have hE : ∀ c : ℕ, c ≤ c0 → LogStruct9 ce c B x ((sc.auxDef_6434 n aux_sym_1930 hnle).auxDef_13189.aux_decl_525 _ h0 h1 h2 h3)
      (h * Real.exp (-(k₀ * η))) := fun c hc => AuxNs6625.aux_lem_24654 hD hx1 hc h_step_36031 h0 h1 h2 h3 (hs.aux_le_lem_7635 h_step_54169)
  have h_step_15874 : aux_sym_7357.auxDef_12108 ((sc.auxDef_6434 n aux_sym_1930 hnle).auxDef_13189.aux_decl_525 _ h0 h1 h2 h3) := by
    refine ⟨by exact le_trans (h_step_32942 ()) h_step_50072, aux_sym_1982, ?_⟩
    show (sc.T ^ ce)⁻¹ ≤ sc.T ^ (-20 : ℝ)
    rw [Real.rpow_neg h_step_41466.le]; norm_cast
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 h_step_12304)
  refine ⟨(sc.auxDef_6434 n aux_sym_1930 hnle).auxDef_13189.aux_decl_525 _ h0 h1 h2 h3, rfl, rfl, rfl, rfl, h_step_15874,
    fun c hc => hE c (by omega), h_step_14262, h_step_39010, h_step_53398, hs.log_fld_51, ?_, ?_, ?_⟩
  · intro c hc Θ h_step_36657 h_step_8675 M hM
    have h_step_7328 := hE c (by omega)
    have h_step_14429 : (n : ℝ) ≤ Θ := le_trans (le_self_pow₀ h_step_14462 (by norm_num) : (n : ℝ) ≤ (n : ℝ) ^ 4) h_step_36657
    have h_step_28855 : 0 < Θ := by linarith
    have h_step_21283 : ((K * aux_sym_9789 : ℕ) : ℝ) + 1 ≤ h₀ := by push_cast; linarith
    have h_step_26445 : K * aux_sym_9789 ≤ ⌈h₀⌉₊ := by
      have : ((K * aux_sym_9789 : ℕ) : ℝ) ≤ ⌈h₀⌉₊ := by linarith [Nat.le_ceil h₀]
      exact_mod_cast this
    have hKc : K * c ≤ K * aux_sym_9789 := Nat.mul_le_mul_left K hc
    have h_step_40319 : K * c ≤ c0 + 1 := by omega
    have h_step_55335 : ((K * c : ℕ) : ℝ) ≤ h₀ := by
      have : ((K * c : ℕ) : ℝ) ≤ ((K * aux_sym_9789 : ℕ) : ℝ) := by exact_mod_cast hKc
      linarith
    refine
      { aux_sym_4140 := h_step_15874
        aux_sym_2272 := ?_
        fld_2017 := h_step_7328.fld_2017
        aux_sym_4805 := h_step_7328.aux_sym_4805
        fld_1990 := h_step_7328.fld_1990
        fld_1650 := h_step_7328.fld_1650
        thin := h_step_7328.thin
        aux_sym_3345 := h_step_7328.aux_sym_3345
        fld_2759 := h_step_7328.fld_2759
        fld_1300 := ?_
        aux_sym_10381 := h_step_7328.fld_2143
        aux_sym_2731 := ?_
        fld_2681 := h_step_25833
        fld_1681 := ?_
        aux_sym_10458 := ?_
        log_fld_49 := ?_
        log_fld_55 := ?_
        fld_2507 := ?_
        fld_2092 := h_step_7328.fld_1383 }
    · show (sc.T ^ ce)⁻¹ ≤ (sc.T ^ c)⁻¹
      exact inv_anti₀ (pow_pos h_step_41466 _) (pow_le_pow_right₀ aux_sym_9572 (by omega))
    · show Θ ^ c ≤ sc.T
      calc Θ ^ c ≤ (x ^ K) ^ c := pow_le_pow_left₀ h_step_28855.le h_step_8675 c
        _ = x ^ (K * c) := by rw [← pow_mul]
        _ ≤ sc.T := h_step_43264 _ h_step_40319
    · show (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
      refine le_trans hM (hxr aux_sym_2996 ?_)
      have h1 : aux_sym_2996 ≤ ⌈aux_sym_2996⌉₊ := Nat.le_ceil aux_sym_2996
      have h2 : ((1000 * ⌈aux_sym_2996⌉₊ : ℕ) : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1000 * ⌈aux_sym_2996⌉₊ ≤ c0 + 1)
      push_cast at h2 ⊢
      linarith
    · show η ≤ Θ ^ (-(c : ℝ))
      calc η ≤ x ^ (-h₀) := h_step_29774
        _ ≤ x ^ (-((K * c : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = (x ^ K) ^ (-(c : ℝ)) := by
          rw [← Real.rpow_natCast x K, ← Real.rpow_mul hxpos.le]; push_cast; ring_nf
        _ ≤ Θ ^ (-(c : ℝ)) := Real.rpow_le_rpow_of_nonpos h_step_28855 h_step_8675 (by simp)
    · show Real.log sc.T ≤ Θ
      linarith
    · show Real.log sc.Y ≤ Θ
      linarith
    · show (n : ℝ) * Real.log sc.Y ≤ Θ
      have h1 := mul_le_mul_of_nonneg_left h_step_3741 (by positivity : (0 : ℝ) ≤ n)
      have h2 : (n : ℝ) * n ≤ (n : ℝ) ^ 4 := by
        calc (n : ℝ) * n = (n : ℝ) ^ 2 := by ring
          _ ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ h_step_14462 (by norm_num)
      linarith
    · show sc.T ^ (-(1 / 2 : ℝ)) ≤ η
      have ha : a ≤ ⌈a⌉₊ := Nat.le_ceil a
      have aux_sym_2090 : ((2 * ⌈a⌉₊ : ℕ) : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * ⌈a⌉₊ ≤ c0 + 1)
      push_cast at aux_sym_2090
      calc sc.T ^ (-(1 / 2 : ℝ)) ≤ (x ^ (c0 + 1)) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h_step_14262 (by norm_num)
        _ = x ^ (-(((c0 + 1 : ℕ) : ℝ) / 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; ring_nf
        _ ≤ x ^ (-a) := Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
        _ ≤ η := h_step_21851
  · intro m hm lo U hlo hU
    have h_step_13080 := hE cS (by omega)
    have h_step_53068 : 1 ≤ h₀ := by
      have : (0 : ℝ) ≤ (K : ℝ) * aux_sym_9789 := by positivity
      linarith
    have h_step_5704 : η ≤ 1 / 50 := by
      calc η ≤ x ^ (-h₀) := h_step_29774
        _ ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x⁻¹ := Real.rpow_neg_one x
        _ ≤ 1 / 50 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_step_160
    have h_step_14704 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
    have aux_sym_9303 : Real.log 1.8 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8); linarith
    have hw0 : (0 : ℤ) ≤ logDef_54 η := Int.ceil_nonneg (div_nonneg h_step_14704.le h_step_25833.le)
    have h_step_46664 : (logDef_54 η : ℝ) < Real.log 1.8 / η + 1 := Int.ceil_lt_add_one _
    have h_step_38330 : (logDef_54 η : ℝ) * η ≤ Real.log 1.8 + η := by
      have := mul_le_mul_of_nonneg_right h_step_46664.le h_step_25833.le
      rw [add_mul, div_mul_cancel₀ _ h_step_25833.ne', one_mul] at this
      exact this
    have h_step_7935 : Real.exp ((logDef_54 η : ℝ) * η) ≤ 4 := by
      have h2 : η ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      calc Real.exp ((logDef_54 η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log 2) := Real.exp_le_exp.2 (by linarith)
        _ = 1.8 * 2 := by rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
        _ ≤ 4 := by norm_num
    have h_step_34246 : η⁻¹ ≤ x ^ a := by
      have := inv_anti₀ (Real.rpow_pos_of_pos hxpos _) h_step_21851
      rwa [Real.rpow_neg hxpos.le, inv_inv] at this
    have h_step_41654 : (logDef_54 η : ℝ) ≤ sc.T := by
      have h1 : x ^ a ≤ x ^ ⌈a⌉₊ := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil a)
      have h2 : x ^ ⌈a⌉₊ + 1 ≤ x ^ (⌈a⌉₊ + 1) := by
        have hp := one_le_pow₀ (M₀ := ℝ) hx1 (n := ⌈a⌉₊)
        have hp2 : x ^ ⌈a⌉₊ * 2 ≤ x ^ ⌈a⌉₊ * x :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        rw [pow_succ]; linarith
      have h3 := h_step_43264 (⌈a⌉₊ + 1) (by omega)
      have h4 : Real.log 1.8 / η ≤ η⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.2 h_step_25833.le) aux_sym_9303
      linarith
    refine h_step_13127 cS le_rfl B x w _ _ η m 0 (logDef_54 η) lo U h_step_13080 h_step_15874 h_step_25833 h_step_5704 hw0 ?_ ?_ ?_ ?_ ?_ hm hlo hU
    · simpa using h_step_7935
    · simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; exact aux_sym_9572
    · simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact hD.fld_2017
    · show Real.exp ((logDef_54 η : ℝ) * η) ≤ sc.T
      linarith
    · push_cast; simp only [sub_zero]; exact h_step_41654
  · intro q _ p hp J
    obtain ⟨aux_sym_6704, hJ1⟩ := J.eq_of_nnreal_lem_451 w n aux_sym_1930 hnlt hp (by linarith)
    obtain ⟨aux_sym_2033, hJ2⟩ := AuxNs1686.AuxNs3805.aux_decl_337 w aux_sym_6704 (sc' := (sc.auxDef_6434 n aux_sym_1930 hnle).auxDef_13189.aux_decl_525 _ h0 h1 h2 h3)
      rfl rfl rfl rfl le_rfl hee le_rfl le_rfl aux_sym_6704.hat
    exact ⟨aux_sym_2033, hJ2.trans hJ1⟩

end aux_sym_10207.AuxNs4777
