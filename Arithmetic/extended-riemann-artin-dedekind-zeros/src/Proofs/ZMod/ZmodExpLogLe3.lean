module

public import Proofs.Measure.MeasureZmodNnreal19

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.ZmodExpNs

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838
theorem log_le_lem_510 {x lo : ℝ} (hx : 1 ≤ x) :
    ∃ Q : ℕ, 0 < Q ∧ x ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ max (Real.log x) lo + Real.log 2 := by
  set M := max x (Real.exp lo) with hM
  have hM1 : 1 ≤ M := le_trans hx (le_max_left _ _)
  have aux_sym_7333 : 0 < M := by linarith
  refine ⟨⌈M⌉₊, Nat.ceil_pos.mpr aux_sym_7333, (le_max_left _ _).trans (Nat.le_ceil _), ?_, ?_⟩
  · have hQ : Real.exp lo ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    have := Real.log_le_log (Real.exp_pos lo) hQ
    rwa [Real.log_exp] at this
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one aux_sym_7333.le
      linarith
    have hc0 : (0 : ℝ) < ⌈M⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr aux_sym_7333
    have h_step_5770 : Real.log M ≤ max (Real.log x) lo := by
      rcases le_total x (Real.exp lo) with h | h
      · rw [hM, max_eq_right h, Real.log_exp]; exact le_max_right _ _
      · rw [hM, max_eq_left h]; exact le_max_left _ _
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log hc0 hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) aux_sym_7333.ne'
      _ ≤ max (Real.log x) lo + Real.log 2 := by linarith

theorem log_le_lem_105 {S₁ s : ℝ} (hS : 10 ^ 9 ≤ S₁) (hs : 0 ≤ s) (aux_sym_4074 : s ^ 2 ≤ S₁) :
    100 * s * Real.log S₁ ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  set u := Real.sqrt S₁ with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have h_step_22072 : u ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have aux_sym_10045 : s ≤ u := by
    have := Real.sqrt_le_sqrt aux_sym_4074
    rwa [Real.sqrt_sq hs] at this
  have hu1 : 31622 ≤ u := by nlinarith
  have aux_sym_5417 : Real.log S₁ = 2 * Real.log u := by
    rw [← h_step_22072, Real.log_pow]; push_cast; ring
  have aux_sym_7560 := Real.log_two_lt_d9
  have hlu : Real.log u ≤ 10 * Real.log 2 + (u / 1024 - 1) := by
    have hu' : 0 < u / 1024 := by positivity
    have h1 := Real.log_le_sub_one_of_pos hu'
    have e : Real.log u = Real.log 1024 + Real.log (u / 1024) := by
      rw [← Real.log_mul (by norm_num) hu'.ne']; congr 1; ring
    have e2 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have h_step_16254 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have h_step_19554 : 400 * Real.log u ≤ u := by linarith
  rw [aux_sym_5417]
  nlinarith [mul_le_mul_of_nonneg_right aux_sym_10045 h_step_16254, mul_le_mul_of_nonneg_left h_step_19554 hu0]

theorem log_le_lem_777 {S₁ h_step_27043 s θ : ℝ} (hS : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ h_step_27043) (hδ1 : h_step_27043 ≤ 1)
    (hs1 : 1 ≤ s) (hsS : s ≤ S₁) (hθ : θ ≤ 1) :
    20 * θ * s * (1 + Real.log (s / h_step_27043)) + 1 ≤ 100 * s * Real.log S₁ := by
  have hS0 : 0 < S₁ := by linarith
  have aux_sym_6035 : 0 < h_step_27043 := lt_of_lt_of_le (by positivity) hδ
  have hs0 : 0 < s := by linarith
  have aux_sym_9303 : 1 ≤ Real.log S₁ := by
    have he : Real.exp 1 ≤ S₁ := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have h_step_52458 : Real.log s ≤ Real.log S₁ := Real.log_le_log hs0 hsS
  have h_step_43836 : -Real.log S₁ ≤ Real.log h_step_27043 := by
    have := Real.log_le_log (by positivity) hδ
    rw [one_div, Real.log_inv] at this
    exact this
  have aux_sym_4289 : Real.log (s / h_step_27043) = Real.log s - Real.log h_step_27043 := Real.log_div hs0.ne' aux_sym_6035.ne'
  have h_step_14704 : 0 ≤ 1 + Real.log (s / h_step_27043) := by
    have h1 : 1 ≤ s / h_step_27043 := (one_le_div aux_sym_6035).mpr (hδ1.trans hs1)
    have := Real.log_nonneg h1
    linarith
  have h_step_8996 : 1 + Real.log (s / h_step_27043) ≤ 1 + 2 * Real.log S₁ := by rw [aux_sym_4289]; linarith
  have h1 : θ * (s * (1 + Real.log (s / h_step_27043))) ≤ s * (1 + Real.log (s / h_step_27043)) := by
    rcases le_total 0 θ with h0 | h0
    · exact mul_le_of_le_one_left (mul_nonneg hs0.le h_step_14704) hθ
    · have : θ * (s * (1 + Real.log (s / h_step_27043))) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (mul_nonneg hs0.le h_step_14704)
      linarith [mul_nonneg hs0.le h_step_14704]
  have h2 : s * (1 + Real.log (s / h_step_27043)) ≤ s * (1 + 2 * Real.log S₁) := mul_le_mul_of_nonneg_left h_step_8996 hs0.le
  have h3 : s ≤ s * Real.log S₁ := le_mul_of_one_le_right hs0.le aux_sym_9303
  have e : 20 * θ * s * (1 + Real.log (s / h_step_27043)) = 20 * (θ * (s * (1 + Real.log (s / h_step_27043)))) := by ring
  have e2 : s * (1 + 2 * Real.log S₁) = s + 2 * (s * Real.log S₁) := by ring
  have aux_sym_7858 : 100 * s * Real.log S₁ = 100 * (s * Real.log S₁) := by ring
  rw [e, aux_sym_7858]
  linarith

theorem of_nnreal_lem_382 {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (h_step_6258 : P.AuxNs149 m k₀ k₁) :
    aux_sym_2427.AuxNs149 (fun j k => min (P j k) θ) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := h_step_6258
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i j hij
    exact min_le_min_right _ (h1 k hij)
  · intro j k
    exact (min_le_left _ _).trans (h2 j k)
  · intro j k hj
    simp only [h3 j k hj]
    exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
  · intro j k aux_sym_8036
    apply h4 j k
    intro h0
    apply aux_sym_8036
    simp only [h0]
    exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))

theorem nnreal_lem_20 {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (h_step_6258 : P.AuxNs149 m k₀ k₁) :
    aux_sym_2427.AuxNs149 (fun j k => (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := h_step_6258
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i j hij
    exact mul_le_mul_of_nonneg_left (add_le_add (h1 k hij) (min_le_min_right _ (h1 k hij))) zero_le
  · intro j k
    have hp := h2 j k
    have hm : min (P j k) θ ≤ 1 := (min_le_left _ _).trans hp
    calc (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ) ≤ 1 / 2 * (1 + 1) := by gcongr
      _ = 1 := by norm_num
  · intro j k hj
    simp [h3 j k hj]
  · intro j k aux_sym_8036
    apply h4 j k
    intro h0
    apply aux_sym_8036
    simp [h0]

theorem eq_of_nnreal_lem_530 (P : aux_sym_2427) (h η : ℝ) (θ : ℝ≥0) :
    aux_sym_2427.aux_sym_3831 (fun j k => P j k - θ) h η = fun j μ => P.aux_sym_3831 h η j μ - θ := by
  funext j μ
  simp only [aux_sym_2427.aux_sym_3831]
  split_ifs
  · rfl
  · exact (zero_tsub θ).symm

theorem eq_of_nnreal_lem_362 (P : aux_sym_2427) (h η : ℝ) (θ : ℝ≥0) :
    aux_sym_2427.aux_sym_3831 (fun j k => min (P j k) θ) h η = fun j μ => min (P.aux_sym_3831 h η j μ) θ := by
  funext j μ
  simp only [aux_sym_2427.aux_sym_3831]
  split_ifs
  · rfl
  · exact (min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))).symm

theorem nnreal_lem_54 (P : aux_sym_2427) (h η : ℝ) (θ : ℝ≥0) :
    aux_sym_2427.aux_sym_3831 (fun j k => (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ)) h η =
      (1 / 2 : ℝ≥0) • (P.aux_sym_3831 h η + fun j μ => min (P.aux_sym_3831 h η j μ) θ) := by
  funext j μ
  simp only [aux_sym_2427.aux_sym_3831, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs
  · rfl
  · simp

theorem aux_le_lem_3757 {sc : AuxStruct286} (aux_sym_9572 : 1 ≤ sc.T) {i j : ℕ} (hij : i ≤ j) : aux_sym_7357.aux_decl_302 sc i ≤ aux_sym_7357.aux_decl_302 sc j := by
  unfold aux_sym_7357.aux_decl_302
  apply Real.rpow_le_rpow_of_exponent_le aux_sym_9572
  have : (1 / 3 : ℝ) ^ j ≤ (1 / 3) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  linarith

theorem log_card_le_lem_48 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {z : ℝ}
    (hqz : ∀ α, Real.log (q α) ≤ z) : Real.log (Fintype.card (aux_sym_10207.aux_sym_5838.Box q)) ≤ Fintype.card σ * z := by
  have hpos : ∀ α, (q α : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (q α)
  simp only [aux_sym_10207.aux_sym_5838.Box, Fintype.card_pi, ZMod.card]
  push_cast
  rw [Real.log_prod (fun α _ => hpos α)]
  calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hqz α
    _ = Fintype.card σ * z := by simp

theorem aux_le_lem_4411 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) : aux_sym_7357.aux_decl_302 sc 3 + aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 5 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h13 : aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 3 := aux_le_lem_3757 aux_sym_9572 (by norm_num)
  set x := sc.T ^ ((8 : ℝ) / 243) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : 2 ≤ x := by
    have h_step_23563 : x ^ (243 : ℕ) = sc.T ^ (8 : ℕ) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
    by_contra h_step_14694
    have hlt : x < 2 := lt_of_not_ge h_step_14694
    have h1 : x ^ (243 : ℕ) < 2 ^ (243 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : sc.T ≤ sc.T ^ (8 : ℕ) := le_self_pow₀ aux_sym_9572 (by norm_num)
    have h3 : (2 : ℝ) ^ (243 : ℕ) ≤ 10 ^ 5000 :=
      calc (2 : ℝ) ^ (243 : ℕ) ≤ 10 ^ (243 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h4 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
    have h5 : sc.T ^ (8 : ℕ) < sc.T ^ (8 : ℕ) :=
      calc sc.T ^ (8 : ℕ) = x ^ (243 : ℕ) := h_step_23563.symm
        _ < 2 ^ (243 : ℕ) := h1
        _ ≤ 10 ^ 5000 := h3
        _ ≤ sc.T := h4
        _ ≤ sc.T ^ (8 : ℕ) := h2
    exact lt_irrefl _ h5
  have aux_sym_6595 : aux_sym_7357.aux_decl_302 sc 5 = x * aux_sym_7357.aux_decl_302 sc 3 := by
    unfold aux_sym_7357.aux_decl_302
    rw [hx, ← Real.rpow_add aux_sym_4786]
    norm_num
  have h3 : 0 ≤ aux_sym_7357.aux_decl_302 sc 3 := by unfold aux_sym_7357.aux_decl_302; positivity
  rw [aux_sym_6595]
  nlinarith

end aux_sym_10207.ZmodExpNs
