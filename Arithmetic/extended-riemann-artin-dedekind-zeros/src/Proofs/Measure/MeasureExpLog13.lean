module
public import Proofs.Measure.MeasureLogSqrt5
public import Proofs.Measure.MeasureExpLog4
public import Proofs.General.SqrtLe3
public import Proofs.Measure.MeasureZmodDistExists
public import Proofs.Measure.MeasureDistExpLe3
public import Proofs.Finset.LogNnrealFinsetLe5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs4777.AuxNs6307
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs4777 aux_sym_10207.AuxNs4777.AuxNs4210

def expLogSqrtDef_2 : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS aux_sym_5078 : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ aux_sym_5078 → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : AuxNs1686) (sc sc' : AuxStruct286) (h : ℝ) (k₀ : ℤ), AuxStruct10 aux_sym_5078 B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → aux_sym_7357.auxDef_12108 sc' →
      LogStruct9 ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → logDef_103 w sc' (h * Real.exp (-(k₀ * η))) η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ aux_sym_991 cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → AuxNs6111 η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ aux_sym_991 → (2 : ℝ) ^ aux_sym_991 ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      logCardSumDef_2 (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (auxDef_4550 e₀ aux_sym_991) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      sqrtCardDef_2 w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (auxDef_4550 e₀ aux_sym_991) E ρ o ε →
      ∃ D₁ R₁ o₁ ε₁ : ℝ, D₁ ≤ D ∧ R₁ ≤ R ∧ 0 ≤ ε₁ ∧
        o₁ + (ε₁ + (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) / Real.sqrt sc'.T) *
              Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) +
            2 * (Fintype.card (Fin N × Fin n × Fin M') : ℝ) / sc'.T ≤
          x ^ (-A) * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ∧
        Nonempty (AuxStruct23 w sc' (h * Real.exp (-(k₀ * η))) η
          (fun β : Fin N × Fin r × Fin M' => aux_sym_2427.aux_decl_583 fun k => g β.1 k - β.2.1) (fun _ => q) D₁ R₁ o₁ ε₁)

set_option maxHeartbeats 800000 in
theorem aux_lem_17629 : expLogSqrtDef_2 := by
  obtain ⟨cd, h_step_31071⟩ := log_sqrt_le_lem_63
  obtain ⟨cr, hres⟩ := log_sqrt_le_lem_53
  refine ⟨cd + cr + 10000, fun c₄ hc₄ A a₄ ce cS aux_sym_5078 hce h_step_36346 B => ⟨100 * (|B| + cd + cr + 100), ?_⟩⟩
  intro x hx η h_step_25833 h_step_21851 n hn1 hnx w sc sc' h k₀ h_step_10179 hk₀ h_step_18159 hn' hT' hY' aux_sym_7719 h_step_15874 h_step_19846 hsup q _ aux_sym_5010 hq3
    r N M' g e₀ aux_sym_991 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_step_38639 hg aux_sym_5417 h_step_12349 h_step_34357 h_step_4308 aux_sym_4735 h_step_22640 h_step_36804 h_step_6475 h_step_6791 hε0 aux_sym_3785
    hD hR st
  rw [← hT'] at aux_sym_5417 h_step_12349 h_step_34357 h_step_6791
  have h_step_4604 : x ^ aux_sym_5078 ≤ sc'.T := by rw [hT']; exact h_step_10179.aux_sym_5686
  have h_step_12536 : (10 : ℝ) ^ 12 ≤ sc'.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h_step_15874.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc'.T := le_trans (by norm_num) h_step_12536
  have aux_sym_4786 : (0 : ℝ) < sc'.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_11547 : 0 ≤ (k₀ : ℝ) * η := mul_nonneg (by exact_mod_cast hk₀) h_step_25833.le
  have h_step_34010 : Real.exp (-(k₀ * η)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h_step_6656 : 1 ≤ h * Real.exp (-(k₀ * η)) := le_trans (one_le_pow₀ aux_sym_9572) h_step_19846.fld_2143
  have h_step_34179 : h * Real.exp (-(k₀ * η)) ≤ h := by
    have h_step_7459 : 0 < h := by
      by_contra hc
      have hc' := not_lt.mp hc
      nlinarith [Real.exp_pos (-(k₀ * η))]
    calc h * Real.exp (-(k₀ * η)) ≤ h * 1 := mul_le_mul_of_nonneg_left h_step_34010 h_step_7459.le
      _ = h := mul_one h
  generalize hH : h * Real.exp (-(k₀ * η)) = H at st h_step_19846 hsup hD h_step_34179 h_step_6656
  have hB0 := abs_nonneg B
  have h_step_6707 : (0 : ℝ) ≤ cd := Nat.cast_nonneg _
  have h_step_20444 : (0 : ℝ) ≤ cr := Nat.cast_nonneg _
  have hx0 : 10000 + 100 * |B| + 100 * ((cd : ℝ) + cr) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have aux_sym_5024 : ∀ k : ℕ, 100 * x ^ k ≤ x ^ k * x := fun k => by
    have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ x by linarith) (pow_nonneg hxpos.le k)
    linarith
  have h_step_43167 : 100 * |B| ≤ x := by linarith
  have h_step_29558 : 100 * ((cd : ℝ) + cr) ≤ x := by linarith
  have h_step_17829 : x ^ c₄ ≤ sc'.T := h_step_19846.aux_sym_5686
  have hHT : sc'.T ^ c₄ ≤ H := h_step_19846.fld_2143
  have h_step_47213 := aux_sym_10207.AuxNs259.log_le_lem_211 h_step_19846 hxpos
  have h_step_4546 : (1 : ℝ) ≤ c₄ := by exact_mod_cast (by omega : 1 ≤ c₄)
  have h_step_28176 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have h_step_45373 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_step_10558 : sc'.T ≤ H * sc'.T := le_mul_of_one_le_left aux_sym_4786.le h_step_6656
  have h_step_34713 : 1 ≤ H * sc'.T := aux_sym_9572.trans h_step_10558
  have h_step_54785 : 0 ≤ Real.log (H * sc'.T) := Real.log_nonneg h_step_34713
  have h_step_24503 : B * Real.log x ≤ |B| * x :=
    (mul_le_mul_of_nonneg_right (le_abs_self B) h_step_45373).trans (mul_le_mul_of_nonneg_left h_step_28176 hB0)
  have h_step_14662 : Real.log (H * sc'.T) ≤ |B| * x := by
    have := mul_le_mul_of_nonneg_right h_step_4546 h_step_54785
    linarith
  have h_step_10252 : 0 ≤ Real.log sc'.T := Real.log_nonneg aux_sym_9572
  have h_step_15253 : Real.log sc'.T ≤ |B| * x := (Real.log_le_log aux_sym_4786 h_step_10558).trans h_step_14662
  have h_step_44595 : 30 * (|B| * x) ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_right (show 30 * |B| ≤ x by linarith) hxpos.le
    linarith
  have h_step_42261 : sc'.T ^ 14 ≤ H := le_trans (pow_le_pow_right₀ aux_sym_9572 (show 14 ≤ c₄ by omega)) hHT
  have h_step_21179 : 10000 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) ≤ aux_sym_5078 := le_trans (Nat.mul_le_mul (by omega) (by omega)) h_step_36346
  have hu : x ^ (10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1)) ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    have := aux_le_lem_5235 hx1 aux_sym_4786 _ 1000 (by norm_num)
      (le_trans (pow_le_pow_right₀ hx1 (show 10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) * 1000 ≤ aux_sym_5078 by omega)) h_step_4604)
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = 1 / 1000 by norm_num] at this
  have hw : x ^ (⌈A⌉₊ + ⌈a₄⌉₊ + 6) ≤ sc'.T ^ (1 / 243 : ℝ) := by
    have := aux_le_lem_5235 hx1 aux_sym_4786 _ 243 (by norm_num)
      (le_trans (pow_le_pow_right₀ hx1 (show (⌈A⌉₊ + ⌈a₄⌉₊ + 6) * 243 ≤ aux_sym_5078 by omega)) h_step_4604)
    rwa [show ((243 : ℕ) : ℝ)⁻¹ = 1 / 243 by norm_num] at this
  have h_step_38481 : (1 : ℝ) ≤ x ^ ⌈a₄⌉₊ := one_le_pow₀ hx1
  have hua : x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ * x ^ 9 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    rw [← pow_add, ← pow_add]
    exact le_trans (pow_le_pow_right₀ hx1 (show ⌈a₄⌉₊ + ⌈a₄⌉₊ + 9 ≤ 10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) by omega)) hu
  have h_step_40482 : 1 ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ := one_le_mul_of_one_le_of_one_le h_step_38481 h_step_38481
  have aux_sym_3111 : x ^ 9 ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ * x ^ 9 := le_mul_of_one_le_left (by positivity) h_step_40482
  have hu0 : 0 ≤ sc'.T ^ (1 / 1000 : ℝ) := by positivity
  have h_step_3958 : 3 * sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := aux_le_lem_2111 aux_sym_4786 (by
    linarith [aux_sym_5024 1, aux_sym_5024 2, pow_le_pow_right₀ hx1 (show 2 ≤ 9 by norm_num)])
  have h_step_5741 : (1 : ℝ) ≤ ((N * M' : ℕ) : ℝ) := by exact_mod_cast (by simpa using Nat.mul_le_mul hN hM' : 1 ≤ N * M')
  have h_step_5195 : x ^ a₄ ≤ x ^ ⌈a₄⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil a₄)
  have hX1 : (1 : ℝ) ≤ x ^ a₄ := h_step_5741.trans hNM
  have h_step_5942 : (n : ℝ) ≤ x :=
    hnx.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.95 : ℝ) ≤ 1)).trans (Real.rpow_one x).le)
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
  have h_step_39528 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have h_step_14462 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h_step_2206 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) = ((N * M' : ℕ) : ℝ) * ((r : ℝ) + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_step_10211 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * r := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_step_33511 : (Fintype.card (Fin N × Fin n × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * n := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hcF : (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) ≤ ((N * M' : ℕ) : ℝ) * n := by
    have h1 : ((n - r : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n r
    have h2 : (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * ((n - r : ℕ) : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h_step_52860 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ x ^ a₄ * (2 * x) := by
    rw [h_step_2206]
    exact mul_le_mul hNM (by linarith) (by positivity) (by positivity)
  have h_step_43696 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ x ^ ⌈a₄⌉₊ * (2 * x) :=
    h_step_52860.trans (mul_le_mul_of_nonneg_right h_step_5195 (by positivity))
  have h_step_55871 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) ≤ Fintype.card ((Fin N × Fin M') × Fin (r + 1)) := by
    rw [h_step_2206, h_step_10211]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_step_11427 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) ≤ x ^ a₄ * x := by
    rw [h_step_10211]
    exact mul_le_mul hNM (hrn.trans h_step_5942) (by positivity) (by positivity)
  have h_step_24565 : (1 : ℝ) ≤ Fintype.card (Fin N × Fin r × Fin M') := by
    rw [h_step_10211]
    exact one_le_mul_of_one_le_of_one_le h_step_5741 h_step_39528
  have h_step_7447 : (1 : ℝ) ≤ Fintype.card (Fin N × Fin n × Fin M') := by
    rw [h_step_33511]
    exact one_le_mul_of_one_le_of_one_le h_step_5741 h_step_14462
  have h_step_12193 : (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ≤ x ^ ⌈a₄⌉₊ * x := by
    rw [h_step_33511]
    exact mul_le_mul (hNM.trans h_step_5195) h_step_5942 (by positivity) (by positivity)
  have hsq : ∀ y : ℝ, 1 ≤ y → Real.sqrt y ≤ y := fun y hy =>
    (Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ y); linarith)).trans
      (Real.sqrt_sq (by linarith)).le
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_24669 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have h_step_20083 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have h_step_35020 : Real.log 5 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have h_step_2346 : Real.log q + 10 * Real.log sc'.T ≤ (aux_sym_991 : ℝ) * Real.log 2 := by
    have := Real.log_le_log (by positivity) h_step_12349
    rw [Real.log_mul aux_sym_2439.ne' (by positivity), Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have h_step_15054 : (aux_sym_991 : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log q + 10 * Real.log sc'.T := by
    have := Real.log_le_log (by positivity) h_step_34357
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) aux_sym_2439.ne', Real.log_pow,
      Real.log_pow] at this
    push_cast at this
    linarith
  push_cast at aux_sym_5417
  have h_step_50977 : 0 ≤ (cF : ℝ) * Real.log sc'.T := mul_nonneg (Nat.cast_nonneg _) h_step_10252
  have h_step_47883 : (0 : ℝ) ≤ e₀ := Nat.cast_nonneg _
  have h_step_38978 : (e₀ : ℝ) * Real.log 2 ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_left h_step_24669.le h_step_47883
    linarith
  have h_step_47524 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ (e₀ : ℝ) * Real.log 2 := by linarith
  have h_step_7853 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ x ^ 2 := h_step_47524.trans h_step_38978
  have h_step_12526 : (cS : ℝ) * Real.log sc'.T ≤ x ^ 2 := by
    have : 0 ≤ (r : ℝ) * Real.log 5 := mul_nonneg (Nat.cast_nonneg _) h_step_20083
    linarith
  have hlm : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (aux_sym_7643 r (auxDef_4550 e₀ aux_sym_991) α) =
      ((auxDef_4550 e₀ aux_sym_991 α.2 : ℕ) : ℝ) * Real.log 2 := by
    intro α
    unfold aux_sym_7643
    push_cast
    exact Real.log_pow _ _
  have h_step_19831 := aux_sym_5024 2
  have hx12 := aux_sym_5024 1
  have h_step_33420 := aux_sym_5024 3
  have h_step_50061 : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (aux_sym_7643 r (auxDef_4550 e₀ aux_sym_991) α) ≤ 2 * x ^ 3 := by
    intro α
    rw [hlm]
    unfold auxDef_4550
    split_ifs
    · linarith [pow_nonneg hxpos.le 2]
    · linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have h_step_46997 : ∀ α : (Fin N × Fin M') × Fin (r + 1),
      (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ Real.log (aux_sym_7643 r (auxDef_4550 e₀ aux_sym_991) α) := by
    intro α
    rw [hlm]
    unfold auxDef_4550
    split_ifs
    · exact h_step_47524
    · linarith
  have hqz : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (aux_sym_7643 r (auxDef_4550 e₀ aux_sym_991) α) ≤ x ^ 4 :=
    fun α => (h_step_50061 α).trans (by linarith [pow_nonneg hxpos.le 3])
  have aux_sym_10234 : (1 : ℝ) ≤ x ^ 4 := one_le_pow₀ hx1
  have h_step_2326 : max (Real.log sc'.Y) 0 ≤ |B| * x := max_le (h_step_19846.log_fld_51.trans h_step_24503) (by positivity)
  have h_step_54627 : ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 ≤ x ^ 3 := by
    have h1 : ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 ≤ (3 * x) * (|B| * x) :=
      mul_le_mul (by linarith) h_step_2326 (le_max_right _ _) (by positivity)
    have h2 : 3 * |B| * x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hlo : ((sc'.n : ℝ) + 2) * Real.log sc'.Y + cS * Real.log sc'.T ≤
      ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 + cS * Real.log sc'.T := by
    rw [hn']
    have h1 : ((n : ℝ) + 2) * Real.log sc'.Y ≤ ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have h2 : 0 ≤ (r : ℝ) * Real.log 5 := mul_nonneg (Nat.cast_nonneg _) h_step_20083
    linarith
  have h_step_20957 : 100 * x ^ 3 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    linarith [aux_sym_5024 4, aux_sym_5024 5, aux_sym_5024 6, aux_sym_5024 7, aux_sym_5024 8, pow_nonneg hxpos.le 3, pow_nonneg hxpos.le 4, pow_nonneg hxpos.le 5, pow_nonneg hxpos.le 6,
      pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
  have h_step_30880 : x ^ 2 ≤ sc'.T := by linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hUT : sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T ≤ sc'.T / 4 := by
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hsupp := hsup r (by omega) (((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 +
    cS * Real.log sc'.T) (sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T) hlo hUT
  have h_step_39840 : ∀ c : ℕ, c ≤ ce → sc'.e ≤ (sc'.T ^ c)⁻¹ := fun c hc => by
    rw [aux_sym_7719, ← hT']
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hc)
  have hed : sc'.e ≤ (sc'.T ^ cd)⁻¹ := h_step_39840 cd (by omega)
  have aux_sym_3326 : sc'.e ≤ (sc'.T ^ cr)⁻¹ := h_step_39840 cr (by omega)
  have h_step_6258 : ∀ α : (Fin N × Fin M') × Fin (r + 1), (auxDef_4878 r (fun α : Fin N × Fin M' => g α.1) α).AuxNs149 r 0 (logDef_54 η) :=
    aux_lem_29396 h_step_25833 (fun ℓ k hk => h_step_38639 ℓ.1 k hk) (fun ℓ k => hg ℓ.1 k)
  have h_step_46868 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ 2 * x ^ ⌈a₄⌉₊ * x ^ 5 := by
    have := mul_le_mul_of_nonneg_right h_step_43696 (by positivity : (0 : ℝ) ≤ x ^ 4)
    linarith
  have h_step_14702 : 2 * x ^ 5 ≤ x ^ 9 := by
    linarith [aux_sym_5024 5, aux_sym_5024 6, aux_sym_5024 7, aux_sym_5024 8, pow_nonneg hxpos.le 5, pow_nonneg hxpos.le 6, pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
  have h_step_42070 : x ^ ⌈a₄⌉₊ * x ^ 9 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hua
    have := mul_le_mul_of_nonneg_right h_step_38481 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊ * x ^ 9)
    linarith
  have hcz : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    refine h_step_46868.trans (le_trans ?_ h_step_42070)
    have := mul_le_mul_of_nonneg_left h_step_14702 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊)
    linarith
  have h_step_33661 : sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := by linarith
  have h_step_29240 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ sc'.T := hcz.trans h_step_33661
  have h_step_27362 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) * x ^ 4 ≤ sc'.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right h_step_55871 (by positivity)) hcz
  have h_step_48609 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) * x ^ 4 ≤ sc'.T := h_step_27362.trans h_step_33661
  have h_step_4520 : AuxStruct74 ((H * sc'.T) ^ 2) sc'.T (1 / sc'.T) :=
    aux_lem_23859 h_step_12536 (le_trans (pow_le_pow_right₀ aux_sym_9572 (show 3 ≤ c₄ by omega)) hHT)
      (le_trans (pow_le_pow_right₀ h_step_34713 (show 280 ≤ c₄ by omega)) h_step_19846.fld_1990)
  have h_step_19038 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    have hs1 : (1 : ℝ) ≤ Fintype.card ((Fin N × Fin M') × Fin (r + 1)) := h_step_24565.trans h_step_55871
    have h1 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤
        x ^ ⌈a₄⌉₊ * (x ^ ⌈a₄⌉₊ * (2 * x)) :=
      mul_le_mul (h_step_36804.trans h_step_5195) ((hsq _ hs1).trans h_step_43696) (Real.sqrt_nonneg _) (by positivity)
    refine h1.trans (le_trans ?_ hua)
    have h2 : 2 * x ≤ x ^ 9 := by
      have := pow_le_pow_right₀ hx1 (by norm_num : 2 ≤ 9)
      linarith [aux_sym_5024 1]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊)
    linarith
  have h_step_29834 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤ sc'.T / 2 := by linarith
  have h_step_33797 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) + 1 / sc'.T ≤ sc'.T / 2 := by
    have : 1 / sc'.T ≤ 1 := (div_le_one aux_sym_4786).mpr aux_sym_9572
    linarith
  have h_step_8519 : (0 : ℝ) ≤ H := by linarith
  have h_step_3799 : ∀ s : ℕ, ((auxDef_4550 e₀ aux_sym_991 s : ℕ) : ℝ) * Real.log 2 ≤ 2 * x ^ 3 := by
    intro s
    unfold auxDef_4550
    split_ifs
    · linarith [pow_nonneg hxpos.le 2]
    · linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have h_step_31482 : logCardSumDef_2 H η r (fun α : Fin N × Fin M' => g α.1) (auxDef_4550 e₀ aux_sym_991) E ≤ H * sc'.T := by
    refine (card_lem_20 (Λ := Fin N × Fin M') h_step_8519 h_step_25833 h_step_21851 (fun α : Fin N × Fin M' => g α.1) (fun ℓ k => hg ℓ.1 k) (auxDef_4550 e₀ aux_sym_991) E (2 * x ^ 3) h_step_3799).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ h_step_8519
    have h_step_20256 := mul_le_mul_of_nonneg_right (hrn.trans h_step_5942) (pow_nonneg hxpos.le 3)
    have aux_sym_10106 : 3 * (r : ℝ) * (2 * x ^ 3) + E ≤ 7 * x ^ 6 := by
      linarith [aux_sym_5024 4, aux_sym_5024 5, pow_nonneg hxpos.le 4, pow_nonneg hxpos.le 5]
    have hc1 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * (3 * (r : ℝ) * (2 * x ^ 3) + E) ≤
        (x ^ ⌈a₄⌉₊ * (2 * x)) * (7 * x ^ 6) :=
      mul_le_mul h_step_43696 aux_sym_10106 (by positivity) (by positivity)
    have h7 : 14 * x ^ 7 ≤ x ^ 9 := by
      linarith [aux_sym_5024 7, aux_sym_5024 8, pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
    have aux_sym_514 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊)
    linarith
  have h_step_40417 : 2 * 10 ^ 10 ≤ H * sc'.T := le_trans (by norm_num) (h_step_12536.trans h_step_10558)
  have h_step_6148 : 2 * (H * sc'.T) ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left h_step_40417 (by linarith : (0 : ℝ) ≤ H * sc'.T)
    linarith
  have h_step_16601 : logCardSumDef_2 H η r (fun α : Fin N × Fin M' => g α.1) (auxDef_4550 e₀ aux_sym_991) E ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    linarith
  have h_step_26894 : Real.log ((H * sc'.T) ^ 2) ≤ x ^ 2 := by
    rw [Real.log_pow]
    push_cast
    linarith
  have h_step_43646 : sc'.T ^ 7 ≤ H := le_trans (pow_le_pow_right₀ aux_sym_9572 (show 7 ≤ 14 by norm_num)) h_step_42261
  have h_step_20051 : sc'.T ^ 6 * Real.log ((H * sc'.T) ^ 2) ≤ sc'.T ^ 7 := by
    have := mul_le_mul_of_nonneg_left (h_step_26894.trans h_step_30880) (by positivity : (0 : ℝ) ≤ sc'.T ^ 6)
    linarith
  have h_step_43494 : sc'.T ^ 7 ≤ H * sc'.T := h_step_43646.trans (le_mul_of_one_le_right h_step_8519 aux_sym_9572)
  have h_step_21353 : logCardSumDef_2 H η r (fun α : Fin N × Fin M' => g α.1) (auxDef_4550 e₀ aux_sym_991) E +
      sc'.T ^ 6 * Real.log ((H * sc'.T) ^ 2) ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    linarith
  have h_step_51167 : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (aux_sym_7643 r (auxDef_4550 e₀ aux_sym_991) α) + 30 * Real.log sc'.T ≤
      sc'.T ^ (1 / 1000 : ℝ) / 2 := fun α => by
    have := h_step_50061 α
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hloc : ∀ c : ℕ, (c : ℝ) ≤ cd + cr → ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 +
      cS * Real.log sc'.T + (c + 30) * Real.log sc'.T ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun c hc => by
    have h1 : ((c : ℝ) + 30) * Real.log sc'.T ≤ x * (|B| * x) :=
      mul_le_mul (by linarith) h_step_15253 h_step_10252 (by linarith)
    have h2 : |B| * x * x ≤ x * x * x := by
      have := mul_le_mul_of_nonneg_right (by linarith : |B| ≤ x) (by positivity : (0 : ℝ) ≤ x * x)
      linarith
    have h3 : (r : ℝ) * Real.log 5 ≤ x * 4 := mul_le_mul (hrn.trans h_step_5942) h_step_35020 h_step_20083 (by linarith)
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have h_step_19590 := hloc cd (by linarith)
  have h_step_30279 := hloc cr (by linarith)
  have h_step_15469 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤
      ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 + cS * Real.log sc'.T := by
    have : 0 ≤ ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 := mul_nonneg (by positivity) (le_max_right _ _)
    linarith
  have h_step_4437 : sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hpos : 0 < Fintype.card (Fin N × Fin r × Fin M') := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hN (Nat.mul_pos hr1 hM')
  obtain ⟨s1, -, -⟩ := h_step_31071 (w := w) (sc := sc') (h := H) (η := η) (m := r) (k₀ := 0) (k₁ := logDef_54 η)
    (z := x ^ 4) (S := (H * sc'.T) ^ 2) (S₁ := sc'.T) (h_step_27043 := 1 / sc'.T) (auxDef_6662 N r M') h_step_15874 hed hsupp h_step_6258
    h_step_46997 hqz aux_sym_10234 hcz h_step_4520 h_step_29834 h_step_29240 h_step_16601 h_step_51167 h_step_19590 h_step_15469 h_step_4437 hpos st
  have h_step_40145 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ Real.log q := h_step_7853.trans aux_sym_5010
  have h_step_34370 : ∀ a : Fin N × Fin r × Fin M', (q : ℝ) * sc'.T ^ 4 ≤
      (aux_sym_7643 r (auxDef_4550 e₀ aux_sym_991) (auxDef_6662 N r M' (Sum.inl a)) : ℝ) := by
    intro a
    rw [aux_eq_lem_9978]
    push_cast
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (Nat.cast_nonneg _)) h_step_12349
  have h_step_47541 : 1 ≤ Fintype.card (Fin N × Fin r × Fin M') := hpos
  obtain ⟨s2, -, -⟩ := hres (w := w) (sc := sc') (h := H) (η := η) (m := r) (k₀ := 0) (k₁ := logDef_54 η)
    (z := x ^ 4) (S := (H * sc'.T) ^ 2) (S₁ := sc'.T) (h_step_27043 := 1 / sc'.T) (fun _ => q) h_step_15874 aux_sym_3326 hsupp
    (fun a => h_step_6258 _) (fun a => h_step_46997 _) (fun a => hqz _) aux_sym_10234 h_step_27362 h_step_4520 h_step_33797 h_step_48609 h_step_21353 (fun a => h_step_51167 _) h_step_30279 h_step_15469
    h_step_4437 h_step_34370 (fun _ => h_step_40145) h_step_47541 s1
  have h_step_44488 : (fun a : Fin N × Fin r × Fin M' =>
      auxDef_4878 r (fun α : Fin N × Fin M' => g α.1) (auxDef_6662 N r M' (Sum.inl a))) =
      fun β : Fin N × Fin r × Fin M' => aux_sym_2427.aux_decl_583 fun k => g β.1 k - β.2.1 :=
    funext fun a => aux_lem_5460 g a
  rw [h_step_44488] at s2
  have h_step_44402 : 0 ≤ o₁ sc' := by unfold o₁ aux_sym_7357.aux_decl_302; positivity
  refine ⟨_, _, _, _, ?_, ?_, add_nonneg (add_nonneg (mul_nonneg hε0 (Real.sqrt_nonneg _)) h_step_44402) h_step_44402, ?_, ⟨s2⟩⟩
  ·
    have h3 : 3 * sc'.T ^ 7 ≤ sc'.T ^ 14 := by
      have := pow_le_pow_right₀ aux_sym_9572 (by norm_num : 8 ≤ 14)
      have h_step_7205 := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ sc'.T by linarith) (pow_nonneg aux_sym_4786.le 7)
      linarith
    linarith
  ·
    exact sqrt_le_lem_39 (by linarith) h_step_43167 aux_sym_9572 hX1 h_step_36804 (h_step_24565.trans h_step_55871) h_step_52860 h_step_24565 h_step_11427 h_step_10252 h_step_15253 hR
  ·
    have hcc : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ 4 * Fintype.card (Fin N × Fin r × Fin M') := by
      rw [h_step_2206, h_step_10211]
      have := mul_le_mul_of_nonneg_left (show (r : ℝ) + 1 ≤ 4 * r by linarith)
        (by positivity : (0 : ℝ) ≤ ((N * M' : ℕ) : ℝ))
      linarith
    exact sqrt_le_lem_82 ⌈A⌉₊ ⌈a₄⌉₊ (by linarith) aux_sym_9572 hw hε0 aux_sym_3785 (Nat.le_ceil A) h_step_6791 (by unfold o₁ aux_sym_7357.aux_decl_302; rfl) h_step_7447 h_step_12193
      (hcF.trans h_step_33511.symm.le) (by linarith) hcc

end aux_sym_10207.AuxNs4777.AuxNs6307
