module
public import Proofs.Measure.MeasurableMeasureZmod67
public import Proofs.Prime.PrimeLogFinset8
public import Proofs.General.ExpLogLe17
public import Proofs.Topology.EventuallyFilterLogLe11
public import Proofs.General.LogLe76
public import Proofs.General.ExpLogNnrealDefs6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249

set_option maxHeartbeats 800000 in
theorem log_le_lem_664 (c c' aux_sym_9789 cH : ℕ) (hc : 1 ≤ c) :
    ∃ D : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∃ P : ExpLogStruct c c' aux_sym_9789 cH m, P.ℓ ≤ D * Real.log m := by
  obtain ⟨a, ha⟩ : ∃ n : ℕ, n = c + c' + 3 := ⟨_, rfl⟩
  obtain ⟨aux_sym_1120, h_step_6004⟩ : ∃ n : ℕ, n = 2 * a + 6 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ n : ℕ, n = c' + aux_sym_9789 + 1 := ⟨_, rfl⟩
  obtain ⟨h_step_27130, h_step_6508⟩ : ∃ n : ℕ, n = 4 * (A + 1) + A * cH + c' * aux_sym_9789 + c' + aux_sym_9789 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n : ℕ, n = (h_step_27130 + A) * (c' + aux_sym_9789 + cH) := ⟨_, rfl⟩
  obtain ⟨aux_sym_3305, hBg⟩ : ∃ n : ℕ, n = W + h_step_27130 + c + c' + 5 := ⟨_, rfl⟩
  obtain ⟨Z, aux_sym_5944⟩ : ∃ n : ℕ, n = A * cH + A := ⟨_, rfl⟩
  obtain ⟨aux_sym_8115, h_step_24503⟩ : ∃ n : ℕ, n = (aux_sym_3305 + A) * 20 + Z + 1 := ⟨_, rfl⟩
  obtain ⟨aux_sym_6948, h_step_26114⟩ : ∃ n : ℕ, n = aux_sym_8115 + 1 + W := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ n : ℕ, n = aux_sym_1120 * aux_sym_6948 := ⟨_, rfl⟩
  obtain ⟨b, aux_sym_7917⟩ : ∃ n : ℕ, n = aux_sym_1120 * W := ⟨_, rfl⟩
  obtain ⟨aux_sym_6304, hKC⟩ : ∃ n : ℕ, n = 4 * M + b + 4 := ⟨_, rfl⟩
  obtain ⟨aux_sym_10647, h_step_30864⟩ : ∃ n : ℕ, n = aux_sym_1120 * (aux_sym_8115 + 1) + aux_sym_6304 * (a + 1) + M + b + a + 3 := ⟨_, rfl⟩
  have aux_sym_6200 : (h_step_27130 + 1) * c' ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have aux_sym_4620 : (h_step_27130 + 1) * aux_sym_9789 ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have h_step_44292 : (h_step_27130 + A) * cH ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have h_step_2811 : aux_sym_1120 ≤ aux_sym_10647 := le_trans (Nat.le_mul_of_pos_right aux_sym_1120 (by omega : 0 < aux_sym_8115 + 1)) (by omega)
  have hA1 : 1 ≤ A := by omega
  obtain ⟨x₀, hx₀⟩ := aux_le_lem_9948
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 ((eventually_filter_le_lem_38 (aux_sym_10647 : ℝ) c).and
    (Filter.eventually_ge_atTop (⌈x₀⌉₊ + 8 * c + c' + 200)))
  refine ⟨aux_sym_10647, m₀, fun m hm => ?_⟩
  obtain ⟨hlc, hmN⟩ := hm₀ m hm
  have h_step_31074 : (200 : ℝ) ≤ m := by exact_mod_cast (by omega : 200 ≤ m)
  have h_step_54074 : x₀ ≤ m := (Nat.le_ceil x₀).trans (by exact_mod_cast (by omega : ⌈x₀⌉₊ ≤ m))
  have h_step_48011 : 8 * (c : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * c ≤ m)
  have h_step_10467 : c' ≤ m := by omega
  have hu1 : (1 : ℝ) ≤ m := by linarith
  have hu0 : (0 : ℝ) < m := by linarith
  have h_step_33229 : ∀ n : ℕ, (1 : ℝ) ≤ (m : ℝ) ^ n := fun n => one_le_pow₀ hu1
  have h_step_4220 : ∀ n : ℕ, (0 : ℝ) < (m : ℝ) ^ n := fun n => pow_pos hu0 n
  have h_step_18142 : ∀ i j : ℕ, i ≤ j → (m : ℝ) ^ i ≤ (m : ℝ) ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (m : ℝ) ^ aux_sym_1120 := ⟨_, rfl⟩
  have aux_sym_9572 : 1 ≤ T := by rw [hT]; exact h_step_33229 aux_sym_1120
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_24761 : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ aux_sym_9572 h
  have h_step_41466 : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos aux_sym_4786 n
  have h_step_55376 : ∀ n : ℕ, 1 ≤ T ^ n := fun n => one_le_pow₀ aux_sym_9572
  have h_step_3958 : ∀ n : ℕ, n ≤ aux_sym_1120 → (m : ℝ) ^ n ≤ T := fun n h => by rw [hT]; exact h_step_18142 n aux_sym_1120 h
  have aux_sym_3668 : (m : ℝ) * m = (m : ℝ) ^ 2 := by ring
  have h_step_55653 : (m : ℝ) ≤ T := by simpa using h_step_3958 1 (by omega)
  have h_step_45209 : 200 ≤ T := by linarith
  have h_step_31847 : (m : ℝ) ^ 2 ≤ T := h_step_3958 2 (by omega)
  have h_step_5110 : (m : ℝ) ^ 3 ≤ T := h_step_3958 3 (by omega)
  have h_step_55018 : 2 * (m : ℝ) ≤ T := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ m) hu0.le
    linarith
  have h_step_27005 : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by simpa using h_step_24761 1 n h
  obtain ⟨q, hqp, aux_sym_1386, aux_sym_5010⟩ := Nat.exists_prime_lt_and_le_two_mul (m ^ a) (pow_ne_zero _ (by omega))
  have h_step_36723 : (m : ℝ) ^ a < q := by exact_mod_cast aux_sym_1386
  have h_step_45152 : (q : ℝ) ≤ 2 * (m : ℝ) ^ a := by exact_mod_cast aux_sym_5010
  have aux_sym_2439 : (0 : ℝ) < q := lt_trans (h_step_4220 a) h_step_36723
  have hua : (m : ℝ) ≤ (m : ℝ) ^ a := by simpa using h_step_18142 1 a (by omega)
  have h_step_22354 : (m : ℝ) ≤ q := hua.trans h_step_36723.le
  have h_step_3763 : (q : ℝ) ≤ (m : ℝ) ^ (a + 1) := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ m) (h_step_4220 a).le
    rw [pow_succ]; linarith
  have h_step_38262 : (q : ℝ) ≤ T := h_step_3763.trans (h_step_3958 _ (by omega))
  have h_step_8620 : (1 : ℝ) ≤ q := by linarith
  have h_step_50213 : ∀ i j : ℕ, i ≤ j → (q : ℝ) ^ i ≤ (q : ℝ) ^ j := fun i j h => pow_le_pow_right₀ h_step_8620 h
  have hq3 : Real.exp 1 ≤ q := by have := Real.exp_one_lt_d9; linarith
  have h_step_31768 : 0 ≤ Real.log q := Real.log_nonneg h_step_8620
  have h_step_37806 : Real.log q ≤ ((a + 1 : ℕ) : ℝ) * Real.log m := by
    have := Real.log_le_log aux_sym_2439 h_step_3763
    rwa [Real.log_pow] at this
  have h_step_12595 : 1 ≤ Real.log m := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  obtain ⟨η, L, K, h_step_25833, h_step_5704, h_step_49961, h_step_2896, h_step_714, h_step_7959, h_step_36179, h_step_55032, hKL, htop, h_step_38017, h_step_2236⟩ :=
    exp_log_le_lem_125 c c' a (by omega) (by omega) h_step_31074 h_step_55018 h_step_36723 h_step_45152
  have h_step_4308 : 0 < Real.exp (L * η) := Real.exp_pos _
  have h_step_12015 : Real.exp (L * η) ≤ q := by
    have h1 : (1 : ℝ) - 1 / T ≤ 1 := by have : 0 < 1 / T := one_div_pos.2 aux_sym_4786; linarith
    have := mul_le_mul_of_nonneg_left h1 aux_sym_2439.le
    linarith
  have h_step_25955 : Real.exp (L * η) ≤ T := h_step_12015.trans h_step_38262
  have h_step_19995 : (K : ℝ) ≤ T := h_step_2236.trans (h_step_3958 _ (by omega))
  have h_step_41230 : Real.exp (K * η) ≤ T := h_step_38017.trans (h_step_3958 _ (by omega))
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (aux_sym_10647 : ℝ) * Real.log m := ⟨_, rfl⟩
  have h_step_29045 : ∀ N : ℕ, N ≤ aux_sym_10647 → (N : ℝ) * Real.log m ≤ ℓ := fun N h => by
    rw [hℓ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
  have h_step_49588 : ∀ N : ℕ, N ≤ aux_sym_10647 → (N : ℝ) ≤ ℓ := fun N h =>
    (le_mul_of_one_le_right (Nat.cast_nonneg N) h_step_12595).trans (h_step_29045 N h)
  have h_step_44469 : 2 ≤ ℓ := by have := h_step_49588 2 (by omega); push_cast at this; linarith
  have h_step_47870 : 1 ≤ ℓ := by linarith
  have h_step_6812 : 0 ≤ ℓ := by linarith
  have h_step_48154 : (M : ℝ) + b + 1 ≤ ℓ := by have := h_step_49588 (M + b + 1) (by omega); push_cast at this; linarith
  have h_step_1867 : ℓ ^ c ≤ m := by rw [hℓ]; exact hlc
  have h_step_24648 : ℓ ≤ ℓ ^ c := le_self_pow₀ h_step_47870 (by omega)
  have h_step_7696 : ℓ ≤ m := h_step_24648.trans h_step_1867
  have h_step_55718 : 0 ≤ ℓ ^ c := pow_nonneg h_step_6812 c
  have h_step_8293 : Real.log q ≤ ℓ := h_step_37806.trans (h_step_29045 _ (by omega))
  have h_step_8625 : Real.log T ≤ ℓ := by rw [hT, Real.log_pow]; exact h_step_29045 aux_sym_1120 h_step_2811
  have h_step_7605 : T ^ aux_sym_8115 = T ^ ((aux_sym_3305 + A) * 20) * T ^ Z * T := by rw [h_step_24503, pow_succ, pow_add]
  have hxx : 4 / (T ^ Z)⁻¹ + 8 ≤ T ^ aux_sym_8115 := by
    rw [div_inv_eq_mul, h_step_7605]
    have h3 : T ^ Z * 200 ≤ T ^ Z * T := mul_le_mul_of_nonneg_left h_step_45209 (h_step_41466 Z).le
    have h4 := mul_le_mul_of_nonneg_right (h_step_55376 ((aux_sym_3305 + A) * 20)) (mul_pos (h_step_41466 Z) aux_sym_4786).le
    have h5 := h_step_55376 Z
    linarith
  obtain ⟨ω, lo, h_step_11548, h_step_21650, h_step_12496, h_step_28351, hΛ⟩ :=
    hx₀ (T ^ aux_sym_8115) (h_step_54074.trans (h_step_55653.trans (h_step_27005 aux_sym_8115 (by omega)))) (T ^ Z)⁻¹
      (inv_pos.2 (h_step_41466 Z)) (inv_le_one_of_one_le₀ (h_step_55376 Z)) hxx
  have h_step_17746 : T ^ aux_sym_3305 ≤ (lo : ℝ) := by
    have h1 := h_step_24761 (aux_sym_3305 + 1) aux_sym_8115 (by omega)
    rw [pow_succ] at h1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ T) (h_step_41466 aux_sym_3305).le
    have h3 := h_step_55376 aux_sym_3305
    linarith
  have h_step_34999 : (1 : ℝ) ≤ lo := (h_step_55376 aux_sym_3305).trans h_step_17746
  have h_step_27748 : 2 * (lo : ℝ) ≤ T ^ (aux_sym_8115 + 1) := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left (by linarith : (8 : ℝ) ≤ T) (h_step_41466 aux_sym_8115).le
    linarith
  have h_step_8188 : Real.log (2 * (lo : ℝ)) ≤ ℓ := by
    have h1 : Real.log (2 * (lo : ℝ)) ≤ Real.log (T ^ (aux_sym_8115 + 1)) := Real.log_le_log (by linarith) h_step_27748
    rw [hT, ← pow_mul, Real.log_pow] at h1
    exact h1.trans (h_step_29045 _ (by omega))
  have h_step_10355 : T ^ ((aux_sym_3305 + A) * 20) ≤ ω.Λ := by
    have hz := (h_step_41466 Z).ne'
    have e1 : (T ^ Z)⁻¹ * T ^ aux_sym_8115 / 40 = T ^ ((aux_sym_3305 + A) * 20) * T * ((T ^ Z)⁻¹ * T ^ Z) / 40 := by
      rw [h_step_7605]; ring
    rw [inv_mul_cancel₀ hz, mul_one] at e1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (40 : ℝ) ≤ T) (h_step_41466 ((aux_sym_3305 + A) * 20)).le
    linarith
  have hP1 : (T ^ h_step_27130 * T) ^ c' ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact h_step_24761 _ _ aux_sym_6200
  have hP2 : (T ^ h_step_27130 * T) ^ aux_sym_9789 ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact h_step_24761 _ _ aux_sym_4620
  have h_step_9506 : (T ^ h_step_27130 * T ^ A) ^ cH ≤ T ^ W := by rw [← pow_add, ← pow_mul]; exact h_step_24761 _ _ h_step_44292
  have h_step_33276 : T ^ W ≤ T ^ aux_sym_3305 := h_step_24761 _ _ (by omega)
  have h_step_11860 : T ^ W ≤ (lo : ℝ) := h_step_33276.trans h_step_17746
  have h_step_24800 : T ^ W ≤ ω.Λ := h_step_33276.trans ((h_step_24761 _ _ (by omega)).trans h_step_10355)
  have h_step_29289 : 1 ≤ T ^ W := h_step_55376 W
  have h_step_46702 : T ^ aux_sym_6948 = (m : ℝ) ^ M := by rw [hT, ← pow_mul, hM]
  have h_step_30878 : ∀ X : ℝ, 0 ≤ X → X ≤ T ^ W → 2 * (lo : ℝ) * X ≤ (q : ℝ) ^ M := fun X h_step_54353 hX =>
    aux_le_lem_2751 aux_sym_9572 hu0.le h_step_22354 h_step_27748 (by rw [← h_step_26114, h_step_46702]) h_step_54353 hX
  obtain ⟨aux_sym_4444, h_step_55856⟩ : ∃ n : ℕ, n = M + ⌈ℓ ^ c⌉₊ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ n : ℕ, n = M * (2 * m + 1) + 2 * m + aux_sym_4444 + b := ⟨_, rfl⟩
  have h_step_40946 : ∀ X : ℝ, 0 ≤ X → X ≤ (T ^ W) ^ (2 * m + 1) →
      (2 * (lo : ℝ)) ^ (2 * m) * X ≤ (q : ℝ) ^ k := fun X h_step_54353 hX =>
    aux_le_lem_196 aux_sym_9572 hu0.le h_step_22354 h_step_8620 (by linarith) h_step_27748 (by rw [← h_step_26114, h_step_46702]) h_step_54353 hX (by omega)
  have h_step_37422 : (T ^ h_step_27130 * T) ^ aux_sym_9789 ≤ (q : ℝ) ^ b := by
    calc (T ^ h_step_27130 * T) ^ aux_sym_9789 ≤ T ^ W := hP2
      _ = (m : ℝ) ^ b := by rw [hT, ← pow_mul, aux_sym_7917]
      _ ≤ (q : ℝ) ^ b := pow_le_pow_left₀ hu0.le h_step_22354 b
  have h_step_44029 : Real.exp (ℓ ^ c) ≤ (q : ℝ) ^ ⌈ℓ ^ c⌉₊ := by
    calc Real.exp (ℓ ^ c) ≤ Real.exp (⌈ℓ ^ c⌉₊ : ℝ) := Real.exp_le_exp.2 (Nat.le_ceil _)
      _ = Real.exp 1 ^ ⌈ℓ ^ c⌉₊ := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (q : ℝ) ^ ⌈ℓ ^ c⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le hq3 _
  have hceil : (⌈ℓ ^ c⌉₊ : ℝ) < ℓ ^ c + 1 := Nat.ceil_lt_add_one h_step_55718
  have h_step_53081 : (k : ℝ) ≤ (aux_sym_6304 : ℝ) * m := by
    rw [hk, h_step_55856, hKC]
    push_cast
    have h1 : ((2 * M + b + 1 : ℕ) : ℝ) ≤ ((2 * M + b + 1 : ℕ) : ℝ) * m :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hu1
    push_cast at h1
    linarith
  have h_step_49680 : (k : ℝ) * Real.log q ≤ (m : ℝ) * ℓ ^ 2 := by
    calc (k : ℝ) * Real.log q ≤ ((aux_sym_6304 : ℝ) * m) * (((a + 1 : ℕ) : ℝ) * Real.log m) :=
          mul_le_mul h_step_53081 h_step_37806 h_step_31768 (by positivity)
      _ = (m : ℝ) * (((aux_sym_6304 * (a + 1) : ℕ) : ℝ) * Real.log m) := by push_cast; ring
      _ ≤ (m : ℝ) * ℓ := mul_le_mul_of_nonneg_left (h_step_29045 _ (by omega)) hu0.le
      _ ≤ (m : ℝ) * ℓ ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ h_step_47870 (by norm_num)) hu0.le
  have h_step_54235 : (k : ℝ) * Real.log q ≤ T := by
    have h1 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ h_step_6812 h_step_7696 2
    have h2 := mul_le_mul_of_nonneg_left h1 hu0.le
    have h3 : (m : ℝ) * (m : ℝ) ^ 2 = (m : ℝ) ^ 3 := by ring
    linarith only [h_step_49680, h2, h3, h_step_5110]
  have hnb : ((aux_sym_4444 + b : ℕ) : ℝ) * Real.log q ≤ ℓ ^ (c + 2) := by
    have h1 : ((aux_sym_4444 + b : ℕ) : ℝ) ≤ ℓ * ℓ ^ c := by
      rw [h_step_55856]; push_cast
      have := mul_le_mul_of_nonneg_right h_step_44469 h_step_55718
      linarith
    calc ((aux_sym_4444 + b : ℕ) : ℝ) * Real.log q ≤ (ℓ * ℓ ^ c) * ℓ :=
          mul_le_mul h1 h_step_8293 h_step_31768 (mul_nonneg h_step_6812 h_step_55718)
      _ = ℓ ^ (c + 2) := by ring
  have aux_sym_2947 : Real.exp (L * η) ≤ 2 * (m : ℝ) ^ a := h_step_12015.trans h_step_45152
  have h_step_3747 := (aux_le_lem_8972 (c := c) (c' := c') (h_step_27130 := h_step_27130) hu0.le h_step_55653 (by linarith) h_step_4308.le h_step_25955
    (mul_nonneg (Nat.cast_nonneg k) h_step_31768) h_step_54235 h_step_6812 (h_step_1867.trans h_step_55653)).trans (h_step_24761 (c' + h_step_27130 + c + 5) aux_sym_3305 (by omega))
  have h_step_30186 := aux_le_lem_2447 (β := T ^ h_step_27130) (by linarith) hu0 (h_step_41466 h_step_27130).le h_step_4308.le aux_sym_2947
    (h_step_3958 (a + c + 2) (by omega))
  have h_step_43784 : (Real.exp (L * η) * (m : ℝ) ^ 2) ^ 2 ≤ T :=
    (aux_le_lem_2398 (by linarith) h_step_4308.le aux_sym_2947).trans (le_of_eq (by rw [hT, h_step_6004]))
  have h_step_47048 : 8 * (c : ℝ) * m ≤ T := by
    have := mul_le_mul_of_nonneg_right h_step_48011 hu0.le
    linarith
  have h_step_32622 : 4 * ((m : ℝ) ^ 2 * (T ^ h_step_27130 * Real.exp (L * η) * (m : ℝ) ^ c)) ≤
      T ^ h_step_27130 * Real.exp (K * η) := by
    calc 4 * ((m : ℝ) ^ 2 * (T ^ h_step_27130 * Real.exp (L * η) * (m : ℝ) ^ c)) =
          T ^ h_step_27130 * (4 * (m : ℝ) ^ (c + 2) * Real.exp (L * η)) := by ring
      _ ≤ T ^ h_step_27130 * Real.exp (K * η) := mul_le_mul_of_nonneg_left htop (h_step_41466 h_step_27130).le
  have h_step_56121 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (lo : ℝ)) ≤ T := by
    push_cast
    have h1 := mul_le_mul_of_nonneg_left (h_step_8188.trans h_step_7696) (by linarith : (0 : ℝ) ≤ 2 * m)
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ m) (by positivity : (0 : ℝ) ≤ m * m)
    have h3 : (m : ℝ) * m * m = (m : ℝ) ^ 3 := by ring
    linarith
  have h_step_41943 : T ≤ T ^ aux_sym_3305 := h_step_27005 aux_sym_3305 (by omega)
  have h_step_14050 : (T ^ A)⁻¹ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ aux_sym_4786 (h_step_27005 A hA1)
  have h_step_13443 : (T ^ h_step_27130)⁻¹ ≤ ((T ^ A)⁻¹ / T) ^ 4 := by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    exact inv_anti₀ (h_step_41466 _) (h_step_24761 _ _ (by omega))
  have h_step_8271 : (T ^ aux_sym_3305 / (T ^ A)⁻¹) ^ 20 ≤ ω.Λ := by
    rw [div_inv_eq_mul, ← pow_add, ← pow_mul]; exact h_step_10355
  obtain ⟨sc, h_step_52853, h_step_35295, h_step_54245, h_step_3586, h_step_31049, h_step_20654, h_step_19086, h_step_30931⟩ := eq_of_log_lem_5 ω h_step_28351 (by omega)
    h_step_56121 (by linarith) h_step_41943 (inv_pos.2 (h_step_41466 A)) h_step_14050 (inv_pos.2 (h_step_41466 h_step_27130)) h_step_13443 h_step_8271
  obtain ⟨sc₁, h_step_31824, h_step_40022, h_step_53592, h_step_17385, h_step_7975, h_step_33630, h_step_25026, h_step_42335⟩ := eq_of_log_lem_5 ω h_step_28351 le_rfl
    (by rw [Nat.cast_one, one_mul]; linarith) (by linarith) h_step_41943 (inv_pos.2 (h_step_41466 A)) h_step_14050
    (inv_pos.2 (h_step_41466 h_step_27130)) h_step_13443 h_step_8271
  obtain ⟨g, h_step_17464, h_step_27380, h_step_18697⟩ : ∃ g : aux_sym_6503, g.β = T ^ h_step_27130 ∧ g.η = η ∧ g.K = K :=
    ⟨⟨T ^ h_step_27130, η, K, h_step_41466 h_step_27130, h_step_25833, h_step_5704⟩, rfl, rfl, rfl⟩
  have h_step_10817 : ∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ h_step_27130 → (T ^ h_step_27130 * T₀) ^ j ≤ T ^ W →
      (T ^ Z)⁻¹ ≤ (T₀ ^ j)⁻¹ → aux_sym_4585 j sc g T₀ := fun j T₀ h1 h2 h3 h4 => by
    unfold aux_sym_4585
    rw [h_step_18697, h_step_27380, h_step_17464, h_step_19086, h_step_52853, h_step_30931, Nat.floor_natCast]
    exact ⟨h_step_19995.trans h1, h_step_41230.trans h1, h2, h3.trans h_step_11860, h3.trans h_step_24800, rfl, h_step_12496.aux_sym_1710 h4, le_rfl⟩
  have h_step_4520 : ∀ j : ℕ, j ≤ A → (T ^ h_step_27130 * T) ^ j ≤ T ^ W → AuxNs1240 j sc g := fun j hj h3 => by
    unfold AuxNs1240
    rw [h_step_3586, h_step_17464, h_step_31049, h_step_54245]
    refine ⟨⟨inv_anti₀ (h_step_41466 j) (h_step_24761 _ _ hj), le_rfl⟩, h_step_10817 j T le_rfl (h_step_24761 _ _ (by omega)) h3 ?_⟩
    exact inv_anti₀ (h_step_41466 j) (h_step_24761 _ _ (by omega))
  have h_step_8167 : T ≤ T ^ A := h_step_27005 A hA1
  have h_step_14758 : (T ^ A) ^ cH ≤ T ^ h_step_27130 := by rw [← pow_mul]; exact h_step_24761 _ _ (by omega)
  have h_step_50104 : aux_sym_4585 cH sc g (T ^ A) :=
    h_step_10817 cH (T ^ A) h_step_8167 h_step_14758 h_step_9506
      (inv_anti₀ (pow_pos (h_step_41466 A) cH) (by rw [← pow_mul]; exact h_step_24761 _ _ (by omega)))
  have h_step_7055 : T ^ W ≤ (T ^ W) ^ (2 * m + 1) := le_self_pow₀ h_step_29289 (by omega)
  have h_step_16801 : ∀ j : ℕ, 0 ≤ (T ^ h_step_27130 * T) ^ j := fun j => (pow_pos (mul_pos (h_step_41466 h_step_27130) aux_sym_4786) j).le
  have h_step_42298 : 0 ≤ (T ^ h_step_27130 * T ^ A) ^ cH := (pow_pos (mul_pos (h_step_41466 h_step_27130) (h_step_41466 A)) cH).le
  refine ⟨{
      sc := sc, sc₁ := sc₁, g := g, L := L, q₀ := ⟨q, hqp⟩, ℓ := ℓ,
      b := b,
      aux_sym_4444 := aux_sym_4444,
      k := k,
      T' := T ^ A,
      n_eq := h_step_35295, n₁ := h_step_40022, ω₁ := h_step_31824.trans h_step_52853.symm, T₁ := h_step_53592.trans h_step_54245.symm,
      e₁ := h_step_17385.trans h_step_3586.symm, τ₁ := h_step_7975.trans h_step_31049.symm, G₁ := h_step_33630.trans h_step_20654.symm,
      lo₁ := h_step_25026.trans h_step_19086.symm, Y₁ := h_step_42335.trans h_step_30931.symm, fld_1553 := h_step_10467, fld_2106 := h_step_44469,
      aux_sym_3345 := by rw [h_step_30931, h_step_19086]; linarith,
      fld_111 := h_step_4520 c' (by omega) hP1,
      aux_sym_433 := by rw [h_step_30931]; exact h_step_8188,
      fld_2246 := h_step_7696, fld_1123 := h_step_1867,
      fld_1681 := by rw [h_step_27380]; exact h_step_49961,
      fld_1398 := by rw [h_step_27380]; exact h_step_36179,
      exp_fld_14 := by rw [h_step_17464, h_step_27380, h_step_18697]; exact h_step_32622,
      fld_403 := by rw [h_step_54245]; exact h_step_3958 c' (by omega),
      fld_769 := by rw [h_step_30931, h_step_17464, h_step_54245]; exact h_step_40946 _ (h_step_16801 c') (hP1.trans h_step_7055),
      log_fld_24 := h_step_49680,
      fld_1450 := fun n _ => by
        rw [h_step_30931, h_step_17464, h_step_54245]
        exact ⟨(h_step_30878 _ (h_step_16801 c') hP1).trans (h_step_50213 _ _ (by omega)), h_step_44029.trans (h_step_50213 _ _ (by omega))⟩,
      fld_2764 := h_step_4520 aux_sym_9789 (by omega) hP2,
      fld_2985 := by rw [h_step_54245]; exact h_step_38262,
      aux_sym_8480 := by rw [h_step_18697]; exact hKL,
      exp_fld_15 := by rw [h_step_27380, h_step_54245]; exact h_step_714,
      fld_723 := by rw [h_step_17464, h_step_54245]; exact h_step_37422,
      fld_2399 := by rw [h_step_30931, h_step_17464, h_step_54245]; exact (h_step_30878 _ (h_step_16801 aux_sym_9789) hP2).trans (h_step_50213 _ _ (by omega)),
      aux_sym_4204 := by omega,
      log_fld_67 := by rw [h_step_54245]; exact h_step_54235,
      fld_282 := by
        rw [h_step_30931, h_step_17464, h_step_54245, pow_mul (T ^ h_step_27130 * T) aux_sym_9789]
        exact h_step_40946 _ (pow_nonneg (h_step_16801 aux_sym_9789) _) (pow_le_pow_left₀ (h_step_16801 aux_sym_9789) hP2 _),
      aux_sym_5563 := by
        rw [h_step_17464]; exact (pow_le_pow_left₀ hu0.le h_step_55653 _).trans (h_step_24761 _ _ (by omega)),
      aux_sym_5031 := by rw [h_step_17464, h_step_27380, h_step_20654]; exact h_step_3747,
      depth_le := by rw [h_step_17464, h_step_27380, h_step_54245]; exact h_step_30186,
      fld_475 := by rw [h_step_54245]; exact h_step_8167,
      fld_2441 := by rw [h_step_3586],
      fld_2398 := h_step_50104,
      fld_2012 := by rw [h_step_17464, h_step_20654]; exact h_step_9506.trans h_step_33276,
      fld_409 := by rw [h_step_31049]; exact inv_anti₀ (pow_pos (h_step_41466 A) cH) h_step_14758,
      fld_1092 := by rw [h_step_17464, h_step_31049],
      fld_1411 := by rw [h_step_30931, h_step_17464]; exact h_step_40946 _ h_step_42298 (h_step_9506.trans h_step_7055),
      fld_1088 := by rw [h_step_30931, h_step_17464]; exact (h_step_30878 _ h_step_42298 h_step_9506).trans (h_step_50213 _ _ (by omega)),
      aux_sym_3820 := by rw [h_step_27380, h_step_54245]; exact h_step_43784,
      log_fld_48 := by rw [h_step_27380]; exact h_step_7959,
      fld_373 := by rw [h_step_27380]; exact h_step_2896,
      log_fld_61 := hnb,
      aux_sym_4668 := by rw [h_step_54245]; exact h_step_8625,
      exp_fld_10 := by rw [h_step_27380]; exact h_step_55032,
      fld_1621 := by rw [h_step_54245]; exact h_step_47048 }, hℓ.le⟩

end aux_sym_9833
