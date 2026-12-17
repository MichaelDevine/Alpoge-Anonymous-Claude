module

public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Topology.EventuallyFilterLogLe9
public import Proofs.General.ExpLogLe23
public import Proofs.Finset.ExpLogFinsetLe19

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

set_option maxHeartbeats 800000 in
theorem choice : ∀ h_step_18415 : ℝ, 0 < h_step_18415 → ∀ aux_sym_2031 : ℝ, ∃ C aux_sym_10149 : ℝ, aux_sym_2031 ≤ C ∧
    ∀ ϑ h₀ a : ℝ, 0 < ϑ → 0 < h₀ → ∀ C₁ K c₀ : ℕ, ∃ (a' : ℝ) (c : ℕ), c₀ ≤ c ∧
    ∀ ce : ℕ, 20 ≤ ce → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ N eq eq₁ : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧
      (aux_sym_2031 + 2 * h_step_18415) * n * Real.log n ≤ eq₁ * Real.log 2 ∧ (eq : ℝ) * Real.log 2 ≤ C * n * Real.log n ∧
    ∀ (sc : AuxStruct286) (h : ℝ), AuxNs4777.LogStruct9 ce c B x sc h → n ≤ sc.n → sc.n ≤ 2000 * n →
    ∃ (Θ : ℝ) (kl aux_sym_2565 aux_sym_7106 R W : ℕ),
      AuxNs3334 ce C₁ c₀ B x sc h η ((n : ℝ) ^ (-h_step_18415)) Θ n ⌈((n : ℝ) ^ (-h_step_18415))⁻¹ ^ 2⌉₊ kl aux_sym_2565 aux_sym_7106 R ∧
      x ≤ Θ ∧ (R : ℝ) ≤ nnrealDef_219 h * Θ ^ (C₁ + 1) ∧ Real.log aux_sym_7106 ≤ aux_sym_10149 * n * Real.log n ∧
      ((C₁ : ℝ) / (n : ℝ) ^ (-h_step_18415)) ^ n * sc.T ^ c₀ ≤ ((2 ^ eq₁ : ℕ) : ℝ) ∧
      ((2 ^ eq₁ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ eq : ℕ) : ℝ) ∧
      ((2 ^ eq : ℕ) : ℝ) * sc.T ^ 10 ≤ W ∧
      (W : ℝ) * (C₁ : ℝ) ^ n * ((⌈((n : ℝ) ^ (-h_step_18415))⁻¹ ^ 2⌉₊ : ℝ) * n) ^ C₁ * sc.T ^ c₀ ≤ aux_sym_7106 ∧
      (aux_sym_7106 : ℝ) * (C₁ : ℝ) ^ n * ((⌈((n : ℝ) ^ (-h_step_18415))⁻¹ ^ 2⌉₊ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₀ ≤
        Real.exp (3 * sc.n * Real.log sc.Y) ∧
      Θ ^ (2 * K) ≤ N ∧ (N : ℝ) ≤ Θ ^ (2 * K + 1) := by
  intro h_step_18415 h_step_10439 aux_sym_2031
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |aux_sym_2031| + 2 * h_step_18415 + 4 := ⟨_, rfl⟩
  have h_step_37854 : 0 ≤ A := by rw [hA]; linarith [abs_nonneg aux_sym_2031]
  refine ⟨A + 3, A + 7, by rw [hA]; linarith [le_abs_self aux_sym_2031], ?_⟩
  intro ϑ h₀ a aux_sym_4395 hh₀ C₁ K c₀
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = |a| + 2 * h_step_18415 + 3 := ⟨_, rfl⟩
  have h_step_9617 : 3 ≤ a₁ := by rw [ha₁]; linarith [abs_nonneg a]
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (⌈a₁⌉₊ * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈h_step_18415⌉₊ + 2000 :=
    ⟨_, rfl⟩
  obtain ⟨hc1, hca, h_step_37971, h_step_54585, h_step_14882, h_step_50969⟩ := ExpLogNs20.aux_le_lem_3991 h_step_10439 h_step_37854 h_step_9617 hc
  refine ⟨a₁ * (2 * K + 1), c, h_step_50969, ?_⟩
  intro ce hce B
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have aux_sym_6765 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have aux_sym_1323 : (0 : ℝ) ≤ C₁ := Nat.cast_nonneg _
  have aux_sym_1492 : 0 ≤ 8 * (C₁ : ℝ) * (2 * h_step_18415 + 2) := by positivity
  have aux_sym_4257 : 0 ≤ 8 * ((c₀ : ℝ) + 10) * |B| / ϑ := by positivity
  have aux_sym_9620 : 0 ≤ 8 * |Real.log C₁| := by positivity
  have aux_sym_4065 : 0 ≤ Real.log 10 / h_step_18415 := div_nonneg aux_sym_6765.le h_step_10439.le
  have aux_sym_3922 : 0 ≤ (A + 5) * Real.log 2 := mul_nonneg (by linarith) hL2.le
  have h_step_35026 : 0 ≤ |B| := abs_nonneg B
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |B| + h_step_18415 + C₁ + (A + 7) + 8 * (C₁ : ℝ) * (2 * h_step_18415 + 2) +
      8 * ((c₀ : ℝ) + 10) * |B| / ϑ + 8 * |Real.log C₁| + Real.log 10 / h_step_18415 + (A + 5) * Real.log 2 + 10 :=
    ⟨_, rfl⟩
  have aux_sym_9596 : |B| ≤ M := by rw [hM]; linarith
  have h_step_56169 : h_step_18415 ≤ M := by rw [hM]; linarith
  have h_step_28967 : (C₁ : ℝ) ≤ M := by rw [hM]; linarith
  have h_step_5088 : A + 7 ≤ M := by rw [hM]; linarith
  have h_step_15862 : 8 * (C₁ : ℝ) * (2 * h_step_18415 + 2) ≤ M := by rw [hM]; linarith
  have h_step_43433 : 8 * ((c₀ : ℝ) + 10) * |B| / ϑ ≤ M := by rw [hM]; linarith
  have h_step_48171 : 8 * |Real.log C₁| ≤ M := by rw [hM]; linarith
  have h_step_45573 : Real.log 10 / h_step_18415 ≤ M := by rw [hM]; linarith
  have h_step_40588 : (A + 5) * Real.log 2 ≤ M := by rw [hM]; linarith
  have h_step_41833 : 10 ≤ M := by rw [hM]; linarith
  clear aux_sym_1492 aux_sym_4257 aux_sym_9620 aux_sym_4065 aux_sym_3922 hM
  obtain ⟨x₀, hx₀⟩ := EventuallyFilterNs5.aux_le_lem_8662 h₀ ϑ M hh₀ aux_sym_4395
  refine ⟨x₀, fun x hx η h_step_21851 h_step_29774 n hn1 hn2 => ?_⟩
  obtain ⟨e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197⟩ := hx₀ x hx
  have h_step_6518 : (100 : ℝ) ≤ x :=
    ((by norm_num : (100 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans e1
  have h_step_34892 : (10 : ℝ) ^ 5000 ≤ x ∨ False := Or.inl e1
  clear e1 hx₀
  obtain ⟨h_step_18414, h_step_388⟩ := ExpLogNs20.log_le_lem_545 h_step_6518 h_step_41833 aux_sym_6595
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h_step_49250 : (16 : ℝ) ≤ x := by linarith
  have h_step_45320 : 0 ≤ Real.log x := by linarith
  have hrp : ∀ {y z : ℝ}, y ≤ z → x ^ y ≤ x ^ z := fun h => Real.rpow_le_rpow_of_exponent_le hx1 h
  obtain ⟨aux_sym_1930, h_step_40366, hnx, h_step_25519, h_step_52187, h_step_44945⟩ := ExpLogNs20.log_le_lem_108 aux_sym_4395 hx1 hn1 hn2 aux_sym_7858 aux_sym_755
  obtain ⟨h_step_40976, hε0, h_step_10978, h_step_13647, h_step_35997⟩ := ExpLogNs20.log_le_lem_204 h_step_10439 aux_sym_1930 (h_step_45573.trans h_step_52187)
  set ε : ℝ := (n : ℝ) ^ (-h_step_18415) with hε
  have h_step_3720 : 1 ≤ Real.log n := by linarith
  have h_step_26519 : ε⁻¹ ≤ x ^ h_step_18415 := by rw [h_step_40976]; exact Real.rpow_le_rpow aux_sym_1930.le hnx h_step_10439.le
  obtain ⟨h_step_9480, h_step_23305, h_step_32329⟩ := ExpLogNs20.aux_le_lem_3998 aux_sym_1930 hε0 h_step_13647 h_step_10978 h_step_3720 h_step_49250 h_step_26519
  set κ : ℕ := ⌈ε⁻¹ ^ 2⌉₊ with hκ
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ, Θ = x ^ a₁ := ⟨_, rfl⟩
  have aux_sym_8098 : x ≤ Θ := by rw [hΘ]; simpa using hrp (show (1 : ℝ) ≤ a₁ by linarith)
  have h_step_7299 : x ^ 2 ≤ Θ := by rw [hΘ, ← Real.rpow_two]; exact hrp (by linarith)
  have h_step_14765 : (κ : ℝ) ≤ Θ := h_step_32329.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith [abs_nonneg a]))
  have h_step_49939 : ε⁻¹ ≤ Θ := h_step_26519.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith [abs_nonneg a]))
  have h_step_4250 : (n : ℝ) ≤ Θ := hnx.trans aux_sym_8098
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (n : ℝ) * Real.log n := ⟨_, rfl⟩
  have h_step_6812 : 0 ≤ ℓ := by rw [hℓ]; exact mul_nonneg aux_sym_1930.le (by linarith)
  have h_step_48670 : Real.log n ≤ ℓ := by rw [hℓ]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have h_step_40582 : (A + 5) * Real.log 2 ≤ ℓ := by linarith
  have h_step_5524 : ℓ ≤ n * Real.log x := by rw [hℓ]; exact mul_le_mul_of_nonneg_left h_step_44945 aux_sym_1930.le
  have h_step_3878 : n * (ϑ * Real.log x) ≤ ℓ := by rw [hℓ]; exact mul_le_mul_of_nonneg_left h_step_25519 aux_sym_1930.le
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = ⌈ℓ / Real.log 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨hu1, hu2⟩ := ExpLogNs20.log_le_lem_490 h_step_6812
  rw [← hu] at hu1 hu2
  obtain ⟨k₁, hk⟩ : ∃ k₁ : ℕ, k₁ = ⌈A⌉₊ := ⟨_, rfl⟩
  have aux_sym_6640 : A ≤ k₁ := by rw [hk]; exact Nat.le_ceil A
  have aux_sym_969 : (k₁ : ℝ) ≤ A + 1 := by rw [hk]; exact (Nat.ceil_lt_add_one h_step_37854).le
  have h_step_52531 : 0 ≤ (u : ℝ) * Real.log 2 := by positivity
  have h_step_43633 : 1 ≤ Θ ^ (2 * K) := one_le_pow₀ (by linarith)
  have h_step_41110 : (⌈Θ ^ (2 * K)⌉₊ : ℝ) ≤ Θ ^ (2 * K + 1) := by
    have h1 := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Θ ^ (2 * K))).le
    have h2 : Θ ^ (2 * K) * 2 ≤ Θ ^ (2 * K) * Θ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [pow_succ]
    linarith
  refine ⟨⌈Θ ^ (2 * K)⌉₊, k₁ * u + u, k₁ * u, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ ⌈Θ ^ (2 * K)⌉₊ := h_step_43633.trans (Nat.le_ceil _)
    exact_mod_cast this
  · calc (⌈Θ ^ (2 * K)⌉₊ : ℝ) ≤ Θ ^ (2 * K + 1) := h_step_41110
      _ = x ^ (a₁ * (2 * K + 1)) := by
        rw [hΘ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        push_cast
        ring_nf
  · have e : (aux_sym_2031 + 2 * h_step_18415) * n * Real.log n = (aux_sym_2031 + 2 * h_step_18415) * ℓ := by rw [hℓ]; ring
    rw [e]
    have h1 : A * ℓ ≤ k₁ * (u * Real.log 2) := mul_le_mul aux_sym_6640 hu1 h_step_6812 (Nat.cast_nonneg _)
    have h2 : (aux_sym_2031 + 2 * h_step_18415) * ℓ ≤ A * ℓ :=
      mul_le_mul_of_nonneg_right (by rw [hA]; linarith [le_abs_self aux_sym_2031])              h_step_6812
    push_cast
    linarith
  · have e : (A + 3) * n * Real.log n = (A + 3) * ℓ := by rw [hℓ]; ring
    rw [e]
    have h1 : ((k₁ : ℝ) + 1) * (u * Real.log 2) ≤ (A + 2) * (ℓ + Real.log 2) :=
      mul_le_mul (by linarith) hu2 h_step_52531 (by linarith)
    push_cast
    linarith
  intro sc h hS hs1 aux_sym_4074
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc1
  obtain ⟨aux_sym_9572, h_step_14262, h_step_6216, h_step_17128, h_step_25912, h_step_51360, h_step_23698, h_step_46751, h_step_25195⟩ := ExpLogNs4.log_le_lem_745 hx1 hc0 hS
  have aux_sym_8602 : 0 < h := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_8128 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_step_17128
  have h_step_26730 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_25833 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_step_21851
  have h_step_5704 : η ≤ 1 / 50 := h_step_29774.trans e2
  have h_step_11120 : η⁻¹ ≤ x ^ |a| := by
    have h1 : η⁻¹ ≤ (x ^ (-a))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hx0 _) h_step_21851
    rw [Real.rpow_neg hx0.le, inv_inv] at h1
    exact h1.trans (hrp (le_abs_self a))
  have h_step_31459 : 0 ≤ Real.log ε⁻¹ := by rw [h_step_10978]; exact mul_nonneg h_step_10439.le (by linarith)
  have h_step_1579 : Real.log ε⁻¹ ≤ h_step_18415 * Real.log x := by rw [h_step_10978]; exact mul_le_mul_of_nonneg_left h_step_44945 h_step_10439.le
  obtain ⟨h_step_10817, h_step_37521, h_step_17464⟩ := ExpLogNs4.aux_le_lem_2625 hS aux_sym_8602 h_step_25833 h_step_5704 h_step_49250 h_step_18414 h_step_10439 h_step_56169 aux_sym_6595 h_step_11120 h_step_31459 h_step_1579
    h_step_50969 h_step_37971 (by rw [ha₁] at h_step_14882; linarith)
  have h_step_24503 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) h_step_45320
  have h_step_18645 : |B| * Real.log x ≤ M * Real.log x := mul_le_mul_of_nonneg_right aux_sym_9596 h_step_45320
  have h_step_34049 : Real.log sc.Y ≤ M * Real.log x := by linarith [hS.log_fld_51]
  have h_step_33416 : Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) := le_mul_of_one_le_left h_step_8128 (by linarith)
  have h_step_10153 : Real.log (h * sc.T) ≤ |B| * Real.log x := by linarith [hS.log_fld_51]
  have h_step_15722 : ((c₀ : ℝ) + 10) * Real.log sc.T ≤ ℓ / 8 := by
    have h1 : 8 * ((c₀ : ℝ) + 10) * |B| / ϑ ≤ n := h_step_43433.trans h_step_40366
    rw [div_le_iff₀ aux_sym_4395] at h1
    have h2 : ((c₀ : ℝ) + 10) * Real.log sc.T ≤ ((c₀ : ℝ) + 10) * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left (h_step_23698.trans h_step_10153) (by positivity)
    have h3 : 8 * ((c₀ : ℝ) + 10) * |B| * Real.log x ≤ n * ϑ * Real.log x := mul_le_mul_of_nonneg_right h1 h_step_45320
    linarith
  have h_step_28640 : (C₁ : ℝ) ≤ n := h_step_28967.trans h_step_40366
  have h_step_947 : (C₁ : ℝ) * Real.log (κ * n) ≤ ℓ / 8 := by
    have h1 : 8 * (C₁ : ℝ) * (2 * h_step_18415 + 2) ≤ n := h_step_15862.trans h_step_40366
    have h2 : (C₁ : ℝ) * Real.log (κ * n) ≤ C₁ * ((2 * h_step_18415 + 2) * Real.log n) := mul_le_mul_of_nonneg_left h_step_23305 aux_sym_1323
    have h3 : 8 * (C₁ : ℝ) * (2 * h_step_18415 + 2) * Real.log n ≤ n * Real.log n :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    rw [hℓ]
    linarith
  have h_step_19810 : (C₁ : ℝ) ≤ Real.exp (Real.log n / 8) := by
    rcases Nat.eq_zero_or_pos C₁ with h0 | h0
    · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
    · have aux_sym_9176 : (0 : ℝ) < C₁ := by exact_mod_cast h0
      refine ExpLogNs20.exp_le_of_log_lem             aux_sym_9176 ?_
      have := le_abs_self (Real.log C₁)
      linarith
  have aux_sym_4735 : (C₁ : ℝ) ^ n ≤ Real.exp (ℓ / 8) := by
    calc (C₁ : ℝ) ^ n ≤ Real.exp (Real.log n / 8) ^ n := pow_le_pow_left₀ aux_sym_1323 h_step_19810 n
      _ = Real.exp (ℓ / 8) := by rw [← Real.exp_nat_mul, hℓ]; congr 1; ring
  have aux_sym_2947 : ((κ : ℝ) * n) ^ C₁ ≤ Real.exp (ℓ / 8) :=
    ExpLogNs20.exp_le_lem_70 (by positivity) (by linarith) h_step_947
  have aux_sym_3652 : sc.T ^ c₀ ≤ Real.exp (ℓ / 8) := ExpLogNs20.exp_le_lem_70 aux_sym_4786.le (by linarith) (by linarith)
  have aux_sym_4384 : sc.T ^ 10 ≤ Real.exp (ℓ / 8) :=
    ExpLogNs20.exp_le_lem_70 aux_sym_4786.le (by linarith)
      (by push_cast; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c₀) h_step_26730])
  have aux_sym_6491 : ∀ k : ℕ, ((C₁ : ℝ) / ε) ^ k ≤ Real.exp (k * ((1 + h_step_18415) * Real.log n)) := by
    intro k
    refine ExpLogNs20.exp_le_lem_70 (div_nonneg aux_sym_1323 hε0.le)
      (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (by linarith) (by linarith))) ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    rcases Nat.eq_zero_or_pos C₁ with h0 | h0
    · rw [h0, Nat.cast_zero, zero_div, Real.log_zero]
      exact mul_nonneg (by linarith) (by linarith)
    · have aux_sym_9176 : (0 : ℝ) < C₁ := by exact_mod_cast h0
      rw [div_eq_mul_inv, Real.log_mul   aux_sym_9176.ne' (inv_pos.2 hε0).ne', h_step_10978]
      have := Real.log_le_log aux_sym_9176 h_step_28640
      linarith
  have h_step_38569 : ((C₁ : ℝ) / ε) ^ n ≤ Real.exp ((1 + h_step_18415) * ℓ) := (aux_sym_6491 n).trans_eq (by rw [hℓ]; ring_nf)
  have h_step_37808 : ((C₁ : ℝ) / ε) ^ (2 * n) ≤ Real.exp ((2 + 2 * h_step_18415) * ℓ) :=
    (aux_sym_6491 (2 * n)).trans_eq (by rw [hℓ]; push_cast; ring_nf)
  obtain ⟨h_step_10265, aux_sym_3331, h_step_41006, h_step_8279, h_step_21260, h_step_46974, h_step_39693⟩ := ExpLogNs4.aux_sym_3255 hA h_step_10439 h_step_6812 h_step_40582 aux_sym_6640 aux_sym_969 hu1 hu2 h_step_38569 h_step_37808
    aux_sym_4735 aux_sym_2947 aux_sym_3652 aux_sym_4384 (pow_nonneg (div_nonneg aux_sym_1323 hε0.le) _) (by positivity) (by positivity) (pow_nonneg aux_sym_4786.le _)
  have h_step_46448 : Real.log (((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ)) ≤ (A + 7) * n * Real.log n := by
    rw [aux_sym_3331, Real.log_exp, show (A + 7) * n * Real.log n = (A + 7) * ℓ by rw [hℓ]; ring]
    exact h_step_10265
  have h_step_29013 : Real.log (((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ)) ≤ Θ := by
    rw [aux_sym_3331, Real.log_exp]
    have h1 : (A + 7) * ℓ ≤ M * ℓ := mul_le_mul_of_nonneg_right h_step_5088 h_step_6812
    have h2 : ℓ ≤ x * Real.log x := h_step_5524.trans (mul_le_mul_of_nonneg_right hnx h_step_45320)
    have h3 : M * ℓ ≤ M * (x * Real.log x) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 : 0 ≤ M * Real.log x := mul_nonneg (by linarith) h_step_45320
    linarith
  have h_step_55190 : (sc.n : ℝ) * Real.log sc.Y ≤ x ^ 2 :=
    (mul_le_mul h_step_25195 h_step_34049 h_step_25912 (by linarith)).trans aux_sym_8197
  have h_step_51316 : x ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_step_35508 : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.aux_sym_5686
    have h1 : (x ^ (c : ℝ)) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos hx0 _).le h_step_35508 (by norm_num)
    rw [← Real.rpow_mul hx0.le] at h1
    refine le_trans ?_ h1
    rw [← Real.rpow_two]
    exact hrp (by linarith)
  have h_step_39840 : sc.e ≤ sc.T ^ (-20 : ℝ) := by
    rw [hS.aux_sym_3761, Real.rpow_neg aux_sym_4786.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 hce)
  have h_step_41210 : Θ ^ c₀ ≤ sc.T := by
    have h_step_35508 : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.aux_sym_5686
    rw [hΘ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    exact (hrp hca).trans h_step_35508
  have hϖ : (nnrealDef_219 h : ℝ) = 2 / 5 * h := by rw [nnrealDef_219, Real.coe_toNNReal _ (by linarith)]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈(nnrealDef_219 h : ℝ) * Θ ^ C₁⌉₊ := ⟨_, rfl⟩
  have h_step_31068 : (R : ℝ) ≤ (nnrealDef_219 h : ℝ) * Θ ^ (C₁ + 1) := by
    have h_step_32936 : 1 ≤ Θ ^ C₁ := one_le_pow₀ (by linarith)
    have hy : 1 ≤ (nnrealDef_219 h : ℝ) * Θ ^ C₁ := by
      rw [hϖ]
      have : (1 : ℝ) ≤ 2 / 5 * h := by linarith [sc.aux_sym_5686]
      exact one_le_mul_of_one_le_of_one_le this h_step_32936
    have h1 : (R : ℝ) ≤ (nnrealDef_219 h : ℝ) * Θ ^ C₁ + 1 := by
      rw [hR]; exact (Nat.ceil_lt_add_one (by linarith)).le
    have h2 : (nnrealDef_219 h : ℝ) * Θ ^ C₁ * 2 ≤ (nnrealDef_219 h : ℝ) * Θ ^ C₁ * Θ :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [pow_succ, ← mul_assoc]
    linarith
  have h_step_7795 : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₀ ≤
      Real.exp (3 * sc.n * Real.log sc.Y) := by
    have h_step_53591 : (h * sc.T) ^ c₀ ≤ Real.exp (Real.log sc.Y) :=
      ExpLogNs20.exp_le_lem_70 (by linarith) h_step_25912
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_50969) h_step_8128).trans h_step_51360)
    have h_step_6022 : (A + 8) * Real.log x ≤ Real.log sc.Y := by
      have h1 := mul_le_mul_of_nonneg_right h_step_54585 h_step_45320
      linarith
    have hsn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
    have aux_sym_5336 : (A + 8) * ℓ ≤ (A + 8) * (n * Real.log x) := mul_le_mul_of_nonneg_left h_step_5524 (by linarith)
    have aux_sym_5555 : n * ((A + 8) * Real.log x) ≤ n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_step_6022 aux_sym_1930.le
    have aux_sym_3657 : (n : ℝ) * Real.log sc.Y ≤ sc.n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs1) h_step_25912
    have h_step_2818 : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) ≤ Real.exp ((A + 7) * ℓ) := by
      rw [aux_sym_3331]; exact Real.exp_le_exp.2 h_step_10265
    exact ExpLogNs4.exp_le_lem_98 h_step_37854 h_step_6812 h_step_2818 aux_sym_4735 aux_sym_2947 h_step_53591 (by positivity) (by positivity)
      (pow_nonneg (by linarith) _) (by linarith) (le_mul_of_one_le_left h_step_25912 hsn)
  have h_step_10782 : AuxNs3334 ce C₁ c₀ B x sc h η ε Θ n κ ⌈Real.log ε⁻¹ / η⌉₊ ⌈Real.log 2 / η⌉₊
      (2 ^ (k₁ * u + u + 2 * u)) R :=
    { aux_sym_4392 := aux_sym_10207.AuxNs200.AuxStruct21.aux_lem_30996 hx1 h_step_50969 hS
      hh := aux_sym_8602
      hη := h_step_25833
      aux_sym_600 := h_step_5704
      wide := h_step_10817
      aux_sym_8111 := h_step_17464
      aux_sym_4140 := by
        unfold aux_sym_7357.auxDef_12108
        exact ⟨h_step_34892.elim (fun h5 => h5.trans h_step_14262) False.elim, h_step_55190.trans h_step_51316, h_step_39840⟩
      fld_1356 := h_step_37521
      fld_220 := by
        have : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
        omega
      ε_pos := hε0
      aux_sym_4997 := h_step_35997
      fld_690 := rfl
      m_pos := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
      aux_sym_2600 := hs1
      fld_2815 := h_step_4250
      fld_1792 := h_step_14765
      fld_2933 := h_step_49939
      log_fld_42 := by linarith
      aux_sym_1209 := by linarith
      fld_2450 := h_step_41210
      fld_1783 := by linarith
      log_fld_32 := h_step_55190.trans h_step_7299
      log_fld_11 := by linarith
      fld_144 := h_step_11120.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith))
      log_fld_28 := rfl
      aux_sym_9750 := rfl
      aux_sym_3267 := h_step_41006
      aux_sym_9794 := h_step_29013
      fld_1518 := by rw [hR]; exact Nat.le_ceil _ }
  exact ⟨Θ, ⌈Real.log ε⁻¹ / η⌉₊, ⌈Real.log 2 / η⌉₊, 2 ^ (k₁ * u + u + 2 * u), R, 2 ^ (k₁ * u + u + u), h_step_10782,
    aux_sym_8098, h_step_31068, h_step_46448, h_step_8279, h_step_21260, h_step_46974, h_step_39693, h_step_7795, Nat.le_ceil _, h_step_41110⟩

end aux_sym_10207.Base
