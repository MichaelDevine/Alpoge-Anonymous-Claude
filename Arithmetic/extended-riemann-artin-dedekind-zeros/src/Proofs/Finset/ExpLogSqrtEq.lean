module

public import Proofs.General.LogNnrealLe3
public import Proofs.General.AuxLeLemmas170

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs1851

open aux_sym_9833

theorem aux_eq_lem_6593 {T : ℝ} (hT : 0 ≤ T) (k : ℕ) (a : ℝ) (ha : a = (k : ℝ) / 10 ^ 5) :
    T ^ a = (T ^ (1 / 10 ^ 5 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT, ha]
  congr 1
  ring

set_option maxHeartbeats 800000 in
theorem aux_le_lem_6443 : ∀ c' : ℕ, ∃ h_step_15061 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_step_41925 Θ : ℝ} {sc : AuxStruct286} {h η : ℝ} {σ : Type} [Fintype σ] [Nonempty σ] {e ex N : ℕ}
      {D o ε Λ : ℝ} {W : σ → ℝ},
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η (2 * Fintype.card σ) → 0 ≤ D → D ≤ h * Θ → 0 ≤ o →
    o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 / 2 → 0 ≤ Λ → Λ ≤ Θ → ex ≤ e →
    3 * sc.n * Real.log sc.Y ≤ ex * Real.log 2 → (e : ℝ) * Real.log 2 ≤ h_step_41925 → Θ ^ 25 ≤ N →
    (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (∀ i, 0 ≤ W i ∧ W i ≤ sc.n) →
    h_step_41925 ≤ sc.T / 4 ∧ (5 * sc.n : ℝ) * Real.log 2 ≤ sc.T / 4 ∧ 100 ≤ (e : ℝ) * Real.log 2 ∧ sc.n * Real.log sc.Y ≤ e * Real.log 2 ∧
      Θ ^ 20 ≤ N ∧ (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) ∧
      (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ ((2 ^ (5 * sc.n) : ℕ) : ℝ) ∧
      ((2 ^ (5 * sc.n) : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ ((2 ^ e : ℕ) : ℝ) ∧
      1 ≤ Θ ^ 3 * Real.sqrt N ∧ Θ ^ 3 * Real.sqrt N ≤ sc.T ∧ N * D + h ≤ h * sc.T ∧
      Real.sqrt N * o + 1 / sc.T ≤ (Θ ^ 10)⁻¹ ∧ ε + η ≤ 1 ∧ 1 ≤ h * sc.T ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧
      (N * D + h) - N * ∑ i, h * W i *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) ≤
        h * sc.T ^ 2 / 10 ^ 9 ∧
      2 * N * ∑ _i : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      N * Λ + 2 * Θ ^ 10 ≤ Θ ^ 11 * N ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * Real.log sc.T +
          sc.T⁻¹ ≤ Θ ^ 13 * Real.sqrt N ∧
      (N * D + h) - N * ∑ i, h * W i *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) +
        sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤
        N * (D - h * (∑ i, W i) * e * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2) ∧
      (Real.sqrt N * o + 1 / sc.T) + 2 / sc.T + 2 * sc.T⁻¹ ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) := by
  intro c'
  obtain ⟨h_step_15061, hce⟩ := aux_le_lem_7664 20
  refine ⟨h_step_15061, 20, 1000, by norm_num, fun ce h_step_9678 => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hce ce h_step_9678
  refine ⟨max c₁ (2 * c' + 1), ?_⟩
  intro B x h_step_41925 Θ sc h η σ _ _ e ex N D o ε Λ W hx hS hD0 h_step_19628 h_step_6475 hole hε0 h_step_35997 h_step_24673 h_step_22425 hex h_step_55190 he h_step_48188 h_step_38920 hW
  obtain ⟨-, -, h_step_6216, h_step_51151, h_step_40926, -, -, -, h_step_1426, h_step_45494⟩ :=
    hc₁ hx (hS.mono hx (le_max_left _ _) le_rfl le_rfl)
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41466 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := h_step_41466.le
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans h_step_45494
  have aux_sym_8602 : (0 : ℝ) < h := by linarith
  have h_step_16016 : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_17000 : (100 : ℝ) ≤ h_step_41925 := hS.fld_1884
  have h_step_5602 : h_step_41925 ≤ Θ := hS.fld_583
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hS.step.fld_2754
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := by linarith
  have aux_sym_6640 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have aux_sym_6142 : (0 : ℝ) ≤ Fintype.card σ := by linarith
  have h_step_21676 : 2 * (Fintype.card σ : ℝ) ≤ Θ := by
    have := hS.step.names
    push_cast at this
    linarith
  have h_step_25833 : 0 < η := hS.fld_2681
  have h_step_21851 : η ≤ 1 / 10000 := hS.step.aux_sym_6187
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_step_17450 : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul aux_sym_8602.ne' h_step_41466.ne'
  have h_step_37385 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_2540 : 0 ≤ Real.log h := Real.log_nonneg h_step_23650
  have h_step_6004 : Real.log (h * sc.T) ≤ h_step_41925 := hS.hT
  have aux_sym_989 : 0 ≤ Real.log (h * sc.T) := by rw [h_step_17450]; linarith
  have hc : (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n := by
    have h2 : (2 * (c' : ℝ) + 1) ≤ ((max c₁ (2 * c' + 1) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right c₁ (2 * c' + 1)
    exact (mul_le_mul_of_nonneg_right h2 aux_sym_989).trans hS.log_fld_44
  have h_step_55777 : 0 ≤ (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) := mul_nonneg (by positivity) aux_sym_989
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = sc.T ^ (1 / 10 ^ 5 : ℝ) := ⟨_, rfl⟩
  rw [← hq] at h_step_1426
  have aux_sym_5406 : ∀ (k : ℕ) (a : ℝ), a = (k : ℝ) / 10 ^ 5 → sc.T ^ a = q ^ k := fun k a ha => by
    rw [hq]; exact aux_eq_lem_6593 aux_sym_4786 k a ha
  have aux_sym_2439 : 0 ≤ q := by rw [hq]; exact Real.rpow_nonneg aux_sym_4786 _
  have h_step_5398 : sc.T = q ^ 100000 := by
    rw [← aux_sym_5406 100000 1 (by norm_num), Real.rpow_one]
  have h_step_19873 : (10 : ℝ) ^ 40 ≤ q := by
    calc (10 : ℝ) ^ 40 = 100 ^ 20 := by norm_num
      _ ≤ Θ ^ 20 := pow_le_pow_left₀ (by norm_num) h_step_16016 20
      _ ≤ q := h_step_1426
  have aux_sym_1386 : (1 : ℝ) ≤ q := le_trans (by norm_num) h_step_19873
  have h_step_27044 : (0 : ℝ) < q := by linarith
  have h_step_15364 : ∀ i j : ℕ, i ≤ j → q ^ i ≤ q ^ j := fun i j hij => pow_le_pow_right₀ aux_sym_1386 hij
  have h_step_2671 : ∀ i j : ℕ, i ≤ j → Θ ^ i ≤ Θ ^ j := fun i j hij => pow_le_pow_right₀ h_step_36657 hij
  have h_step_38262 : q ≤ sc.T := by rw [h_step_5398]; exact le_self_pow₀ aux_sym_1386 (by norm_num)
  have h_step_31013 : ∀ i : ℕ, i ≤ 20 → Θ ^ i ≤ q := fun i hi => (h_step_2671 i 20 hi).trans h_step_1426
  have h_step_17690 : Θ ≤ q := by simpa using h_step_31013 1 (by norm_num)
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ h_step_36657).trans h_step_48188
  have h_step_48168 : (N : ℝ) ≤ q ^ 50 := h_step_38920.trans (le_of_eq (aux_sym_5406 50 (1 / 2000) (by norm_num)))
  have h_step_45125 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have h_step_29068 : (1 : ℝ) ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN1
  have h_step_49112 : Real.sqrt N ≤ q ^ 25 := by
    calc Real.sqrt N ≤ Real.sqrt ((q ^ 25) ^ 2) := Real.sqrt_le_sqrt (by convert h_step_48168 using 1; ring)
      _ = q ^ 25 := Real.sqrt_sq (pow_nonneg aux_sym_2439 _)
  have aux_sym_7560 := Real.log_two_gt_d9
  have h_step_24669 := Real.log_two_lt_d9
  have hTY : sc.T ≤ sc.Y := h_step_6216.trans (h_step_51151.trans h_step_40926)
  have hY : (2 : ℝ) ^ 25 ≤ sc.Y := by
    have : (2 : ℝ) ^ 25 ≤ q := le_trans (by norm_num) h_step_19873
    linarith
  have h_step_5984 : 25 * Real.log 2 ≤ Real.log sc.Y := by
    have := Real.log_le_log (by norm_num) hY
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have h_step_34828 : (sc.n : ℝ) * Real.log sc.Y ≤ h_step_41925 := hS.aux_sym_4386
  have h_step_30834 : (sc.n : ℝ) * (25 * Real.log 2) ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_step_5984 aux_sym_1930
  have h_step_4250 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.log sc.Y by linarith) aux_sym_1930
    linarith
  have h_step_46361 : (ex : ℝ) * Real.log 2 ≤ e * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hex) (by linarith)
  have hE : (100 : ℝ) ≤ e * Real.log 2 := by
    have := mul_le_mul_of_nonneg_right hn2 (show (0 : ℝ) ≤ Real.log 2 by linarith)
    linarith
  have h_step_4308 : (0 : ℝ) ≤ e * Real.log 2 := by linarith
  have h_step_33375 : (e : ℝ) * Real.log 2 ≤ Θ := he.trans h_step_5602
  have h_step_54583 : (75 * sc.n : ℝ) * Real.log 2 ≤ e * Real.log 2 := by linarith
  have h7 : 7 * sc.n ≤ e := by
    have : (75 * sc.n : ℝ) ≤ e := le_of_mul_le_mul_right h_step_54583 (by linarith)
    have : (7 * sc.n : ℝ) ≤ e := by linarith
    exact_mod_cast this
  have h_step_37309 : η * ((e : ℝ) * Real.log 2) ^ 2 ≤ 1 := by
    have aux_sym_600 := hS.fld_1681
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast] at aux_sym_600
    have aux_sym_2947 : ((e : ℝ) * Real.log 2) ^ 2 ≤ h_step_41925 ^ 20 :=
      (pow_le_pow_left₀ h_step_4308 he 2).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
    calc η * ((e : ℝ) * Real.log 2) ^ 2 ≤ (h_step_41925 ^ 20)⁻¹ * h_step_41925 ^ 20 :=
          mul_le_mul aux_sym_600 aux_sym_2947 (sq_nonneg _) (inv_nonneg.2 (pow_nonneg (by linarith) _))
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ (show (0 : ℝ) < h_step_41925 by linarith).ne')
  have h_step_47018 : Real.log sc.T ≤ Θ := by rw [h_step_17450] at h_step_6004; linarith
  have h_step_50559 : 4 * Θ ≤ sc.T := by
    have : Θ ^ 2 ≤ q := h_step_31013 2 (by norm_num)
    have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ Θ by linarith) h_step_23845
    linarith
  have hsum : ∀ X : ℝ, ∑ i, h * W i * X = h * (∑ i, W i) * X := fun X => by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h_step_54644 : 0 ≤ ∑ i, W i := Finset.sum_nonneg fun i _ => (hW i).1
  have h_step_31213 : ∑ i, W i ≤ (Fintype.card σ : ℝ) * sc.n := by
    calc ∑ i, W i ≤ ∑ _i : σ, (sc.n : ℝ) := Finset.sum_le_sum fun i _ => (hW i).2
      _ = (Fintype.card σ : ℝ) * sc.n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA : Real.log ((2 : ℝ) ^ (5 * sc.n)) = 5 * sc.n * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have h_step_51502 : 5 * (sc.n : ℝ) * Real.log 2 + (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ 5 * sc.n := by
    have := mul_le_mul_of_nonneg_left h_step_24669.le aux_sym_1930
    linarith
  have hQ : (N : ℝ) * h * ((∑ i, W i) * (5 * (sc.n : ℝ) * Real.log 2 + (2 * (c' : ℝ) + 1) * Real.log (h * sc.T))) ≤
      (N : ℝ) * h * (((Fintype.card σ : ℝ) * sc.n) * (5 * sc.n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul h_step_31213 h_step_51502 (add_nonneg (mul_nonneg (by positivity) (by linarith)) h_step_55777)
      (by positivity)) (mul_nonneg aux_sym_6804 aux_sym_8602.le)
  have hcard : (((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ) ≤ Θ * N := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) aux_sym_6804
  have h_step_56017 : Real.sqrt Θ ≤ Θ / 10 := by
    rw [show Θ / 10 = Real.sqrt ((Θ / 10) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    have h_step_40367 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_step_16016 h_step_23845
    exact Real.sqrt_le_sqrt (by rw [div_pow, show (10 : ℝ) ^ 2 = 100 by norm_num]; linarith)
  have h_step_54948 : Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) ≤ Θ / 10 * Real.sqrt N := by
    calc Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) ≤ Real.sqrt (Θ * N) := Real.sqrt_le_sqrt hcard
      _ = Real.sqrt Θ * Real.sqrt N := Real.sqrt_mul h_step_23845 _
      _ ≤ Θ / 10 * Real.sqrt N := mul_le_mul_of_nonneg_right h_step_56017 h_step_45125
  have hX : Θ ^ 11 * Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) * Real.log sc.T ≤
      Θ ^ 13 * Real.sqrt N / 10 := by
    calc Θ ^ 11 * Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) * Real.log sc.T
        ≤ Θ ^ 11 * (Θ / 10 * Real.sqrt N) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_step_54948 (pow_nonneg h_step_23845 _)) h_step_47018 h_step_37385
            (mul_nonneg (pow_nonneg h_step_23845 _) (mul_nonneg (by linarith) h_step_45125))
      _ = Θ ^ 13 * Real.sqrt N / 10 := by ring
  have h_step_30396 : 0 ≤ Θ ^ 13 * Real.sqrt N := mul_nonneg (pow_nonneg h_step_23845 _) h_step_45125
  have h_step_35930 : 20 * (Θ ^ 3 * Real.sqrt N) ≤ Θ ^ 13 * Real.sqrt N := by
    have h_step_41701 : (20 : ℝ) ≤ Θ ^ 10 := by
      have := h_step_2671 1 10 (by norm_num); simp only [pow_one] at this; linarith
    have := mul_le_mul_of_nonneg_right h_step_41701 (mul_nonneg (pow_nonneg h_step_23845 3) h_step_45125)
    linarith
  have h_step_49375 : Θ ^ 13 * Real.sqrt N ≤ q * q ^ 25 := mul_le_mul (h_step_31013 13 (by norm_num)) h_step_49112 h_step_45125 aux_sym_2439
  have h_step_16490 : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h := by
    have hl : Real.log (h * sc.T ^ 2) ≤ sc.T := by
      rw [Real.log_mul aux_sym_8602.ne' (pow_pos h_step_41466 2).ne', Real.log_pow]
      push_cast
      rw [h_step_17450] at h_step_6004
      linarith
    calc sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 6 * sc.T := mul_le_mul_of_nonneg_left hl (pow_nonneg aux_sym_4786 6)
      _ = sc.T ^ 7 := by ring
      _ ≤ sc.T ^ 20 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
      _ ≤ h := h_step_45494
  refine ⟨?_, ?_, hE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    have := mul_le_mul_of_nonneg_left (show 5 * Real.log 2 ≤ Real.log sc.Y by linarith) aux_sym_1930
    linarith
  ·
    have : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := mul_nonneg aux_sym_1930 (by linarith)
    linarith
  ·
    exact (h_step_2671 20 25 (by norm_num)).trans h_step_48188
  ·
    rw [aux_sym_5406 10000 (1 / 10) (by norm_num)]
    exact h_step_48168.trans (h_step_15364 50 10000 (by norm_num))
  ·
    have h_step_23329 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [h_step_17450]; linarith
    have aux_sym_5417 : (c' : ℝ) * Real.log sc.T ≤ sc.n * 1 := by
      have : (c' : ℝ) ≤ 2 * c' + 1 := by linarith [(Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]
      have := mul_le_mul this h_step_23329 h_step_37385 (by positivity)
      linarith
    have h_step_13241 : sc.T ^ c' ≤ Real.exp 1 ^ sc.n := by
      rw [← Real.log_le_log_iff (pow_pos h_step_41466 _) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
      exact aux_sym_5417
    have he1 : Real.exp 1 ≤ 32 / 5 := by linarith [Real.exp_one_lt_d9]
    push_cast
    calc (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ 5 ^ sc.n * (32 / 5) ^ sc.n :=
          mul_le_mul_of_nonneg_left (h_step_13241.trans (pow_le_pow_left₀ (Real.exp_pos 1).le he1 _)) (by positivity)
      _ = 2 ^ (5 * sc.n) := by rw [← mul_pow, pow_mul]; norm_num
  ·
    have aux_sym_5417 : ((2 * c' : ℕ) : ℝ) * Real.log (h * sc.T) ≤ sc.n * 1 := by
      push_cast
      linarith
    have h_step_13241 : (h * sc.T) ^ (2 * c') ≤ Real.exp 1 ^ sc.n := by
      rw [← Real.log_le_log_iff (pow_pos (mul_pos aux_sym_8602 h_step_41466) _) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_exp]
      exact aux_sym_5417
    have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    push_cast
    calc (2 : ℝ) ^ (5 * sc.n) * (h * sc.T) ^ (2 * c') ≤ 2 ^ (5 * sc.n) * 4 ^ sc.n :=
          mul_le_mul_of_nonneg_left (h_step_13241.trans (pow_le_pow_left₀ (Real.exp_pos 1).le he1 _)) (by positivity)
      _ = 2 ^ (7 * sc.n) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) h7
  ·
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_step_36657) h_step_29068
  ·
    calc Θ ^ 3 * Real.sqrt N ≤ q * q ^ 25 := mul_le_mul (h_step_31013 3 (by norm_num)) h_step_49112 h_step_45125 aux_sym_2439
      _ = q ^ 26 := by ring
      _ ≤ sc.T := by rw [h_step_5398]; exact h_step_15364 26 100000 (by norm_num)
  ·
    have hD' : D ≤ h * q := h_step_19628.trans (mul_le_mul_of_nonneg_left h_step_17690 aux_sym_8602.le)
    have h_step_22190 : (N : ℝ) * D ≤ q ^ 50 * (h * q) := mul_le_mul h_step_48168 hD' hD0 (pow_nonneg aux_sym_2439 _)
    have h_step_50676 : (1 : ℝ) ≤ q ^ 51 := one_le_pow₀ aux_sym_1386
    have h_step_47032 : 2 * q ^ 51 ≤ q ^ 100000 := by
      calc 2 * q ^ 51 ≤ q * q ^ 51 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg aux_sym_2439 _)
        _ = q ^ 52 := by ring
        _ ≤ q ^ 100000 := h_step_15364 52 100000 (by norm_num)
    rw [h_step_5398]
    calc (N : ℝ) * D + h ≤ q ^ 50 * (h * q) + h * q ^ 51 := add_le_add h_step_22190 (le_mul_of_one_le_right aux_sym_8602.le h_step_50676)
      _ = h * (2 * q ^ 51) := by ring
      _ ≤ h * q ^ 100000 := mul_le_mul_of_nonneg_left h_step_47032 aux_sym_8602.le
  ·
    have ho' : o ≤ (q ^ 50000)⁻¹ := hole.trans (le_of_eq (by rw [Real.rpow_neg aux_sym_4786, aux_sym_5406 50000 (1 / 2) (by norm_num)]))
    have hA1 : q ^ 25 * (q ^ 50000)⁻¹ ≤ (2 * q)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos h_step_27044 _) (by linarith)]
      calc q ^ 25 * (2 * q) = 2 * q ^ 26 := by ring
        _ ≤ q * q ^ 26 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg aux_sym_2439 _)
        _ = q ^ 27 := by ring
        _ ≤ 1 * q ^ 50000 := by rw [one_mul]; exact h_step_15364 27 50000 (by norm_num)
    have hB1 : (q ^ 100000)⁻¹ ≤ (2 * q)⁻¹ := inv_anti₀ (by linarith) (by
      calc 2 * q ≤ q * q := mul_le_mul_of_nonneg_right (by linarith) aux_sym_2439
        _ = q ^ 2 := by ring
        _ ≤ q ^ 100000 := h_step_15364 2 100000 (by norm_num))
    have hso : Real.sqrt N * o ≤ q ^ 25 * (q ^ 50000)⁻¹ := mul_le_mul h_step_49112 ho' h_step_6475 (pow_nonneg aux_sym_2439 _)
    have h_step_54553 : (2 * q)⁻¹ + (2 * q)⁻¹ = q⁻¹ := by
      rw [← two_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    have h_step_42165 : q⁻¹ ≤ (Θ ^ 10)⁻¹ := inv_anti₀ (pow_pos (by linarith) _) (h_step_31013 10 (by norm_num))
    rw [one_div, h_step_5398]
    linarith
  ·
    linarith
  ·
    exact one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  ·
    rw [Fintype.card_sum]
    have h3 : 3 * (q * q ^ 25) ≤ sc.T := by
      rw [h_step_5398]
      calc 3 * (q * q ^ 25) ≤ q * (q * q ^ 25) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg aux_sym_2439 (pow_nonneg aux_sym_2439 _))
        _ = q ^ 27 := by ring
        _ ≤ q ^ 100000 := h_step_15364 27 100000 (by norm_num)
    linarith
  ·
    have h_step_45406 : (N : ℝ) * Θ ^ 4 ≤ q ^ 51 := by
      have := mul_le_mul h_step_48168 (h_step_31013 4 (by norm_num)) (pow_nonneg h_step_23845 _) (pow_nonneg aux_sym_2439 _)
      calc (N : ℝ) * Θ ^ 4 ≤ q ^ 50 * q := this
        _ = q ^ 51 := by ring
    have h_step_51044 : (10 : ℝ) ^ 11 * q ^ 51 ≤ sc.T ^ 2 := by
      rw [h_step_5398]
      calc (10 : ℝ) ^ 11 * q ^ 51 ≤ q * q ^ 51 :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) h_step_19873) (pow_nonneg aux_sym_2439 _)
        _ = q ^ 52 := by ring
        _ ≤ (q ^ 100000) ^ 2 := by rw [← pow_mul]; exact h_step_15364 _ _ (by norm_num)
    rw [hsum, Fintype.card_sum]
    push_cast
    rw [hA]
    exact AuxNs941.aux_le_lem_8253 hN1 aux_sym_8602 h_step_19628 h_step_36657 aux_sym_6142 h_step_21676 aux_sym_1930 h_step_4250 h_step_54644 hE h_step_33375 hε0 h_step_35997 h_step_25833.le h_step_21851 hQ h_step_45406 h_step_51044
  ·
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, aux_sym_5406 100 (1 / 1000) (by norm_num)]
    push_cast
    rw [Real.log_pow]
    have h_step_1651 : (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ q :=
      (mul_le_mul (by linarith) h_step_33375 h_step_4308 h_step_23845).trans (by simpa [sq] using h_step_31013 2 (by norm_num))
    have h_step_35146 : (N : ℝ) * ((Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2)) ≤ q ^ 50 * q :=
      mul_le_mul h_step_48168 h_step_1651 (mul_nonneg aux_sym_6142 h_step_4308) (pow_nonneg aux_sym_2439 _)
    have h_step_47032 : 2 * (q ^ 50 * q) ≤ q ^ 100 := by
      calc 2 * (q ^ 50 * q) ≤ q * (q ^ 50 * q) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg aux_sym_2439 _) aux_sym_2439)
        _ = q ^ 52 := by ring
        _ ≤ q ^ 100 := h_step_15364 52 100 (by norm_num)
    linarith
  ·
    have g1 : (N : ℝ) * Λ ≤ N * Θ := mul_le_mul_of_nonneg_left h_step_22425 aux_sym_6804
    have g2 : 2 * Θ ^ 10 ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h_step_23845 _)
    have aux_sym_8244 : Θ ^ 11 ≤ Θ ^ 25 := h_step_2671 11 25 (by norm_num)
    have aux_sym_10718 : (N : ℝ) ≤ N * Θ := le_mul_of_one_le_right aux_sym_6804 h_step_36657
    have aux_sym_1654 : 2 * Θ ≤ Θ ^ 11 := by
      have : Θ ^ 2 ≤ Θ ^ 11 := h_step_2671 2 11 (by norm_num)
      have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ Θ by linarith) h_step_23845
      linarith
    have aux_sym_4651 : (N : ℝ) * (2 * Θ) ≤ N * Θ ^ 11 := mul_le_mul_of_nonneg_left aux_sym_1654 aux_sym_6804
    have aux_sym_421 : Θ * Θ ^ 10 = Θ ^ 11 := by ring
    linarith
  ·
    rw [Fintype.card_sum]
    have hTi : sc.T⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos aux_sym_9572
    have h_step_32037 : Θ ≤ Θ ^ 13 := by simpa using h_step_2671 1 13 (by norm_num)
    have h_step_49391 : Θ ^ 13 ≤ Θ ^ 13 * Real.sqrt N := le_mul_of_one_le_right (pow_nonneg h_step_23845 _) h_step_29068
    linarith
  ·
    rw [hsum, Fintype.card_sum]
    push_cast
    rw [hA]
    exact AuxNs941.aux_le_lem_155 hN1 aux_sym_8602 aux_sym_6640 (by linarith) hε0 hE h_step_37309 hQ h_step_16490
  ·
    rw [Real.rpow_neg aux_sym_4786, aux_sym_5406 90000 (9 / 10) (by norm_num), one_div, div_eq_mul_inv]
    have h5 : 5 * (q ^ 100000)⁻¹ ≤ (q ^ 90000)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos h_step_27044 _) (pow_pos h_step_27044 _)]
      calc 5 * q ^ 90000 ≤ q * q ^ 90000 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg aux_sym_2439 _)
        _ = q ^ 90001 := by ring
        _ ≤ 1 * q ^ 100000 := by rw [one_mul]; exact h_step_15364 _ _ (by norm_num)
    have hTi : sc.T⁻¹ = (q ^ 100000)⁻¹ := by rw [h_step_5398]
    linarith

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs1851
