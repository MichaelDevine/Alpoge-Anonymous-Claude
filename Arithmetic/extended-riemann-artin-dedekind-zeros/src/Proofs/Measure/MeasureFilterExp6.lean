module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureExpLogLe3
public import Proofs.Finset.FinsetLe13
public import Proofs.Measure.MeasureZmodPrime130
public import Proofs.Measure.MeasureExpNnrealEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs4769
open aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

namespace MeasureFilterNs13

theorem aux_lem_20748 (g : aux_sym_6503) {m : ℕ} (i₀ kl aux_sym_2565 : ℕ) (hK : i₀ + aux_sym_2565 ≤ g.K) (α : AuxStruct196 1 m) :
    g.AuxNs4445 (AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold AuxNs77.nnrealFinsetIndicatorDef_8
    refine Finset.sum_congr rfl fun i' _ => ?_
    by_cases h : i' = i
    · subst h
      rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ']
      rfl
    · rw [Set.indicator_of_notMem (fun h' => h (aux_sym_10207.aux_sym_142.AuxNs3728.aux_eq_lem_7828 h' hμ)),
        Set.indicator_of_notMem (fun h' => h (aux_sym_10207.aux_sym_142.AuxNs3728.aux_eq_lem_7828 h' hμ'))]
  · unfold AuxNs77.nnrealFinsetIndicatorDef_8
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Set.indicator_of_notMem (hμ i (by have := (Finset.mem_Ico.1 hi).2; omega)), mul_zero]

theorem aux_le_lem_10403 (g : aux_sym_6503) {m : ℕ} (i₀ kl aux_sym_2565 : ℕ) (α : AuxStruct196 1 m) (j : ℕ) (μ : ℝ) :
    AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 α j μ ≤ 1 := by
  unfold AuxNs77.nnrealFinsetIndicatorDef_8
  have hc : ∀ i, (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ 1 := by
    intro i
    split_ifs
    · rcases Nat.eq_zero_or_pos m with h0 | h0
      · simp [h0]
      · refine div_le_one_of_le₀ ?_ (by positivity)
        have h1 : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
        exact h1.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    · exact le_rfl
    · exact zero_le_one
  by_cases hex : ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565), μ ∈ g.aux_sym_2084 i
  · obtain ⟨i, hi, hμ⟩ := hex
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
      exact hc i
    · intro b _ hb
      rw [Set.indicator_of_notMem (fun h => hb (aux_sym_10207.aux_sym_142.AuxNs3728.aux_eq_lem_7828 h hμ)), mul_zero]
    · intro h
      exact absurd hi h
  · push_neg at hex
    rw [Finset.sum_eq_zero fun i hi => by rw [Set.indicator_of_notMem (hex i hi), mul_zero]]
    exact zero_le_one

theorem exp_log_le_lem_14 (Y : ℝ) (n : ℕ) (hn : 1 ≤ n) : Y ^ n ≤ Real.exp (n * Real.log Y) := by
  rcases eq_or_ne Y 0 with h | h
  · subst h
    rw [zero_pow (by omega)]
    exact (Real.exp_pos _).le
  · calc Y ^ n ≤ |Y| ^ n := by rw [← abs_pow]; exact le_abs_self _
      _ = Real.exp (n * Real.log Y) := by
        rw [← Real.log_abs, ← Real.exp_log (pow_pos (abs_pos.2 h) n), Real.log_pow]

end MeasureFilterNs13

set_option maxHeartbeats 800000 in
theorem aux_sym_3255 (h_step_8873 : aux_sym_9833.expNnrealDef_4) : ∃ c₀ : ℕ, ∀ ce D : ℕ, ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g →
    aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → aux_sym_7357.auxDef_12108 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ kl : ℕ), kl ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∃ (q q' N₁ R : ℕ) (_ : NeZero q) (_ : NeZero q') (_ : NeZero N₁) (_ : w.AuxNs3805 sc q (nnrealFinsetIndicatorDef_6 g f))
      (_ : ∀ α : Unit × Fin (m + 1), w.AuxNs3805 sc N₁ (AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), α.2))),
      Θ ^ ((D : ℝ) * Θ) ≤ N₁ ∧ (N₁ : ℝ) * Θ ^ ((D : ℝ) * Θ) ≤ q' ∧ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q ∧
      Real.log q ≤ (D + c₂) * Θ ^ 3 ∧ 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' ∧ 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁ ∧
      (ϖ : ℝ) * sc.G ^ 2 ≤ R ∧ (R : ℝ) ≤ sc.G ^ 3 := by
  refine ⟨0, fun ce D => ?_⟩
  obtain ⟨cF, hF⟩ := aux_sym_10207.aux_sym_5838.AuxNs5409.log_nnreal_le_lem_10 h_step_8873 ce
  refine ⟨cF + D + 22, fun c hc => ?_⟩
  intro w sc g h_step_5876 hW hG h_step_50137 _ he Θ r m k hm aux_sym_1068 hrn h_step_8765 hΘ aux_sym_7601 h_step_55190 h_step_45884 _ ϖ i₀ kl _ hK hϖ f aux_sym_875 hft
  have h_step_25428 : (10 : ℝ) ≤ c := by exact_mod_cast (show 10 ≤ c by omega)
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_step_50137.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_45916 := g.fld_2271
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) hW.2.2.1
  have hB1 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have hB0 : 0 < g.β * sc.T := by linarith
  have h_step_8625 : Real.log sc.T ≤ Θ := by
    have := Real.log_le_log aux_sym_4786 (le_mul_of_one_le_left aux_sym_4786.le h_step_10953)
    linarith
  have hτ : g.β⁻¹ ≤ sc.τ := h_step_5876.1.2
  have h_step_31128 : 0 < sc.τ := lt_of_lt_of_le (inv_pos.2 h_step_45916) hτ
  have h_step_34208 : sc.τ⁻¹ ≤ g.β := (inv_le_comm₀ h_step_31128 h_step_45916).2 hτ
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have h_step_38994 : Real.log Θ ≤ Θ := (Real.log_le_sub_one_of_pos h_step_23845).trans (by linarith)
  have h_step_54183 : Θ ≤ Θ ^ 2 := by nlinarith
  have h_step_7507 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_left hΘ (sq_nonneg Θ)
    linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have h_step_50977 : (0 : ℝ) ≤ cF := Nat.cast_nonneg cF
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have eB : g.β * sc.T ≤ Real.exp Θ := by
    rw [← Real.exp_log hB0]
    exact Real.exp_le_exp.2 h_step_45884
  have eT : sc.T ≤ Real.exp Θ := by
    rw [← Real.exp_log aux_sym_4786]
    exact Real.exp_le_exp.2 h_step_8625
  have aux_sym_7699 : sc.Y ^ sc.n ≤ Real.exp Θ :=
    (MeasureFilterNs13.exp_log_le_lem_14 _ _ sc.aux_sym_1418).trans (Real.exp_le_exp.2 h_step_55190)
  have h_step_1314 : 1 ≤ Θ ^ ((D : ℝ) * Θ) := Real.one_le_rpow h_step_36657 (mul_nonneg hD0 h_step_23845.le)
  have h_step_22431 : (D : ℝ) * Θ ^ 2 ≤ ((D : ℝ) + cF + 2) * Θ ^ 2 := by nlinarith [sq_nonneg Θ]
  have aux_sym_2418 : Θ ^ ((D : ℝ) * Θ) ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
    rw [Real.rpow_def_of_pos h_step_23845]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left h_step_38994 (mul_nonneg hD0 h_step_23845.le)
    linarith
  have h_step_42224 : (g.β * sc.T) ^ cF ≤ Real.exp (cF * Θ) := by
    calc (g.β * sc.T) ^ cF ≤ Real.exp Θ ^ cF := pow_le_pow_left₀ hB0.le eB cF
      _ = Real.exp (cF * Θ) := (Real.exp_nat_mul Θ cF).symm
  have eA : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
    have h1 := mul_le_mul aux_sym_7699 h_step_42224 (pow_nonneg hB0.le _) (Real.exp_pos _).le
    rw [← Real.exp_add] at h1
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left h_step_54183 h_step_50977
    nlinarith
  have eZ : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ 10 * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
    have h1 : 10 * sc.Y ^ sc.n * sc.T ≤ 10 * Real.exp Θ * sc.T :=
      mul_le_mul_of_nonneg_right (by linarith) aux_sym_4786.le
    have h2 : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ 10 * Real.exp Θ * sc.T / sc.τ := div_le_div_of_nonneg_right h1 h_step_31128.le
    have h3 : 10 * Real.exp Θ * sc.T / sc.τ ≤ 10 * Real.exp Θ * (sc.T * g.β) := by
      rw [div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_34208 aux_sym_4786.le) (by positivity)
    have h4 : sc.T * g.β ≤ Real.exp Θ := by linarith
    have h5 : Real.exp Θ * Real.exp Θ ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg Θ])
    linarith [mul_le_mul_of_nonneg_left h4 (Real.exp_pos Θ).le]
  have aux_sym_4735 : 1 ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := Real.one_le_exp (by positivity)
  have h_step_266 : 1 ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := one_le_mul_of_one_le_of_one_le aux_sym_4735 aux_sym_4735
  have hM1 : 1 ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) := le_trans h_step_1314 (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_4270 : max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) ≤ 10 * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) :=
    max_le (max_le (by linarith [Real.exp_pos (((D : ℝ) + cF + 2) * Θ ^ 2)]) (by linarith [Real.exp_pos (((D : ℝ) + cF + 2) * Θ ^ 2)])) eZ
  set N₁ : ℕ := ⌈max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ)⌉₊ with hN₁
  have hMN : max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) ≤ N₁ := Nat.le_ceil _
  have hN1 : (1 : ℝ) ≤ N₁ := le_trans hM1 hMN
  have h_step_23915 : (N₁ : ℝ) ≤ 2 * max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) by linarith)
    linarith
  set q' : ℕ := ⌈(N₁ : ℝ) * Θ ^ ((D : ℝ) * Θ)⌉₊ with hq'
  have h_step_23114 : (N₁ : ℝ) * Θ ^ ((D : ℝ) * Θ) ≤ q' := Nat.le_ceil _
  have h_step_14819 : (N₁ : ℝ) ≤ N₁ * Θ ^ ((D : ℝ) * Θ) := le_mul_of_one_le_right (by linarith) h_step_1314
  have h_step_49222 : (q' : ℝ) ≤ 40 * (Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2)) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ N₁ * Θ ^ ((D : ℝ) * Θ) by linarith)
    have h2 := mul_le_mul (show (N₁ : ℝ) ≤ 20 * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) by linarith) aux_sym_2418 (by linarith) (by positivity)
    linarith
  set q : ℕ := ⌈(q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10⌉₊ with hq
  have h_step_22689 : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q := Nat.le_ceil _
  have h_step_31944 : (q' : ℝ) ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by
    have h1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
    have h3 : (1 : ℝ) ≤ 3 ^ r * (r + 1) := one_le_mul_of_one_le_of_one_le h1 (by linarith)
    have h4 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le h3 h2
    have := le_mul_of_one_le_right (Nat.cast_nonneg q' : (0 : ℝ) ≤ q') h4
    linarith
  have h_step_36625 : (q : ℝ) ≤ 2 * ((q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 by linarith)
    linarith
  have aux_sym_1386 : (1 : ℝ) ≤ q := by linarith
  have h_step_37499 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q := by linarith [le_trans (le_max_right _ _) (le_max_left _ _ : _ ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ))]
  have h_step_48168 : (N₁ : ℝ) ≤ q := by linarith
  have h_step_28678 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have f1 : (3 : ℝ) ^ r ≤ Real.exp 2 ^ r := pow_le_pow_left₀ (by norm_num) h_step_28678 r
  have f2 : (r : ℝ) + 1 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have aux_sym_2616 : sc.T ^ 10 ≤ Real.exp Θ ^ 10 := pow_le_pow_left₀ aux_sym_4786.le eT 10
  have m1 := mul_le_mul h_step_49222 f1 (by positivity) (by positivity)
  have aux_sym_1112 := mul_le_mul m1 f2 (by positivity) (by positivity)
  have aux_sym_9946 := mul_le_mul aux_sym_1112 aux_sym_2616 (by positivity) (by positivity)
  have hXe : Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp 2 ^ r * Real.exp r * Real.exp Θ ^ 10 = Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2 + ((D : ℝ) + cF + 2) * Θ ^ 2 + (r : ℝ) * 2 + r + ((10 : ℕ) : ℝ) * Θ) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  have h80 : (80 : ℝ) ≤ Real.exp 7 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 := pow_le_pow_left₀ (by norm_num) h1 7
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    linarith
  have h_step_12378 : (q : ℝ) ≤ Real.exp (7 + (((D : ℝ) + cF + 2) * Θ ^ 2 + ((D : ℝ) + cF + 2) * Θ ^ 2 + (r : ℝ) * 2 + r + ((10 : ℕ) : ℝ) * Θ)) := by
    rw [Real.exp_add, ← hXe]
    have := mul_le_mul_of_nonneg_right h80 (show 0 ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp 2 ^ r * Real.exp r * Real.exp Θ ^ 10 by positivity)
    linarith
  have h_step_7959 : Real.log q ≤ 7 + (((D : ℝ) + cF + 2) * Θ ^ 2 + ((D : ℝ) + cF + 2) * Θ ^ 2 + (r : ℝ) * 2 + r + ((10 : ℕ) : ℝ) * Θ) := by
    have := Real.log_le_log (by linarith) h_step_12378
    rwa [Real.log_exp] at this
  push_cast at h_step_7959
  have h_step_44846 : Real.log q ≤ ((D : ℝ) + (cF + D + 22 : ℕ)) * Θ ^ 3 := by
    push_cast
    have a1 := mul_le_mul_of_nonneg_left h_step_7507 hD0
    have a2 := mul_le_mul_of_nonneg_left h_step_7507 h_step_50977
    have a3 := mul_nonneg hD0 (sq_nonneg Θ)
    have aux_sym_6438 := mul_nonneg h_step_50977 (sq_nonneg Θ)
    linarith
  have aux_sym_5406 : (2 * c : ℝ) * Θ ^ 3 ≤ Θ ^ c := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) (c - 3)
    have hcast : ((c - 3 : ℕ) : ℝ) = (c : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hcast, show 1 + (Θ - 1) = Θ by ring] at hb
    have h_step_46925 := mul_le_mul_of_nonneg_left (show (99 : ℝ) ≤ Θ - 1 by linarith) (show (0 : ℝ) ≤ (c : ℝ) - 3 by linarith)
    have h_step_29595 : (2 * c : ℝ) ≤ Θ ^ (c - 3) := by linarith
    calc (2 * c : ℝ) * Θ ^ 3 ≤ Θ ^ (c - 3) * Θ ^ 3 := mul_le_mul_of_nonneg_right h_step_29595 (pow_nonneg h_step_23845.le 3)
      _ = Θ ^ c := by rw [← pow_add]; congr 1; omega
  have h_step_37798 : Real.log q ≤ sc.T := by
    have h1 : ((D : ℝ) + (cF + D + 22 : ℕ)) ≤ 2 * c := by
      have : D + (cF + D + 22) ≤ 2 * c := by omega
      exact_mod_cast this
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg h_step_23845.le 3)
    linarith
  have h_step_33088 : Real.log N₁ ≤ sc.T := le_trans (Real.log_le_log (by linarith) h_step_48168) h_step_37798
  have aux_sym_2439 : q ≠ 0 := (Nat.cast_pos.1 (by linarith : (0 : ℝ) < q)).ne'
  have h_step_53183 : q' ≠ 0 := (Nat.cast_pos.1 (by linarith : (0 : ℝ) < q')).ne'
  have aux_sym_6804 : N₁ ≠ 0 := (Nat.cast_pos.1 (by linarith : (0 : ℝ) < N₁)).ne'
  haveI : NeZero q := ⟨aux_sym_2439⟩
  haveI : NeZero N₁ := ⟨aux_sym_6804⟩
  have h_step_8023 : aux_sym_4585 cF sc g sc.T := aux_sym_10207.aux_sym_142.AuxNs1394.AuxNs2957.aux_lem_15531 (by omega) hW
  have h_step_52251 : (g.β * sc.T) ^ cF ≤ sc.G := le_trans (pow_le_pow_right₀ hB1 (by omega)) hG
  obtain ⟨J₁⟩ := hF w sc g h_step_8023 h_step_52251 he hτ (nnrealFinsetIndicatorDef_6 g f) q (aux_sym_10207.MeasureZmodNs45.aux_lem_1722 g f aux_sym_875)
    (aux_sym_10207.aux_sym_142.AuxNs3728.aux_lem_25533 g f) (aux_sym_10207.aux_sym_142.AuxNs3728.aux_le_lem_3636 g f) h_step_37499 h_step_37798
  have h_step_18401 : ∀ α : Unit × Fin (m + 1),
      Nonempty (w.AuxNs3805 sc N₁ (AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), α.2))) := fun α =>
    hF w sc g h_step_8023 h_step_52251 he hτ _ N₁ (aux_lem_6177 g (by omega) i₀ kl _ _) (MeasureFilterNs13.aux_lem_20748 g i₀ kl _ hK _)
      (MeasureFilterNs13.aux_le_lem_10403 g i₀ kl _ _) (by linarith [le_trans (le_max_right _ _) (le_max_left _ _ : _ ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ))])
      h_step_33088
  have aux_sym_4200 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ g.fld_2681.le)) hW.2.1
    exact_mod_cast (show i₀ ≤ g.K by omega)
  have h_step_27561 : g.β * sc.T ≤ sc.G := by
    have := pow_le_pow_right₀ hB1 (show 1 ≤ c by omega)
    rw [pow_one] at this
    linarith
  have h_step_27148 : (ϖ : ℝ) ≤ 2 / 5 * sc.G := by
    rw [hϖ]
    have := mul_le_mul_of_nonneg_left aux_sym_4200 h_step_45916.le
    linarith
  have aux_sym_7803 : 2 ≤ sc.G := by
    have h_step_42554 : (10 : ℝ) ^ 1 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [pow_one] at h_step_42554
    have h_step_53901 : (10 : ℝ) ≤ sc.T := le_trans h_step_42554 h_step_50137.1
    have := le_mul_of_one_le_left aux_sym_4786.le h_step_10953
    linarith
  have aux_sym_7114 : sc.G ≤ sc.G ^ 3 := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ sc.G by linarith) (show 1 ≤ 3 by norm_num)
    rwa [pow_one] at this
  have h_step_7253 : (ϖ : ℝ) * sc.G ^ 2 ≤ 2 / 5 * sc.G ^ 3 := by
    have := mul_le_mul_of_nonneg_right h_step_27148 (sq_nonneg sc.G)
    linarith
  have hR := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ϖ * sc.G ^ 2 by positivity)
  refine ⟨q, q', N₁, ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, ⟨aux_sym_2439⟩, ⟨h_step_53183⟩, ⟨aux_sym_6804⟩, J₁, fun α => (h_step_18401 α).some,
    by linarith [le_trans (le_max_left _ _) (le_max_left (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ))], h_step_23114, h_step_22689, h_step_44846, ?_, ?_, Nat.le_ceil _, by linarith⟩
  · have h_step_51894 : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ q' := by linarith [le_max_right (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ)]
    rw [div_le_iff₀ h_step_31128] at h_step_51894
    linarith
  · have h_step_45072 : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ N₁ := by linarith [le_max_right (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ)]
    rw [div_le_iff₀ h_step_31128] at h_step_45072
    linarith

end aux_sym_10207.aux_sym_142.AuxNs4769
