module
public import Proofs.Measure.MeasureLogSqrt5
public import Proofs.Measure.MeasureGaloisNumberField77
public import Proofs.Measure.MeasureExpNnrealLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs4777
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

theorem exp_log_ne_zero_lem_5 : ∀ (h_step_28539 δ ϑ β₀ B : ℝ), 0 < δ → 0 < ϑ → 0 < β₀ → β₀ ≤ 1 / 100 →
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, 0 < η → η ≤ 1 / 100 →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (T h : ℝ) (q : ℕ) (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (k₀ : ℤ) (e₀ aux_sym_991 : ℕ) (E : ℝ),
      100 ≤ T → Real.log T ≤ B * Real.log x → 0 < h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      r ≤ n → 1 ≤ N → 1 ≤ M' → (∀ t k, g t k ≤ r) →
      (∀ t k, g t k ≠ 0 → 0 ≤ k - k₀ ∧ (k - k₀ + 1) * η ≤ β₀) →
      x ^ 2 ≤ Real.log q → (2 : ℝ) ^ aux_sym_991 ≤ 2 * q * T ^ 10 → E ≤ h_step_28539 * n ^ 2 * Real.log n + h_step_28539 →
      logCardSumDef_2 (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (auxDef_4550 e₀ aux_sym_991) E + h ≤
        h * (∑ α : Fin N × Fin n × Fin M',
            aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => g α.1 (k + k₀) - α.2.1) η n 0 (auxDef_7627 β₀ η)) * Real.log q +
          (N * n * M' : ℕ) * h * n ^ 2 * ((2 * max h_step_28539 0 + 2) * Real.log n + δ * Real.log x) := by
  intro h_step_28539 δ ϑ β₀ B hδ aux_sym_4395 h_step_45916 h_step_10953
  have hK0 : 0 ≤ max h_step_28539 0 := le_max_right _ _
  have h_step_44554 : 0 ≤ max B 0 := le_max_right _ _
  have hX : 0 ≤ (66 * max B 0 + 4 * max h_step_28539 0 + 2) / δ := div_nonneg (by linarith) hδ.le
  refine ⟨max (Real.exp 1) (((66 * max B 0 + 4 * max h_step_28539 0 + 2) / δ + 1) ^ (1 / ϑ)), ?_⟩
  intro x hx η hη h_step_21851 n hn1 hn2 T h q r N M' g k₀ e₀ aux_sym_991 E hT h_step_39657 hh aux_sym_6142 h_step_47869 hrn hN hM hg hw hq h_step_47734 hE
  have hx1 : Real.exp 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx1
  have h_step_13788 : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hxpos]; exact hx1
  have h_step_9951 : (66 * max B 0 + 4 * max h_step_28539 0 + 2) / δ + 1 ≤ (n : ℝ) := by
    have h1 : ((66 * max B 0 + 4 * max h_step_28539 0 + 2) / δ + 1) ^ (1 / ϑ) ≤ x := le_trans (le_max_right _ _) hx
    calc (66 * max B 0 + 4 * max h_step_28539 0 + 2) / δ + 1
        = (((66 * max B 0 + 4 * max h_step_28539 0 + 2) / δ + 1) ^ (1 / ϑ)) ^ ϑ := by
          rw [← Real.rpow_mul (by linarith), one_div_mul_cancel aux_sym_4395.ne', Real.rpow_one]
      _ ≤ x ^ ϑ := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 aux_sym_4395.le
      _ ≤ n := hn1
  have h_step_14462 : (1 : ℝ) ≤ n := by linarith
  have h_step_12766 : 66 * max B 0 + 4 * max h_step_28539 0 + 2 ≤ δ * n := by
    have := (div_le_iff₀ hδ).mp (by linarith : (66 * max B 0 + 4 * max h_step_28539 0 + 2) / δ ≤ n)
    linarith
  have h_step_37385 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have h_step_49658 : 0 ≤ Real.log q := le_trans (sq_nonneg x) hq
  have hln : 0 ≤ Real.log n := Real.log_nonneg h_step_14462
  have h_step_27044 : (0 : ℝ) < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · exfalso
      have h2 : x ^ 2 ≤ 0 := by simpa [h0] using hq
      nlinarith
    · exact_mod_cast h0
  have h_step_10473 : (aux_sym_991 : ℝ) * Real.log 2 ≤ Real.log q + 11 * Real.log T := by
    have h1 : Real.log ((2 : ℝ) ^ aux_sym_991) ≤ Real.log (2 * q * T ^ 10) := Real.log_le_log (by positivity) h_step_47734
    rw [Real.log_pow, Real.log_mul (mul_pos two_pos h_step_27044).ne' (pow_pos (by linarith) 10).ne',
      Real.log_mul two_ne_zero h_step_27044.ne', Real.log_pow] at h1
    have h2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    push_cast at h1
    linarith
  have h_step_2491 : 0 ≤ (aux_sym_991 : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hc0 : 0 ≤ Real.log q + 11 * Real.log T := by linarith
  have h_step_43693 : (0 : ℝ) ≤ k₀ := by exact_mod_cast aux_sym_6142
  have h_step_34010 : Real.exp (-(k₀ * η)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h_step_10660 : 0 < h * Real.exp (-(k₀ * η)) := mul_pos hh (Real.exp_pos _)
  have h_step_2979 : h * Real.exp (-(k₀ * η)) ≤ h := mul_le_of_le_one_right hh.le h_step_34010
  have aux_sym_4786 : 0 ≤ auxDef_7627 β₀ η := Int.ceil_nonneg (div_nonneg h_step_45916.le hη.le)
  have h_step_1213 : (auxDef_7627 β₀ η : ℝ) * η ≤ 1 := by
    have h2 : (auxDef_7627 β₀ η : ℝ) < β₀ / η + 1 := Int.ceil_lt_add_one (β₀ / η)
    have h3 : (auxDef_7627 β₀ η : ℝ) * η < (β₀ / η + 1) * η := mul_lt_mul_of_pos_right h2 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h3
    linarith
  have h_step_51395 : ∑ k ∈ Finset.Ico (0 : ℤ) (auxDef_7627 β₀ η), (Real.exp ((k + 1) * η) - Real.exp (k * η)) ≤ 3 := by
    obtain ⟨T', hT'⟩ := Int.eq_ofNat_of_zero_le aux_sym_4786
    have h_step_31405 : (T' : ℝ) * η ≤ 1 := by rw [hT'] at h_step_1213; exact_mod_cast h_step_1213
    rw [hT', MeasureExpNs.sum_lem_53]
    have := Real.exp_le_exp.mpr h_step_31405
    have := Real.exp_one_lt_d9
    linarith
  have h_step_25227 : ∀ (t : Fin N) (j : ℕ),
      aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => g t (k + k₀) - j) η n 0 (auxDef_7627 β₀ η) ≤ 3 * n := by
    intro t j
    rw [MeasureExpNs.exp_finset_mem_lem_5 _ _ _ _ _ (fun k => by have := hg t (k + k₀); omega)]
    calc _ ≤ ∑ k ∈ Finset.Ico (0 : ℤ) (auxDef_7627 β₀ η), (n : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
          apply Finset.sum_le_sum
          intro k _
          apply mul_le_mul_of_nonneg_right _ (MeasureExpNs.aux_sym_596 hη.le k)
          have := hg t (k + k₀)
          exact_mod_cast (by omega : g t (k + k₀) - j ≤ n)
      _ = n * ∑ k ∈ Finset.Ico (0 : ℤ) (auxDef_7627 β₀ η), (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
          rw [Finset.mul_sum]
      _ ≤ n * 3 := mul_le_mul_of_nonneg_left h_step_51395 (by linarith)
      _ = 3 * n := by ring
  have hinner : ∀ (t : Fin N) (u : Fin M'),
      ∑ s : Fin (r + 1), h * Real.exp (-(k₀ * η)) *
          (aux_sym_2427.wt (auxDef_4878 r (fun α : Fin N × Fin M' => g α.1) ((t, u), s)) η r 0 (logDef_54 η) *
            (auxDef_4550 e₀ aux_sym_991 s : ℝ) * Real.log 2) ≤
        ∑ j : Fin n, h * aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => g t (k + k₀) - j) η n 0 (auxDef_7627 β₀ η) *
            (Real.log q + 11 * Real.log T) := by
    intro t u
    have hL := Fin.sum_univ_eq_sum_range (fun s : ℕ => h * Real.exp (-(k₀ * η)) *
          (aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => g t k + s - r) η r 0 (logDef_54 η) * (auxDef_4550 e₀ aux_sym_991 s : ℝ) * Real.log 2)) (r + 1)
    have hR := Fin.sum_univ_eq_sum_range (fun j : ℕ => h * aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => g t (k + k₀) - j) η n 0
          (auxDef_7627 β₀ η) * (Real.log q + 11 * Real.log T)) n
    refine le_trans (le_of_eq hL) (le_trans ?_ (le_of_eq hR.symm))
    apply MeasureExpNs.finset_sum_le_lem_125 hrn
    · have hz : aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => g t k + 0 - r) η r 0 (logDef_54 η) = 0 := by
        rw [MeasureExpNs.exp_finset_mem_lem_5 _ _ _ _ _ (fun k => by have := hg t k; omega)]
        exact Finset.sum_eq_zero fun k _ => by
          have := hg t k
          rw [show g t k + 0 - r = 0 by omega]
          simp
      show h * Real.exp (-(k₀ * η)) *
          (aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => g t k + 0 - r) η r 0 (logDef_54 η) * (auxDef_4550 e₀ aux_sym_991 0 : ℝ) * Real.log 2) ≤ 0
      rw [hz]
      simp
    · intro s hs1 hsr
      show h * Real.exp (-(k₀ * η)) *
          (aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => g t k + s - r) η r 0 (logDef_54 η) * (auxDef_4550 e₀ aux_sym_991 s : ℝ) * Real.log 2) ≤
        h * aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => g t (k + k₀) - (r - s)) η n 0 (auxDef_7627 β₀ η) *
          (Real.log q + 11 * Real.log T)
      have hls : auxDef_4550 e₀ aux_sym_991 s = aux_sym_991 := by
        unfold auxDef_4550
        exact if_neg (by omega)
      rw [hls, MeasureExpNs.exp_finset_mem_lem_5 _ _ _ _ _ (fun k => by have := hg t k; omega),
        MeasureExpNs.exp_finset_mem_lem_5 _ _ _ _ _ (fun k => by have := hg t (k + k₀); omega)]
      have h_step_45126 := MeasureExpNs.aux_le_lem_5607 (fun k => g t k + s - r) hη hh k₀ 0 (logDef_54 η) (β₀ := β₀)
        (fun k hk => by
          have hk' : g t k + s - r ≠ 0 := hk
          exact hw t k (by omega))
      have h_step_10213 : ∑ k ∈ Finset.Ico 0 (auxDef_7627 β₀ η),
            ((g t (k + k₀) + s - r : ℕ) : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) =
          ∑ k ∈ Finset.Ico 0 (auxDef_7627 β₀ η),
            ((g t (k + k₀) - (r - s) : ℕ) : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) :=
        Finset.sum_congr rfl fun k _ => by rw [show g t (k + k₀) + s - r = g t (k + k₀) - (r - s) by omega]
      rw [h_step_10213] at h_step_45126
      exact MeasureExpNs.aux_le_lem_5782 h_step_45126 hh.le
        (Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (MeasureExpNs.aux_sym_596 hη.le k)) h_step_2491 h_step_10473
    · intro j
      exact mul_nonneg (mul_nonneg hh.le (MeasureExpNs.aux_le_lem_7761 _ hη.le _ _ _)) hc0
  have h_step_7688 : h * Real.exp (-(k₀ * η)) * ∑ α : (Fin N × Fin M') × Fin (r + 1),
        aux_sym_2427.wt (auxDef_4878 r (fun α : Fin N × Fin M' => g α.1) α) η r 0 (logDef_54 η) * (auxDef_4550 e₀ aux_sym_991 α.2 : ℝ) *
          Real.log 2 ≤
      h * (∑ α : Fin N × Fin n × Fin M', aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => g α.1 (k + k₀) - α.2.1) η n 0
          (auxDef_7627 β₀ η)) * (Real.log q + 11 * Real.log T) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun t _ => ?_
    refine le_trans (Finset.sum_le_sum fun u _ => hinner t u) (le_of_eq ?_)
    exact Finset.sum_comm
  have h_step_30850 : 0 ≤ ∑ α : Fin N × Fin n × Fin M', aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => g α.1 (k + k₀) - α.2.1) η n 0
      (auxDef_7627 β₀ η) :=
    Finset.sum_nonneg fun α _ => MeasureExpNs.aux_le_lem_7761 _ hη.le _ _ _
  have h_step_32225 : ∑ α : Fin N × Fin n × Fin M', aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => g α.1 (k + k₀) - α.2.1) η n 0
      (auxDef_7627 β₀ η) ≤ ((N * n * M' : ℕ) : ℝ) * (3 * n) := by
    calc _ ≤ ∑ α : Fin N × Fin n × Fin M', (3 * n : ℝ) := Finset.sum_le_sum fun α _ => h_step_25227 α.1 α.2.1
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  have hcard : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ 2 * ((N * n * M' : ℕ) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have h_step_5193 : 1 ≤ n := by exact_mod_cast h_step_14462
    have : N * M' * (r + 1) ≤ 2 * (N * n * M') := by
      calc N * M' * (r + 1) ≤ N * M' * (2 * n) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (N * n * M') := by ring
    exact_mod_cast this
  have h_step_36968 : max E 0 ≤ max h_step_28539 0 * ((n : ℝ) ^ 2 * Real.log n + 1) := by
    have hnl : 0 ≤ (n : ℝ) ^ 2 * Real.log n := mul_nonneg (sq_nonneg _) hln
    have h1 : h_step_28539 * n ^ 2 * Real.log n + h_step_28539 ≤ max h_step_28539 0 * ((n : ℝ) ^ 2 * Real.log n + 1) := by
      have hk : h_step_28539 ≤ max h_step_28539 0 := le_max_left _ _
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) hnl]
    exact max_le (by linarith) (mul_nonneg hK0 (by linarith))
  have h_step_45083 : h * Real.exp (-(k₀ * η)) * (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * E ≤
      h * (2 * ((N * n * M' : ℕ) : ℝ)) * (max h_step_28539 0 * ((n : ℝ) ^ 2 * Real.log n + 1)) := by
    have h_step_39290 : (0 : ℝ) ≤ Fintype.card ((Fin N × Fin M') × Fin (r + 1)) := Nat.cast_nonneg _
    calc _ ≤ h * Real.exp (-(k₀ * η)) * (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * max E 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg h_step_10660.le h_step_39290)
      _ ≤ h * (2 * ((N * n * M' : ℕ) : ℝ)) * max E 0 :=
          mul_le_mul_of_nonneg_right (mul_le_mul h_step_2979 hcard h_step_39290 hh.le) (le_max_right _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left h_step_36968 (mul_nonneg hh.le (by positivity))
  have hP1 : (1 : ℝ) ≤ ((N * n * M' : ℕ) : ℝ) := by
    have h_step_5193 : 1 ≤ n := by exact_mod_cast h_step_14462
    have : 1 ≤ N * n * M' := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have h_step_42392 : 33 * max B 0 * (n * Real.log x) + 2 * max h_step_28539 0 + 1 ≤ δ * n * (n * Real.log x) := by
    have hu : 1 ≤ (n : ℝ) * Real.log x := one_le_mul_of_one_le_of_one_le h_step_14462 h_step_13788
    have ha := mul_le_mul_of_nonneg_right h_step_12766 (by linarith : (0 : ℝ) ≤ n * Real.log x)
    have hb := mul_nonneg h_step_44554 (by linarith : (0 : ℝ) ≤ n * Real.log x)
    have hc := mul_le_mul_of_nonneg_left hu (by linarith : (0 : ℝ) ≤ 4 * max h_step_28539 0 + 2)
    linarith
  have h_step_54597 : (∑ α : Fin N × Fin n × Fin M', aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => g α.1 (k + k₀) - α.2.1) η n 0
      (auxDef_7627 β₀ η)) * Real.log T ≤ ((N * n * M' : ℕ) : ℝ) * (3 * n) * (max B 0 * Real.log x) := by
    have hB1 : B * Real.log x ≤ max B 0 * Real.log x :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    calc _ ≤ (∑ α : Fin N × Fin n × Fin M', aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => g α.1 (k + k₀) - α.2.1) η n 0
          (auxDef_7627 β₀ η)) * (max B 0 * Real.log x) := mul_le_mul_of_nonneg_left (h_step_39657.trans hB1) h_step_30850
      _ ≤ _ := mul_le_mul_of_nonneg_right h_step_32225 (mul_nonneg h_step_44554 (by linarith))
  have hQ : 11 * ((∑ α : Fin N × Fin n × Fin M', aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => g α.1 (k + k₀) - α.2.1) η n 0
      (auxDef_7627 β₀ η)) * Real.log T) + 2 * ((N * n * M' : ℕ) : ℝ) * (max h_step_28539 0 * ((n : ℝ) ^ 2 * Real.log n + 1)) + 1 ≤
      ((N * n * M' : ℕ) : ℝ) * n ^ 2 * ((2 * max h_step_28539 0 + 2) * Real.log n + δ * Real.log x) := by
    have hP0 : (0 : ℝ) ≤ ((N * n * M' : ℕ) : ℝ) := by linarith
    have ha := mul_le_mul_of_nonneg_left h_step_42392 hP0
    have hb := mul_nonneg hP0 (mul_nonneg (sq_nonneg (n : ℝ)) hln)
    have hc := mul_le_mul_of_nonneg_left h_step_54597 (by norm_num : (0 : ℝ) ≤ 11)
    have hd := mul_nonneg hP0 hK0
    linarith
  unfold logCardSumDef_2
  linarith [mul_le_mul_of_nonneg_left hQ hh.le]

theorem finset_sum_mem_lem_19 (β₀ η : ℝ) (n r N : ℕ) (g : Fin N → ℤ → ℕ) (k₀ : ℤ) (hr : r ≤ n)
    (hg : ∀ t k, g t k ≤ r) (hw : ∀ t k, g t k ≠ 0 → 0 ≤ k - k₀ ∧ (k - k₀ + 1) * η ≤ β₀) :
    (∀ t, auxDef_10122 β₀ η n fun k => g t (k + k₀)) ∧
      finsetSumDef_65 β₀ η (fun t k => g t (k + k₀)) =
        η * ∑ k ∈ Finset.Ico k₀ (k₀ + ⌈β₀ / η⌉), (∑ t, (g t k : ℝ)) / N := by
  refine ⟨fun t => ⟨fun k => (hg t _).trans hr, fun k hk => ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := hw t (k + k₀) hk
    refine ⟨by simpa using h1, ?_⟩
    have : ((k + k₀ : ℤ) : ℝ) - k₀ = k := by push_cast; ring
    simpa [this] using h2
  · unfold finsetSumDef_65 auxDef_7627
    congr 1
    have : Finset.Ico k₀ (k₀ + ⌈β₀ / η⌉) = (Finset.Ico 0 ⌈β₀ / η⌉).map (addRightEmbedding k₀) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_map, addRightEmbedding_apply]
      constructor
      · intro hk; exact ⟨k - k₀, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; omega
    rw [this, Finset.sum_map]
    rfl

theorem log_le_lem_783 : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n : ℕ, (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    2 * n * Real.log x ^ 3 ≤ x ^ 2 := by
  refine ⟨(54 : ℝ) ^ (20 : ℝ), fun x hx n hn => ?_⟩
  have h_step_37546 : (1 : ℝ) ≤ (54 : ℝ) ^ (20 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hx1 : 1 ≤ x := h_step_37546.trans hx
  have hx0 : 0 < x := by linarith
  have h_step_17229 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hl : Real.log x ≤ x ^ (1 / 3 : ℝ) / (1 / 3) := Real.log_le_rpow_div hx0.le (by norm_num)
  have hc : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have h_step_27671 : Real.log x ^ 3 ≤ 27 * x := by
    calc Real.log x ^ 3 ≤ (x ^ (1 / 3 : ℝ) / (1 / 3)) ^ 3 := pow_le_pow_left₀ h_step_17229 hl 3
      _ = 27 * (x ^ (1 / 3 : ℝ)) ^ 3 := by ring
      _ = 27 * x := by rw [hc]
  have h_step_41701 : (54 : ℝ) ≤ x ^ (0.05 : ℝ) := by
    have h5 : ((54 : ℝ) ^ (20 : ℝ)) ^ (0.05 : ℝ) = 54 := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h5]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hx (by norm_num)
  have hp : 0 ≤ x ^ (0.95 : ℝ) := Real.rpow_nonneg hx0.le _
  calc 2 * (n : ℝ) * Real.log x ^ 3 ≤ 2 * x ^ (0.95 : ℝ) * (27 * x) :=
        mul_le_mul (by linarith) h_step_27671 (pow_nonneg h_step_17229 3) (by linarith)
    _ = 54 * (x ^ (0.95 : ℝ) * x) := by ring
    _ ≤ x ^ (0.05 : ℝ) * (x ^ (0.95 : ℝ) * x) := mul_le_mul_of_nonneg_right h_step_41701 (mul_nonneg hp hx0.le)
    _ = x ^ 2 := by
      rw [← mul_assoc, ← Real.rpow_add hx0, show (0.05 : ℝ) + 0.95 = 1 by norm_num, Real.rpow_one]
      ring

end aux_sym_10207.AuxNs4777

