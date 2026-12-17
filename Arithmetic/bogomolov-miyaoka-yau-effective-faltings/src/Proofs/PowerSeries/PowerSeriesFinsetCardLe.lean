import Proofs.PowerSeries.PowerSeriesFinsetCoeff5

noncomputable section

open PowerSeries Finset

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.PowerSeriesFinsetNs5
open aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.PowerSeriesFinsetNs6

variable {R : Type} [CommRing R]

theorem le_of_power_series_finset_lem {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {a b K : ℕ} {t : R} {Y P : PowerSeries R}
    {ι : Type} {L : Finset ι} {c : ι → R} {e f g : ι → ℕ} {r x δ A : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (aux_sym_6035 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A) (hP0 : constantCoeff P = 0)
    (hP : C t * ((Y ^ b - 1) - P * ∑ j ∈ range a, ((1 + P) ^ j - 1) -
      ∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i) = P)
    (hY : ∀ W, aux_sym_6391 ν r W (Y - 1) ≤ x) (ht : ν t ≤ A) (hc : ∀ i ∈ L, ν (c i) ≤ A) (he : ∀ i ∈ L, 1 ≤ e i)
    (hf : ∀ i ∈ L, f i ≤ K) (hg : ∀ i ∈ L, g i ≤ K) (ha : a ≤ K) (hb : b ≤ K) (hL : L.card ≤ K)
    (hineq : A * (K * 2 ^ K * x + δ * (K * (K * 2 ^ K * δ)) + K * (A * r * 2 ^ K * 2 ^ K)) ≤ δ) :
    ∀ W, aux_sym_6391 ν r W P ≤ δ := by
  have h2K : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have hmono : ∀ n ≤ K, (n : ℝ) * 2 ^ n ≤ K * 2 ^ K := fun n hn =>
    mul_le_mul (by exact_mod_cast hn) (pow_le_pow_right₀ (by norm_num) hn) (by positivity) (by positivity)
  have hpow2 : ∀ {y : ℝ}, 0 ≤ y → y ≤ 1 → ∀ n ≤ K, (1 + y) ^ n ≤ 2 ^ K := fun hy0 hy1 n hn =>
    (pow_le_pow_left₀ (by linarith) (by linarith) n).trans (pow_le_pow_right₀ (by norm_num) hn)
  intro W
  induction W with
  | zero =>
    simp [aux_sym_6391, hP0]
    exact aux_sym_6035
  | succ W ih =>
    set T := ∑ j ∈ range a, ((1 + P) ^ j - 1) with h_step_53689
    set S := ∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i with h_step_38171
    have hP1 : aux_sym_6391 ν r W ((1 + P) - 1) ≤ δ := by rwa [add_sub_cancel_left]
    have aux_sym_4786 : constantCoeff T = 0 := by simp [h_step_53689, hP0]
    have hT : aux_sym_6391 ν r W T ≤ K * (K * 2 ^ K * δ) := by
      refine (sum_le_of_finset_lem_18 hr0 W _ _).trans ?_
      have h_step_12338 : ∀ j ∈ range a, aux_sym_6391 ν r W ((1 + P) ^ j - 1) ≤ K * 2 ^ K * δ := by
        intro j hj
        have h_step_6138 : j ≤ K := (Finset.mem_range.mp hj).le.trans ha
        calc aux_sym_6391 ν r W ((1 + P) ^ j - 1) ≤ (1 + δ) ^ j - 1 := le_of_power_series_lem_18 hr0 W hP1 j
          _ ≤ j * 2 ^ j * δ := aux_le_lem_921 aux_sym_6035 hδ1 j
          _ ≤ K * 2 ^ K * δ := mul_le_mul_of_nonneg_right (hmono j h_step_6138) aux_sym_6035
      refine (Finset.sum_le_sum h_step_12338).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)
    have h_step_44540 : aux_sym_6391 ν r (W + 1) (P * T) ≤ δ * (K * (K * 2 ^ K * δ)) :=
      (le_of_power_series_lem_16 hr0 W hP0 aux_sym_4786).trans
        (mul_le_mul ih hT (aux_le_lem_4554 hr0 W T) aux_sym_6035)
    have h_step_5484 : aux_sym_6391 ν r (W + 1) (Y ^ b - 1) ≤ K * 2 ^ K * x :=
      calc aux_sym_6391 ν r (W + 1) (Y ^ b - 1) ≤ (1 + x) ^ b - 1 := le_of_power_series_lem_18 hr0 (W + 1) (hY _) b
        _ ≤ b * 2 ^ b * x := aux_le_lem_921 hx0 hx1 b
        _ ≤ K * 2 ^ K * x := mul_le_mul_of_nonneg_right (hmono b hb) hx0
    have hS : aux_sym_6391 ν r (W + 1) S ≤ K * (A * r * 2 ^ K * 2 ^ K) := by
      refine (sum_le_of_finset_lem_18 hr0 (W + 1) _ _).trans ?_
      have h_step_12338 : ∀ i ∈ L, aux_sym_6391 ν r (W + 1) (C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i) ≤
          A * r * 2 ^ K * 2 ^ K := by
        intro i hi
        rw [show C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i = C (c i) * (X ^ e i * (Y ^ f i * (1 + P) ^ g i)) by ring]
        have h_step_10042 : aux_sym_6391 ν r W (Y ^ f i) ≤ 2 ^ K :=
          (aux_le_lem_10171 hr0 hν W (hY W) (f i)).trans (hpow2 hx0 hx1 _ (hf i hi))
        have h_step_38128 : aux_sym_6391 ν r W ((1 + P) ^ g i) ≤ 2 ^ K :=
          (aux_le_lem_10171 hr0 hν W hP1 (g i)).trans (hpow2 aux_sym_6035 hδ1 _ (hg i hi))
        have aux_sym_8200 : aux_sym_6391 ν r W (Y ^ f i * (1 + P) ^ g i) ≤ 2 ^ K * 2 ^ K :=
          (aux_le_lem_6539 hr0 W _ _).trans (mul_le_mul h_step_10042 h_step_38128 (aux_le_lem_4554 hr0 W _) (by positivity))
        calc aux_sym_6391 ν r (W + 1) (C (c i) * (X ^ e i * (Y ^ f i * (1 + P) ^ g i)))
            ≤ ν (c i) * aux_sym_6391 ν r (W + 1) (X ^ e i * (Y ^ f i * (1 + P) ^ g i)) :=
              le_of_power_series_lem_11 hr0 _ _ _
          _ ≤ A * (r * (2 ^ K * 2 ^ K)) :=
              mul_le_mul (hc i hi) ((le_of_power_series_lem_8 hr0 hr1 W (he i hi) _).trans
                (mul_le_mul_of_nonneg_left aux_sym_8200 hr0)) (aux_le_lem_4554 hr0 _ _) hA
          _ = A * r * 2 ^ K * 2 ^ K := by ring
      refine (Finset.sum_le_sum h_step_12338).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity)
    have hQ : aux_sym_6391 ν r (W + 1) ((Y ^ b - 1) - P * T - S) ≤
        K * 2 ^ K * x + δ * (K * (K * 2 ^ K * δ)) + K * (A * r * 2 ^ K * 2 ^ K) :=
      (le_of_power_series_lem_4 hr0 _ _ _).trans (add_le_add ((le_of_power_series_lem_4 hr0 _ _ _).trans (add_le_add h_step_5484 h_step_44540)) hS)
    rw [← hP]
    calc aux_sym_6391 ν r (W + 1) (C t * ((Y ^ b - 1) - P * T - S))
        ≤ ν t * aux_sym_6391 ν r (W + 1) ((Y ^ b - 1) - P * T - S) := le_of_power_series_lem_11 hr0 _ _ _
      _ ≤ A * (K * 2 ^ K * x + δ * (K * (K * 2 ^ K * δ)) + K * (A * r * 2 ^ K * 2 ^ K)) :=
          mul_le_mul ht hQ (aux_le_lem_4554 hr0 _ _) hA
      _ ≤ δ := hineq

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.PowerSeriesFinsetNs5
