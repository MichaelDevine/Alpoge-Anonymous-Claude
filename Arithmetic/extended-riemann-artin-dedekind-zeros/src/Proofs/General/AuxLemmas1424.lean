module

public import Mathlib

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs6315

def aux_sym_1028 (k σ hi M T ϖ s : ℝ) : ℝ := k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T

structure Std (k σ lo hi M Θ T ϖ s Φ K : ℝ) : Prop where
  fld_958 : 1 ≤ k
  fld_419 : 1 ≤ σ
  fld_2048 : σ ≤ s
  aux_sym_4649 : 1 ≤ M
  fld_2347 : 2 ≤ Θ
  aux_sym_5686 : 100 ≤ T
  fld_1376 : Θ ^ 2 ≤ Φ
  aux_sym_10720 : 0 < lo
  aux_sym_8545 : lo ≤ hi
  aux_sym_6003 : 4 * hi ≤ k * σ
  fld_717 : 0 ≤ ϖ
  fld_568 : 100 ≤ K

variable {k σ lo hi M Θ T ϖ s Φ K : ℝ}

theorem Std.aux_sym_10853 (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    0 ≤ k * hi * σ * ϖ ∧ 0 ≤ hi ^ 2 ∧ 0 ≤ M * k ^ 2 * s ∧ 0 ≤ k ^ 2 * σ ^ 2 / T := by
  have hk : 0 ≤ k := by linarith [h.fld_958]
  have hσ : 0 ≤ σ := by linarith [h.fld_419]
  have hhi : 0 ≤ hi := by linarith [h.aux_sym_10720, h.aux_sym_8545]
  have hM : 0 ≤ M := by linarith [h.aux_sym_4649]
  have hs : 0 ≤ s := by linarith [h.fld_419, h.fld_2048]
  have hT : 0 ≤ T := by linarith [h.aux_sym_5686]
  exact ⟨mul_nonneg (mul_nonneg (mul_nonneg hk hhi) hσ) h.fld_717, sq_nonneg hi,
    mul_nonneg (mul_nonneg hM (sq_nonneg k)) hs, div_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg σ)) hT⟩

theorem aux_le_lem_485 (h : Std k σ lo hi M Θ T ϖ s Φ K) : 0 ≤ aux_sym_1028 k σ hi M T ϖ s := by
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ := h.aux_sym_10853
  unfold aux_sym_1028
  linarith

theorem Std.aux_le_lem_9778 (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    k * hi * σ * ϖ ≤ aux_sym_1028 k σ hi M T ϖ s ∧ hi ^ 2 ≤ aux_sym_1028 k σ hi M T ϖ s ∧ M * k ^ 2 * s ≤ aux_sym_1028 k σ hi M T ϖ s ∧
      k ^ 2 * σ ^ 2 / T ≤ aux_sym_1028 k σ hi M T ϖ s := by
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ := h.aux_sym_10853
  unfold aux_sym_1028
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Std.aux_lem_53 (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    0 < k ∧ 0 < σ ∧ 0 < hi ∧ 1 ≤ M ∧ 0 < T⁻¹ ∧ T⁻¹ ≤ 1 ∧ 4 ≤ Φ ∧ Θ ≤ Φ ∧ 4 ≤ Φ * M ∧ 1 ≤ s ∧
      hi ≤ k * σ ∧ 1 ≤ M * k ^ 2 * s ∧ 0 ≤ Φ * M * aux_sym_1028 k σ hi M T ϖ s := by
  have hk := h.fld_958
  have hσ := h.fld_419
  have hM := h.aux_sym_4649
  have hΘ := h.fld_2347
  have h_step_10822 := h.fld_1376
  have hhi : 0 < hi := lt_of_lt_of_le h.aux_sym_10720 h.aux_sym_8545
  have hs : 1 ≤ s := le_trans hσ h.fld_2048
  have aux_sym_969 : 1 ≤ k ^ 2 := one_le_pow₀ hk
  have hT : 1 ≤ T := by linarith [h.aux_sym_5686]
  have h_step_12350 : 4 ≤ Φ := by nlinarith
  have h_step_15933 : 4 ≤ Φ * M := by nlinarith
  refine ⟨by linarith, by linarith, hhi, hM, inv_pos.2 (by linarith), inv_le_one_of_one_le₀ hT, h_step_12350,
    by nlinarith, h_step_15933, hs, by linarith [h.aux_sym_6003], ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM aux_sym_969) hs
  · exact mul_nonneg (by linarith) (aux_le_lem_485 h)

theorem Std.aux_le_lem_4048 (h : Std k σ lo hi M Θ T ϖ s Φ K) {x : ℝ} (hx : x ≤ aux_sym_1028 k σ hi M T ϖ s) :
    x ≤ Φ * M * aux_sym_1028 k σ hi M T ϖ s := by
  obtain ⟨-, -, -, -, -, -, -, -, h_step_15933, -, -, -, -⟩ := h.aux_lem_53
  exact hx.trans (le_mul_of_one_le_left (aux_le_lem_485 h) (by linarith))

theorem Std.aux_le_lem_8370 (h : Std k σ lo hi M Θ T ϖ s Φ K) {c : ℝ} (hc : c ≤ K) :
    c * (Φ * M * aux_sym_1028 k σ hi M T ϖ s) ≤ K * Φ * M * aux_sym_1028 k σ hi M T ϖ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h_step_55255⟩ := h.aux_lem_53
  have := mul_le_mul_of_nonneg_right hc h_step_55255
  linarith

theorem Std.aux_le_lem_10121 (h : Std k σ lo hi M Θ T ϖ s Φ K) {θ : ℝ} (hθ : θ ≤ Φ) :
    θ * (M * k ^ 2 * σ) ≤ Φ * M * (M * k ^ 2 * s) := by
  obtain ⟨hk, hσ, -, hM, -, -, h_step_12350, h_step_10822, -, -, -, -, -⟩ := h.aux_lem_53
  have h1 : M * k ^ 2 * σ ≤ M * k ^ 2 * s :=
    mul_le_mul_of_nonneg_left h.fld_2048 (mul_nonneg (by linarith) (sq_nonneg k))
  have h2 : M * k ^ 2 * s ≤ M * (M * k ^ 2 * s) :=
    le_mul_of_one_le_left (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg k)) (by linarith [h.fld_2048])) hM
  have h3 : 0 ≤ M * k ^ 2 * σ := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg k)) hσ.le
  have := mul_le_mul hθ (h1.trans h2) h3 (by linarith)
  linarith

theorem Std.aux_lem_19862 (h : Std k σ lo hi M Θ T ϖ s Φ K) {θ x : ℝ} (hθ : θ ≤ Φ) (hx0 : 0 ≤ x)
    (hx : x ≤ aux_sym_1028 k σ hi M T ϖ s) : θ * M * x ≤ Φ * M * aux_sym_1028 k σ hi M T ϖ s := by
  obtain ⟨-, -, -, hM, -, -, h_step_12350, -, -, -, -, -, -⟩ := h.aux_lem_53
  exact mul_le_mul (mul_le_mul_of_nonneg_right hθ (by linarith)) hx hx0 (by nlinarith)

theorem Std.aux_le_lem_10162 (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    k * (k * σ) * (σ / T ^ 2) ≤ k ^ 2 * σ ^ 2 / T ∧ 0 ≤ k * (k * σ) * (σ / T ^ 2) := by
  obtain ⟨hk, hσ, -, -, aux_sym_9449, aux_sym_799, -, -, -, -, -, -, -⟩ := h.aux_lem_53
  obtain ⟨-, -, -, aux_sym_8421⟩ := h.aux_sym_10853
  have aux_sym_4786 : 0 < T := by linarith [h.aux_sym_5686]
  have e : k * (k * σ) * (σ / T ^ 2) = k ^ 2 * σ ^ 2 / T * T⁻¹ := by field_simp
  refine ⟨?_, ?_⟩
  · rw [e]
    calc k ^ 2 * σ ^ 2 / T * T⁻¹ ≤ k ^ 2 * σ ^ 2 / T * 1 := mul_le_mul_of_nonneg_left aux_sym_799 aux_sym_8421
      _ = _ := mul_one _
  · rw [e]
    exact mul_nonneg aux_sym_8421 aux_sym_9449.le

theorem aux_le_lem_9263 (h : Std k σ lo hi M Θ T ϖ s Φ K) {S aux_sym_10119 nz : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ M * Θ) (h_step_9511 : 0 ≤ aux_sym_10119)
    (aux_sym_10309 : aux_sym_10119 ^ 2 ≤ S + T⁻¹) (h_step_52056 : 0 ≤ nz) (hnz : nz ≤ σ * aux_sym_10119 + (2 + σ / T ^ 2)) :
    k ^ 2 * nz ^ 2 ≤ k ^ 2 * (σ ^ 2 * S) + K * Φ * M * aux_sym_1028 k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, -, hM, aux_sym_9449, aux_sym_799, h_step_12350, h_step_10822, h_step_15933, hs1, -, h_step_49577, h_step_55255⟩ := h.aux_lem_53
  obtain ⟨-, -, aux_sym_5404, aux_sym_9087⟩ := h.aux_le_lem_9778
  obtain ⟨-, -, aux_sym_9222, aux_sym_8421⟩ := h.aux_sym_10853
  have aux_sym_9572 : 1 ≤ T := by linarith [h.aux_sym_5686]
  have aux_sym_4786 : 0 < T := by linarith
  have hΘ := h.fld_2347
  have h_step_45788 : 2 ≤ M * Θ := by nlinarith
  have hu0 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  have h_step_48483 : σ / T ^ 2 ≤ σ := div_le_self hσ.le (one_le_pow₀ aux_sym_9572)
  have h_step_17535 : aux_sym_10119 ≤ M * Θ := by nlinarith [sq_nonneg (aux_sym_10119 - 1)]
  have aux_sym_969 : 0 ≤ k ^ 2 := sq_nonneg k
  have aux_sym_7014 : nz ^ 2 ≤ (σ * aux_sym_10119 + (2 + σ / T ^ 2)) ^ 2 := pow_le_pow_left₀ h_step_52056 hnz 2
  have aux_sym_619 := mul_le_mul_of_nonneg_left aux_sym_7014 aux_sym_969
  have aux_sym_2634 : k ^ 2 * σ ^ 2 * aux_sym_10119 ^ 2 ≤ k ^ 2 * σ ^ 2 * (S + T⁻¹) :=
    mul_le_mul_of_nonneg_left aux_sym_10309 (mul_nonneg aux_sym_969 (sq_nonneg σ))
  have h_step_30896 : k ^ 2 * σ ^ 2 * T⁻¹ ≤ aux_sym_1028 k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact aux_sym_9087
  have f1 : k ^ 2 * σ * aux_sym_10119 ≤ k ^ 2 * σ * (M * Θ) := mul_le_mul_of_nonneg_left h_step_17535 (mul_nonneg aux_sym_969 hσ.le)
  have h_step_34432 := h.aux_le_lem_10121 h_step_10822
  have h_step_45798 : Φ * M * (M * k ^ 2 * s) ≤ Φ * M * aux_sym_1028 k σ hi M T ϖ s := mul_le_mul_of_nonneg_left aux_sym_5404 (by nlinarith)
  have f2 : k ^ 2 * σ * aux_sym_10119 * (σ / T ^ 2) ≤ k ^ 2 * σ * (M * Θ) * (σ / T ^ 2) := mul_le_mul_of_nonneg_right f1 hu0
  obtain ⟨x1, x0⟩ := h.aux_le_lem_10162
  have h_step_10618 := h.aux_lem_19862 h_step_10822 x0 (x1.trans aux_sym_9087)
  have aux_sym_2616 : k ^ 2 ≤ M * k ^ 2 * s := by
    have a1 : k ^ 2 ≤ M * k ^ 2 := le_mul_of_one_le_left aux_sym_969 hM
    have a2 : M * k ^ 2 ≤ M * k ^ 2 * s := le_mul_of_one_le_right (by nlinarith) hs1
    linarith
  have aux_sym_9157 : k ^ 2 * (σ / T ^ 2) ≤ M * k ^ 2 * s := by
    have a1 : k ^ 2 * (σ / T ^ 2) ≤ k ^ 2 * σ := mul_le_mul_of_nonneg_left h_step_48483 aux_sym_969
    have a2 : k ^ 2 * σ ≤ k ^ 2 * s := mul_le_mul_of_nonneg_left h.fld_2048 aux_sym_969
    have a3 : k ^ 2 * s ≤ M * (k ^ 2 * s) := le_mul_of_one_le_left (by nlinarith) hM
    linarith
  have aux_sym_3991 : k ^ 2 * (σ / T ^ 2) ^ 2 ≤ k ^ 2 * σ ^ 2 / T := by
    have e : k ^ 2 * (σ / T ^ 2) ^ 2 = k ^ 2 * σ ^ 2 / T * (T ^ 3)⁻¹ := by field_simp <;> ring
    rw [e]
    calc k ^ 2 * σ ^ 2 / T * (T ^ 3)⁻¹ ≤ k ^ 2 * σ ^ 2 / T * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)) aux_sym_8421
      _ = _ := mul_one _
  have aux_sym_8244 := h.aux_le_lem_4048 (aux_sym_2616.trans aux_sym_5404)
  have aux_sym_10718 := h.aux_le_lem_4048 (aux_sym_9157.trans aux_sym_5404)
  have aux_sym_1654 := h.aux_le_lem_4048 (aux_sym_3991.trans aux_sym_9087)
  have aux_sym_4651 := h.aux_le_lem_4048 h_step_30896
  have aux_sym_8570 := h.aux_le_lem_8370 (c := 16) (by linarith [h.fld_568])
  have ex : k ^ 2 * (σ * aux_sym_10119 + (2 + σ / T ^ 2)) ^ 2 = k ^ 2 * σ ^ 2 * aux_sym_10119 ^ 2 + 4 * (k ^ 2 * σ * aux_sym_10119) +
      2 * (k ^ 2 * σ * aux_sym_10119 * (σ / T ^ 2)) + 4 * k ^ 2 + 4 * (k ^ 2 * (σ / T ^ 2)) + k ^ 2 * (σ / T ^ 2) ^ 2 := by ring
  rw [ex] at aux_sym_619
  linarith

theorem aux_le_lem_3336 (h : Std k σ lo hi M Θ T ϖ s Φ K) {S Dg F h_step_39110 : ℝ} (h_step_21463 : 0 ≤ h_step_39110) (h_step_4596 : h_step_39110 ≤ Φ)
    (hF : F ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + h_step_39110 * M * (hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T)) :
    F ≤ k ^ 2 * (σ ^ 2 * S) - 2 * k * (σ * Dg) + K * Φ * M * aux_sym_1028 k σ hi M T ϖ s := by
  obtain ⟨-, -, -, hM, -, -, h_step_12350, -, -, -, -, -, -⟩ := h.aux_lem_53
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ := h.aux_sym_10853
  have aux_sym_7472 : hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T ≤ aux_sym_1028 k σ hi M T ϖ s := by unfold aux_sym_1028; linarith
  have h2 := h.aux_lem_19862 h_step_4596 (by linarith) aux_sym_7472
  have h3 := h.aux_le_lem_8370 (c := 1) (by linarith [h.fld_568])
  linarith

theorem aux_le_lem_5173 (h : Std k σ lo hi M Θ T ϖ s Φ K) (aux_sym_8599 : ℝ) (h_step_31711 : 0 ≤ aux_sym_8599) (hK : 16 * aux_sym_8599 + 3 ≤ K)
    {S aux_sym_10119 aux_sym_1319 h_step_52082 aux_sym_5421 : ℝ} (aux_sym_10309 : aux_sym_10119 ^ 2 ≤ S + T⁻¹) (aux_sym_6672 : 2 * (k * σ) * h_step_52082 - (k * σ) ^ 2 * aux_sym_10119 ^ 2 ≤ aux_sym_1319 ^ 2)
    (hip : k * σ * S + aux_sym_5421 - (aux_sym_8599 * Θ ^ 2 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * √M) + k * σ * T⁻¹) ≤ h_step_52082) :
    k ^ 2 * (σ ^ 2 * S) + 2 * k * σ * aux_sym_5421 - K * Φ * M * aux_sym_1028 k σ hi M T ϖ s ≤ aux_sym_1319 ^ 2 := by
  obtain ⟨hk, hσ, hhi, hM, aux_sym_9449, aux_sym_799, h_step_12350, h_step_10822, h_step_15933, hs1, h_step_14181, h_step_49577, h_step_55255⟩ := h.aux_lem_53
  obtain ⟨aux_sym_8407, -, aux_sym_5404, aux_sym_9087⟩ := h.aux_le_lem_9778
  obtain ⟨t1, -, aux_sym_9222, aux_sym_8421⟩ := h.aux_sym_10853
  have aux_sym_6640 := h.fld_958
  have h_step_16452 : 0 ≤ k * σ := mul_nonneg hk.le hσ.le
  have h_step_8675 : Θ ^ 2 ≤ Φ := h.fld_1376
  have h_step_31177 : 0 ≤ Φ * M := by linarith
  obtain ⟨x1, x0⟩ := h.aux_le_lem_10162
  have h_step_42436 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  obtain ⟨u, hu⟩ : ∃ u, u = σ / T ^ 2 := ⟨_, rfl⟩
  rw [← hu] at hip x0 x1 h_step_42436
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (k + 1) * (2 + u) * √M := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = aux_sym_8599 * Θ ^ 2 * (M * (hi * ϖ + k) + Q) + k * σ * T⁻¹ := ⟨_, rfl⟩
  rw [← hQ, ← hE] at hip
  have hc0 : 0 ≤ 2 + u := by linarith
  have hsq : √M ≤ M := by nlinarith [Real.sq_sqrt (show 0 ≤ M by linarith), Real.sqrt_nonneg M]
  have aux_sym_1323 : Q ≤ 2 * k * (2 + u) * M := by
    rw [hQ]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hc0) hsq (Real.sqrt_nonneg _)
      (mul_nonneg (by linarith) hc0)
  have h_step_29595 : 0 ≤ aux_sym_8599 * Θ ^ 2 := mul_nonneg h_step_31711 (sq_nonneg Θ)
  have aux_sym_1492 : 2 * (k * σ) * (aux_sym_8599 * Θ ^ 2 * Q) ≤ 2 * (k * σ) * (aux_sym_8599 * Θ ^ 2 * (2 * k * (2 + u) * M)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux_sym_1323 h_step_29595) (by linarith)
  have aux_sym_4145 : 2 * (k * σ) * E + (k * σ) ^ 2 * T⁻¹ = 2 * aux_sym_8599 * (Θ ^ 2 * M * (k * hi * σ * ϖ)) +
      2 * aux_sym_8599 * (Θ ^ 2 * (M * k ^ 2 * σ)) + 2 * (k * σ) * (aux_sym_8599 * Θ ^ 2 * Q) + 3 * (k ^ 2 * σ ^ 2 * T⁻¹) := by
    rw [hE]; ring
  have aux_sym_8404 : 2 * (k * σ) * (aux_sym_8599 * Θ ^ 2 * (2 * k * (2 + u) * M)) =
      8 * aux_sym_8599 * (Θ ^ 2 * (M * k ^ 2 * σ)) + 4 * aux_sym_8599 * (Θ ^ 2 * M * (k * (k * σ) * u)) := by ring
  have h_step_30896 : k ^ 2 * σ ^ 2 * T⁻¹ ≤ aux_sym_1028 k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact aux_sym_9087
  have a1 := mul_le_mul_of_nonneg_left (h.aux_lem_19862 h_step_8675 t1 aux_sym_8407) h_step_31711
  have a2 := mul_le_mul_of_nonneg_left
    ((h.aux_le_lem_10121 h_step_8675).trans (mul_le_mul_of_nonneg_left aux_sym_5404 h_step_31177)) h_step_31711
  have a3 := mul_le_mul_of_nonneg_left (h.aux_lem_19862 h_step_8675 x0 (x1.trans aux_sym_9087)) h_step_31711
  have aux_sym_6135 := h.aux_le_lem_4048 h_step_30896
  have aux_sym_8570 := h.aux_le_lem_8370 (c := 16 * aux_sym_8599 + 3) hK
  have key : 2 * (k * σ) * E + (k * σ) ^ 2 * T⁻¹ ≤ K * Φ * M * aux_sym_1028 k σ hi M T ϖ s := by
    rw [aux_sym_4145]
    have := aux_sym_1492.trans_eq aux_sym_8404
    linarith
  have l1 := mul_le_mul_of_nonneg_left hip (by linarith : 0 ≤ 2 * (k * σ))
  have aux_sym_1247 : (k * σ) ^ 2 * aux_sym_10119 ^ 2 ≤ (k * σ) ^ 2 * (S + T⁻¹) := mul_le_mul_of_nonneg_left aux_sym_10309 (sq_nonneg _)
  linarith

theorem aux_le_lem_4501 (h : Std k σ lo hi M Θ T ϖ s Φ K) {ms mU aux_sym_3102 h_step_24757 h_step_39566 : ℝ} (hm : ms = mU + aux_sym_3102) (hm0 : 0 ≤ ms)
    (aux_sym_1930 : 0 ≤ h_step_24757) (hn : h_step_24757 ^ 2 ≤ M * Θ) (hsum : k * (-(σ * (ms + T⁻¹)) - (2 + σ / T ^ 2) * h_step_24757) ≤ h_step_39566) :
    -(k * hi * (σ * aux_sym_3102 + σ * mU)) - K * Φ * M * aux_sym_1028 k σ hi M T ϖ s ≤ hi * h_step_39566 := by
  obtain ⟨hk, hσ, hhi, hM, aux_sym_9449, aux_sym_799, h_step_12350, h_step_10822, h_step_15933, hs1, h_step_14181, h_step_49577, h_step_55255⟩ := h.aux_lem_53
  obtain ⟨-, -, aux_sym_5404, aux_sym_9087⟩ := h.aux_le_lem_9778
  have hΘ := h.fld_2347
  have h_step_45788 : 1 ≤ M * Θ := by nlinarith
  have hnle : h_step_24757 ≤ M * Θ := by nlinarith
  have hu0 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  have e0 := mul_le_mul_of_nonneg_left hsum hhi.le
  have h_step_30896 : k ^ 2 * σ ^ 2 * T⁻¹ ≤ aux_sym_1028 k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact aux_sym_9087
  have a1 : k * σ * T⁻¹ * hi ≤ k * σ * T⁻¹ * (k * σ) :=
    mul_le_mul_of_nonneg_left h_step_14181 (mul_nonneg (mul_nonneg hk.le hσ.le) aux_sym_9449.le)
  have h_step_17768 := h.aux_le_lem_4048 h_step_30896
  have h_step_40244 : k * hi ≤ k * (k * σ) := mul_le_mul_of_nonneg_left h_step_14181 hk.le
  have a2 : k * hi * h_step_24757 ≤ k * (k * σ) * (M * Θ) :=
    mul_le_mul h_step_40244 hnle aux_sym_1930 (mul_nonneg hk.le (mul_nonneg hk.le hσ.le))
  have a2' := (h.aux_le_lem_10121 h_step_10822).trans (mul_le_mul_of_nonneg_left aux_sym_5404 (by nlinarith))
  have a3 : k * hi * (σ / T ^ 2) * h_step_24757 ≤ k * (k * σ) * (σ / T ^ 2) * (M * Θ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h_step_40244 hu0) hnle aux_sym_1930
      (mul_nonneg (mul_nonneg hk.le (mul_nonneg hk.le hσ.le)) hu0)
  obtain ⟨x1, x0⟩ := h.aux_le_lem_10162
  have h_step_34020 := h.aux_lem_19862 h_step_10822 x0 (x1.trans aux_sym_9087)
  have aux_sym_8570 := h.aux_le_lem_8370 (c := 4) (by linarith [h.fld_568])
  subst hm
  linarith

theorem aux_le_lem_1143 (h : Std k σ lo hi M Θ T ϖ s Φ K) {ny h_step_46425 : ℝ} (h_step_4695 : 0 ≤ ny) (hny : ny ≤ hi * h_step_46425 + 2)
    (h_step_33108 : 0 ≤ h_step_46425) (h_step_27243 : h_step_46425 ^ 2 ≤ M * Θ) : ny ^ 2 ≤ K * Φ * M * aux_sym_1028 k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, hhi, hM, aux_sym_9449, aux_sym_799, h_step_12350, h_step_10822, h_step_15933, hs1, h_step_14181, h_step_49577, h_step_55255⟩ := h.aux_lem_53
  obtain ⟨-, aux_sym_6691, aux_sym_5404, -⟩ := h.aux_le_lem_9778
  have e1 : ny ^ 2 ≤ (hi * h_step_46425 + 2) ^ 2 := pow_le_pow_left₀ h_step_4695 hny 2
  have e2 : (hi * h_step_46425 + 2) ^ 2 ≤ 2 * (hi ^ 2 * h_step_46425 ^ 2) + 8 := by nlinarith [sq_nonneg (hi * h_step_46425 - 2)]
  have aux_sym_7858 : hi ^ 2 * h_step_46425 ^ 2 ≤ hi ^ 2 * (M * Θ) := mul_le_mul_of_nonneg_left h_step_27243 (sq_nonneg hi)
  have aux_sym_755 := h.aux_lem_19862 h_step_10822 (sq_nonneg hi) aux_sym_6691
  have aux_sym_8197 : (8 : ℝ) ≤ 2 * (Φ * M * (M * k ^ 2 * s)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h_step_15933) (sub_nonneg.2 h_step_49577)]
  have h_step_33036 : Φ * M * (M * k ^ 2 * s) ≤ Φ * M * aux_sym_1028 k σ hi M T ϖ s := mul_le_mul_of_nonneg_left aux_sym_5404 (by linarith)
  have aux_sym_8570 := h.aux_le_lem_8370 (c := 4) (by linarith [h.fld_568])
  linarith

theorem aux_le_lem_10585 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by nlinarith

theorem aux_le_lem_6937 (h : Std k σ lo hi M Θ T ϖ s Φ K) {S Dg aux_sym_1319 h_step_39110 : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ M * Θ)
    (h_step_5815 : -(M * Θ * hi) ≤ Dg) (h_step_21463 : 0 ≤ h_step_39110) (h_step_4596 : h_step_39110 ≤ Φ) (aux_sym_9988 : 0 ≤ aux_sym_1319)
    (aux_sym_6672 : aux_sym_1319 ^ 2 ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + h_step_39110 * M * (hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T)) :
    2 * aux_sym_1319 ≤ K * Φ * M * aux_sym_1028 k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, hhi, hM, aux_sym_9449, aux_sym_799, h_step_12350, h_step_10822, h_step_15933, hs1, h_step_14181, h_step_49577, h_step_55255⟩ := h.aux_lem_53
  obtain ⟨-, -, aux_sym_5404, -⟩ := h.aux_le_lem_9778
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ := h.aux_sym_10853
  have hΘ := h.fld_2347
  have h_step_16452 : 0 ≤ k * σ := mul_nonneg hk.le hσ.le
  have hB0 := aux_le_lem_485 h
  have hB1 : 1 ≤ aux_sym_1028 k σ hi M T ϖ s := h_step_49577.trans aux_sym_5404
  have aux_sym_7472 : hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T ≤ aux_sym_1028 k σ hi M T ϖ s := by unfold aux_sym_1028; linarith
  have d3 := h.aux_lem_19862 h_step_4596 (by linarith) aux_sym_7472
  have d1 : k ^ 2 * σ ^ 2 * S ≤ k ^ 2 * σ ^ 2 * (M * Θ) := mul_le_mul_of_nonneg_left hS (by positivity)
  have d2 : 2 * k * σ * (-Dg) ≤ 2 * k * σ * (M * Θ * hi) :=
    mul_le_mul_of_nonneg_left (neg_le.mp h_step_5815) (by linarith)
  have aux_sym_6133 : 2 * k * σ * (M * Θ) * hi ≤ 2 * k * σ * (M * Θ) * (k * σ / 4) :=
    mul_le_mul_of_nonneg_left (by linarith [h.aux_sym_6003]) (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
  have e1 : k * σ ≤ aux_sym_1028 k σ hi M T ϖ s := by
    have a1 : k * σ ≤ k * s := mul_le_mul_of_nonneg_left h.fld_2048 hk.le
    have a2 := mul_le_mul_of_nonneg_right h.fld_958 (mul_nonneg hk.le (by linarith : (0 : ℝ) ≤ s))
    have a3 : k ^ 2 * s ≤ M * (k ^ 2 * s) := le_mul_of_one_le_left (mul_nonneg (sq_nonneg k) (by linarith)) hM
    linarith
  have aux_sym_7310 : (k * σ) ^ 2 ≤ aux_sym_1028 k σ hi M T ϖ s ^ 2 := pow_le_pow_left₀ h_step_16452 e1 2
  have h_step_28259 : (k * σ) ^ 2 * (M * Θ) ≤ aux_sym_1028 k σ hi M T ϖ s ^ 2 * (Φ * M) :=
    mul_le_mul aux_sym_7310 (by have := mul_le_mul_of_nonneg_left h_step_10822 (by linarith : (0 : ℝ) ≤ M); linarith)
      (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have h_step_38062 : 4 ≤ Φ * M * aux_sym_1028 k σ hi M T ϖ s := by
    have := mul_le_mul h_step_15933 hB1 (by norm_num) (by linarith); linarith
  have h_step_35166 : 4 * (Φ * M * aux_sym_1028 k σ hi M T ϖ s ^ 2) ≤ (Φ * M) * (Φ * M * aux_sym_1028 k σ hi M T ϖ s ^ 2) :=
    mul_le_mul_of_nonneg_right h_step_15933 (mul_nonneg (by linarith) (sq_nonneg _))
  have h_step_25864 : 4 * (Φ * M * aux_sym_1028 k σ hi M T ϖ s) ≤ (Φ * M * aux_sym_1028 k σ hi M T ϖ s) * (Φ * M * aux_sym_1028 k σ hi M T ϖ s) :=
    mul_le_mul_of_nonneg_right h_step_38062 h_step_55255
  have hK2 : (10000 : ℝ) ≤ K ^ 2 := by
    have := mul_le_mul h.fld_568 h.fld_568 (by norm_num) (by linarith [h.fld_568]); linarith
  have aux_sym_7216 := mul_le_mul_of_nonneg_right hK2 (sq_nonneg (Φ * M * aux_sym_1028 k σ hi M T ϖ s))
  have hsq : (2 * aux_sym_1319) ^ 2 ≤ (K * Φ * M * aux_sym_1028 k σ hi M T ϖ s) ^ 2 := by linarith
  have hW : 0 ≤ K * Φ * M * aux_sym_1028 k σ hi M T ϖ s := by
    have := h.aux_le_lem_8370 (c := 0) (by linarith [h.fld_568]); linarith
  exact aux_le_lem_10585 hW hsq

end aux_sym_10207.AuxNs124.AuxNs6315
