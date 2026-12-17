import Proofs.Finset.LogFinsetCard27
import Proofs.Topology.FilterNnrealSumLe3
import Proofs.Finset.ExpLogNnreal5
import Proofs.Topology.PrimeFilterNnrealLe5
import Proofs.Topology.PrimeFilterNnrealLe6
import Proofs.Metric.DistNnrealFinsetLe9
import Proofs.Topology.FilterNnrealFinset
import Proofs.Prime.PrimeLogFinsetLe14

noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020 E E.AuxNs5582 E.AuxNs6720

theorem of_log_lem_15 {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((aux_sym_5687 2000 n : ℝ) + 1) ^ 3 ≤ t)
    (aux_sym_5952 : t ^ (auxDef_154 n * 530) ≤ J)
    (aux_sym_5417 : Real.log J ≤ t) : aux_sym_6058 n (auxDef_154 n) (auxDef_154 n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ aux_sym_5687 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ aux_sym_5687 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have aux_sym_1112 : 2000 ≤ aux_sym_5687 2000 n := le_max_right _ _
  have aux_sym_8728 : (aux_sym_5687 2000 n : ℝ) + 1 ≤ ((aux_sym_5687 2000 n : ℝ) + 1) ^ 3 :=
      le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((aux_sym_5687 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have aux_sym_9569 : ∀ k ≤ auxDef_154 n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans aux_sym_5952
  have aux_sym_8307 : t ≤ J := by simpa using aux_sym_9569 1 (by unfold auxDef_154; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2
      (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (auxDef_154 n * 530) ≤ J := aux_sym_5952
  have aux_sym_9729 : ((auxDef_154 n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((auxDef_154 n * 530 : ℕ) : ℝ) ≤ (auxDef_154 n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (auxDef_154 n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := aux_sym_5417
  exact ⟨aux_sym_5417, by linarith, by unfold auxDef_154; omega, ⟨aux_sym_9729, by linarith, by nlinarith⟩, hC,
    aux_sym_9569 _ (by unfold auxDef_154; omega)⟩

theorem log_le_lem_767 {n K : ℕ} {J t : ℝ} (hn : 0 < n)
    (hT : 10 ^ 6 * ((aux_sym_5687 2000 n : ℝ) + 1) ^ 3 ≤ t) (aux_sym_5952 : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ aux_sym_5687 2000 n := Nat.cast_nonneg _
  have aux_sym_8728 : (1 : ℝ) ≤ ((aux_sym_5687 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have aux_sym_7933 : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans aux_sym_5952)
  have aux_sym_9569 : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

theorem aux_lem_7558 : auxDef_5900 := by
  intro hL A d hc n J t 𝔖 hn hT aux_sym_5952 h_step_32633 h𝔖 card
  have hB := of_log_lem_15 hT aux_sym_5952 (log_le_lem_767 hn hT aux_sym_5952 h_step_32633)
  have h_step_24029 : (20 : ℝ) ≤ t := by linarith [hB.fld_360.2.1, Nat.cast_nonneg (α := ℝ) n]
  have aux_sym_9569 : ∀ k ≤ auxDef_154 n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans aux_sym_5952
  have lifts := hL d hc n J t hn hT hB.fld_1602 h_step_32633
  have small : 3 * AuxNs5582.aux_sym_36 t < 1 - 1 / 2 := by
    have : AuxNs5582.aux_sym_36 t ≤ (20 : ℝ)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h_step_24029) 2
    linarith
  obtain ⟨ζ, ζ', aux_sym_7346, aux_sym_5309⟩ := aux_le_lem_4128 (θ := 1 / 2) le_rfl (by norm_num)
      (by linarith [hB.fld_723])
    (by linarith) small (aux_sym_9569 _ (by unfold auxDef_154; omega)) (by linarith [hB.aux_sym_1946]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := AuxNs5582.AuxNs1686.aux_lem_8001
      (aux_sym_5167.E.AuxNs1686.aux_sym_8188.aux_lem_21513 aux_sym_5167.E.AuxNs1686.aux_sym_8188.aux_lem_6472)
    (AuxNs5582.AuxNs1686.aux_lem_17485 AuxNs5582.AuxNs1686.aux_lem_33444)
        (AuxNs5582.AuxNs1686.aux_lem_27320 aux_sym_5167.E.AuxNs1686.aux_lem_24853)
    AuxNs5582.AuxNs1686.aux_lem_21140 AuxNs5582.AuxNs1686.AuxNs3910.aux_lem_3709
    ⟨auxDef_154 n, auxDef_154 n * 530, 2000, J, t, hc, hB, ζ, ζ', aux_sym_7346, aux_sym_5309⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end aux_sym_5167.AuxNs6095

end

namespace aux_sym_5167.AuxNs6095
open E AuxNs6720

theorem aux_le_lem_8880 {n : ℕ} (hn : 0 < n) : auxDef_154 n * 530 ≤ 2 ^ 21 * n := by
  unfold auxDef_154 aux_sym_5687
  omega

theorem aux_lem_24531 : logDef_96 := by
  intro n Q J hn hQ aux_sym_5952
  have h_step_10229 := aux_le_lem_8880 hn
  have hK0 : 0 < auxDef_154 n * 530 := by unfold auxDef_154; omega
  generalize auxDef_154 n * 530 = K at aux_sym_5952 h_step_10229 hK0 ⊢
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast hK0
  have h_step_38893 : (K : ℝ) ≤ 2 ^ 21 * n := by exact_mod_cast h_step_10229
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have three : Real.exp (100 * n ^ 2) ≤ 3 ^ (100 * n ^ 2) := by
    have e : Real.exp (100 * n ^ 2) = Real.exp 1 ^ (100 * n ^ 2) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have p1 : (1 : ℝ) ≤ 3 ^ (100 * n ^ 2) := one_le_pow₀ (by norm_num)
  have aux_sym_9577 : 0 < Q * 3 ^ (100 * n ^ 2) := by positivity
  have aux_sym_9461 : 0 < J := (pow_pos aux_sym_9577 _).trans_le aux_sym_5952
  obtain ⟨y, hy⟩ : ∃ y, Real.log J = K * y := ⟨Real.log J / K, by field_simp⟩
  have hB : Q * 3 ^ (100 * n ^ 2) ≤ Real.exp y := by
    rw [← Real.exp_log aux_sym_9577, Real.exp_le_exp]
    have := Real.log_le_log (pow_pos aux_sym_9577 _) aux_sym_5952
    rw [Real.log_pow, hy] at this
    exact le_of_mul_le_mul_left this (by linarith)
  have h_step_53065 : 100 * (n : ℝ) ^ 2 ≤ y := Real.exp_le_exp.1 (three.trans (le_trans (by nlinarith) hB))
  refine ⟨Real.exp y, le_trans (by nlinarith)
      hB, by rw [← Real.exp_nat_mul, ← hy, Real.exp_log aux_sym_9461], ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, y = 4 * n * x := ⟨y / (4 * n), by field_simp⟩
  have h_step_329 : 25 * (n : ℝ) ≤ x := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 4 * (n : ℝ) by linarith)
    nlinarith
  have x0 : 25 ≤ x := by linarith
  have taylor : x ^ 12 / (12 : ℕ).factorial ≤ Real.exp x :=
      Real.pow_div_factorial_le_exp x (by linarith) 12
  have fact : ((12 : ℕ).factorial : ℝ) = 479001600 := by norm_num [Nat.factorial]
  have nine : (25 : ℝ) ^ 9 ≤ x ^ 9 := pow_le_pow_left₀ (by norm_num) x0 9
  have aux_sym_8728 : 625 * ((n : ℝ) * n * x) ≤ x ^ 3 := by
    have : 25 * (n : ℝ) * (25 * n) ≤ x * x := mul_le_mul h_step_329 h_step_329 (by linarith) (by linarith)
    nlinarith
  have nn : 25 ≤ (n : ℝ) * n * x := by nlinarith
  have small : 7000 * x ^ 3 ≤ Real.exp x := by
    refine le_trans ?_ taylor
    rw [fact, le_div_iff₀ (by norm_num), show x ^ 12 = x ^ 9 * x ^ 3 by ring]
    have : 0 ≤ x ^ 3 := by positivity
    nlinarith
  have aux_sym_9019 : 5 ≤ Real.exp (x / 2) := le_trans (by linarith) (Real.add_one_le_exp _)
  have base : 2 * Real.log J + 4 ≤ Real.exp (x / 2) * Real.exp x := by
    have h₁ : (K : ℝ) * y ≤ 2 ^ 21 * n * (4 * n * x) := by
      rw [hx]; exact mul_le_mul_of_nonneg_right h_step_38893 (by positivity)
    have h₂ : 5 * Real.exp x ≤ Real.exp (x / 2) * Real.exp x :=
        mul_le_mul_of_nonneg_right aux_sym_9019 (Real.exp_pos _).le
    rw [hy]
    nlinarith
  have aux_sym_7933 : 0 ≤ 2 * Real.log J + 4 := by
    have : 0 ≤ (K : ℝ) * y := by rw [hx]; positivity
    rw [hy]; linarith
  have root : √(Real.exp y) = Real.exp (n * (x / 2)) * (Real.exp (x / 2) * Real.exp x) ^ n := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_half, hx]
    congr 1
    ring
  rw [root]
  refine mul_le_mul (aux_sym_9019.trans (Real.exp_le_exp.2 (by nlinarith))) (pow_le_pow_left₀ aux_sym_7933 base n)
      (pow_nonneg aux_sym_7933 n)
    (Real.exp_pos _).le

theorem aux_le_lem_1619 (j : ℕ) : j ^ 2 * (j + 300) ≤ 2 ^ (15 + 3 * (j / 11)) := by
  have key : ∀ q : ℕ, (11 * q + 10) ^ 2 * (11 * q + 310) ≤ 2 ^ (15 + 3 * q) := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
      rw [show 15 + 3 * (q + 1) = 15 + 3 * q + 3 by ring, pow_add]
      refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
      nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
  exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)) (key (j / 11))

theorem aux_sym_4853 : AuxNs1088 := by
  intro size height j hj
  have aux_sym_10106 : 6 ≤ aux_sym_6479.auxDef_1745 j := by unfold aux_sym_6479.auxDef_1745; omega
  have h_step_8338 : 64 ≤ aux_sym_6479.depth j := (Nat.pow_le_pow_right (by norm_num) aux_sym_10106 : 2 ^ 6 ≤
      2 ^ aux_sym_6479.auxDef_1745 j)
  have aux_sym_8728 : (aux_sym_6479.depth j + 1) ^ 3 ≤ 2 * 2 ^ (3 * aux_sym_6479.auxDef_1745 j) := by
    rw [mul_comm 3, pow_mul]
    change _ ≤ 2 * aux_sym_6479.depth j ^ 3
    generalize aux_sym_6479.depth j = D at h_step_8338
    nlinarith [Nat.mul_le_mul_right (D * D) h_step_8338, Nat.mul_le_mul_right D h_step_8338]
  have H := height size auxDef_3990 (2 ^ 26 * (aux_sym_6479.depth j + 1)) j hj (by omega) fun m hm => by
    generalize aux_sym_6479.depth j = D at h_step_8338 hm
    have sq : 1400 ≤ (D + 1) ^ 2 := by nlinarith
    have h₁ : 100 ^ 200 ≤ m :=
      calc 100 ^ 200 ≤ (2 ^ 7) ^ 200 := Nat.pow_le_pow_left (by norm_num) 200
        _ = 2 ^ (7 * 200) := (pow_mul _ _ _).symm
        _ ≤ m := (Nat.pow_le_pow_right (by norm_num) sq).trans hm
    have h₂ : 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 200 :=
      calc 3 ^ (100 * (D + 1) ^ 2) ≤ (2 ^ 2) ^ (100 * (D + 1) ^ 2) :=
            Nat.pow_le_pow_left (by norm_num) _
        _ = (2 ^ (D + 1) ^ 2) ^ 200 := by
          rw [← pow_mul, ← pow_mul, show 2 * (100 * (D + 1) ^ 2) = (D + 1) ^ 2 * 200 by ring]
        _ ≤ m ^ 200 := Nat.pow_le_pow_left hm 200
    have h₃ : (100 * m ^ 3) ^ 200 * 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 801 := by
      rw [mul_pow, ← pow_mul, show 801 = 1 + 3 * 200 + 200 from rfl, pow_add, pow_add, pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) h₂
    have m1 : 0 < m := lt_of_lt_of_le (by positivity) hm
    refine (Nat.pow_le_pow_left h₃ _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right m1 ?_
    unfold auxDef_154 aux_sym_5687
    omega
  refine H.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  calc 2 ^ 28 * j ^ 2 * (j + 300) * (aux_sym_6479.depth j + 1) ^ 2 * (2 ^ 26 * (aux_sym_6479.depth j + 1))
      = 2 ^ 54 * (j ^ 2 * (j + 300)) * (aux_sym_6479.depth j + 1) ^ 3 := by ring
    _ ≤ 2 ^ 54 * 2 ^ (15 + 3 * (j / 11)) * (2 * 2 ^ (3 * aux_sym_6479.auxDef_1745 j)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (aux_le_lem_1619 j)) aux_sym_8728
    _ = 2 ^ (54 + (15 + 3 * (j / 11)) + (1 + 3 * aux_sym_6479.auxDef_1745 j)) := by
        rw [pow_add 2 (54 + _), pow_add 2 54, pow_add 2 1, pow_one]
    _ ≤ 2 ^ (12 * j + 65) := Nat.pow_le_pow_right (by norm_num) (by unfold aux_sym_6479.auxDef_1745; omega)

end aux_sym_5167.AuxNs6095
