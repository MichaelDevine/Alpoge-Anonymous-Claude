module

public import Proofs.Measure.MeasureZmodFilter12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.MeasureFilterNs24

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86

theorem aux_le_lem_9213 (M : ℝ) : ∃ ω : AuxNs26, M ≤ ω.Λ := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (max 7 ⌈Real.exp M⌉₊)
  have h7 : 7 ≤ p := le_trans (le_max_left _ _) hp
  have aux_sym_4200 : Real.exp M ≤ p :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hp)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hpos : 0 < Real.log p := Real.log_pos hp1
  classical
  let P : Nat.Primes := ⟨p, hpp⟩
  refine ⟨AuxNs26.mk {P} (fun Q => if Q = P then 1 else 0) (Real.log p) hpos ?_ ?_ ?_ ?_ ?_, ?_⟩
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    rw [hQ]
    exact h7
  · intro Q
    split_ifs <;> norm_num
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    simp [hQ]
  · simp
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    rw [hQ, if_pos rfl]
    show (1 : ℝ) ≤ Real.log (p : ℝ) / Real.log (p : ℝ)
    rw [div_self hpos.ne']
  · show M ≤ Real.log (p : ℝ)
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log p := Real.log_le_log (Real.exp_pos M) aux_sym_4200

theorem log_le_lem_413 {a G K r : ℝ} (ha : 10 ^ 5 ≤ a) (hG : a ^ 1000 ≤ G) (hK : 0 ≤ K)
    (hr : 0 ≤ r) (h_step_51941 : r ≤ K) (h_step_52409 : K ≤ a) :
    a ^ 10 * G + 20 * (K + 1) * a * (1 + Real.log (a / (a ^ 10)⁻¹)) + r + 2 ≤ 2 * a ^ 10 * G ∧
    a ^ 10 * G ^ 2 + (r + 2) * (2 * a ^ 10 * G) ^ 6 * Real.log ((2 * a ^ 10 * G) ^ 9) ≤
      (2 * a ^ 10 * G) ^ 9 / 10 ^ 9 := by
  have aux_sym_4153 : 1 ≤ a := le_trans (by norm_num) ha
  have ha0 : 0 < a := lt_of_lt_of_le one_pos aux_sym_4153
  have aux_sym_4939 : 1 ≤ G := le_trans (one_le_pow₀ aux_sym_4153) hG
  have h_step_41509 : 0 < G := lt_of_lt_of_le one_pos aux_sym_4939
  have h_step_42554 : 1 ≤ a ^ 10 := one_le_pow₀ aux_sym_4153
  constructor
  · have aux_sym_5417 : Real.log (a / (a ^ 10)⁻¹) ≤ 11 * a := by
      rw [div_inv_eq_mul, ← pow_succ', Real.log_pow]
      have := Real.log_le_sub_one_of_pos ha0
      push_cast
      nlinarith
    have h_step_46413 : 0 ≤ Real.log (a / (a ^ 10)⁻¹) := by
      apply Real.log_nonneg
      rw [div_inv_eq_mul, ← pow_succ']
      exact one_le_pow₀ aux_sym_4153
    have h1 : 20 * (K + 1) * a * (1 + Real.log (a / (a ^ 10)⁻¹)) ≤ 20 * (2 * a) * a * (12 * a) := by
      apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
      apply mul_le_mul_of_nonneg_right _ ha0.le
      linarith
    have h7 : 10 ^ 5 ≤ a ^ 7 := le_trans ha (le_self_pow₀ aux_sym_4153 (by norm_num))
    have h3 : 1 ≤ a ^ 3 := one_le_pow₀ aux_sym_4153
    have h_step_42131 : a ^ 10 = a ^ 7 * a ^ 3 := by ring
    have h4 : 482 * a ^ 3 ≤ a ^ 10 := by rw [h_step_42131]; nlinarith
    have h5 : a ≤ a ^ 3 := le_self_pow₀ aux_sym_4153 (by norm_num)
    have aux_sym_10106 : 480 * a ^ 3 + a + 2 ≤ a ^ 10 := by nlinarith
    have h_step_21241 : a ^ 10 ≤ a ^ 10 * G := le_mul_of_one_le_right (by positivity) aux_sym_4939
    nlinarith
  · set S₁ := 2 * a ^ 10 * G with hS₁
    have hS1 : 10 ^ 10 ≤ S₁ := by
      have : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
        calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
          _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) ha 10
      have : a ^ 10 ≤ S₁ := by rw [hS₁]; nlinarith
      linarith [show (10 : ℝ) ^ 10 ≤ 10 ^ 50 by norm_num]
    have hS0 : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS1
    have aux_sym_10652 : 1 ≤ S₁ := le_trans (by norm_num) hS1
    have hD : a ^ 10 * G ^ 2 ≤ S₁ ^ 2 := by
      rw [hS₁]
      have : a ^ 10 ≤ a ^ 20 := pow_le_pow_right₀ aux_sym_4153 (by norm_num)
      nlinarith [sq_nonneg G, mul_pos h_step_41509 h_step_41509]
    have aux_sym_4352 : r + 2 ≤ S₁ := by
      have : a + 2 ≤ 3 * a := by linarith
      have : 3 * a ≤ S₁ := by
        rw [hS₁]
        have h_step_256 : 2 ≤ a ^ 9 := le_trans (by norm_num) (le_trans ha (le_self_pow₀ aux_sym_4153 (by norm_num)))
        have h_step_8106 : a ^ 10 = a * a ^ 9 := by ring
        have h_step_30231 : 2 * a ≤ a ^ 10 := by rw [h_step_8106]; nlinarith
        have : a ^ 10 ≤ a ^ 10 * G := le_mul_of_one_le_right (by positivity) aux_sym_4939
        nlinarith
      linarith
    have hlg : Real.log (S₁ ^ 9) ≤ 9 * S₁ := by
      rw [Real.log_pow]
      have := Real.log_le_sub_one_of_pos hS0
      push_cast
      linarith
    have h_step_18960 : 0 ≤ Real.log (S₁ ^ 9) := Real.log_nonneg (one_le_pow₀ aux_sym_10652)
    have hmid : (r + 2) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ S₁ * S₁ ^ 6 * (9 * S₁) := by
      apply mul_le_mul _ hlg h_step_18960 (by positivity)
      exact mul_le_mul_of_nonneg_right aux_sym_4352 (by positivity)
    have hsq : S₁ ^ 2 ≤ S₁ ^ 8 := pow_le_pow_right₀ aux_sym_10652 (by norm_num)
    have h_step_256 : S₁ ^ 9 = S₁ * S₁ ^ 8 := by ring
    have hfin : 10 * S₁ ^ 8 ≤ S₁ ^ 9 / 10 ^ 9 := by
      rw [h_step_256, le_div_iff₀ (by norm_num)]
      have : 0 ≤ S₁ ^ 8 := by positivity
      nlinarith
    have : S₁ * S₁ ^ 6 * (9 * S₁) = 9 * S₁ ^ 8 := by ring
    linarith

theorem le_of_sqrt_lem {d e m ε : ℝ} (aux_sym_6653 : 0 ≤ d) (he0 : 0 ≤ e) (hm0 : 0 ≤ m) (hε0 : 0 ≤ ε)
    (hd : d ≤ Real.sqrt 2 * m + 4 * ε) (he : e ^ 2 ≤ d ^ 2 / 2) : e ≤ m + 3 * ε := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hs1 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  have hsq : d ^ 2 ≤ (Real.sqrt 2 * m + 4 * ε) ^ 2 := pow_le_pow_left₀ aux_sym_6653 hd 2
  have hx2 : (Real.sqrt 2 * m + 4 * ε) ^ 2 = 2 * m ^ 2 + 8 * Real.sqrt 2 * (m * ε) + 16 * ε ^ 2 := by
    rw [add_sq, mul_pow, hs]
    ring
  have hk : Real.sqrt 2 * (m * ε) ≤ 3 / 2 * (m * ε) := mul_le_mul_of_nonneg_right hs1 (mul_nonneg hm0 hε0)
  have aux_sym_5187 : e ^ 2 ≤ (m + 3 * ε) ^ 2 := by nlinarith
  nlinarith

theorem le_of_exp_lem_37 {L ε m s e₅ : ℝ} (aux_sym_3885 : 5000 ≤ L) (h_step_9279 : ε = Real.exp (L * (-(1 / 27))))
    (h_step_18935 : e₅ = Real.exp (L * (-(1 / 243)))) (hm0 : 0 ≤ m) (hs0 : 0 ≤ s)
    (hm : m ≤ Real.exp (L * (1 / 200))) (hs : s ≤ Real.exp (L * (1 / 200))) :
    20 * ε * (m + s + 1) ≤ e₅ ^ 2 := by
  have hB1 : 1 ≤ Real.exp (L * (1 / 200)) := Real.one_le_exp (by linarith)
  have hε0 : 0 ≤ ε := by rw [h_step_9279]; exact (Real.exp_pos _).le
  have h1 : 20 * ε * (m + s + 1) ≤ 60 * (ε * Real.exp (L * (1 / 200))) := by nlinarith
  have h2 : ε * Real.exp (L * (1 / 200)) = Real.exp (L * (-(1 / 27)) + L * (1 / 200)) := by
    rw [h_step_9279, ← Real.exp_add]
  have h3 : e₅ ^ 2 = Real.exp (L * (-(1 / 243)) + L * (-(1 / 243))) := by
    rw [h_step_18935, sq, Real.exp_add]
  have h_step_14821 : (60 : ℝ) ≤ Real.exp 59 := by linarith [Real.add_one_le_exp (59 : ℝ)]
  have h4 : 60 * Real.exp (L * (-(1 / 27)) + L * (1 / 200)) ≤
      Real.exp (L * (-(1 / 243)) + L * (-(1 / 243))) := by
    calc 60 * Real.exp (L * (-(1 / 27)) + L * (1 / 200))
        ≤ Real.exp 59 * Real.exp (L * (-(1 / 27)) + L * (1 / 200)) :=
          mul_le_mul_of_nonneg_right h_step_14821 (Real.exp_pos _).le
      _ = Real.exp (59 + (L * (-(1 / 27)) + L * (1 / 200))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (L * (-(1 / 243)) + L * (-(1 / 243))) := Real.exp_le_exp.2 (by linarith)
  rw [h3]
  rw [h2] at h1
  linarith

theorem aux_le_lem_9343 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

theorem exp_log_le_lem_105 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) :
    5000 ≤ Real.log sc.T ∧ aux_sym_7357.aux_decl_302 sc 3 = Real.exp (Real.log sc.T * (-(1 / 27))) ∧
      aux_sym_7357.aux_decl_302 sc 5 = Real.exp (Real.log sc.T * (-(1 / 243))) ∧
      sc.T ^ (1 / 200 : ℝ) = Real.exp (Real.log sc.T * (1 / 200)) ∧ aux_sym_7357.aux_decl_302 sc 3 ≤ 1 / 2 := by
  have aux_sym_8951 : (10 : ℝ) ^ 5000 ≤ sc.T := aux_sym_9897.1
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) aux_sym_8951
  have aux_sym_4200 : ∀ x : ℝ, sc.T ^ x = Real.exp (Real.log sc.T * x) := fun x => Real.rpow_def_of_pos aux_sym_4786 x
  have aux_sym_3885 : 5000 ≤ Real.log sc.T := by
    have h_step_42554 : (1 : ℝ) ≤ Real.log 10 := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 10 := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h := Real.log_le_log (by positivity) aux_sym_8951
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h_step_9279 : aux_sym_7357.aux_decl_302 sc 3 = Real.exp (Real.log sc.T * (-(1 / 27))) := by
    show sc.T ^ (-((1 / 3 : ℝ) ^ 3)) = _
    rw [aux_sym_4200]
    norm_num
  have h_step_18935 : aux_sym_7357.aux_decl_302 sc 5 = Real.exp (Real.log sc.T * (-(1 / 243))) := by
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    rw [aux_sym_4200]
    norm_num
  refine ⟨aux_sym_3885, h_step_9279, h_step_18935, aux_sym_4200 _, ?_⟩
  rw [h_step_9279]
  have h1 : Real.exp (Real.log sc.T * (-(1 / 27))) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  linarith [Real.exp_neg_one_lt_d9]

end aux_sym_10207.aux_sym_86.MeasureFilterNs24
