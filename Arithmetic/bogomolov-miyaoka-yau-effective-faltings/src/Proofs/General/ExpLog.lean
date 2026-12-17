import Proofs.General.NnrealCard
import Proofs.Topology.FilterLogNnrealLe3

noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249

theorem of_log_lem_33 (model : auxDef_520) (aux_sym_8572 : AuxStruct244) (st : AuxNs5867) {T : AuxNs4834} {s : AuxNs4096.AuxStruct286} {m Q' : ℕ}
    {J t : ℝ} (hyp : AuxNs3967.AuxNs327 T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (h_step_40429 : ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ t)
    (hT : 10 ^ 6 * ((aux_sym_5687 2000 T.n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ aux_sym_5477 2000 T.n ≤ J) (aux_sym_5417 : Real.log J ≤ t) :
    AuxNs3967.zmodPrimeDef_9 T s m Q' J := by
  obtain ⟨aux_sym_1403⟩ := model
  obtain ⟨A⟩ := aux_nonempty_lem_94 aux_sym_1403
  obtain ⟨d⟩ := aux_nonempty_lem_42 A
  obtain ⟨-, n0, hQ, h_step_46465⟩ := aux_le_lem_8539 hyp
  have c : (2000 : ℝ) ≤ (2000 : ℕ) := by norm_num
  obtain ⟨s₁, s₂⟩ := st.aux_sym_3056 aux_sym_8572 T.n _ _ _ _ J t (AuxNs5582.aux_lem_5631 c hT hK aux_sym_5417).1 hQ h_step_46465 h_step_40429
  obtain ⟨S, num, aux_sym_7269, sizes, -⟩ := AuxNs5582.aux_lem_26094 d (AuxNs5538.aux_lem_7009 d) c hT hK aux_sym_5417 _ s₁ s₂
  exact aux_lem_11186 aux_sym_8572 st ⟨num, aux_sym_7269, hQ, n0, h_step_46465, h_step_40429, sizes⟩ hyp tol

def aux_sym_10695 (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * aux_sym_5477 2000 n ^ 2)

theorem exp_le_lem_81 {x : ℝ} {k : ℕ} (hx : 0 < x) (h : 4 * (k : ℝ) ^ 2 ≤ x) : x ^ k ≤ Real.exp x := by
  have aux_sym_6612 : 0 < √x := Real.sqrt_pos.2 hx
  have r1 : 2 * (k : ℝ) ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have r2 : √x * √x = x := Real.mul_self_sqrt hx.le
  have l1 : Real.log √x ≤ √x := (Real.log_le_sub_one_of_pos aux_sym_6612).trans (by linarith)
  have aux_sym_1247 : Real.log x = 2 * Real.log √x := by rw [Real.log_sqrt hx.le]; ring
  have aux_sym_5270 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [← Real.exp_log (pow_pos hx k), Real.exp_le_exp, Real.log_pow, aux_sym_1247]
  nlinarith [mul_le_mul_of_nonneg_left l1 aux_sym_5270, mul_le_mul_of_nonneg_right r1 aux_sym_6612.le]

theorem aux_lem_8907 (model : auxDef_520) (aux_sym_8572 : AuxStruct244) (st : AuxNs5867) {T : AuxNs4834} {s : AuxNs4096.AuxStruct286}
    {m Q' : ℕ} {J : ℝ} (hyp : AuxNs3967.AuxNs327 T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (aux_sym_5952 : (aux_sym_10695 T.n m : ℝ) ≤ J) :
    AuxNs3967.zmodPrimeDef_9 T s m Q' J := by
  obtain ⟨-, -, hQ, h_step_46465⟩ := aux_le_lem_8539 hyp
  have aux_sym_5336 : 1 ≤ aux_sym_5477 2000 T.n := by unfold aux_sym_5477; omega
  have mQ : aux_sym_5687 2000 T.n + 1 ≤ 21 * (100 * m ^ 3) := by unfold aux_sym_5687; omega
  unfold aux_sym_10695 at aux_sym_5952
  rw [Nat.cast_pow] at aux_sym_5952
  have h_step_24031 : (100 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast hQ
  have h_step_55012 : (aux_sym_5687 2000 T.n : ℝ) + 1 ≤ 21 * ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast mQ
  set Q : ℝ := ((100 * m ^ 3 : ℕ) : ℝ)
  have aux_sym_4884 : (1 : ℝ) ≤ Q := by linarith
  have aux_sym_9461 : 0 < J := (pow_pos (by linarith) _).trans_le aux_sym_5952
  have aux_sym_1684 : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have k1' : (1 : ℝ) ≤ (aux_sym_5477 2000 T.n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast aux_sym_5336)
  have h_step_26998 : 200 * (aux_sym_5477 2000 T.n : ℝ) ^ 2 ≤ Real.log J := by
    have := Real.log_le_log (pow_pos (by linarith) _) aux_sym_5952
    rw [Real.log_pow] at this
    push_cast at this
    nlinarith
  refine of_log_lem_33 model aux_sym_8572 st (t := max (Q ^ 200) (Real.log J)) hyp tol (le_max_left _ _)
    (le_trans ?_ (le_max_left _ _)) ?_ (le_max_right _ _)
  · calc 10 ^ 6 * ((aux_sym_5687 2000 T.n : ℝ) + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 := by
          have h₁ : (10 : ℝ) ^ 6 ≤ Q ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_24031 3)
          have h₂ : (aux_sym_5687 2000 T.n : ℝ) + 1 ≤ Q * Q := by nlinarith
          gcongr
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := pow_le_pow_right₀ aux_sym_4884 (by norm_num)
  · rcases le_total (Real.log J) (Q ^ 200) with h | h
    · rw [max_eq_left h, ← pow_mul]
      exact (pow_le_pow_right₀ aux_sym_4884 (Nat.mul_le_mul_left 200 (Nat.le_self_pow two_ne_zero _))).trans aux_sym_5952
    · rw [max_eq_right h]
      exact (exp_le_lem_81 (by linarith) (by linarith)).trans_eq (Real.exp_log aux_sym_9461)

end aux_sym_5167.E.AuxStruct286
