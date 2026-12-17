module
public import Proofs.General.AuxLemmas1287
public import Proofs.General.AuxLemmas488
public import Proofs.Prime.CoprimeLe
public import Proofs.Finset.FinsetProdLe
public import Proofs.Weierstrass.WeierstrassEq
public import Proofs.Prime.PrimeFinsetFinsuppEq
public import Proofs.Prime.PrimeExpLogLe3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real

private theorem aux_lem_21691 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    (h : NaturalInequalityAtInternal ε K) : weierstrassDef_56 ε K :=
  aux_sym_10130 ε K hε hε' hK aux_sym_1092
    (aux_lem_9874 ε K hε hε' hK (aux_lem_25427 ε K h))

private theorem aux_le_lem_10532 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K) {a b : ℕ}
    (hab : a ≤ b) :
    aux_sym_7981 ε K a ≤ aux_sym_7981 ε K b := by
  have he : 0 ≤ 1 / (2 * (1 - 5 * ε)) := by
    have : 0 < 2 * (1 - 5 * ε) := by linarith
    positivity
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h_step_48463 : (0 : ℝ) ≤ 36 * (a : ℝ) := by positivity
  unfold aux_sym_7981
  gcongr

private theorem aux_lt_lem_104 {ε K : ℝ} (hK : 1 ≤ K) {a : ℕ} (ha : 1 ≤ a) :
    0 < aux_sym_7981 ε K a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have : 0 < K * (36 * (a : ℝ)) ^ (1 + ε) :=
    mul_pos (by linarith) (rpow_pos_of_pos (by positivity) _)
  unfold aux_sym_7981
  positivity

private theorem aux_eq_lem_7962 {ε K : ℝ} (hε' : ε < 1 / 5) (hK : 1 ≤ K) (a : ℕ) :
    aux_sym_7981 ε K a ^ 12 = 6 ^ 12 * (K * (36 * (a : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
  have hX : 0 ≤ K * (36 * (a : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (rpow_nonneg (by positivity) _)
  have aux_sym_8036 : (1 - 5 * ε) ≠ 0 := by linarith
  rw [aux_sym_7981, mul_pow, ← rpow_natCast (_ ^ _), ← rpow_mul hX]
  congr 2
  push_cast
  field_simp
  ring

private theorem log_lem_40 {ε K : ℝ} (hK : 1 ≤ K) {a : ℕ} (ha : 1 ≤ a) :
    log (aux_sym_7981 ε K a) =
      log 6 + (log K + (1 + ε) * log (36 * (a : ℝ))) / (2 * (1 - 5 * ε)) := by
  have ha' : (0 : ℝ) < 36 * a := by
    have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  have hK0 : 0 < K := by linarith
  have hX : 0 < K * (36 * (a : ℝ)) ^ (1 + ε) := mul_pos hK0 (rpow_pos_of_pos ha' _)
  rw [aux_sym_7981, log_mul (by norm_num) (rpow_pos_of_pos hX _).ne', log_rpow hX,
    log_mul hK0.ne' (rpow_pos_of_pos ha' _).ne', log_rpow ha']
  ring

theorem aux_lem_23438 : auxDef_5047 := by
  intro hT hD ε K hε hε' hK h_step_10543 W hΔ aux_sym_2099 N hN
  obtain ⟨hN1, hdvd⟩ := hT W hΔ aux_sym_2099
  rw [← hN] at hN1 hdvd
  have h_step_10498 : aux_sym_5228 W ≤ N := Nat.le_of_dvd (by omega) hdvd
  have aux_sym_799 : 1 ≤ aux_sym_5228 W := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hmono := aux_le_lem_10532 hε hε' hK h_step_10498
  have hS0 : 0 ≤ aux_sym_7981 ε K (aux_sym_5228 W) := (aux_lt_lem_104 hK aux_sym_799).le
  have h_step_40194 : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      aux_sym_7981 ε K N ^ 12 := by
    refine ((aux_lem_21691 hε hε' hK h_step_10543) W hΔ aux_sym_2099).trans ?_
    rw [← aux_eq_lem_7962 hε' hK]
    exact pow_le_pow_left₀ hS0 hmono 12
  refine ⟨h_step_40194, ?_, ?_⟩
  · refine (aux_lem_1335 ε K hε hε' hK h_step_10543 W hΔ aux_sym_2099).trans ?_
    rw [← log_lem_40 hK aux_sym_799]
    exact log_le_log (aux_lt_lem_104 hK aux_sym_799) hmono
  · intro k hk
    have h_step_34918 : 0 ≤ aux_sym_7981 ε K N := hS0.trans hmono
    have h_step_28644 : (W.Δ.natAbs : ℝ) ≤ aux_sym_7981 ε K N ^ 12 := by
      refine le_trans ?_ h_step_40194
      rw [Nat.cast_natAbs]
      push_cast
      have h0 : (0 : ℝ) ≤ |(W.Δ : ℝ)| := abs_nonneg _
      exact le_trans (by linarith) (le_max_right _ _)
    calc (tamagawaProduct_2 W : ℝ) ≤ (W.Δ.natAbs.divisors.card : ℝ) := by
          exact_mod_cast (hD W hΔ aux_sym_2099).2
      _ ≤ ((2 * k) ^ 2 ^ k : ℕ) * (W.Δ.natAbs : ℝ) ^ (1 / (k : ℝ)) :=
          aux_lem_19288 k _ hk
      _ ≤ ((2 * k) ^ 2 ^ k : ℕ) * (aux_sym_7981 ε K N ^ 12) ^ (1 / (k : ℝ)) := by
          gcongr
      _ = (2 * k) ^ 2 ^ k * aux_sym_7981 ε K N ^ (12 / k : ℝ) := by
          rw [← rpow_natCast (aux_sym_7981 ε K N), ← rpow_mul h_step_34918]
          push_cast
          ring_nf

end AuxNs3019
