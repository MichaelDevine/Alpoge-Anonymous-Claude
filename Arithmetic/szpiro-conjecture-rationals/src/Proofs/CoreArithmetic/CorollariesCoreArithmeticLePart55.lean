module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart111
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart7
public import Proofs.CoreArithmetic.CorollariesAbsLe672
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart3
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticMem
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraphLePart11

@[expose] public section

namespace Corollaries

open AbcStatement Real

private theorem core_arithmetic_le_lem_4486 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    (h : NaturalInequalityAt ε K) : IsAbsNeZeroPred52 ε K :=
  core_arithmetic_eq_lem_23686 ε K hε hε' hK abelian_heights_eq_lem_238
    (core_arithmetic_ne_zero_lem_244 ε K hε hε' hK (core_arithmetic_lt_lem_694 ε K h))

private theorem core_arithmetic_le_lem_6726 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K) {a b : ℕ}
    (hab : a ≤ b) :
    sizeRoot ε K a ≤ sizeRoot ε K b := by
  have he : 0 ≤ 1 / (2 * (1 - 5 * ε)) := by
    have : 0 < 2 * (1 - 5 * ε) := by linarith
    positivity
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h_eq_hyp_8478 : (0 : ℝ) ≤ 36 * (a : ℝ) := by positivity
  unfold sizeRoot
  gcongr

private theorem core_arithmetic_lt_lem_52 {ε K : ℝ} (hK : 1 ≤ K) {a : ℕ} (ha : 1 ≤ a) :
    0 < sizeRoot ε K a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have : 0 < K * (36 * (a : ℝ)) ^ (1 + ε) :=
    mul_pos (by linarith) (rpow_pos_of_pos (by positivity) _)
  unfold sizeRoot
  positivity

private theorem core_arithmetic_eq_lem_12346 {ε K : ℝ} (hε' : ε < 1 / 5) (hK : 1 ≤ K) (a : ℕ) :
    sizeRoot ε K a ^ 12 = 6 ^ 12 * (K * (36 * (a : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
  have hX : 0 ≤ K * (36 * (a : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (rpow_nonneg (by positivity) _)
  have coeff_ne_zero_of_val_lem : (1 - 5 * ε) ≠ 0 := by linarith
  rw [sizeRoot, mul_pow, ← rpow_natCast (_ ^ _), ← rpow_mul hX]
  congr 2
  push_cast
  field_simp
  ring

private theorem core_arithmetic_eq_lem_12364 {ε K : ℝ} (hK : 1 ≤ K) {a : ℕ} (ha : 1 ≤ a) :
    log (sizeRoot ε K a) =
      log 6 + (log K + (1 + ε) * log (36 * (a : ℝ))) / (2 * (1 - 5 * ε)) := by
  have ha' : (0 : ℝ) < 36 * a := by
    have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  have hK0 : 0 < K := by linarith
  have hX : 0 < K * (36 * (a : ℝ)) ^ (1 + ε) := mul_pos hK0 (rpow_pos_of_pos ha' _)
  rw [sizeRoot, log_mul (by norm_num) (rpow_pos_of_pos hX _).ne', log_rpow hX,
    log_mul hK0.ne' (rpow_pos_of_pos ha' _).ne', log_rpow ha']
  ring

theorem core_arithmetic_eq_lem_18066 : IsCoreArithmeticEqPred1054 := by
  intro hT hD ε K hε hε' hK h_step_hyp_11966 W hΔ artin_galois_exists_of_submodule_matrix_lem N hN
  obtain ⟨hN1, hdvd⟩ := hT W hΔ artin_galois_exists_of_submodule_matrix_lem
  rw [← hN] at hN1 hdvd
  have h_eq_hyp_1834 : abelianHeightsDef_422 W ≤ N := Nat.le_of_dvd (by omega) hdvd
  have core_arithmetic_eq_lem_1284 : 1 ≤ abelianHeightsDef_422 W := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hmono := core_arithmetic_le_lem_6726 hε hε' hK h_eq_hyp_1834
  have hS0 : 0 ≤ sizeRoot ε K (abelianHeightsDef_422 W) := (core_arithmetic_lt_lem_52 hK core_arithmetic_eq_lem_1284).le
  have h_step_hyp_45532 : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      sizeRoot ε K N ^ 12 := by
    refine ((core_arithmetic_le_lem_4486 hε hε' hK h_step_hyp_11966) W hΔ artin_galois_exists_of_submodule_matrix_lem).trans ?_
    rw [← core_arithmetic_eq_lem_12346 hε' hK]
    exact pow_le_pow_left₀ hS0 hmono 12
  refine ⟨h_step_hyp_45532, ?_, ?_⟩
  · refine (core_arithmetic_eq_lem_914 ε K hε hε' hK h_step_hyp_11966 W hΔ artin_galois_exists_of_submodule_matrix_lem).trans ?_
    rw [← core_arithmetic_eq_lem_12364 hK core_arithmetic_eq_lem_1284]
    exact log_le_log (core_arithmetic_lt_lem_52 hK core_arithmetic_eq_lem_1284) hmono
  · intro k hk
    have h_le_hyp_9800 : 0 ≤ sizeRoot ε K N := hS0.trans hmono
    have h_step_hyp_32494 : (W.Δ.natAbs : ℝ) ≤ sizeRoot ε K N ^ 12 := by
      refine le_trans ?_ h_step_hyp_45532
      rw [Nat.cast_natAbs]
      push_cast
      have h0 : (0 : ℝ) ≤ |(W.Δ : ℝ)| := abs_nonneg _
      exact le_trans (by linarith) (le_max_right _ _)
    calc (tamagawaProduct W : ℝ) ≤ (W.Δ.natAbs.divisors.card : ℝ) := by
          exact_mod_cast (hD W hΔ artin_galois_exists_of_submodule_matrix_lem).2
      _ ≤ ((2 * k) ^ 2 ^ k : ℕ) * (W.Δ.natAbs : ℝ) ^ (1 / (k : ℝ)) :=
          combinatorics_graph_le_lem_1818 k _ hk
      _ ≤ ((2 * k) ^ 2 ^ k : ℕ) * (sizeRoot ε K N ^ 12) ^ (1 / (k : ℝ)) := by
          gcongr
      _ = (2 * k) ^ 2 ^ k * sizeRoot ε K N ^ (12 / k : ℝ) := by
          rw [← rpow_natCast (sizeRoot ε K N), ← rpow_mul h_le_hyp_9800]
          push_cast
          ring_nf

end Corollaries
