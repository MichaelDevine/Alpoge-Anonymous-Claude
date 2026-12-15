module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810CoreArithmetic12
public import Proofs.MatrixLinear.CoreArithmeticNs1810Matrix734
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

namespace WittSubspaceNs1028

namespace MatrixLinearNs2776

theorem abs_le_lem_260 (MatrixLinearNs1918 j o : ℕ) (hj : j < 2 * MatrixLinearNs1918) (ho : o < 2 * MatrixLinearNs1918) (u : ℤ) (hu : u ≠ 0) :
    |(((-1 : ℚ) ^ o * (((2 * MatrixLinearNs1918 - j + o - 1).choose o : ℕ) : ℚ) *
        (u : ℚ) ^ (-((2 * MatrixLinearNs1918 - j + o : ℕ) : ℤ)) : ℚ) : ℝ)| ≤ 4 ^ (2 * MatrixLinearNs1918) := by
  have hu1 : (1 : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast Int.one_le_abs hu
  have hz : |(u : ℝ)| ^ (-((2 * MatrixLinearNs1918 - j + o : ℕ) : ℤ)) ≤ 1 := by
    rw [_root_.zpow_neg, _root_.zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
  have hc : (((2 * MatrixLinearNs1918 - j + o - 1).choose o : ℕ) : ℝ) ≤ 4 ^ (2 * MatrixLinearNs1918) := by
    have h : (2 * MatrixLinearNs1918 - j + o - 1).choose o ≤ 4 ^ (2 * MatrixLinearNs1918) :=
      calc (2 * MatrixLinearNs1918 - j + o - 1).choose o ≤ 2 ^ (2 * MatrixLinearNs1918 - j + o - 1) := Nat.choose_le_two_pow _ _
        _ ≤ 2 ^ (2 * (2 * MatrixLinearNs1918)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 ^ (2 * MatrixLinearNs1918) := by rw [pow_mul]; norm_num
    exact_mod_cast h
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Rat.cast_zpow,
    Rat.cast_intCast]
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, abs_zpow]
  calc (((2 * MatrixLinearNs1918 - j + o - 1).choose o : ℕ) : ℝ) * |(u : ℝ)| ^ (-((2 * MatrixLinearNs1918 - j + o : ℕ) : ℤ))
      ≤ (((2 * MatrixLinearNs1918 - j + o - 1).choose o : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)
    _ ≤ 4 ^ (2 * MatrixLinearNs1918) := by rw [mul_one]; exact hc

theorem log_le_lem_898 (N : ℕ) (hN : 1 ≤ N) : ((Nat.clog 2 N : ℕ) : ℝ) + 1 ≤ 4 * Real.log (2 * N) := by
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_log_ne_zero_hyp : 0 ≤ Real.log N := Real.log_nonneg hN'
  rw [Real.log_mul (by norm_num) (by positivity)]
  rcases Nat.lt_or_ge N 2 with h | h
  · have h1 : N = 1 := by omega
    subst h1
    simp
    linarith
  · have hc := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := N) (by omega)
    rw [Nat.pred_eq_sub_one] at hc
    have diff_on_diff_exists_lem_8 : (((Nat.clog 2 N - 1 : ℕ) : ℝ)) * Real.log 2 < Real.log N := by
      have h2 : ((2 : ℝ) ^ (Nat.clog 2 N - 1)) < N := by exact_mod_cast hc
      have h3 := Real.log_lt_log (by positivity) h2
      rwa [Real.log_pow] at h3
    have hcle : ((Nat.clog 2 N : ℕ) : ℝ) ≤ ((Nat.clog 2 N - 1 : ℕ) : ℝ) + 1 := by
      have : Nat.clog 2 N ≤ (Nat.clog 2 N - 1) + 1 := by omega
      exact_mod_cast this
    have hp : (0 : ℝ) ≤ ((Nat.clog 2 N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (le_of_lt polynomial_rings_mem_of_mvpoly_poly_lem_170) hp]

theorem log_le_lem_942 (N : ℕ) (hN : 1 ≤ N) : coreArithmeticDef_2634 (N + N) ≤ 4 * N * Real.log (2 * N) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold coreArithmeticDef_2634
  push_cast
  have h2 : Real.log (2 * ((N : ℝ) + N)) = Real.log 2 + Real.log (2 * N) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have h3 : Real.log 2 ≤ Real.log (2 * N) := Real.log_le_log (by norm_num) (by linarith)
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ N)]

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

def IsMatrixLtPred (a : ℕ) (c : Fin k) : Matrix (Fin (k * (2 * F.MatrixLinearNs1918)) × Unit) (Fin (2 * F.MatrixLinearNs1918) × Fin k) ℚ :=
  Matrix.of fun p artinGaloisDef_1574 => F.core_arithmetic_prop_of_matrix_log_lem a c p.1 artinGaloisDef_1574

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

theorem matrix_linear_lt_lem_88 (a : ℕ) (c : Fin k) (n : ℕ) (x : Fin (2 * F.MatrixLinearNs1918) × Fin k → W)
    (m : Fin (k * (2 * F.MatrixLinearNs1918))) :
    arithmeticAction W (F.IsMatrixLtPred14 a c n) x m = if (m : ℕ) < n then arithmeticAction W (F.core_arithmetic_prop_of_matrix_log_lem a c) x m else 0 := by
  rw [matrix_sum_iff_lem_12]
  split_ifs with h
  · rw [matrix_sum_iff_lem_12]; simp [IsMatrixLtPred14, h]
  · simp [IsMatrixLtPred14, h]

theorem matrix_linear_eq_lem_3316 (a : ℕ) (c : Fin k) (x : Fin (2 * F.MatrixLinearNs1918) × Fin k → W)
    (p : Fin (k * (2 * F.MatrixLinearNs1918)) × Unit) : arithmeticAction W (IsMatrixLtPred F a c) x p = arithmeticAction W (F.core_arithmetic_prop_of_matrix_log_lem a c) x p.1 := by
  simp [matrix_sum_iff_lem_12, IsMatrixLtPred]

theorem matrix_linear_eq_lem_9898 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.MatrixLinearNs1918))) (x : Fin (2 * F.MatrixLinearNs1918) × Fin k → W)
    (u : Unit) : arithmeticAction W (F.matrixDef_382 a c n) x u = arithmeticAction W (F.core_arithmetic_prop_of_matrix_log_lem a c) x n := by
  simp [matrix_sum_iff_lem_12, matrixDef_382]

theorem matrix_lt_lem_34 {m : ℕ} (n : ℕ) (y : Fin m × Unit → W) (p : Fin m × Unit) :
    arithmeticAction W (Matrix.of fun p q : Fin m × Unit => if p = q ∧ (p.1 : ℕ) < n then (1 : ℚ) else 0) y p =
      if (p.1 : ℕ) < n then y p else 0 := by
  rw [matrix_sum_iff_lem_12]
  split_ifs with h <;> simp [h]

theorem matrix_lt_lem_156 (a : ℕ) (c : Fin k) (n : ℕ) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (F.IsMatrixLtPred14 a c n) (⊥ : A.M.Sub (Fin (k * (2 * F.MatrixLinearNs1918)))) =
      CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred F a c) (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.of fun p q : Fin (k * (2 * F.MatrixLinearNs1918)) × Unit =>
        if p = q ∧ (p.1 : ℕ) < n then (1 : ℚ) else 0) ⊥) := by
  ext x
  simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot, funext_iff, Pi.zero_apply,
    matrix_linear_lt_lem_88, matrix_lt_lem_34, matrix_linear_eq_lem_3316]
  constructor
  · intro h p
    exact h p.1
  · intro h m
    exact h (m, ())

theorem matrix_linear_eq_lem_452 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.MatrixLinearNs1918))) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (F.IsMatrixLtPred14 a c ((n : ℕ) + 1)) (⊥ : A.M.Sub (Fin (k * (2 * F.MatrixLinearNs1918)))) =
      CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (F.IsMatrixLtPred14 a c n) ⊥ ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (F.matrixDef_382 a c n) (⊥ : A.M.Sub Unit) := by
  ext x
  simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot,
    funext_iff, Pi.zero_apply, matrix_linear_lt_lem_88, matrix_linear_eq_lem_9898, forall_const]
  constructor
  · intro h
    refine ⟨fun m => ?_, ?_⟩
    · have hm := h m
      by_cases h1 : (m : ℕ) < n
      · rw [if_pos (by omega)] at hm
        rw [if_pos h1]
        exact hm
      · rw [if_neg h1]
    · have hm := h n
      rwa [if_pos (by omega)] at hm
  · rintro ⟨h, hn⟩ m
    by_cases h1 : (m : ℕ) < n + 1
    · rw [if_pos h1]
      by_cases h2 : (m : ℕ) < n
      · have hm := h m
        rwa [if_pos h2] at hm
      · have hmn : m = n := Fin.ext (by omega)
        rw [hmn]
        exact hn
    · rw [if_neg h1]

theorem matrix_linear_eq_zero_lem_100 (a : ℕ) (c : Fin k) : F.IsMatrixLtPred14 a c 0 = 0 := by
  ext m artinGaloisDef_1574
  simp [IsMatrixLtPred14]

theorem matrix_linear_eq_lem_11464 (a : ℕ) (c : Fin k) : F.CombinatoricsGraphNs172 a c 0 = F.S := by
  simp [CombinatoricsGraphNs172, matrix_linear_eq_zero_lem_100, CoreArithmeticNs170.Sub.matrix_abs_lt_lem]

theorem matrix_linear_eq_lem_11766 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.MatrixLinearNs1918))) :
    F.CombinatoricsGraphNs172 a c ((n : ℕ) + 1) = F.CombinatoricsGraphNs172 a c n ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (F.matrixDef_382 a c n) (⊥ : A.M.Sub Unit) := by
  simp only [CombinatoricsGraphNs172]
  rw [matrix_linear_eq_lem_452, inf_assoc]

theorem matrix_linear_eq_lem_5066 (a : ℕ) (c : Fin k) (n : ℕ) :
    (F.CombinatoricsGraphNs172 a c n).map (IsMatrixLtPred F a c) = IsMatrixLtPred10 (F.S.map (IsMatrixLtPred F a c)) n := by
  unfold IsMatrixLtPred10
  simp only [CombinatoricsGraphNs172]
  rw [matrix_lt_lem_156, CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14]

theorem matrix_linear_eq_lem_7116 (a : ℕ) (c : Fin k) :
    ((F.CombinatoricsGraphNs172 a c (k * (2 * F.MatrixLinearNs1918))).map (IsMatrixLtPred F a c) : A.M.Sub (Fin (k * (2 * F.MatrixLinearNs1918)) × Unit)) = ⊥ := by
  rw [matrix_linear_eq_lem_5066]
  unfold IsMatrixLtPred10
  have h : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.of fun p q : Fin (k * (2 * F.MatrixLinearNs1918)) × Unit =>
      if p = q ∧ (p.1 : ℕ) < k * (2 * F.MatrixLinearNs1918) then (1 : ℚ) else 0)
        (⊥ : A.M.Sub (Fin (k * (2 * F.MatrixLinearNs1918)) × Unit)) = ⊥ := by
    ext y
    simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot, funext_iff, Pi.zero_apply, matrix_lt_lem_34]
    simp
  rw [h, inf_bot_eq]

theorem matrix_linear_prop_lem_1358 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.MatrixLinearNs1918))) :
    matrixDef_716 (κ := Unit) n * IsMatrixLtPred F a c = F.matrixDef_382 a c n := by
  ext u artinGaloisDef_1574
  simp [matrixDef_716, IsMatrixLtPred, matrixDef_382, Matrix.mul_apply]

theorem matrix_linear_prop_lem_850 (a : ℕ) (c : Fin k) (h : IsAbsMatrixLePred (F.core_arithmetic_prop_of_matrix_log_lem a c) (4 ^ (2 * F.MatrixLinearNs1918))) :
    IsAbsMatrixLePred (IsMatrixLtPred F a c) (4 ^ (2 * F.MatrixLinearNs1918)) := fun p artinGaloisDef_1574 => by
  simpa [IsMatrixLtPred] using h p.1 artinGaloisDef_1574

theorem matrix_linear_ne_zero_lem_454 : A.ConvexMeasureNs104 F.S := by
  unfold S matrixDef_52
  exact convex_measure_prop_lem_1702 fun v => matrix_linear_prop_lem_1896 fun i => (F.E.fin v).2 _

end MatrixLinearNs2776

theorem matrix_linear_prop_lem_1944 {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k) {a : ℕ} (ha : 1 ≤ a)
    (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) : IsAbsMatrixLePred (F.core_arithmetic_prop_of_matrix_log_lem a c) (4 ^ (2 * F.MatrixLinearNs1918)) := by
  intro n artinGaloisDef_1574
  have hn : (n : ℕ) / k < 2 * F.MatrixLinearNs1918 :=
    (Nat.div_lt_iff_lt_mul (by have := F.two_le; omega)).2 (lt_of_lt_of_eq n.2 (Nat.mul_comm _ _))
  have h := MatrixLinearNs2776.abs_le_lem_260 F.MatrixLinearNs1918 artinGaloisDef_1574.1 ((n : ℕ) / k) artinGaloisDef_1574.1.2 hn _ (hu (F.coreArithmeticDef_12 c n) artinGaloisDef_1574.2)
  exact h

theorem log_le_of_sum_lem : ∃ C : ℝ, ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (k : ℕ) (F : WittSubspaceNs1028 A k) (a : ℕ),
    1 ≤ a → (∀ w v, F.u a w v ≠ 0) → ∀ c : Fin k,
      d.deg F.S - ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), d.deg ((F.CombinatoricsGraphNs172 a c n).map (F.matrixDef_382 a c n) : A.M.Sub Unit) +
          ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), tor d (F.CombinatoricsGraphNs172 a c n) (F.matrixDef_382 a c n) ≤
        k * (2 * F.MatrixLinearNs1918 : ℕ) ^ 2 * Real.log 4 +
          C * (k * (2 * F.MatrixLinearNs1918) : ℕ) * Real.log (2 * (k * (2 * F.MatrixLinearNs1918) : ℕ)) := by
  obtain ⟨C0, val_fld_5594⟩ := card_le_lem_838
  refine ⟨8 + 4 * max C0 0, ?_⟩
  intro A d k F a ha hu c
  have hS := MatrixLinearNs2776.matrix_linear_ne_zero_lem_454 F
  have hSn : ∀ n : ℕ, A.ConvexMeasureNs104 (F.CombinatoricsGraphNs172 a c n) := fun n => convex_measure_eq_lem_690 hS (matrix_eq_lem_860 _ convex_measure_eq_lem_6724)
  have hper : ∀ n : Fin (k * (2 * F.MatrixLinearNs1918)), tor d (F.CombinatoricsGraphNs172 a c n) (F.matrixDef_382 a c n) =
      (d.matrixDef_868 (F.CombinatoricsGraphNs172 a c n) (MatrixLinearNs2776.IsMatrixLtPred F a c) -
          d.matrixDef_868 (F.CombinatoricsGraphNs172 a c ((n : ℕ) + 1)) (MatrixLinearNs2776.IsMatrixLtPred F a c)) +
        d.matrixDef_868 (IsMatrixLtPred10 (F.S.map (MatrixLinearNs2776.IsMatrixLtPred F a c)) n) (matrixDef_716 (κ := Unit) n) +
        (d.deg (F.CombinatoricsGraphNs172 a c ((n : ℕ) + 1)) - d.deg (F.CombinatoricsGraphNs172 a c n)) +
        d.deg ((F.CombinatoricsGraphNs172 a c n).map (F.matrixDef_382 a c n) : A.M.Sub Unit) := by
    intro n
    have hmul := d.matrix_linear_eq_of_matrix_lem_1330 (hSn n) (matrixDef_716 (κ := Unit) n) (MatrixLinearNs2776.IsMatrixLtPred F a c)
    rw [MatrixLinearNs2776.matrix_linear_prop_lem_1358, ← MatrixLinearNs2776.matrix_linear_eq_lem_11766, MatrixLinearNs2776.matrix_linear_eq_lem_5066] at hmul
    simp only [tor]
    rw [← MatrixLinearNs2776.matrix_linear_eq_lem_11766]
    linarith
  rw [Finset.sum_congr rfl fun n _ => hper n]
  simp only [Finset.sum_add_distrib]
  have e1 : ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), (d.matrixDef_868 (F.CombinatoricsGraphNs172 a c n) (MatrixLinearNs2776.IsMatrixLtPred F a c) -
      d.matrixDef_868 (F.CombinatoricsGraphNs172 a c ((n : ℕ) + 1)) (MatrixLinearNs2776.IsMatrixLtPred F a c)) =
      d.matrixDef_868 (F.CombinatoricsGraphNs172 a c 0) (MatrixLinearNs2776.IsMatrixLtPred F a c) -
        d.matrixDef_868 (F.CombinatoricsGraphNs172 a c (k * (2 * F.MatrixLinearNs1918))) (MatrixLinearNs2776.IsMatrixLtPred F a c) :=
    (Fin.sum_univ_eq_sum_range (fun m => d.matrixDef_868 (F.CombinatoricsGraphNs172 a c m) (MatrixLinearNs2776.IsMatrixLtPred F a c) -
      d.matrixDef_868 (F.CombinatoricsGraphNs172 a c (m + 1)) (MatrixLinearNs2776.IsMatrixLtPred F a c)) _).trans
      (Finset.sum_range_sub' (fun m => d.matrixDef_868 (F.CombinatoricsGraphNs172 a c m) (MatrixLinearNs2776.IsMatrixLtPred F a c)) _)
  have e2 : ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), (d.deg (F.CombinatoricsGraphNs172 a c ((n : ℕ) + 1)) - d.deg (F.CombinatoricsGraphNs172 a c n)) =
      d.deg (F.CombinatoricsGraphNs172 a c (k * (2 * F.MatrixLinearNs1918))) - d.deg (F.CombinatoricsGraphNs172 a c 0) :=
    (Fin.sum_univ_eq_sum_range (fun m => d.deg (F.CombinatoricsGraphNs172 a c (m + 1)) - d.deg (F.CombinatoricsGraphNs172 a c m)) _).trans
      (Finset.sum_range_sub (fun m => d.deg (F.CombinatoricsGraphNs172 a c m)) _)
  have matrix_linear_eq_lem_9940 : ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), d.matrixDef_868 (IsMatrixLtPred10 (F.S.map (MatrixLinearNs2776.IsMatrixLtPred F a c)) n)
      (matrixDef_716 (κ := Unit) n) = sumDef_388 d (F.S.map (MatrixLinearNs2776.IsMatrixLtPred F a c)) := rfl
  rw [e1, e2, matrix_linear_eq_lem_9940, MatrixLinearNs2776.matrix_linear_eq_lem_11464]
  have h0 : d.matrixDef_868 (F.CombinatoricsGraphNs172 a c (k * (2 * F.MatrixLinearNs1918))) (MatrixLinearNs2776.IsMatrixLtPred F a c) = 0 :=
    d.matrix_linear_eq_zero_of_matrix_lem_46 (hSn _) (MatrixLinearNs2776.matrix_linear_eq_lem_7116 F a c)
  have hlast : d.deg (F.CombinatoricsGraphNs172 a c (k * (2 * F.MatrixLinearNs1918))) ≤ 0 := d.nonpos _ (hSn _)
  have hnorm := MatrixLinearNs2776.matrix_linear_prop_lem_850 F a c (matrix_linear_prop_lem_1944 F ha hu c)
  have hV := d.matrix_linear_le_of_matrix_lem_64 hS (by positivity : (0 : ℝ) < 4 ^ (2 * F.MatrixLinearNs1918)) hnorm
  have hcard : Fintype.card (Fin (2 * F.MatrixLinearNs1918) × Fin k) + Fintype.card (Fin (k * (2 * F.MatrixLinearNs1918)) × Unit) =
      k * (2 * F.MatrixLinearNs1918) + k * (2 * F.MatrixLinearNs1918) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one]
    ring
  rw [hcard] at hV
  have hlg : ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (F.S.map (MatrixLinearNs2776.IsMatrixLtPred F a c) :
      A.M.Sub (Fin (k * (2 * F.MatrixLinearNs1918)) × Unit)) ≤ ((k * (2 * F.MatrixLinearNs1918) : ℕ) : ℝ) := by
    calc ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (F.S.map (MatrixLinearNs2776.IsMatrixLtPred F a c) : A.M.Sub (Fin (k * (2 * F.MatrixLinearNs1918)) × Unit))
        ≤ ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (⊤ : A.M.Sub (Fin (k * (2 * F.MatrixLinearNs1918)) × Unit)) :=
          ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone le_top
      _ = ((k * (2 * F.MatrixLinearNs1918) : ℕ) : ℝ) := by
          rw [ConvexMeasureNs826.card_eq_lem_38, A.mass]
          simp
  have h_log_le_hyp_508 : 0 ≤ Real.log ((4 : ℝ) ^ (2 * F.MatrixLinearNs1918)) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hV' : d.matrixDef_868 F.S (MatrixLinearNs2776.IsMatrixLtPred F a c) ≤
      k * (2 * F.MatrixLinearNs1918 : ℕ) ^ 2 * Real.log 4 + 2 * coreArithmeticDef_2634 (k * (2 * F.MatrixLinearNs1918) + k * (2 * F.MatrixLinearNs1918)) := by
    have h1 := mul_le_mul_of_nonneg_right hlg h_log_le_hyp_508
    have h2 : ((k * (2 * F.MatrixLinearNs1918) : ℕ) : ℝ) * Real.log ((4 : ℝ) ^ (2 * F.MatrixLinearNs1918)) =
        k * (2 * F.MatrixLinearNs1918 : ℕ) ^ 2 * Real.log 4 := by
      rw [Real.log_pow]
      push_cast
      ring
    linarith
  have hΦ := val_fld_5594 A d Unit (k * (2 * F.MatrixLinearNs1918)) (F.S.map (MatrixLinearNs2776.IsMatrixLtPred F a c)) (matrix_eq_lem_2464 _ hS)
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hΦ
  have hN1 : 1 ≤ k * (2 * F.MatrixLinearNs1918) :=
    Nat.mul_pos (by have := F.two_le; omega) (by have := F.prop_fld_2390; omega)
  have log_le_fld_16 : (0 : ℝ) ≤ ((k * (2 * F.MatrixLinearNs1918) : ℕ) : ℝ) := Nat.cast_nonneg _
  have polynomial_rings_eq_lem_148 := MatrixLinearNs2776.log_le_lem_898 (k * (2 * F.MatrixLinearNs1918)) hN1
  have ideal_iff_lem_88 := MatrixLinearNs2776.log_le_lem_942 (k * (2 * F.MatrixLinearNs1918)) hN1
  have h_lt_hyp_850 : (0 : ℝ) ≤ ((Nat.clog 2 (k * (2 * F.MatrixLinearNs1918)) : ℕ) : ℝ) + 1 := by positivity
  have h_step_hyp_48670 : sumDef_388 d (F.S.map (MatrixLinearNs2776.IsMatrixLtPred F a c)) ≤
      max C0 0 * ((k * (2 * F.MatrixLinearNs1918) : ℕ) : ℝ) * (4 * Real.log (2 * ((k * (2 * F.MatrixLinearNs1918) : ℕ) : ℝ))) := by
    calc sumDef_388 d (F.S.map (MatrixLinearNs2776.IsMatrixLtPred F a c))
        ≤ C0 * ((k * (2 * F.MatrixLinearNs1918) : ℕ) : ℝ) * (((Nat.clog 2 (k * (2 * F.MatrixLinearNs1918)) : ℕ) : ℝ) + 1) := hΦ
      _ ≤ max C0 0 * ((k * (2 * F.MatrixLinearNs1918) : ℕ) : ℝ) * (((Nat.clog 2 (k * (2 * F.MatrixLinearNs1918)) : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) log_le_fld_16) h_lt_hyp_850
      _ ≤ _ := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_148 (mul_nonneg (le_max_right _ _) log_le_fld_16)
  have hfin : (8 + 4 * max C0 0) * ((k * (2 * F.MatrixLinearNs1918) : ℕ) : ℝ) *
      Real.log (2 * ((k * (2 * F.MatrixLinearNs1918) : ℕ) : ℝ)) =
      2 * (4 * ((k * (2 * F.MatrixLinearNs1918) : ℕ) : ℝ) * Real.log (2 * ((k * (2 * F.MatrixLinearNs1918) : ℕ) : ℝ))) +
        max C0 0 * ((k * (2 * F.MatrixLinearNs1918) : ℕ) : ℝ) * (4 * Real.log (2 * ((k * (2 * F.MatrixLinearNs1918) : ℕ) : ℝ))) := by
    ring
  rw [hfin]
  linarith

end WittSubspaceNs1028

end ArtinDedekindLSeries.CoreArithmeticNs1810
