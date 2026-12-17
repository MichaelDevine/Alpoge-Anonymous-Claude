module

public import Proofs.Polynomial.PolyMatrix3
public import Proofs.Matrix.MatrixSubmoduleLog3
public import Proofs.Measure.MeasureMatrixEventuallyMem2

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

namespace AuxNs5834

namespace PolyMatrixNs36

theorem aux_le_lem_1074 (aux_sym_7579 j o : ℕ) (hj : j < 2 * aux_sym_7579) (ho : o < 2 * aux_sym_7579) (u : ℤ) (hu : u ≠ 0) :
    |(((-1 : ℚ) ^ o * (((2 * aux_sym_7579 - j + o - 1).choose o : ℕ) : ℚ) *
        (u : ℚ) ^ (-((2 * aux_sym_7579 - j + o : ℕ) : ℤ)) : ℚ) : ℝ)| ≤ 4 ^ (2 * aux_sym_7579) := by
  have hu1 : (1 : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast Int.one_le_abs hu
  have hz : |(u : ℝ)| ^ (-((2 * aux_sym_7579 - j + o : ℕ) : ℤ)) ≤ 1 := by
    rw [_root_.zpow_neg, _root_.zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
  have hc : (((2 * aux_sym_7579 - j + o - 1).choose o : ℕ) : ℝ) ≤ 4 ^ (2 * aux_sym_7579) := by
    have h : (2 * aux_sym_7579 - j + o - 1).choose o ≤ 4 ^ (2 * aux_sym_7579) :=
      calc (2 * aux_sym_7579 - j + o - 1).choose o ≤ 2 ^ (2 * aux_sym_7579 - j + o - 1) := Nat.choose_le_two_pow _ _
        _ ≤ 2 ^ (2 * (2 * aux_sym_7579)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 ^ (2 * aux_sym_7579) := by rw [pow_mul]; norm_num
    exact_mod_cast h
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Rat.cast_zpow,
    Rat.cast_intCast]
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, abs_zpow]
  calc (((2 * aux_sym_7579 - j + o - 1).choose o : ℕ) : ℝ) * |(u : ℝ)| ^ (-((2 * aux_sym_7579 - j + o : ℕ) : ℤ))
      ≤ (((2 * aux_sym_7579 - j + o - 1).choose o : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)
    _ ≤ 4 ^ (2 * aux_sym_7579) := by rw [mul_one]; exact hc

theorem log_le_lem_467 (N : ℕ) (hN : 1 ≤ N) : ((Nat.clog 2 N : ℕ) : ℝ) + 1 ≤ 4 * Real.log (2 * N) := by
  have aux_sym_7560 := Real.log_two_gt_d9
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_8977 : 0 ≤ Real.log N := Real.log_nonneg hN'
  rw [Real.log_mul (by norm_num) (by positivity)]
  rcases Nat.lt_or_ge N 2 with h | h
  · have h1 : N = 1 := by omega
    subst h1
    simp
    linarith
  · have hc := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := N) (by omega)
    rw [Nat.pred_eq_sub_one] at hc
    have aux_sym_5417 : (((Nat.clog 2 N - 1 : ℕ) : ℝ)) * Real.log 2 < Real.log N := by
      have h2 : ((2 : ℝ) ^ (Nat.clog 2 N - 1)) < N := by exact_mod_cast hc
      have h3 := Real.log_lt_log (by positivity) h2
      rwa [Real.log_pow] at h3
    have hcle : ((Nat.clog 2 N : ℕ) : ℝ) ≤ ((Nat.clog 2 N - 1 : ℕ) : ℝ) + 1 := by
      have : Nat.clog 2 N ≤ (Nat.clog 2 N - 1) + 1 := by omega
      exact_mod_cast this
    have hp : (0 : ℝ) ≤ ((Nat.clog 2 N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (le_of_lt aux_sym_7560) hp]

theorem aux_le_lem_5963 (N : ℕ) (hN : 1 ≤ N) : aux_sym_9945 (N + N) ≤ 4 * N * Real.log (2 * N) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold aux_sym_9945
  push_cast
  have h2 : Real.log (2 * ((N : ℝ) + N)) = Real.log 2 + Real.log (2 * N) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have h3 : Real.log 2 ≤ Real.log (2 * N) := Real.log_le_log (by norm_num) (by linarith)
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ N)]

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

def matrixDef_24 (a : ℕ) (c : Fin k) : Matrix (Fin (k * (2 * F.aux_sym_7579)) × Unit) (Fin (2 * F.aux_sym_7579) × Fin k) ℚ :=
  Matrix.of fun p aux_sym_10603 => F.aux_decl_172 a c p.1 aux_sym_10603

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

theorem aux_lt_lem_272 (a : ℕ) (c : Fin k) (n : ℕ) (x : Fin (2 * F.aux_sym_7579) × Fin k → W)
    (m : Fin (k * (2 * F.aux_sym_7579))) :
    aux_sym_47 W (F.matrixDef_142 a c n) x m = if (m : ℕ) < n then aux_sym_47 W (F.aux_decl_172 a c) x m else 0 := by
  rw [aux_sym_9294]
  split_ifs with h
  · rw [aux_sym_9294]; simp [matrixDef_142, h]
  · simp [matrixDef_142, h]

theorem aux_eq_lem_4020 (a : ℕ) (c : Fin k) (x : Fin (2 * F.aux_sym_7579) × Fin k → W)
    (p : Fin (k * (2 * F.aux_sym_7579)) × Unit) : aux_sym_47 W (matrixDef_24 F a c) x p = aux_sym_47 W (F.aux_decl_172 a c) x p.1 := by
  simp [aux_sym_9294, matrixDef_24]

theorem aux_eq_lem_11686 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.aux_sym_7579))) (x : Fin (2 * F.aux_sym_7579) × Fin k → W)
    (u : Unit) : aux_sym_47 W (F.matrixDef_137 a c n) x u = aux_sym_47 W (F.aux_decl_172 a c) x n := by
  simp [aux_sym_9294, matrixDef_137]

theorem matrix_lt_lem {m : ℕ} (n : ℕ) (y : Fin m × Unit → W) (p : Fin m × Unit) :
    aux_sym_47 W (Matrix.of fun p q : Fin m × Unit => if p = q ∧ (p.1 : ℕ) < n then (1 : ℚ) else 0) y p =
      if (p.1 : ℕ) < n then y p else 0 := by
  rw [aux_sym_9294]
  split_ifs with h <;> simp [h]

theorem matrix_lt_lem_7 (a : ℕ) (c : Fin k) (n : ℕ) :
    AuxStruct26.Sub.aux_sym_254 (F.matrixDef_142 a c n) (⊥ : A.M.Sub (Fin (k * (2 * F.aux_sym_7579)))) =
      AuxStruct26.Sub.aux_sym_254 (matrixDef_24 F a c) (AuxStruct26.Sub.aux_sym_254 (Matrix.of fun p q : Fin (k * (2 * F.aux_sym_7579)) × Unit =>
        if p = q ∧ (p.1 : ℕ) < n then (1 : ℚ) else 0) ⊥) := by
  ext x
  simp only [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot, funext_iff, Pi.zero_apply,
    aux_lt_lem_272, matrix_lt_lem, aux_eq_lem_4020]
  constructor
  · intro h p
    exact h p.1
  · intro h m
    exact h (m, ())

theorem aux_lem_1159 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.aux_sym_7579))) :
    AuxStruct26.Sub.aux_sym_254 (F.matrixDef_142 a c ((n : ℕ) + 1)) (⊥ : A.M.Sub (Fin (k * (2 * F.aux_sym_7579)))) =
      AuxStruct26.Sub.aux_sym_254 (F.matrixDef_142 a c n) ⊥ ⊓ AuxStruct26.Sub.aux_sym_254 (F.matrixDef_137 a c n) (⊥ : A.M.Sub Unit) := by
  ext x
  simp only [AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot,
    funext_iff, Pi.zero_apply, aux_lt_lem_272, aux_eq_lem_11686, forall_const]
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

theorem aux_eq_zero_lem_199 (a : ℕ) (c : Fin k) : F.matrixDef_142 a c 0 = 0 := by
  ext m aux_sym_10603
  simp [matrixDef_142]

theorem aux_eq_lem_13543 (a : ℕ) (c : Fin k) : F.aux_sym_1595 a c 0 = F.S := by
  simp [aux_sym_1595, aux_eq_zero_lem_199, AuxStruct26.Sub.matrix_eq_lem]

theorem aux_eq_lem_13920 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.aux_sym_7579))) :
    F.aux_sym_1595 a c ((n : ℕ) + 1) = F.aux_sym_1595 a c n ⊓ AuxStruct26.Sub.aux_sym_254 (F.matrixDef_137 a c n) (⊥ : A.M.Sub Unit) := by
  simp only [aux_sym_1595]
  rw [aux_lem_1159, inf_assoc]

theorem aux_eq_lem_6011 (a : ℕ) (c : Fin k) (n : ℕ) :
    (F.aux_sym_1595 a c n).map (matrixDef_24 F a c) = matrixDef_88 (F.S.map (matrixDef_24 F a c)) n := by
  unfold matrixDef_88
  simp only [aux_sym_1595]
  rw [matrix_lt_lem_7, AuxStruct26.Sub.eq_of_matrix_lem_378]

theorem aux_eq_lem_8283 (a : ℕ) (c : Fin k) :
    ((F.aux_sym_1595 a c (k * (2 * F.aux_sym_7579))).map (matrixDef_24 F a c) : A.M.Sub (Fin (k * (2 * F.aux_sym_7579)) × Unit)) = ⊥ := by
  rw [aux_eq_lem_6011]
  unfold matrixDef_88
  have h : AuxStruct26.Sub.aux_sym_254 (Matrix.of fun p q : Fin (k * (2 * F.aux_sym_7579)) × Unit =>
      if p = q ∧ (p.1 : ℕ) < k * (2 * F.aux_sym_7579) then (1 : ℚ) else 0)
        (⊥ : A.M.Sub (Fin (k * (2 * F.aux_sym_7579)) × Unit)) = ⊥ := by
    ext y
    simp only [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot, funext_iff, Pi.zero_apply, matrix_lt_lem]
    simp
  rw [h, inf_bot_eq]

theorem aux_eq_lem_9273 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.aux_sym_7579))) :
    matrixDef_270 (κ := Unit) n * matrixDef_24 F a c = F.matrixDef_137 a c n := by
  ext u aux_sym_10603
  simp [matrixDef_270, matrixDef_24, matrixDef_137, Matrix.mul_apply]

theorem aux_lem_11830 (a : ℕ) (c : Fin k) (h : matrixDef_16 (F.aux_decl_172 a c) (4 ^ (2 * F.aux_sym_7579))) :
    matrixDef_16 (matrixDef_24 F a c) (4 ^ (2 * F.aux_sym_7579)) := fun p aux_sym_10603 => by
  simpa [matrixDef_24] using h p.1 aux_sym_10603

theorem aux_lem_17662 : A.AuxNs457 F.S := by
  unfold S aux_sym_640
  exact aux_lem_31152 fun v => aux_lem_25029 fun i => (F.E.fin v).2 _

end PolyMatrixNs36

theorem aux_lem_25705 {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k) {a : ℕ} (ha : 1 ≤ a)
    (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) : matrixDef_16 (F.aux_decl_172 a c) (4 ^ (2 * F.aux_sym_7579)) := by
  intro n aux_sym_10603
  have hn : (n : ℕ) / k < 2 * F.aux_sym_7579 :=
    (Nat.div_lt_iff_lt_mul (by have := F.two_le; omega)).2 (lt_of_lt_of_eq n.2 (Nat.mul_comm _ _))
  have h := PolyMatrixNs36.aux_le_lem_1074 F.aux_sym_7579 aux_sym_10603.1 ((n : ℕ) / k) aux_sym_10603.1.2 hn _ (hu (F.aux_decl_47 c n) aux_sym_10603.2)
  exact h

theorem log_sum_ne_zero_lem : ∃ C : ℝ, ∀ (A : aux_sym_279) (d : AuxNs273 A) (k : ℕ) (F : AuxNs5834 A k) (a : ℕ),
    1 ≤ a → (∀ w v, F.u a w v ≠ 0) → ∀ c : Fin k,
      d.deg F.S - ∑ n : Fin (k * (2 * F.aux_sym_7579)), d.deg ((F.aux_sym_1595 a c n).map (F.matrixDef_137 a c n) : A.M.Sub Unit) +
          ∑ n : Fin (k * (2 * F.aux_sym_7579)), tor d (F.aux_sym_1595 a c n) (F.matrixDef_137 a c n) ≤
        k * (2 * F.aux_sym_7579 : ℕ) ^ 2 * Real.log 4 +
          C * (k * (2 * F.aux_sym_7579) : ℕ) * Real.log (2 * (k * (2 * F.aux_sym_7579) : ℕ)) := by
  obtain ⟨C0, aux_sym_9176⟩ := log_card_le_lem_76
  refine ⟨8 + 4 * max C0 0, ?_⟩
  intro A d k F a ha hu c
  have hS := PolyMatrixNs36.aux_lem_17662 F
  have hSn : ∀ n : ℕ, A.AuxNs457 (F.aux_sym_1595 a c n) := fun n => aux_lem_2807 hS (of_matrix_lem_107 _ aux_sym_9692)
  have hper : ∀ n : Fin (k * (2 * F.aux_sym_7579)), tor d (F.aux_sym_1595 a c n) (F.matrixDef_137 a c n) =
      (d.matrixLogDef_4 (F.aux_sym_1595 a c n) (PolyMatrixNs36.matrixDef_24 F a c) -
          d.matrixLogDef_4 (F.aux_sym_1595 a c ((n : ℕ) + 1)) (PolyMatrixNs36.matrixDef_24 F a c)) +
        d.matrixLogDef_4 (matrixDef_88 (F.S.map (PolyMatrixNs36.matrixDef_24 F a c)) n) (matrixDef_270 (κ := Unit) n) +
        (d.deg (F.aux_sym_1595 a c ((n : ℕ) + 1)) - d.deg (F.aux_sym_1595 a c n)) +
        d.deg ((F.aux_sym_1595 a c n).map (F.matrixDef_137 a c n) : A.M.Sub Unit) := by
    intro n
    have hmul := d.eq_of_matrix_lem_872 (hSn n) (matrixDef_270 (κ := Unit) n) (PolyMatrixNs36.matrixDef_24 F a c)
    rw [PolyMatrixNs36.aux_eq_lem_9273, ← PolyMatrixNs36.aux_eq_lem_13920, PolyMatrixNs36.aux_eq_lem_6011] at hmul
    simp only [tor]
    rw [← PolyMatrixNs36.aux_eq_lem_13920]
    linarith
  rw [Finset.sum_congr rfl fun n _ => hper n]
  simp only [Finset.sum_add_distrib]
  have e1 : ∑ n : Fin (k * (2 * F.aux_sym_7579)), (d.matrixLogDef_4 (F.aux_sym_1595 a c n) (PolyMatrixNs36.matrixDef_24 F a c) -
      d.matrixLogDef_4 (F.aux_sym_1595 a c ((n : ℕ) + 1)) (PolyMatrixNs36.matrixDef_24 F a c)) =
      d.matrixLogDef_4 (F.aux_sym_1595 a c 0) (PolyMatrixNs36.matrixDef_24 F a c) -
        d.matrixLogDef_4 (F.aux_sym_1595 a c (k * (2 * F.aux_sym_7579))) (PolyMatrixNs36.matrixDef_24 F a c) :=
    (Fin.sum_univ_eq_sum_range (fun m => d.matrixLogDef_4 (F.aux_sym_1595 a c m) (PolyMatrixNs36.matrixDef_24 F a c) -
      d.matrixLogDef_4 (F.aux_sym_1595 a c (m + 1)) (PolyMatrixNs36.matrixDef_24 F a c)) _).trans
      (Finset.sum_range_sub' (fun m => d.matrixLogDef_4 (F.aux_sym_1595 a c m) (PolyMatrixNs36.matrixDef_24 F a c)) _)
  have e2 : ∑ n : Fin (k * (2 * F.aux_sym_7579)), (d.deg (F.aux_sym_1595 a c ((n : ℕ) + 1)) - d.deg (F.aux_sym_1595 a c n)) =
      d.deg (F.aux_sym_1595 a c (k * (2 * F.aux_sym_7579))) - d.deg (F.aux_sym_1595 a c 0) :=
    (Fin.sum_univ_eq_sum_range (fun m => d.deg (F.aux_sym_1595 a c (m + 1)) - d.deg (F.aux_sym_1595 a c m)) _).trans
      (Finset.sum_range_sub (fun m => d.deg (F.aux_sym_1595 a c m)) _)
  have aux_sym_7858 : ∑ n : Fin (k * (2 * F.aux_sym_7579)), d.matrixLogDef_4 (matrixDef_88 (F.S.map (PolyMatrixNs36.matrixDef_24 F a c)) n)
      (matrixDef_270 (κ := Unit) n) = sumDef_147 d (F.S.map (PolyMatrixNs36.matrixDef_24 F a c)) := rfl
  rw [e1, e2, aux_sym_7858, PolyMatrixNs36.aux_eq_lem_13543]
  have h0 : d.matrixLogDef_4 (F.aux_sym_1595 a c (k * (2 * F.aux_sym_7579))) (PolyMatrixNs36.matrixDef_24 F a c) = 0 :=
    d.eq_zero_of_matrix_lem_27 (hSn _) (PolyMatrixNs36.aux_eq_lem_8283 F a c)
  have hlast : d.deg (F.aux_sym_1595 a c (k * (2 * F.aux_sym_7579))) ≤ 0 := d.nonpos _ (hSn _)
  have hnorm := PolyMatrixNs36.aux_lem_11830 F a c (aux_lem_25705 F ha hu c)
  have hV := d.log_card_le_of_matrix_lem_17 hS (by positivity : (0 : ℝ) < 4 ^ (2 * F.aux_sym_7579)) hnorm
  have hcard : Fintype.card (Fin (2 * F.aux_sym_7579) × Fin k) + Fintype.card (Fin (k * (2 * F.aux_sym_7579)) × Unit) =
      k * (2 * F.aux_sym_7579) + k * (2 * F.aux_sym_7579) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one]
    ring
  rw [hcard] at hV
  have hlg : aux_sym_3844.aux_sym_6360 (M := A.M) (F.S.map (PolyMatrixNs36.matrixDef_24 F a c) :
      A.M.Sub (Fin (k * (2 * F.aux_sym_7579)) × Unit)) ≤ ((k * (2 * F.aux_sym_7579) : ℕ) : ℝ) := by
    calc aux_sym_3844.aux_sym_6360 (M := A.M) (F.S.map (PolyMatrixNs36.matrixDef_24 F a c) : A.M.Sub (Fin (k * (2 * F.aux_sym_7579)) × Unit))
        ≤ aux_sym_3844.aux_sym_6360 (M := A.M) (⊤ : A.M.Sub (Fin (k * (2 * F.aux_sym_7579)) × Unit)) :=
          aux_sym_3844.aux_sym_4351.monotone le_top
      _ = ((k * (2 * F.aux_sym_7579) : ℕ) : ℝ) := by
          rw [aux_sym_3844.aux_eq_lem_930, A.mass]
          simp
  have h_step_25706 : 0 ≤ Real.log ((4 : ℝ) ^ (2 * F.aux_sym_7579)) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hV' : d.matrixLogDef_4 F.S (PolyMatrixNs36.matrixDef_24 F a c) ≤
      k * (2 * F.aux_sym_7579 : ℕ) ^ 2 * Real.log 4 + 2 * aux_sym_9945 (k * (2 * F.aux_sym_7579) + k * (2 * F.aux_sym_7579)) := by
    have h1 := mul_le_mul_of_nonneg_right hlg h_step_25706
    have h2 : ((k * (2 * F.aux_sym_7579) : ℕ) : ℝ) * Real.log ((4 : ℝ) ^ (2 * F.aux_sym_7579)) =
        k * (2 * F.aux_sym_7579 : ℕ) ^ 2 * Real.log 4 := by
      rw [Real.log_pow]
      push_cast
      ring
    linarith
  have hΦ := aux_sym_9176 A d Unit (k * (2 * F.aux_sym_7579)) (F.S.map (PolyMatrixNs36.matrixDef_24 F a c)) (of_matrix_lem_316 _ hS)
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hΦ
  have hN1 : 1 ≤ k * (2 * F.aux_sym_7579) :=
    Nat.mul_pos (by have := F.two_le; omega) (by have := F.fld_2981; omega)
  have aux_sym_3331 : (0 : ℝ) ≤ ((k * (2 * F.aux_sym_7579) : ℕ) : ℝ) := Nat.cast_nonneg _
  have aux_sym_446 := PolyMatrixNs36.log_le_lem_467 (k * (2 * F.aux_sym_7579)) hN1
  have aux_sym_6613 := PolyMatrixNs36.aux_le_lem_5963 (k * (2 * F.aux_sym_7579)) hN1
  have h_step_21166 : (0 : ℝ) ≤ ((Nat.clog 2 (k * (2 * F.aux_sym_7579)) : ℕ) : ℝ) + 1 := by positivity
  have h_step_43071 : sumDef_147 d (F.S.map (PolyMatrixNs36.matrixDef_24 F a c)) ≤
      max C0 0 * ((k * (2 * F.aux_sym_7579) : ℕ) : ℝ) * (4 * Real.log (2 * ((k * (2 * F.aux_sym_7579) : ℕ) : ℝ))) := by
    calc sumDef_147 d (F.S.map (PolyMatrixNs36.matrixDef_24 F a c))
        ≤ C0 * ((k * (2 * F.aux_sym_7579) : ℕ) : ℝ) * (((Nat.clog 2 (k * (2 * F.aux_sym_7579)) : ℕ) : ℝ) + 1) := hΦ
      _ ≤ max C0 0 * ((k * (2 * F.aux_sym_7579) : ℕ) : ℝ) * (((Nat.clog 2 (k * (2 * F.aux_sym_7579)) : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) aux_sym_3331) h_step_21166
      _ ≤ _ := mul_le_mul_of_nonneg_left aux_sym_446 (mul_nonneg (le_max_right _ _) aux_sym_3331)
  have hfin : (8 + 4 * max C0 0) * ((k * (2 * F.aux_sym_7579) : ℕ) : ℝ) *
      Real.log (2 * ((k * (2 * F.aux_sym_7579) : ℕ) : ℝ)) =
      2 * (4 * ((k * (2 * F.aux_sym_7579) : ℕ) : ℝ) * Real.log (2 * ((k * (2 * F.aux_sym_7579) : ℕ) : ℝ))) +
        max C0 0 * ((k * (2 * F.aux_sym_7579) : ℕ) : ℝ) * (4 * Real.log (2 * ((k * (2 * F.aux_sym_7579) : ℕ) : ℝ))) := by
    ring
  rw [hfin]
  linarith

end AuxNs5834

end aux_sym_10207.aux_sym_4778
