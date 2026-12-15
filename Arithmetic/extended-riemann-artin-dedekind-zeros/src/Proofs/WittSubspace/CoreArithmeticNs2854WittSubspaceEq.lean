module
public import Proofs.WittSubspace.CoreArithmeticNs2854WittSubspaceLe

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026

variable {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2} (b : CoreArithmeticStruct330 M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem witt_subspace_eq_lem_2132 (u : ℤ) (P N : ℕ) :
    matrixCoeffDef_14 (prodZmodDef_2 u P 1) 1 N = IsCoreArithmeticExistsPred526 ℤ (fun _ : Fin 1 => ()) * matrixDef_770 ((u, 1) : ℤ × ℤ) N := by
  ext r i
  have hb : prodZmodDef_2 u P 1 = Polynomial.X - Polynomial.C u := by
    simp [prodZmodDef_2]
  have hr : (r : ℕ) = 0 := by omega
  simp only [matrixCoeffDef_14, hb]
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hr, Polynomial.coeff_C_zero, Polynomial.eval_pow,
    Polynomial.eval_X]
  simp [Matrix.mul_apply, IsCoreArithmeticExistsPred526, matrixDef_770]

theorem matrix_eq_lem_934 (n : T.Sub Unit) : n.pow (Fin 1) = n.map (IsCoreArithmeticExistsPred526 ℤ (fun _ : Fin 1 => ())) := by
  have hEF : IsCoreArithmeticExistsPred526 ℤ (fun _ : Fin 1 => ()) * IsCoreArithmeticExistsPred526 ℤ (fun _ : Unit => (0 : Fin 1)) = (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, IsCoreArithmeticExistsPred526]
  have hFE : IsCoreArithmeticExistsPred526 ℤ (fun _ : Unit => (0 : Fin 1)) * IsCoreArithmeticExistsPred526 ℤ (fun _ : Fin 1 => ()) = (1 : Matrix Unit Unit ℤ) := by
    ext i j
    simp [Matrix.mul_apply, IsCoreArithmeticExistsPred526]
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 hEF hFE, CoreArithmeticNs170.Sub.submodule_le_lem_2]
  simp

theorem witt_subspace_le_lem_1134 {P : ℕ} (hP : 0 < P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o) (G : MatrixLinearNs130 M) {N : ℕ} (hN : 1 ≤ N) (u : ℤ) :
    tau_2 b n E G N u 2 ≤ 2 * G.dg := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have h_eq_hyp_310 := core_arithmetic_le_lem_4878 b hE hn hon h_le_hyp_6690 G u hP 1 k (s := 2) (by norm_num)
  have hC : n ∈ T.C Unit := T.prop_fld_1106 Unit hn
  have hFE : IsCoreArithmeticExistsPred526 ℤ (fun _ : Unit => (0 : Fin 1)) * IsCoreArithmeticExistsPred526 ℤ (fun _ : Fin 1 => ()) = (1 : Matrix Unit Unit ℤ) := by
    ext i j
    simp [Matrix.mul_apply, IsCoreArithmeticExistsPred526]
  have val_fld_4140 : lam b n E G (k + 1) u 2 =
      (T.rel ((core_arithmetic_prop_lem_2 b n E (G.S (k + 1))).map (matrixCoeffDef_14 (prodZmodDef_2 u P 1) 1 (k + 1)))
        (T.tensorPower 2 (n.pow (Fin 1)))).toReal := by
    rw [witt_subspace_eq_lem_2132, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, matrix_eq_lem_934, Closed2.convex_measure_eq_of_matrix_lem_154 2 _ hC,
      core_arithmetic_eq_of_matrix_lem_112 _ _ hFE]
    rfl
  unfold tau_2
  rw [val_fld_4140]
  push_cast at h_eq_hyp_310
  linarith

theorem witt_subspace_prop_of_sum_lem_26 (f : ℕ → ℝ) (a J : ℕ) :
    ∑ j ∈ Finset.range (a * J), f j = ∑ m ∈ Finset.range a, ∑ r : Fin J, f (m * J + r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ,
      Fin.sum_univ_eq_sum_range (fun r => f (a * J + r)) J]

theorem sum_le_of_prime_lem_40 {P : ℕ} (hP : P.Prime) (h_le_hyp_8720 : T.MatrixLinearNs P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o) (G : MatrixLinearNs130 M) (v : ℤ) {K N i : ℕ}
    (hi : 1 ≤ i) (h_step_hyp_53404 : i ≤ K) (hN : 2 ^ (K - 1) ≤ N) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)),
      (tau_2 b n E G N (v + P * j) (2 ^ (i + 1)) - tau_2 b n E G N (v + P * j) (2 ^ i)) ≤ 2 ^ K * G.dg := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J, J = 2 ^ (i - 1) := ⟨_, rfl⟩
  have hsplit : 2 ^ (K - 1) = 2 ^ (K - i) * J := by
    rw [matrix_eq_zero_lem_168, ← pow_add]; congr 1; omega
  have h_le_hyp_5780 : J ≤ N := matrix_eq_zero_lem_168 ▸ le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hN
  have h_le_hyp_10318 : 2 * J = 2 ^ i := by
    rw [matrix_eq_zero_lem_168, ← pow_succ']; congr 1; omega
  have hw : (padicValNat P (coreArithmeticDef_422 P J) : ℝ) ≤ (2 : ℝ) ^ i := by
    have h1 := (padic_val_eq_zero_of_prime_lem hP J).1
    have h2 : padicValNat P (coreArithmeticDef_422 P J) ≤ 2 ^ i := h_le_hyp_10318 ▸ h1
    exact_mod_cast h2
  rw [hsplit, witt_subspace_prop_of_sum_lem_26]
  have h_step_hyp_9594 : ∀ m : ℕ, ∑ r : Fin J,
      (tau_2 b n E G N (v + P * ((m * J + (r : ℕ) : ℕ) : ℤ)) (2 ^ (i + 1)) -
        tau_2 b n E G N (v + P * ((m * J + (r : ℕ) : ℕ) : ℤ)) (2 ^ i)) ≤ 2 ^ i * G.dg := by
    intro m
    have h := witt_subspace_le_of_padic_val_prime_lem_2 b hP h_le_hyp_8720 hE hn hon h_le_hyp_6690 G (v + P * ((m * J : ℕ) : ℤ)) J (N - J) hw
    rw [Nat.sub_add_cancel h_le_hyp_5780] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun r _ => ?_) h
    have matrix_linear_exists_lem_288 : v + (P : ℤ) * ((m * J + (r : ℕ) : ℕ) : ℤ) = v + P * ((m * J : ℕ) : ℤ) + P * ((r : ℕ) : ℤ) := by
      push_cast; ring
    rw [matrix_linear_exists_lem_288, pow_succ']
  calc _ ≤ ∑ m ∈ Finset.range (2 ^ (K - i)), (2 : ℝ) ^ i * G.dg := Finset.sum_le_sum fun m _ => h_step_hyp_9594 m
    _ = 2 ^ K * G.dg := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h_step_hyp_53404]

theorem sum_le_of_prime_lem_8 {P : ℕ} (hP : P.Prime) (h_le_hyp_8720 : T.MatrixLinearNs P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o) (G : MatrixLinearNs130 M) (v : ℤ) {K N : ℕ}
    (hK : 1 ≤ K) (hN : 2 ^ (K - 1) ≤ N) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), tau_2 b n E G N (v + P * j) (2 ^ (K + 1)) ≤
      2 ^ (K - 1) * (2 * (K + 1) * G.dg) := by
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have key : ∀ m, m ≤ K → ∑ j ∈ Finset.range (2 ^ (K - 1)), tau_2 b n E G N (v + P * j) (2 ^ (m + 1)) ≤
      2 ^ (K - 1) * (2 * G.dg) + m * (2 ^ K * G.dg) := by
    intro m
    induction m with
    | zero =>
      intro _
      calc _ ≤ ∑ j ∈ Finset.range (2 ^ (K - 1)), 2 * G.dg :=
            Finset.sum_le_sum fun j _ => by
              simpa using witt_subspace_le_lem_1134 b hP.pos hE hn hon h_le_hyp_6690 G hN1 (v + P * j)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
    | succ m ih =>
      intro hm
      have hs := sum_le_of_prime_lem_40 b hP h_le_hyp_8720 hE hn hon h_le_hyp_6690 G v (i := m + 1) (by omega) hm hN
      have hsum : ∑ j ∈ Finset.range (2 ^ (K - 1)), tau_2 b n E G N (v + P * j) (2 ^ (m + 1 + 1)) =
          ∑ j ∈ Finset.range (2 ^ (K - 1)), tau_2 b n E G N (v + P * j) (2 ^ (m + 1)) +
          ∑ j ∈ Finset.range (2 ^ (K - 1)),
            (tau_2 b n E G N (v + P * j) (2 ^ (m + 1 + 1)) - tau_2 b n E G N (v + P * j) (2 ^ (m + 1))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      have := ih (by omega)
      push_cast
      linarith
  have hK2 : (2 : ℝ) ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  have := key K le_rfl
  rw [hK2] at this
  linarith

end AnalyticZeroFree.Field.CoreArithmeticNs2854
