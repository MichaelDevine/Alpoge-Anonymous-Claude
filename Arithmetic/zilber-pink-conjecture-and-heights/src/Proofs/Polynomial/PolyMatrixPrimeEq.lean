module
public import Proofs.Matrix.MatrixPrimeEnnrealLe

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field.AuxNs4887
open aux_sym_4249 aux_sym_4249.aux_sym_10033

variable {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223} (b : MatrixComapStruct M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_eq_lem_9964 (u : ℤ) (P N : ℕ) :
    polyMatrixCoeffDef_8 (polyProdDef_10 u P 1) 1 N = aux_sym_10991 ℤ (fun _ : Fin 1 => ()) * aux_sym_8762 ((u, 1) : ℤ × ℤ) N := by
  ext r i
  have hb : polyProdDef_10 u P 1 = Polynomial.X - Polynomial.C u := by
    simp [polyProdDef_10]
  have hr : (r : ℕ) = 0 := by omega
  simp only [polyMatrixCoeffDef_8, hb]
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hr, Polynomial.coeff_C_zero, Polynomial.eval_pow,
    Polynomial.eval_X]
  simp [Matrix.mul_apply, aux_sym_10991, aux_sym_8762]

theorem aux_eq_lem_4968 (n : T.Sub Unit) : n.pow (Fin 1) = n.map (aux_sym_10991 ℤ (fun _ : Fin 1 => ())) := by
  have hEF : aux_sym_10991 ℤ (fun _ : Fin 1 => ()) * aux_sym_10991 ℤ (fun _ : Unit => (0 : Fin 1)) = (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, aux_sym_10991]
  have hFE : aux_sym_10991 ℤ (fun _ : Unit => (0 : Fin 1)) * aux_sym_10991 ℤ (fun _ : Fin 1 => ()) = (1 : Matrix Unit Unit ℤ) := by
    ext i j
    simp [Matrix.mul_apply, aux_sym_10991]
  rw [AuxStruct26.Sub.eq_of_matrix_lem_882 hEF hFE, AuxStruct26.Sub.aux_lem_486]
  simp

theorem aux_le_lem_9035 {P : ℕ} (hP : 0 < P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o) (G : AuxNs427 M) {N : ℕ} (hN : 1 ≤ N) (u : ℤ) :
    aux_sym_358 b n E G N u 2 ≤ 2 * G.dg := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have h_step_1963 := aux_le_lem_7555 b hE hn hon h_step_23960 G u hP 1 k (s := 2) (by norm_num)
  have hC : n ∈ T.C Unit := T.fld_1412 Unit hn
  have hFE : aux_sym_10991 ℤ (fun _ : Unit => (0 : Fin 1)) * aux_sym_10991 ℤ (fun _ : Fin 1 => ()) = (1 : Matrix Unit Unit ℤ) := by
    ext i j
    simp [Matrix.mul_apply, aux_sym_10991]
  have aux_sym_6910 : lam b n E G (k + 1) u 2 =
      (T.rel ((aux_sym_23 b n E (G.S (k + 1))).map (polyMatrixCoeffDef_8 (polyProdDef_10 u P 1) 1 (k + 1)))
        (T.aux_sym_9569 2 (n.pow (Fin 1)))).toReal := by
    rw [aux_eq_lem_9964, ← AuxStruct26.Sub.aux_eq_lem_195, aux_eq_lem_4968, aux_sym_223.aux_sym_10593 2 _ hC,
      of_matrix_lem_44 _ _ hFE]
    rfl
  unfold aux_sym_358
  rw [aux_sym_6910]
  push_cast at h_step_1963
  linarith

theorem finset_sum_eq_lem_141 (f : ℕ → ℝ) (a J : ℕ) :
    ∑ j ∈ Finset.range (a * J), f j = ∑ m ∈ Finset.range a, ∑ r : Fin J, f (m * J + r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ,
      Fin.sum_univ_eq_sum_range (fun r => f (a * J + r)) J]

theorem finset_sum_le_of_prime_lem_5 {P : ℕ} (hP : P.Prime) (h_step_31185 : T.AuxNs4 P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o) (G : AuxNs427 M) (v : ℤ) {K N i : ℕ}
    (hi : 1 ≤ i) (h_step_47289 : i ≤ K) (hN : 2 ^ (K - 1) ≤ N) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)),
      (aux_sym_358 b n E G N (v + P * j) (2 ^ (i + 1)) - aux_sym_358 b n E G N (v + P * j) (2 ^ i)) ≤ 2 ^ K * G.dg := by
  obtain ⟨J, aux_sym_5952⟩ : ∃ J, J = 2 ^ (i - 1) := ⟨_, rfl⟩
  have hsplit : 2 ^ (K - 1) = 2 ^ (K - i) * J := by
    rw [aux_sym_5952, ← pow_add]; congr 1; omega
  have h_step_20789 : J ≤ N := aux_sym_5952 ▸ le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hN
  have h_step_36780 : 2 * J = 2 ^ i := by
    rw [aux_sym_5952, ← pow_succ']; congr 1; omega
  have hw : (padicValNat P (auxDef_2006 P J) : ℝ) ≤ (2 : ℝ) ^ i := by
    have h1 := (eq_zero_of_prime_lem_3 hP J).1
    have h2 : padicValNat P (auxDef_2006 P J) ≤ 2 ^ i := h_step_36780 ▸ h1
    exact_mod_cast h2
  rw [hsplit, finset_sum_eq_lem_141]
  have h_step_8435 : ∀ m : ℕ, ∑ r : Fin J,
      (aux_sym_358 b n E G N (v + P * ((m * J + (r : ℕ) : ℕ) : ℤ)) (2 ^ (i + 1)) -
        aux_sym_358 b n E G N (v + P * ((m * J + (r : ℕ) : ℕ) : ℤ)) (2 ^ i)) ≤ 2 ^ i * G.dg := by
    intro m
    have h := sum_le_of_prime_lem_2 b hP h_step_31185 hE hn hon h_step_23960 G (v + P * ((m * J : ℕ) : ℤ)) J (N - J) hw
    rw [Nat.sub_add_cancel h_step_20789] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun r _ => ?_) h
    have aux_sym_2202 : v + (P : ℤ) * ((m * J + (r : ℕ) : ℕ) : ℤ) = v + P * ((m * J : ℕ) : ℤ) + P * ((r : ℕ) : ℤ) := by
      push_cast; ring
    rw [aux_sym_2202, pow_succ']
  calc _ ≤ ∑ m ∈ Finset.range (2 ^ (K - i)), (2 : ℝ) ^ i * G.dg := Finset.sum_le_sum fun m _ => h_step_8435 m
    _ = 2 ^ K * G.dg := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h_step_47289]

theorem finset_sum_le_of_prime_lem_2 {P : ℕ} (hP : P.Prime) (h_step_31185 : T.AuxNs4 P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o) (G : AuxNs427 M) (v : ℤ) {K N : ℕ}
    (hK : 1 ≤ K) (hN : 2 ^ (K - 1) ≤ N) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), aux_sym_358 b n E G N (v + P * j) (2 ^ (K + 1)) ≤
      2 ^ (K - 1) * (2 * (K + 1) * G.dg) := by
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have key : ∀ m, m ≤ K → ∑ j ∈ Finset.range (2 ^ (K - 1)), aux_sym_358 b n E G N (v + P * j) (2 ^ (m + 1)) ≤
      2 ^ (K - 1) * (2 * G.dg) + m * (2 ^ K * G.dg) := by
    intro m
    induction m with
    | zero =>
      intro _
      calc _ ≤ ∑ j ∈ Finset.range (2 ^ (K - 1)), 2 * G.dg :=
            Finset.sum_le_sum fun j _ => by
              simpa using aux_le_lem_9035 b hP.pos hE hn hon h_step_23960 G hN1 (v + P * j)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
    | succ m ih =>
      intro hm
      have hs := finset_sum_le_of_prime_lem_5 b hP h_step_31185 hE hn hon h_step_23960 G v (i := m + 1) (by omega) hm hN
      have hsum : ∑ j ∈ Finset.range (2 ^ (K - 1)), aux_sym_358 b n E G N (v + P * j) (2 ^ (m + 1 + 1)) =
          ∑ j ∈ Finset.range (2 ^ (K - 1)), aux_sym_358 b n E G N (v + P * j) (2 ^ (m + 1)) +
          ∑ j ∈ Finset.range (2 ^ (K - 1)),
            (aux_sym_358 b n E G N (v + P * j) (2 ^ (m + 1 + 1)) - aux_sym_358 b n E G N (v + P * j) (2 ^ (m + 1))) := by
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

end aux_sym_9833.Field.AuxNs4887
