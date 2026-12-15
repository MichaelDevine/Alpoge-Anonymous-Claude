module
public import Proofs.SchemesCurves.AbelianHeightsMatrixExistsPred242

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Finset

private theorem matrix_eq_lem_518 {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℕ)
    (Z : Matrix ι ι ℤ) (i j : ι) : ((c : Matrix ι ι ℤ) * Z) i j = (c : ℤ) * Z i j := by
  rw [← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]

private theorem matrix_iff_lem_20 {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℕ)
    (M : Matrix ι ι ℤ) : (c : Matrix ι ι ℤ) ∣ M ↔ ∀ i j, (c : ℤ) ∣ M i j := by
  constructor
  · rintro ⟨Z, rfl⟩ i j
    exact ⟨Z i j, matrix_eq_lem_518 c Z i j⟩
  · intro h
    refine ⟨Matrix.of fun i j => M i j / c, ?_⟩
    ext i j
    rw [matrix_eq_lem_518, Matrix.of_apply, Int.mul_ediv_cancel' (h i j)]

private theorem matrix_iff_lem_166 {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (γ : Matrix ι ι ℤ) : CoreArithmeticNs3394 n γ ↔ (n : Matrix ι ι ℤ) ∣ γ - 1 := by
  rw [matrix_iff_lem_20]
  rfl

private theorem combinatorics_graph_dvd_lem_32 {R : Type} [Ring R] (c : ℕ) (x : R)
    (h : (c : R) ∣ x - 1) (m : ℕ) : (c : R) ∣ x ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : x ^ (m + 1) - 1 = (x ^ m - 1) * x + (x - 1) := by
      rw [pow_succ, sub_mul, one_mul]
      abel
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left ih x) h

private theorem sum_mem_lem_2100 {R : Type} [Ring R] (x : R) (l : ℕ)
    (h : (x + 1) ^ l = 1) : x * l = -∑ m ∈ Ico 2 (l + 1), x ^ m * (l.choose m : R) := by
  have hsum := (Commute.one_right x).add_pow l
  rw [h] at hsum
  simp only [one_pow, mul_one] at hsum
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le 2) (by omega : 2 ≤ l + 1),
    ← range_eq_Ico, sum_range_succ, sum_range_succ, sum_range_zero] at hsum
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one,
    Nat.choose_one_right] at hsum
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← add_right_inj (1 : R), add_zero, ← add_assoc]
  exact hsum.symm

private theorem combinatorics_graph_dvd_lem_34 {R : Type} [Ring R] (Z : R) (q N C m : ℕ)
    (hN : N ∣ q ^ m * C) : (N : R) ∣ ((q : R) * Z) ^ m * (C : R) := by
  obtain ⟨K, hK⟩ := hN
  refine ⟨K * Z ^ m, ?_⟩
  rw [(Nat.cast_commute q Z).mul_pow, mul_assoc, ← (Nat.cast_commute C (Z ^ m)).eq, ← mul_assoc,
    ← Nat.cast_pow, ← Nat.cast_mul, hK, Nat.cast_mul, mul_assoc]

private theorem combinatorics_graph_dvd_lem_40 {R : Type} [Ring R] (Z : R) (q l N : ℕ)
    (h : ((q : R) * Z + 1) ^ l = 1) (hN : ∀ m, 2 ≤ m → m ≤ l → N ∣ q ^ m * l.choose m) :
    (N : R) ∣ ((q * l : ℕ) : R) * Z := by
  have key := sum_mem_lem_2100 _ l h
  have e : ((q * l : ℕ) : R) * Z = (q : R) * Z * l := by
    rw [Nat.cast_mul, mul_assoc, mul_assoc, (Nat.cast_commute l Z).eq]
  rw [e, key, dvd_neg]
  refine Finset.dvd_sum fun m hm => ?_
  rw [Finset.mem_Ico] at hm
  exact combinatorics_graph_dvd_lem_34 Z q N _ m (hN m hm.1 (by omega))

private theorem combinatorics_graph_dvd_of_matrix_prime_lem {ι : Type} [Fintype ι] [DecidableEq ι]
    {δ : Matrix ι ι ℤ} {p l b : ℕ} (hp : p.Prime) (hl : l.Prime) (hδ : δ ^ l = 1) (hb : 1 ≤ b)
    (h2 : p = 2 → 2 ≤ b) (hdvd : ∀ i j, ((p ^ b : ℕ) : ℤ) ∣ (δ - 1) i j) :
    ∀ i j, ((p ^ (b + 1) : ℕ) : ℤ) ∣ (δ - 1) i j := by
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := (matrix_iff_lem_20 _ _).2 hdvd
  have prop_fld_1140 : (((p ^ b : ℕ) : Matrix ι ι ℤ) * Z + 1) ^ l = 1 := by rw [← IsConvexMeasureExistsPred82, sub_add_cancel, hδ]
  suffices h_step_hyp_16092 : ∀ i j, (p : ℤ) ∣ Z i j by
    intro i j
    rw [IsConvexMeasureExistsPred82, matrix_eq_lem_518, pow_succ, Nat.cast_mul]
    exact mul_dvd_mul_left _ (h_step_hyp_16092 i j)
  have hpb : ((p : ℤ) ^ b) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases combinatorics_graph_ne_zero_lem_98 : l = p
  · subst combinatorics_graph_ne_zero_lem_98
    have hN := combinatorics_graph_dvd_lem_40 Z (l ^ b) l (l ^ (b + 2)) prop_fld_1140 ?_
    · intro i j
      have hij := (matrix_iff_lem_20 _ _).1 hN i j
      rw [matrix_eq_lem_518] at hij
      have e1 : ((l ^ (b + 2) : ℕ) : ℤ) = (l : ℤ) ^ b * ((l : ℤ) * l) := by push_cast; ring
      have e2 : ((l ^ b * l : ℕ) : ℤ) * Z i j = (l : ℤ) ^ b * ((l : ℤ) * Z i j) := by
        push_cast; ring
      rw [e1, e2, mul_dvd_mul_iff_left hpb, mul_dvd_mul_iff_left hp0] at hij
      exact hij
    · intro m matrix_linear_eq_zero_lem_508 hml
      rw [← pow_mul]
      rcases lt_or_eq_of_le hml with hlt | rfl
      · have artin_galois_exists_lem_376 : b * 2 ≤ b * m := Nat.mul_le_mul_left b matrix_linear_eq_zero_lem_508
        refine (pow_dvd_pow l (by omega : b + 2 ≤ b * m + 1)).trans ?_
        rw [pow_succ]
        exact mul_dvd_mul_left _ (hl.dvd_choose_self (by omega) hlt)
      · rw [Nat.choose_self, mul_one]
        refine pow_dvd_pow m ?_
        by_cases hm : m = 2
        · subst hm
          have := h2 rfl
          omega
        · have prop_fld_212 : b * 3 ≤ b * m := Nat.mul_le_mul_left b (by omega)
          omega
  · have hN := combinatorics_graph_dvd_lem_40 Z (p ^ b) l (p ^ (b + 1)) prop_fld_1140 ?_
    · intro i j
      have hij := (matrix_iff_lem_20 _ _).1 hN i j
      rw [matrix_eq_lem_518] at hij
      have e1 : ((p ^ (b + 1) : ℕ) : ℤ) = (p : ℤ) ^ b * p := by push_cast; ring
      have e2 : ((p ^ b * l : ℕ) : ℤ) * Z i j = (p : ℤ) ^ b * ((l : ℤ) * Z i j) := by
        push_cast; ring
      rw [e1, e2, mul_dvd_mul_iff_left hpb] at hij
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hij with matrix_linear_eq_lem_8968 | hpz
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hl).1 (Int.natCast_dvd_natCast.1 matrix_linear_eq_lem_8968)).symm
          combinatorics_graph_ne_zero_lem_98
      · exact hpz
    · intro m matrix_linear_eq_zero_lem_508 _
      rw [← pow_mul]
      have artin_galois_exists_lem_376 : b * 2 ≤ b * m := Nat.mul_le_mul_left b matrix_linear_eq_zero_lem_508
      exact (pow_dvd_pow p (by omega : b + 1 ≤ b * m)).trans (dvd_mul_right _ _)

private theorem prime_exists_lem_18 {n : ℕ} (hn : 3 ≤ n) :
    ∃ p a, p.Prime ∧ 1 ≤ a ∧ (p = 2 → 2 ≤ a) ∧ p ^ a ∣ n := by
  by_cases hodd : ∃ p, p.Prime ∧ p ∣ n ∧ p ≠ 2
  · obtain ⟨p, hp, hpn, hp2⟩ := hodd
    exact ⟨p, 1, hp, le_rfl, fun h => absurd h hp2, by simpa using hpn⟩
  · push Not at hodd
    have h := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : n ≠ 0)
      (fun hd hdn => hodd _ hd hdn)
    set k := n.primeFactorsList.length
    refine ⟨2, 2, Nat.prime_two, by omega, fun _ => le_rfl, ?_⟩
    rw [h]
    refine pow_dvd_pow 2 ?_
    by_contra hk
    have hle : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← h] at hle
    omega

private theorem combinatorics_graph_eq_of_matrix_prime_lem {ι : Type} [Fintype ι] [DecidableEq ι]
    {δ : Matrix ι ι ℤ} {n l : ℕ} (hn : 3 ≤ n) (hl : l.Prime) (hδ : δ ^ l = 1)
    (hc : CoreArithmeticNs3394 n δ) : δ = 1 := by
  obtain ⟨p, a, hp, ha, h2, hpa⟩ := prime_exists_lem_18 hn
  have hdvd : ∀ b, a ≤ b → ∀ i j, ((p ^ b : ℕ) : ℤ) ∣ (δ - 1) i j := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => exact fun i j => (Int.natCast_dvd_natCast.2 hpa).trans (hc i j)
    | succ b hab ih =>
      exact combinatorics_graph_dvd_of_matrix_prime_lem hp hl hδ (by omega) (fun h => (h2 h).trans hab) ih
  refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
  rw [Matrix.zero_apply]
  set y := (δ - 1) i j
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hdvd (a + y.natAbs) (by omega) i j) ?_
  rw [Int.natAbs_natCast]
  exact (Nat.lt_pow_self hp.one_lt).trans_le (Nat.pow_le_pow_right hp.pos (by omega))

theorem abs_eq_lem_372 : MatrixStruct12 := by
  intro ι _ _ γ n k hn hk hγ hc
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases schemes_curves_mem_lem_272 : k = 1
    · subst schemes_curves_mem_lem_272
      simpa using hγ
    obtain ⟨l, hl, m, rfl⟩ := Nat.exists_prime_and_dvd schemes_curves_mem_lem_272
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
    have hδ : (γ ^ m) ^ l = 1 := by rw [← pow_mul, mul_comm, hγ]
    have abs_eq_lem_1044 : CoreArithmeticNs3394 n (γ ^ m) :=
      (matrix_iff_lem_166 _ _).2 (combinatorics_graph_dvd_lem_32 _ _ ((matrix_iff_lem_166 _ _).1 hc) m)
    have hlt : m < l * m := by
      have := hl.two_le
      nlinarith
    exact ih m hlt hm (combinatorics_graph_eq_of_matrix_prime_lem hn hl hδ abs_eq_lem_1044)

end Arithmetic2.AbelianHeights
