module
public import Proofs.ArtinGalois.CurvesAlgebraMatrix802
public import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

section IsMatrixLinearLePred134
variable {F : Type} [Field F] [NumberField F]

private theorem log_le_lem_1542 : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9
  norm_num at this
  linarith

private theorem log_sum_le_lem_100 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [log_le_lem_156 (f a) (∑ i ∈ s, f i)]

private theorem log_height_log_abs_le_lem_2 (n : ℕ) : ht (n : F) ≤ n := by
  have h := log_abs_le_lem_132 (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((n : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg n)]
  rcases le_total (n : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

private def CoreArithmeticNs3446 (H : ℝ) (p : F[X]) (s : ℕ) : Prop :=
  p.natDegree ≤ s ∧ ∀ j, ht (p.coeff j) ≤ s * (1 + H)

private theorem CoreArithmeticNs3446.mono {H : ℝ} (hH : 0 ≤ H) {p : F[X]} {s s' : ℕ} (h : CoreArithmeticNs3446 H p s)
    (hs : s ≤ s') : CoreArithmeticNs3446 H p s' :=
  ⟨h.1.trans hs, fun j => (h.2 j).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by linarith))⟩

private theorem CoreArithmeticNs3446.C {H : ℝ} {x : F} {s : ℕ} (hx : ht x ≤ s * (1 + H)) :
    CoreArithmeticNs3446 H (Polynomial.C x) s := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact hx
  · rw [mvpoly_poly_sum_ne_zero_lem_2]; exact (log_height_le_lem_88 x).trans hx

private theorem CoreArithmeticNs3446.mvpoly_poly_eq_lem_14 {H : ℝ} {p : F[X]} {s : ℕ} (h : CoreArithmeticNs3446 H p s) : CoreArithmeticNs3446 H (-p) s :=
  ⟨by rw [natDegree_neg]; exact h.1, fun j => by rw [coeff_neg, log_height_le_lem_20]; exact h.2 j⟩

private theorem CoreArithmeticNs3446.add {H : ℝ} (hH : 0 ≤ H) {p q : F[X]} {a b : ℕ} (hp : CoreArithmeticNs3446 H p a)
    (hq : CoreArithmeticNs3446 H q b) : CoreArithmeticNs3446 H (p + q) (a + b + 1) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le (by have := hp.1; omega) (by have := hq.1; omega)),
    fun j => ?_⟩
  rw [coeff_add]
  have h1 := log_le_lem_156 (p.coeff j) (q.coeff j)
  have h2 := log_le_lem_1542
  have h3 := hp.2 j
  have h4 := hq.2 j
  push_cast
  nlinarith

private theorem CoreArithmeticNs3446.core_arithmetic_prop_lem_12 {H : ℝ} (hH : 0 ≤ H) {p q : F[X]} {a b : ℕ} (hp : CoreArithmeticNs3446 H p a)
    (hq : CoreArithmeticNs3446 H q b) : CoreArithmeticNs3446 H (p - q) (a + b + 1) := by
  rw [sub_eq_add_neg]
  exact hp.add hH hq.mvpoly_poly_eq_lem_14

private theorem CoreArithmeticNs3446.mul {H : ℝ} (hH : 0 ≤ H) {p q : F[X]} {a b : ℕ} (hp : CoreArithmeticNs3446 H p a)
    (hq : CoreArithmeticNs3446 H q b) : CoreArithmeticNs3446 H (p * q) ((a + b + 1) ^ 2) := by
  have hpd := hp.1
  have h_step_hyp_9328 := hq.1
  refine ⟨?_, fun j => ?_⟩
  · calc (p * q).natDegree ≤ p.natDegree + q.natDegree := natDegree_mul_le
      _ ≤ a + b := by omega
      _ ≤ (a + b + 1) ^ 2 := by nlinarith
  · rcases le_or_gt j (a + b) with hj | hj
    · rw [coeff_mul]
      refine (log_sum_le_lem_100 _ _).trans ?_
      have hcard : ((Finset.HasAntidiagonal.antidiagonal j).card : ℝ) ≤ a + b + 1 := by
        rw [Finset.Nat.card_antidiagonal]
        exact_mod_cast (by omega : j + 1 ≤ a + b + 1)
      have h_abs_hyp_36 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal j,
          ht (p.coeff x.1 * q.coeff x.2) + Real.log 2 ≤ (a + b + 1 : ℝ) * (1 + H) := by
        intro x _
        have h1 := log_height_le_lem_132 (p.coeff x.1) (q.coeff x.2)
        have h2 := hp.2 x.1
        have h3 := hq.2 x.2
        have h4 := log_le_lem_1542
        nlinarith
      have hpos : (0 : ℝ) ≤ (a + b + 1 : ℝ) * (1 + H) := by positivity
      calc _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, ((a + b + 1 : ℝ) * (1 + H)) :=
            Finset.sum_le_sum h_abs_hyp_36
        _ = (Finset.HasAntidiagonal.antidiagonal j).card * ((a + b + 1 : ℝ) * (1 + H)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (a + b + 1 : ℝ) * ((a + b + 1 : ℝ) * (1 + H)) :=
          mul_le_mul_of_nonneg_right hcard hpos
        _ = (((a + b + 1) ^ 2 : ℕ) : ℝ) * (1 + H) := by push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (by
        calc (p * q).natDegree ≤ p.natDegree + q.natDegree := natDegree_mul_le
          _ < j := by omega), mvpoly_poly_sum_ne_zero_lem_2]
      positivity

private theorem CoreArithmeticNs3446.mvpoly_poly_deriv_mem_lem {H : ℝ} (hH : 0 ≤ H) {p : F[X]} {a : ℕ} (hp : CoreArithmeticNs3446 H p a) :
    CoreArithmeticNs3446 H (Polynomial.derivative p) (2 * a) := by
  have hpd := hp.1
  refine ⟨(natDegree_derivative_le p).trans (by omega), fun j => ?_⟩
  rw [coeff_derivative]
  rcases le_or_gt (j + 1) a with hj | hj
  · have h1 := log_height_le_lem_132 (p.coeff (j + 1)) ((j : F) + 1)
    have h2 : ht ((j : F) + 1) ≤ a := by
      have := log_height_log_abs_le_lem_2 (F := F) (j + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hj)
    have h3 := hp.2 (j + 1)
    have h4 : (a : ℝ) ≤ a * (1 + H) := by nlinarith
    push_cast
    linarith
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, mvpoly_poly_sum_ne_zero_lem_2]
    positivity

private theorem CoreArithmeticNs3446.core_arithmetic_prop_lem_8 {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X]) {a : ℕ}
    (hf : ∀ i ∈ s, CoreArithmeticNs3446 H (f i) a) : CoreArithmeticNs3446 H (∑ i ∈ s, f i) (s.card * (a + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun j => by simp⟩
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    have h1 := hf x (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add hH h2).mono hH (by nlinarith)

private theorem CoreArithmeticNs3446.sum_prod_mem_of_mvpoly_poly_lem {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X]) {a : ℕ}
    (hf : ∀ i ∈ s, CoreArithmeticNs3446 H (f i) a) : CoreArithmeticNs3446 H (∏ i ∈ s, f i) ((a + 4) ^ (3 ^ s.card)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, pow_one]
    rw [← Polynomial.C_1]
    exact CoreArithmeticNs3446.C (by rw [log_height_log_eq_zero_lem_2]; positivity)
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have h1 := hf x (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine (h1.mul hH h2).mono hH ?_
    set X := (a + 4) ^ (3 ^ s.card) with h_step_hyp_53260
    have hX : a + 4 ≤ X := Nat.le_self_pow (by positivity) _
    have h_le_hyp_8760 : (a + 4) ^ (3 ^ (s.card + 1)) = X ^ 3 := by
      rw [h_step_hyp_53260, ← pow_mul, pow_succ]
    rw [h_le_hyp_8760]
    have h5 : a + X + 1 ≤ 2 * X := by omega
    calc (a + X + 1) ^ 2 ≤ (2 * X) ^ 2 := Nat.pow_le_pow_left h5 2
      _ = 4 * X ^ 2 := by ring
      _ ≤ X * X ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = X ^ 3 := by ring

private theorem CoreArithmeticNs3446.det {H : ℝ} (hH : 0 ≤ H) {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X]) {a : ℕ}
    (hM : ∀ i j, CoreArithmeticNs3446 H (M i j) a) :
    CoreArithmeticNs3446 H M.det (n.factorial * ((a + 4) ^ (3 ^ n) + 1)) := by
  rw [Matrix.det_apply]
  have h := CoreArithmeticNs3446.core_arithmetic_prop_lem_8 hH Finset.univ
    (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ • ∏ i, M (σ i) i) (a := (a + 4) ^ (3 ^ n))
    (fun σ _ => by
      have hp := CoreArithmeticNs3446.sum_prod_mem_of_mvpoly_poly_lem hH Finset.univ (fun i => M (σ i) i) (fun i _ => hM _ _)
      rw [Finset.card_univ, Fintype.card_fin] at hp
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h, one_smul]; exact hp
      · rw [h, Units.neg_smul, one_smul]; exact hp.mvpoly_poly_eq_lem_14)
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h

private theorem CoreArithmeticNs3446.matrix_linear_eq_of_matrix_lem_2 {H : ℝ} (hH : 0 ≤ H) {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X])
    {a : ℕ} (hM : ∀ i j, CoreArithmeticNs3446 H (M i j) a) (i j : Fin n) :
    CoreArithmeticNs3446 H (M.adjugate i j) (n.factorial * ((a + 4) ^ (3 ^ n) + 1)) := by
  classical
  rw [Matrix.adjugate_apply]
  refine CoreArithmeticNs3446.det hH _ (fun i' j' => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · rw [← Polynomial.C_1]; exact CoreArithmeticNs3446.C (by rw [log_height_log_eq_zero_lem_2]; positivity)
    · rw [← Polynomial.C_0]; exact CoreArithmeticNs3446.C (by rw [mvpoly_poly_sum_ne_zero_lem_2]; positivity)
  · exact hM i' j'

private theorem CoreArithmeticNs3446.combinatorics_graph_le_lem_2410 {H : ℝ} (hH : 0 ≤ H) {p : F[X]} {s : ℕ} (hp : CoreArithmeticNs3446 H p s) {c : F}
    (hc : ht c ≤ H) : ht (p.eval c) ≤ (((s + 1) * (2 * s + 1) : ℕ) : ℝ) * (1 + H) := by
  rw [eval_eq_sum_range' (n := s + 1) (by have := hp.1; omega)]
  refine (log_sum_le_lem_100 _ _).trans ?_
  have h_abs_hyp_36 : ∀ i ∈ Finset.range (s + 1),
      ht (p.coeff i * c ^ i) + Real.log 2 ≤ (2 * s + 1 : ℝ) * (1 + H) := by
    intro i hi
    have hi' : (i : ℝ) ≤ s := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := log_height_le_lem_132 (p.coeff i) (c ^ i)
    rw [finrank_ne_zero_lem_20] at h1
    have h2 := hp.2 i
    have h0 := log_height_le_lem_88 c
    have h3 : (i : ℝ) * ht c ≤ s * (1 + H) := by nlinarith
    have := log_le_lem_1542
    nlinarith
  calc _ ≤ ∑ i ∈ Finset.range (s + 1), ((2 * s + 1 : ℝ) * (1 + H)) := Finset.sum_le_sum h_abs_hyp_36
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end IsMatrixLinearLePred134

section h_step_hyp_54892
variable {F : Type} [Field F] [NumberField F]

private def IsAbsLePred168 (A n s₀ : ℕ) : ℕ → ℕ
  | 0 => s₀
  | k + 1 => ((2 * IsAbsLePred168 A n s₀ k + A + 1) ^ 2 +
      ((k + 1 + IsAbsLePred168 A n s₀ k + 1) ^ 2 + 2 * A + 1) ^ 2 + 1) +
      n * ((IsAbsLePred168 A n s₀ k + A + 1) ^ 2 + 1) + 1

private theorem combinatorics_graph_prop_lem_646 {H : ℝ} (hH : 0 ≤ H) (m : ℕ)
    (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X]) (A s₀ : ℕ) (l : Fin (m + 1))
    (hΔ : CoreArithmeticNs3446 H (matrixDetDef_80 m T) A) (hQ : ∀ b a, CoreArithmeticNs3446 H (matrixDerivAbsDef m T b a) A)
    (h0 : ∀ a, CoreArithmeticNs3446 H (matrixDef_246 m T l a) s₀) (k : ℕ) :
    ∀ a, CoreArithmeticNs3446 H (derivAbsSumDef m T l k a) (IsAbsLePred168 A (m + 1) s₀ k) := by
  induction k with
  | zero => intro a; simpa [derivAbsSumDef, IsAbsLePred168] using h0 a
  | succ k ih =>
    intro a
    simp only [derivAbsSumDef, IsAbsLePred168]
    have hcast : ((k + 1 : ℕ) : F[X]) = Polynomial.C ((k + 1 : ℕ) : F) :=
      (map_natCast Polynomial.C (k + 1)).symm
    have hk : CoreArithmeticNs3446 H (((k + 1 : ℕ) : F[X])) (k + 1) := by
      rw [hcast]
      refine CoreArithmeticNs3446.C ((log_height_log_abs_le_lem_2 _).trans ?_)
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    have t1 := ((ih a).mvpoly_poly_deriv_mem_lem hH).mul hH hΔ
    have t2 := (hk.mul hH (ih a)).mul hH (hΔ.mvpoly_poly_deriv_mem_lem hH)
    have matrix_linear_le_lem_2088 := CoreArithmeticNs3446.core_arithmetic_prop_lem_8 hH Finset.univ
      (fun b => derivAbsSumDef m T l k b * matrixDerivAbsDef m T b a)
      (fun b _ => (ih b).mul hH (hQ b a))
    rw [Finset.card_univ, Fintype.card_fin] at matrix_linear_le_lem_2088
    exact (t1.core_arithmetic_prop_lem_12 hH t2).add hH matrix_linear_le_lem_2088

private theorem combinatorics_graph_le_lem_1766 (A n s₀ K W : ℕ) (hn : n ≤ A) (hA : A + K + 2 ≤ W) (hs : s₀ ≤ W)
    (hW : 32768 ≤ W) : ∀ k ≤ K, IsAbsLePred168 A n s₀ k ≤ W ^ (6 ^ k) := by
  intro k
  induction k with
  | zero => intro _; simpa [IsAbsLePred168] using hs
  | succ k ih =>
    intro hk
    have hs' := ih (by omega)
    have hX : W ≤ W ^ (6 ^ k) := Nat.le_self_pow (by positivity) _
    have h_step_hyp_45552 : W ^ (6 ^ (k + 1)) = (W ^ (6 ^ k)) ^ 6 := by rw [← pow_mul, pow_succ]
    rw [IsAbsLePred168, h_step_hyp_45552]
    generalize W ^ (6 ^ k) = X at hs' hX
    generalize IsAbsLePred168 A n s₀ k = s at hs'
    have e1 : 2 * s + A + 1 ≤ 8 * X := by omega
    have e2 : k + 1 + s + 1 ≤ 8 * X := by omega
    have matrix_linear_eq_lem_9940 : 2 * A ≤ 8 * X := by omega
    have matrix_linear_eq_lem_662 : n ≤ 8 * X := by omega
    have matrix_linear_eq_lem_8308 : s + A + 1 ≤ 8 * X := by omega
    have core_arithmetic_eq_lem_18972 : 1 ≤ 8 * X := by omega
    have hU : 32768 ≤ 8 * X := by omega
    generalize prop_fld_1338 : 8 * X = U at e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972 hU
    have step : ((2 * s + A + 1) ^ 2 + ((k + 1 + s + 1) ^ 2 + 2 * A + 1) ^ 2 + 1) +
        n * ((s + A + 1) ^ 2 + 1) + 1 ≤
          (U ^ 2 + (U ^ 2 + U + U) ^ 2 + 1) + U * (U ^ 2 + 1) + 1 := by
      gcongr
    have a1 : U ≤ U ^ 2 := Nat.le_self_pow (by norm_num) U
    have a2 : U ^ 2 ≤ U ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a3 : U ^ 3 ≤ U ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have polynomial_rings_le_lem_1128 : 32 * U ^ 4 ≤ U ^ 5 := by
      calc 32 * U ^ 4 ≤ U * U ^ 4 := Nat.mul_le_mul_right _ (by omega)
        _ = U ^ 5 := by ring
    have p1 : (U ^ 2 + U + U) ^ 2 ≤ 4 * U ^ 4 := by
      have h : U ^ 2 + U + U ≤ 2 * U ^ 2 := by
        have : 2 * U ≤ U ^ 2 := by
          calc 2 * U ≤ U * U := Nat.mul_le_mul_right _ (by omega)
            _ = U ^ 2 := by ring
        omega
      calc (U ^ 2 + U + U) ^ 2 ≤ (2 * U ^ 2) ^ 2 := Nat.pow_le_pow_left h 2
        _ = 4 * U ^ 4 := by ring
    have p2 : U * (U ^ 2 + 1) = U ^ 3 + U := by ring
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : (U ^ 2 + (U ^ 2 + U + U) ^ 2 + 1) + U * (U ^ 2 + 1) + 1 ≤ U ^ 5 := by
      rw [p2]
      have : 1 ≤ U ^ 4 := le_trans (by omega) (a1.trans (a2.trans a3))
      linarith
    have hfin : U ^ 5 ≤ X ^ 6 := by
      rw [← prop_fld_1338]
      have : 8 ^ 5 * X ^ 5 ≤ X * X ^ 5 := Nat.mul_le_mul_right _ (by norm_num; omega)
      calc (8 * X) ^ 5 = 8 ^ 5 * X ^ 5 := by ring
        _ ≤ X * X ^ 5 := this
        _ = X ^ 6 := by ring
    exact le_trans step (le_trans matrix_linear_eq_of_mvpoly_poly_lem_444 hfin)

private theorem combinatorics_graph_le_lem_2280 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  set Y := G^[i] b
  calc Y ≤ Y + 2 := by omega
    _ = (Y + 2) ^ 1 := (pow_one _).symm
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem combinatorics_graph_le_lem_796 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact (ih (by omega)).trans (combinatorics_graph_le_lem_2280 hG j b)
    · rw [le_antisymm h h']

private theorem combinatorics_graph_le_lem_3084 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {x i j b : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (combinatorics_graph_le_lem_796 hG h b)

private theorem combinatorics_graph_le_lem_1942 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := combinatorics_graph_le_lem_3084 hG hx (le_max_left i j)
  have hy' := combinatorics_graph_le_lem_3084 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x ^ y ≤ (Y + 2) ^ y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem combinatorics_graph_le_lem_2278 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := combinatorics_graph_le_lem_3084 hG hx (le_max_left i j)
  have hy' := combinatorics_graph_le_lem_3084 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x * y ≤ (Y + 2) * (Y + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem combinatorics_graph_le_lem_360 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := combinatorics_graph_le_lem_3084 hG hx (le_max_left i j)
  have hy' := combinatorics_graph_le_lem_3084 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x + y ≤ (Y + 2) * (Y + 2) := by nlinarith
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem combinatorics_graph_le_lem_3134 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {c : ℕ} (hc : c ≤ 46656) (b : ℕ) :
    c ≤ G^[2] b := by
  have h1 : 4 ≤ G^[1] b := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.2 b)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  calc c ≤ 6 ^ 6 := hc.trans (by norm_num)
    _ ≤ (G^[1] b + 2) ^ 6 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (G^[1] b + 2) ^ (G^[1] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end h_step_hyp_54892

section ConvexMeasureNs2232
variable {F : Type} [Field F] [NumberField F]

theorem sum_le_of_coeff_nat_deg_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (m : ℕ)
    (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X]) (g : ℕ) (H : ℝ) (c : F)
    (w : Fin (m + 1) → F) (hm : m + 1 ≤ g) (hd : ∀ l l' a, (T l l' a).natDegree ≤ 2 * g)
    (hT : ∀ l l' a j, ht ((T l l' a).coeff j) ≤ H) (hc : ht c ≤ H) (hw : ∀ a, ht (w a) ≤ H)
    (l : Fin (m + 1)) (k : ℕ) :
    ht ((∑ a, (derivAbsSumDef m T l k a).eval c * w a) / (matrixDetDef_80 m T).eval c ^ (k + 1) /
      k.factorial) ≤ (G^[99] (g + k) : ℝ) * (1 + H) := by
  classical
  have hH : 0 ≤ H := (log_height_le_lem_88 c).trans hc
  have hg1 : 1 ≤ g := by omega
  have h_eq_hyp_9244 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hTs : ∀ l l' a, CoreArithmeticNs3446 H (T l l' a) (2 * g) := fun l l' a =>
    ⟨(hd l l' a), fun j => (hT l l' a j).trans (by push_cast; nlinarith)⟩
  have h_step_hyp_10942 : ∀ i j, CoreArithmeticNs3446 H (matrixDef_802 m T i j) (2 * g) := fun i j => hTs i j 0
  have hΔ : CoreArithmeticNs3446 H (matrixDetDef_80 m T) ((m + 1).factorial * ((2 * g + 4) ^ (3 ^ (m + 1)) + 1)) :=
    CoreArithmeticNs3446.det hH _ h_step_hyp_10942
  have hadj : ∀ i j, CoreArithmeticNs3446 H ((matrixDef_802 m T).adjugate i j)
      ((m + 1).factorial * ((2 * g + 4) ^ (3 ^ (m + 1)) + 1)) := CoreArithmeticNs3446.matrix_linear_eq_of_matrix_lem_2 hH _ h_step_hyp_10942
  generalize h_step_hyp_24056 : (m + 1).factorial * ((2 * g + 4) ^ (3 ^ (m + 1)) + 1) = PolynomialRingsNs280 at hΔ hadj
  have hc0 : CoreArithmeticNs3446 H (Polynomial.C ((m + 1 : F)⁻¹)) g := CoreArithmeticNs3446.C (by
    rw [log_height_eq_lem_14]
    have h1 := log_height_log_abs_le_lem_2 (F := F) (m + 1)
    push_cast at h1
    have h2 : ((m : ℝ) + 1) ≤ g := by exact_mod_cast hm
    nlinarith)
  have h_sum_hyp_218 : ∀ a, CoreArithmeticNs3446 H (matrixDef_246 m T l a) ((g + PolynomialRingsNs280 + 1) ^ 2) := fun a => by
    simp only [matrixDef_246, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact hc0.mul hH (hadj a l)
  have hN : ∀ l j, CoreArithmeticNs3446 H (∑ a, ∑ b, Polynomial.derivative (T l a b) * T j b a)
      ((m + 1) * ((m + 1) * ((2 * (2 * g) + 2 * g + 1) ^ 2 + 1) + 1)) := fun l j => by
    have h := CoreArithmeticNs3446.core_arithmetic_prop_lem_8 hH Finset.univ (fun a => ∑ b, Polynomial.derivative (T l a b) * T j b a)
      (a := (m + 1) * ((2 * (2 * g) + 2 * g + 1) ^ 2 + 1)) (fun a _ => by
        have h' := CoreArithmeticNs3446.core_arithmetic_prop_lem_8 hH Finset.univ (fun b => Polynomial.derivative (T l a b) * T j b a)
          (fun b _ => ((hTs l a b).mvpoly_poly_deriv_mem_lem hH).mul hH (hTs j b a))
        rwa [Finset.card_univ, Fintype.card_fin] at h')
    rwa [Finset.card_univ, Fintype.card_fin] at h
  generalize hSn : (m + 1) * ((m + 1) * ((2 * (2 * g) + 2 * g + 1) ^ 2 + 1) + 1) = CombinatoricsGraphNs172 at hN
  have hQ : ∀ b a, CoreArithmeticNs3446 H (matrixDerivAbsDef m T b a)
      ((g + (m + 1) * ((CombinatoricsGraphNs172 + PolynomialRingsNs280 + 1) ^ 2 + 1) + 1) ^ 2) :=
    fun b a => by
      simp only [matrixDerivAbsDef, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
      refine hc0.mul hH ?_
      have h := CoreArithmeticNs3446.core_arithmetic_prop_lem_8 hH Finset.univ (fun j => (∑ a', ∑ b',
        Polynomial.derivative (T b a' b') * T j b' a') * (matrixDef_802 m T).adjugate j a)
        (fun j _ => (hN b j).mul hH (hadj j a))
      rwa [Finset.card_univ, Fintype.card_fin] at h
  generalize h_ideal_hyp_96 : (g + (m + 1) * ((CombinatoricsGraphNs172 + PolynomialRingsNs280 + 1) ^ 2 + 1) + 1) ^ 2 = MatrixLinearNs1734 at hQ
  have h_step_hyp_28920 := combinatorics_graph_prop_lem_646 hH m T (PolynomialRingsNs280 + MatrixLinearNs1734 + (m + 1) + 16) ((g + PolynomialRingsNs280 + 1) ^ 2) l
    (hΔ.mono hH (by omega)) (fun b a => (hQ b a).mono hH (by omega)) h_sum_hyp_218 k
  have h_step_hyp_13802 := combinatorics_graph_le_lem_1766 (PolynomialRingsNs280 + MatrixLinearNs1734 + (m + 1) + 16) (m + 1) ((g + PolynomialRingsNs280 + 1) ^ 2) k
    ((PolynomialRingsNs280 + MatrixLinearNs1734 + (m + 1) + 16) + (g + PolynomialRingsNs280 + 1) ^ 2 + k + 32768) (by omega) (by omega) (by omega)
    (by omega) k le_rfl
  generalize IsAbsLePred168 (PolynomialRingsNs280 + MatrixLinearNs1734 + (m + 1) + 16) (m + 1) ((g + PolynomialRingsNs280 + 1) ^ 2) k = s at h_step_hyp_28920 h_step_hyp_13802
  have hnum : ht (∑ a, (derivAbsSumDef m T l k a).eval c * w a) ≤
      (((m + 1) * ((s + 1) * (2 * s + 1) + 2) : ℕ) : ℝ) * (1 + H) := by
    refine (log_sum_le_lem_100 _ _).trans ?_
    calc _ ≤ ∑ _a : Fin (m + 1), ((((s + 1) * (2 * s + 1) + 2 : ℕ) : ℝ) * (1 + H)) :=
          Finset.sum_le_sum fun a _ => by
            have h1 := log_height_le_lem_132 ((derivAbsSumDef m T l k a).eval c) (w a)
            have h2 := (h_step_hyp_28920 a).combinatorics_graph_le_lem_2410 hH hc
            have h3 := hw a
            have h4 := log_le_lem_1542
            push_cast at h2 ⊢
            nlinarith
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
  have hden : ht ((matrixDetDef_80 m T).eval c ^ (k + 1)) ≤
      (((k + 1) * ((PolynomialRingsNs280 + 1) * (2 * PolynomialRingsNs280 + 1)) : ℕ) : ℝ) * (1 + H) := by
    rw [finrank_ne_zero_lem_20]
    have h1 := hΔ.combinatorics_graph_le_lem_2410 hH hc
    have h2 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    calc _ ≤ _ := h3
      _ = _ := by push_cast; ring
  have hfac : ht ((k.factorial : ℕ) : F) ≤ ((k.factorial : ℕ) : ℝ) * (1 + H) :=
    (log_height_log_abs_le_lem_2 _).trans (by
      have : (0 : ℝ) ≤ ((k.factorial : ℕ) : ℝ) := by positivity
      nlinarith)
  have hsum : ht ((∑ a, (derivAbsSumDef m T l k a).eval c * w a) /
      (matrixDetDef_80 m T).eval c ^ (k + 1) /
      k.factorial) ≤ (((m + 1) * ((s + 1) * (2 * s + 1) + 2) + (k + 1) * ((PolynomialRingsNs280 + 1) * (2 * PolynomialRingsNs280 + 1)) +
        k.factorial : ℕ) : ℝ) * (1 + H) := by
    have h1 := log_height_le_lem_150 ((∑ a, (derivAbsSumDef m T l k a).eval c * w a) /
      (matrixDetDef_80 m T).eval c ^ (k + 1)) (k.factorial : F)
    have h2 := log_height_le_lem_150 (∑ a, (derivAbsSumDef m T l k a).eval c * w a)
      ((matrixDetDef_80 m T).eval c ^ (k + 1))
    push_cast at hnum hden hfac ⊢
    nlinarith
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have hb : ∀ x, x ≤ g + k → x ≤ G^[0] (g + k) := fun x hx => by
    rw [Function.iterate_zero_apply]; exact hx
  have core_arithmetic_le_lem_1142 := hb (m + 1) (by omega)
  have hg0 := hb g (by omega)
  have core_arithmetic_exists_lem_758 := hb k (by omega)
  have c1 := combinatorics_graph_le_lem_3134 hG (c := 1) (by norm_num) (g + k)
  have c2 := combinatorics_graph_le_lem_3134 hG (c := 2) (by norm_num) (g + k)
  have matrix_linear_eq_lem_12938 := combinatorics_graph_le_lem_3134 hG (c := 3) (by norm_num) (g + k)
  have combinatoricsGraphDef_634 := combinatorics_graph_le_lem_3134 hG (c := 4) (by norm_num) (g + k)
  have polynomial_rings_prop_lem_1164 := combinatorics_graph_le_lem_3134 hG (c := 6) (by norm_num) (g + k)
  have h_step_hyp_22272 := combinatorics_graph_le_lem_3134 hG (c := 16) (by norm_num) (g + k)
  have h_eq_hyp_5052 := combinatorics_graph_le_lem_3134 hG (c := 32768) (by norm_num) (g + k)
  have h_le_hyp_9768 := (Nat.factorial_le_pow (m + 1)).trans (combinatorics_graph_le_lem_1942 hG core_arithmetic_le_lem_1142 core_arithmetic_le_lem_1142)
  have h_le_hyp_13490 : PolynomialRingsNs280 ≤ _ := h_step_hyp_24056 ▸ combinatorics_graph_le_lem_2278 hG h_le_hyp_9768
    (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_1942 hG (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_2278 hG c2 hg0) combinatoricsGraphDef_634) (combinatorics_graph_le_lem_1942 hG matrix_linear_eq_lem_12938 core_arithmetic_le_lem_1142)) c1)
  have h_le_hyp_5850 : CombinatoricsGraphNs172 ≤ _ := hSn ▸ combinatorics_graph_le_lem_2278 hG core_arithmetic_le_lem_1142 (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_2278 hG core_arithmetic_le_lem_1142 (combinatorics_graph_le_lem_360 hG
    (combinatorics_graph_le_lem_1942 hG (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_2278 hG c2 (combinatorics_graph_le_lem_2278 hG c2 hg0)) (combinatorics_graph_le_lem_2278 hG c2 hg0)) c1)
      c2) c1)) c1)
  have h_le_hyp_250 : MatrixLinearNs1734 ≤ _ := h_ideal_hyp_96 ▸ combinatorics_graph_le_lem_1942 hG (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_360 hG hg0 (combinatorics_graph_le_lem_2278 hG core_arithmetic_le_lem_1142 (combinatorics_graph_le_lem_360 hG
    (combinatorics_graph_le_lem_1942 hG (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_360 hG h_le_hyp_5850 h_le_hyp_13490) c1) c2) c1))) c1) c2
  have h_coeff_nat_deg_eq_hyp := combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_360 hG h_le_hyp_13490 h_le_hyp_250) core_arithmetic_le_lem_1142) h_step_hyp_22272
  have h_eq_hyp_4750 := combinatorics_graph_le_lem_1942 hG (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_360 hG hg0 h_le_hyp_13490) c1) c2
  have hWl := combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_360 hG h_coeff_nat_deg_eq_hyp h_eq_hyp_4750) core_arithmetic_exists_lem_758) h_eq_hyp_5052
  have polynomial_rings_eq_lem_5442 := h_step_hyp_13802.trans (combinatorics_graph_le_lem_1942 hG hWl (combinatorics_graph_le_lem_1942 hG polynomial_rings_prop_lem_1164 core_arithmetic_exists_lem_758))
  have h_step_hyp_4898 := combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_2278 hG core_arithmetic_le_lem_1142 (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_2278 hG (combinatorics_graph_le_lem_360 hG polynomial_rings_eq_lem_5442 c1)
    (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_2278 hG c2 polynomial_rings_eq_lem_5442) c1)) c2)) (combinatorics_graph_le_lem_2278 hG (combinatorics_graph_le_lem_360 hG core_arithmetic_exists_lem_758 c1)
      (combinatorics_graph_le_lem_2278 hG (combinatorics_graph_le_lem_360 hG h_le_hyp_13490 c1) (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_2278 hG c2 h_le_hyp_13490) c1))))
    ((Nat.factorial_le_pow k).trans (combinatorics_graph_le_lem_1942 hG core_arithmetic_exists_lem_758 core_arithmetic_exists_lem_758))
  exact_mod_cast combinatorics_graph_le_lem_3084 hG h_step_hyp_4898 (by norm_num)

end ConvexMeasureNs2232

end Corollaries.Curves
