import Proofs.WittSubspace.CurvesPolynomialRings362
import Proofs.MatrixLinear.ExplicitBoundsCombinatoricsGraphEq

noncomputable section

namespace ExplicitBounds.Curves

open NumberField Polynomial Arithmetic2.D

def combinatoricsGraphDef_424 (a N _d : ℕ) : ℕ :=
  2 * (N + 1) ^ 2 * (a * N + N + 1)

section h_step_hyp_25920

variable {F : Type} [Field F] [NumberField F]

private theorem card_le_of_mvpoly_poly_lem_8 {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 2) (𝓞 F))) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i j, IsMvpolyPolySuppLePred2 (M i j) ≤ B) (k : ℕ) (i j : n) :
    IsMvpolyPolySuppLePred2 ((M ^ k) i j) ≤ (Fintype.card n * B) ^ k := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs
    · exact mvpoly_poly_le_lem_54
    · simp [mvpoly_poly_eq_zero_lem_156]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc IsMvpolyPolySuppLePred2 (∑ l, (M ^ k) i l * M l j)
        ≤ ∑ _l : n, (Fintype.card n * B) ^ k * B :=
          (sum_le_of_mvpoly_poly_lem_20 _ _).trans <| Finset.sum_le_sum fun l _ =>
            (matrix_linear_le_of_mvpoly_poly_lem_24 _ _).trans <|
              mul_le_mul (ih i l) (hB l j) (mvpoly_poly_supp_le_lem_84 _) (by positivity)
      _ = (Fintype.card n * B) ^ (k + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
          ring

private theorem det_card_le_of_mvpoly_poly_lem_8 {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 2) (𝓞 F))) {B : ℝ}
    (hB : ∀ i j, IsMvpolyPolySuppLePred2 (M i j) ≤ B) :
    IsMvpolyPolySuppLePred2 M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc IsMvpolyPolySuppLePred2 (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n :=
        (sum_le_of_mvpoly_poly_lem_20 _ _).trans <| Finset.sum_le_sum fun σ _ =>
          (matrix_linear_le_of_mvpoly_poly_lem_8 _ _).trans <| (prod_le_of_mvpoly_poly_lem_30 _ _).trans <| by
            rw [← Finset.card_univ, ← Finset.prod_const]
            exact Finset.prod_le_prod₀ (fun i _ => mvpoly_poly_supp_le_lem_84 _) fun i _ => hB _ _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem coeff_nat_deg_le_of_mvpoly_poly_lem_32 (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
    (hG : G.Monic) {k i : ℕ} (hk : k ≤ G.natDegree) (hi : i < G.natDegree) :
    IsMvpolyPolySuppLePred2 ((X ^ k %ₘ G).coeff i) ≤
      1 + ∑ l ∈ Finset.range (G.natDegree + 1), IsMvpolyPolySuppLePred2 (G.coeff l) := by
  have hS : 0 ≤ ∑ l ∈ Finset.range (G.natDegree + 1), IsMvpolyPolySuppLePred2 (G.coeff l) :=
    Finset.sum_nonneg fun l _ => mvpoly_poly_supp_le_lem_84 _
  have h_step_hyp_7792 : IsMvpolyPolySuppLePred2 ((X ^ k : (MvPolynomial (Fin 2) (𝓞 F))[X]).coeff i) ≤ 1 := by
    rw [coeff_X_pow]
    split_ifs
    · exact mvpoly_poly_le_lem_54
    · simp [mvpoly_poly_eq_zero_lem_156]
  rcases hk.lt_or_eq with hk | hk
  · rw [(modByMonic_eq_self_iff hG).2 (by
      rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]
      exact_mod_cast hk)]
    linarith
  · have h_eq_hyp_1560 : (X ^ k : (MvPolynomial (Fin 2) (𝓞 F))[X]).degree = G.degree := by
      rw [degree_X_pow, degree_eq_natDegree hG.ne_zero, hk]
    have IsPolyCoeffNatDegLePred6 : (X ^ k - G).degree < G.degree := h_eq_hyp_1560 ▸
      degree_sub_lt_left h_eq_hyp_1560 (monic_X_pow k).ne_zero
        (by rw [(monic_X_pow k).leadingCoeff, hG.leadingCoeff])
    rw [(div_modByMonic_unique 1 (X ^ k - G) hG ⟨by ring, IsPolyCoeffNatDegLePred6⟩).2, coeff_sub, sub_eq_add_neg]
    refine (matrix_linear_le_of_mvpoly_poly_lem_6 _ _).trans ?_
    rw [matrix_linear_eq_of_mvpoly_poly_lem_56]
    have := Finset.single_le_sum (f := fun l => IsMvpolyPolySuppLePred2 (G.coeff l))
      (fun l _ => mvpoly_poly_supp_le_lem_84 _) (Finset.mem_range.2 (by omega : i < G.natDegree + 1))
    linarith

private theorem matrix_coeff_le_of_mvpoly_poly_lem (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
    (hG : G.Monic) (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    IsMvpolyPolySuppLePred2
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.root G) i j) ≤
      1 + ∑ k ∈ Finset.range (G.natDegree + 1), IsMvpolyPolySuppLePred2 (G.coeff k) := by
  have hj : (j : ℕ) + 1 ≤ G.natDegree := j.isLt
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
    ← pow_succ', ← AdjoinRoot.mk_X, ← map_pow]
  have h_step_hyp_27416 : (AdjoinRoot.powerBasis' hG).basis.repr (AdjoinRoot.mk G (X ^ ((j : ℕ) + 1))) i =
      (X ^ ((j : ℕ) + 1) %ₘ G).coeff i :=
    (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans (by rw [AdjoinRoot.modByMonicHom_mk])
  rw [h_step_hyp_27416]
  exact coeff_nat_deg_le_of_mvpoly_poly_lem_32 G hG hj i.isLt

end h_step_hyp_25920

private theorem sum_le_lem_1562 (N : ℕ) {s B : ℝ} (hs : 1 ≤ s) (hB0 : 0 ≤ B)
    (hB : B ≤ 1 + (N + 1) * s) :
    ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k ≤ ((N + 1) * (N + 2) * s) ^ (N + 1) := by
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have polynomial_rings_eq_lem_774 : 1 ≤ (N + 1) * (N + 2) * s := by nlinarith
  have hNB : N * B ≤ (N + 1) * (N + 2) * s := by nlinarith
  calc ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k
      ≤ ∑ _k ∈ Finset.range (N + 1), s * ((N + 1) * (N + 2) * s) ^ N :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (by positivity) hNB k).trans
            (pow_le_pow_right₀ polynomial_rings_eq_lem_774 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))) (by linarith)
    _ = (N + 1) * s * ((N + 1) * (N + 2) * s) ^ N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((N + 1) * (N + 2) * s) * ((N + 1) * (N + 2) * s) ^ N :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := (pow_succ' _ _).symm

private theorem log_le_of_exp_lem_22 {x L : ℝ} (a N d : ℕ) (hL : 0 ≤ L)
    (hx : x ≤ ((N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) : ℕ) : ℝ) *
      Real.exp L ^ (N * (N + 1))) :
    Real.log (max 1 x) ≤ combinatoricsGraphDef_424 a N d * (1 + L) := by
  set Q : ℕ := (N + 1) * (N + 2) * (a * N + 1) ^ 2 with h_step_hyp_55996
  set e : ℕ := N * (N + 1) with h_step_hyp_48986
  have hF0 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by rw [h_step_hyp_55996]; positivity
  have hK0 : (0 : ℝ) < ((N.factorial * Q ^ e : ℕ) : ℝ) := by push_cast; positivity
  have hE : 1 ≤ Real.exp L ^ e := one_le_pow₀ (Real.one_le_exp hL)
  have h1 : max 1 x ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e := by
    refine max_le ?_ hx
    have hK1 : (1 : ℝ) ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.factorial_pos N) (by positivity))
    exact one_le_mul_of_one_le_of_one_le hK1 hE
  have h2 : Real.log (max 1 x) ≤ Real.log N.factorial + e * Real.log Q + e * L := by
    calc Real.log (max 1 x) ≤ Real.log (((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e) :=
          Real.log_le_log (lt_max_of_lt_left one_pos) h1
      _ = Real.log N.factorial + e * Real.log Q + e * L := by
          push_cast
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hF0.ne' (by positivity),
            Real.log_pow, Real.log_pow, Real.log_exp]
  have diff_on_diff_exists_lem_8 : ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ n := fun n => by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
    linarith
  have hfac : Real.log N.factorial ≤ (N : ℝ) * N := by
    have hle : N.factorial ≤ (N + 1) ^ N :=
      (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
    calc Real.log N.factorial ≤ Real.log (((N + 1) ^ N : ℕ) : ℝ) :=
          Real.log_le_log hF0 (by exact_mod_cast hle)
      _ = N * Real.log ((N : ℝ) + 1) := by push_cast; rw [Real.log_pow]
      _ ≤ N * N := mul_le_mul_of_nonneg_left (diff_on_diff_exists_lem_8 N) (Nat.cast_nonneg N)
  have h_mem_hyp_1032 : Real.log Q ≤ 2 * (a : ℝ) * N + 2 * N + 1 := by
    have h3 := diff_on_diff_exists_lem_8 N
    have h4 := diff_on_diff_exists_lem_8 (N + 1)
    have h5 := diff_on_diff_exists_lem_8 (a * N)
    rw [h_step_hyp_55996]
    push_cast at h4 h5 ⊢
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have h_eq_hyp_1048 : Real.log ((N : ℝ) + 2) ≤ N + 1 := by
      rw [show (N : ℝ) + 2 = N + 1 + 1 by ring]
      exact h4
    push_cast
    linarith
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hA : Real.log N.factorial + e * Real.log Q ≤
      (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have := mul_le_mul_of_nonneg_left h_mem_hyp_1032 he0
    linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_eq_hyp_3036 : (e : ℝ) = N * (N + 1) := by rw [h_step_hyp_48986]; push_cast; ring
  have h_step_hyp_41694 : (combinatoricsGraphDef_424 a N d : ℝ) = ((N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1)) +
      ((N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1) := by
    rw [h_eq_hyp_3036]
    unfold combinatoricsGraphDef_424
    push_cast
    ring
  have hR : (0 : ℝ) ≤ (N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1 := by positivity
  have h_step_hyp_44916 : (e : ℝ) ≤ (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have core_arithmetic_eq_lem_23628 : (0 : ℝ) ≤ e * (2 * (a : ℝ) * N + 2 * N) := by positivity
    nlinarith
  rw [h_step_hyp_41694]
  nlinarith [mul_nonneg hR hL, mul_nonneg (sub_nonneg.2 h_step_hyp_44916) hL]

theorem mvpoly_poly_finrank_le_lem_4 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G H : (MvPolynomial (Fin 2) (𝓞 F))[X]) (L : ℝ), 0 ≤ L →
      MvpolyPolyStruct242 a N G → H.natDegree ≤ N →
      (∀ i, (H.coeff i).totalDegree ≤ a * N) →
      (∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
      (∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
      ∀ m, Real.log (max 1 (house (((mvpolyPolyMvpolyDef_158 G H).coeff m : 𝓞 F) : F))) ≤ combinatoricsGraphDef_424 a
        N d * (1 + L) := by
  intro a N d F _ _ _ G H L hL hG hHN h_tot_deg_hyp_2 h_eq_hyp_9156 hHL m
  have h_log_le_hyp_542 : G.natDegree = N := hG.natDegree_eq
  set s : ℝ := ((a * N + 1) ^ 2 : ℕ) * Real.exp L with h_step_hyp_21154
  have hs : 1 ≤ s := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) (Real.one_le_exp hL)
  have h_cont_hyp_150 k : IsMvpolyPolySuppLePred2 (G.coeff k) ≤ s :=
    exp_le_of_mvpoly_poly_lem_2 _ (coeff_tot_deg_le_of_mvpoly_poly_lem_48 hG k) (h_eq_hyp_9156 k)
  have h_ne_zero_hyp_124 k : IsMvpolyPolySuppLePred2 (H.coeff k) ≤ s := exp_le_of_mvpoly_poly_lem_2 _ (h_tot_deg_hyp_2 k) (hHL k)
  set B : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), IsMvpolyPolySuppLePred2 (G.coeff k)
  have hB0 : 0 ≤ B :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => mvpoly_poly_supp_le_lem_84 _)
  have h_eq_hyp_8844 : B ≤ 1 + (N + 1) * s := by
    have h := Finset.sum_le_sum (s := Finset.range (N + 1)) fun k _ => h_cont_hyp_150 k
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h
    linarith
  let P := AdjoinRoot.powerBasis' hG.monic
  have hcard : Fintype.card (Fin P.dim) = N := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, h_log_le_hyp_542]
  have hM i j : IsMvpolyPolySuppLePred2 (Algebra.leftMulMatrix P.basis (AdjoinRoot.root G) i j) ≤ B := by
    simpa only [h_log_le_hyp_542] using matrix_coeff_le_of_mvpoly_poly_lem G hG.monic i j
  have hP i j : IsMvpolyPolySuppLePred2 (Algebra.leftMulMatrix P.basis (AdjoinRoot.mk G H) i j) ≤
      ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k := by
    rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, aeval_eq_sum_range' (Nat.lt_succ_of_le hHN),
      Matrix.sum_apply]
    refine (sum_le_of_mvpoly_poly_lem_20 _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (matrix_linear_le_of_mvpoly_poly_lem_24 _ _).trans
      (mul_le_mul (h_ne_zero_hyp_124 k) ?_ (mvpoly_poly_supp_le_lem_84 _) (by positivity))
    simpa only [hcard] using card_le_of_mvpoly_poly_lem_8 _ hB0 hM k i j
  have diff_det_eq_of_matrix_lem_6 : IsMvpolyPolySuppLePred2 (mvpolyPolyMvpolyDef_158 G H) ≤
      N.factorial * (∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k) ^ N := by
    simpa only [hcard, mvpolyPolyMvpolyDef_158, ← Algebra.norm_eq_matrix_det] using
      det_card_le_of_mvpoly_poly_lem_8 _ hP
  refine log_le_of_exp_lem_22 a N d hL ?_
  calc house (((mvpolyPolyMvpolyDef_158 G H).coeff m : 𝓞 F) : F)
      ≤ N.factorial * (∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k) ^ N :=
        (coeff_le_of_mvpoly_poly_lem_2 _ m).trans diff_det_eq_of_matrix_lem_6
    _ ≤ N.factorial * (((N + 1) * (N + 2) * s) ^ (N + 1)) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (sum_le_lem_1562 N hs hB0 h_eq_hyp_8844) N) (by positivity)
    _ = _ := by
        have hq : ((N : ℝ) + 1) * (N + 2) * s =
            (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) * Real.exp L := by
          rw [h_step_hyp_21154]
          push_cast
          ring
        rw [← pow_mul', hq, mul_pow, ← mul_assoc]
        norm_cast

end ExplicitBounds.Curves
