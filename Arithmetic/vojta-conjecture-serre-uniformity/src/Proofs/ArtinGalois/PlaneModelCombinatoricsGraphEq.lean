import Proofs.ArtinGalois.PlaneModelMatrix494
import Proofs.ArtinGalois.PlaneModelMvpolyPolySupp

noncomputable section
namespace Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K]

private theorem combinatorics_graph_eq_zero_lem_366 : house (1 : K) = 1 := by
  simpa using house_intCast (K := K) 1

private theorem mvpoly_poly_eq_zero_lem_114 : IsMvpolyPolySuppLePred4 (0 : (𝓞 K)[X][X]) = 0 := by
  simp [IsMvpolyPolySuppLePred4]

private theorem mvpoly_poly_supp_le_lem_56 (P : (𝓞 K)[X][X]) : IsMvpolyPolySuppLePred4 (-P) = IsMvpolyPolySuppLePred4 P := by
  simp [IsMvpolyPolySuppLePred4, house]

private theorem mvpoly_poly_le_lem_268 : IsMvpolyPolySuppLePred4 (1 : (𝓞 K)[X][X]) ≤ 1 := by
  simpa using polynomial_rings_le_of_mvpoly_poly_lem_54 (1 : (𝓞 K)[X][X]) 0

private theorem artin_galois_le_lem_3328 (k : ℕ) : IsMvpolyPolySuppLePred4 ((X : (𝓞 K)[X][X]) ^ k) ≤ 1 := by
  have hX : IsMvpolyPolySuppLePred4 (X : (𝓞 K)[X][X]) ≤ 1 := by
    simp only [IsMvpolyPolySuppLePred4, support_X, Finset.sum_singleton, coeff_X_one]
    rw [← C_1, support_C one_ne_zero, Finset.sum_singleton, coeff_C_zero]
    simp [combinatorics_graph_eq_zero_lem_366]
  refine (polynomial_rings_le_of_mvpoly_poly_lem_54 X k).trans ?_
  rw [max_eq_left hX, one_pow]

private theorem supp_coeff_le_lem_2 (P : (𝓞 K)[X][X]) (i : ℕ) : IsMvpolyPolySuppLePred4 (C (P.coeff i)) ≤ IsMvpolyPolySuppLePred4 P := by
  rw [supp_coeff_sum_mem_lem_2]
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, house (((P.coeff i).coeff j : 𝓞 K) : K))
      (fun i _ => Finset.sum_nonneg fun j _ => house_nonneg _) hi
  · rw [notMem_support_iff.mp hi]
    simpa using mvpoly_poly_supp_le_lem_44 P

private theorem deriv_exp_le_lem_2 (P Q : (𝓞 K)[X][X]) : IsMvpolyPolySuppLePred4 (P - Q) ≤ IsMvpolyPolySuppLePred4 P + IsMvpolyPolySuppLePred4 Q := by
  rw [sub_eq_add_neg, ← mvpoly_poly_supp_le_lem_56 Q]
  exact polynomial_rings_le_of_mvpoly_poly_lem_38 P (-Q)

private theorem prod_le_of_mvpoly_poly_lem_20 {ι : Type*} (s : Finset ι) (F : ι → (𝓞 K)[X][X]) :
    IsMvpolyPolySuppLePred4 (∏ i ∈ s, F i) ≤ ∏ i ∈ s, IsMvpolyPolySuppLePred4 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_le_lem_268
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans (mul_le_mul_of_nonneg_left ih (mvpoly_poly_supp_le_lem_44 _))

private theorem nat_deg_le_lem_92 {g : (𝓞 K)[X][X]} (hg : g.Monic) (P : (𝓞 K)[X][X]) :
    IsMvpolyPolySuppLePred4 (P %ₘ g) ≤ IsMvpolyPolySuppLePred4 P * (1 + IsMvpolyPolySuppLePred4 g) ^ P.natDegree := by
  have h1 : 1 ≤ 1 + IsMvpolyPolySuppLePred4 g := le_add_of_nonneg_right (mvpoly_poly_supp_le_lem_44 g)
  induction h : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hlt : P.degree < g.degree
    · rw [(modByMonic_eq_self_iff hg).mpr hlt]
      exact le_mul_of_one_le_right (mvpoly_poly_supp_le_lem_44 P) (one_le_pow₀ h1)
    have h_step_hyp_13988 : g.natDegree ≤ P.natDegree := natDegree_le_natDegree (not_lt.mp hlt)
    have hP0 : P ≠ 0 := by
      rintro rfl
      exact hlt (by rw [degree_zero]; exact bot_lt_iff_ne_bot.mpr (by simpa using hg.ne_zero))
    set T := C P.leadingCoeff * X ^ (P.natDegree - g.natDegree) * g with hT
    set Q := P - T with hQ
    have absDef_164 : P %ₘ g = Q %ₘ g := by
      rw [hQ, sub_modByMonic, (modByMonic_eq_zero_iff_dvd hg).mpr (dvd_mul_left g _), sub_zero]
    have h_step_hyp_5246 : IsMvpolyPolySuppLePred4 Q ≤ IsMvpolyPolySuppLePred4 P * (1 + IsMvpolyPolySuppLePred4 g) := by
      have h_le_hyp_6890 : IsMvpolyPolySuppLePred4 T ≤ IsMvpolyPolySuppLePred4 P * IsMvpolyPolySuppLePred4 g := by
        refine (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans (mul_le_mul_of_nonneg_right ?_ (mvpoly_poly_supp_le_lem_44 g))
        refine (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans ?_
        calc IsMvpolyPolySuppLePred4 (C P.leadingCoeff) * IsMvpolyPolySuppLePred4 (X ^ (P.natDegree - g.natDegree))
            ≤ IsMvpolyPolySuppLePred4 P * 1 := mul_le_mul (supp_coeff_le_lem_2 P _) (artin_galois_le_lem_3328 _)
              (mvpoly_poly_supp_le_lem_44 _) (mvpoly_poly_supp_le_lem_44 _)
          _ = IsMvpolyPolySuppLePred4 P := mul_one _
      calc IsMvpolyPolySuppLePred4 Q ≤ IsMvpolyPolySuppLePred4 P + IsMvpolyPolySuppLePred4 T := deriv_exp_le_lem_2 P T
        _ ≤ IsMvpolyPolySuppLePred4 P + IsMvpolyPolySuppLePred4 P * IsMvpolyPolySuppLePred4 g := by linarith
        _ = IsMvpolyPolySuppLePred4 P * (1 + IsMvpolyPolySuppLePred4 g) := by ring
    by_cases h_ne_zero_hyp_604 : Q = 0
    · rw [absDef_164, h_ne_zero_hyp_604, zero_modByMonic, mvpoly_poly_eq_zero_lem_114]
      exact mul_nonneg (mvpoly_poly_supp_le_lem_44 P) (pow_nonneg (zero_le_one.trans h1) _)
    have h_ne_zero_hyp_500 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    have val_fld_2864 : T ≠ 0 := mul_ne_zero (by simpa using h_ne_zero_hyp_500) hg.ne_zero
    have h_deg_eq_hyp_8 : T.natDegree = P.natDegree := by
      rw [hT, natDegree_mul (by simpa using h_ne_zero_hyp_500) hg.ne_zero, natDegree_C_mul_X_pow _ _ h_ne_zero_hyp_500]
      omega
    have h_step_hyp_21254 : T.leadingCoeff = P.leadingCoeff := by
      simp [hT, hg.leadingCoeff]
    have h_nat_deg_lt_hyp_26 : Q.natDegree < n := by
      rw [← h]
      refine natDegree_lt_natDegree h_ne_zero_hyp_604 (degree_sub_lt_left ?_ hP0 h_step_hyp_21254.symm)
      rw [degree_eq_natDegree hP0, degree_eq_natDegree val_fld_2864, h_deg_eq_hyp_8]
    rw [absDef_164]
    calc IsMvpolyPolySuppLePred4 (Q %ₘ g) ≤ IsMvpolyPolySuppLePred4 Q * (1 + IsMvpolyPolySuppLePred4 g) ^ Q.natDegree := ih _ h_nat_deg_lt_hyp_26 Q rfl
      _ ≤ IsMvpolyPolySuppLePred4 P * (1 + IsMvpolyPolySuppLePred4 g) * (1 + IsMvpolyPolySuppLePred4 g) ^ (n - 1) :=
        mul_le_mul h_step_hyp_5246 (pow_le_pow_right₀ h1 (by omega)) (pow_nonneg (zero_le_one.trans h1) _)
          (mul_nonneg (mvpoly_poly_supp_le_lem_44 P) (zero_le_one.trans h1))
      _ = IsMvpolyPolySuppLePred4 P * (1 + IsMvpolyPolySuppLePred4 g) ^ n := by
        rw [mul_assoc, ← pow_succ']
        congr 2
        omega


private theorem matrix_coeff_eq_lem_18 {R : Type} [CommRing R] {g : R[X]} (hg : g.Monic) (A : R[X])
    (i j : Fin (AdjoinRoot.powerBasis' hg).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A) i j =
      ((A * X ^ (j : ℕ)) %ₘ g).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis]
  simp only [AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hg _ i).trans (by rw [AdjoinRoot.modByMonicHom_mk])

private theorem exp_le_lem_130 {x a : ℝ} (ha : 0 ≤ a) (h : x ≤ Real.exp a) : 1 + x ≤ Real.exp (1 + a) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private theorem core_arithmetic_le_lem_6780 {n d m L Λ : ℝ} (hn : 0 ≤ n) (hnd : n ≤ d) (hm : 0 ≤ m) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) :
    n * n + n * (1 + 2 * m + L + (m + n) * (3 + 6 * d + Λ)) ≤ (m + d + 2) ^ 5 * (L + Λ + 1) := by
  have hd : 0 ≤ d := hn.trans hnd
  calc n * n + n * (1 + 2 * m + L + (m + n) * (3 + 6 * d + Λ))
      ≤ d * d + d * (1 + 2 * m + L + (m + d) * (3 + 6 * d + Λ)) := by gcongr
    _ ≤ (m + d + 2) ^ 5 * (L + Λ + 1) := by
      rw [← sub_nonneg]
      ring_nf
      positivity

theorem log_coeff_le_lem_2 {δ m : ℕ} {Λ L : ℝ} (M : ArtinGaloisNs80 K δ Λ) (A : (𝓞 K)[X][X])
    (hA : Sized2 A m L) (j k : ℕ) :
    Real.log (max 1 (house ((((matrixDef_494 M.g A M.monic).coeff j).coeff k : 𝓞 K) : K))) ≤
      (m + δ + 2) ^ 5 * (L + Λ + 1) := by
  classical
  have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((M.sized.1.2 0).2 0)
  set N := M.g.natDegree with hN
  set H := IsMvpolyPolySuppLePred4 M.g with h_step_hyp_47006
  set E := IsMvpolyPolySuppLePred4 A * (1 + H) ^ (m + N) with hE
  have h_ne_zero_hyp_280 : 0 ≤ H := mvpoly_poly_supp_le_lem_44 M.g
  have h_mem_hyp_1742 : 1 ≤ 1 + H := le_add_of_nonneg_right h_ne_zero_hyp_280
  have h_step_hyp_4904 : 0 ≤ E := mul_nonneg (mvpoly_poly_supp_le_lem_44 A) (pow_nonneg (zero_le_one.trans h_mem_hyp_1742) _)
  set Mat := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' M.monic).basis (AdjoinRoot.mk M.g A) with h_abs_le_hyp_108
  have hentry : ∀ i l, IsMvpolyPolySuppLePred4 (C (Mat i l)) ≤ E := by
    intro i l
    rw [h_abs_le_hyp_108, matrix_coeff_eq_lem_18]
    refine (supp_coeff_le_lem_2 _ _).trans ((nat_deg_le_lem_92 M.monic _).trans ?_)
    have IsPolyCoeffNatDegLePred6 : (A * X ^ (l : ℕ)).natDegree ≤ m + N :=
      natDegree_mul_le.trans (add_le_add hA.1 ((natDegree_X_pow_le _).trans l.is_lt.le))
    refine mul_le_mul ?_ (pow_le_pow_right₀ h_mem_hyp_1742 IsPolyCoeffNatDegLePred6) (pow_nonneg (zero_le_one.trans h_mem_hyp_1742) _)
      (mvpoly_poly_supp_le_lem_44 A)
    calc IsMvpolyPolySuppLePred4 (A * X ^ (l : ℕ)) ≤ IsMvpolyPolySuppLePred4 A * 1 :=
          (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans (mul_le_mul_of_nonneg_left (artin_galois_le_lem_3328 _) (mvpoly_poly_supp_le_lem_44 A))
      _ = IsMvpolyPolySuppLePred4 A := mul_one _
  have hchar : ∀ i l, IsMvpolyPolySuppLePred4 (Mat.charmatrix i l) ≤ 1 + E := by
    intro i l
    rw [Matrix.charmatrix_apply]
    refine (deriv_exp_le_lem_2 _ _).trans (add_le_add ?_ (hentry i l))
    by_cases artin_galois_eq_lem_4524 : i = l
    · simpa [artin_galois_eq_lem_4524] using artin_galois_le_lem_3328 (K := K) 1
    · simp [Matrix.diagonal_apply_ne _ artin_galois_eq_lem_4524, mvpoly_poly_eq_zero_lem_114]
  have diff_det_eq_of_matrix_lem_6 : IsMvpolyPolySuppLePred4 (matrixDef_494 M.g A M.monic) ≤ N.factorial * (1 + E) ^ N := by
    rw [matrixDef_494, ← h_abs_le_hyp_108, Matrix.charpoly, Matrix.det_apply]
    refine (Finset.le_sum_of_subadditive IsMvpolyPolySuppLePred4 mvpoly_poly_eq_zero_lem_114.le polynomial_rings_le_of_mvpoly_poly_lem_38 _ _).trans ?_
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin (AdjoinRoot.powerBasis' M.monic).dim), (1 + E) ^ N :=
          Finset.sum_le_sum fun σ _ => by
            have mvpoly_poly_tot_deg_le_lem_206 : IsMvpolyPolySuppLePred4 (∏ i, Mat.charmatrix (σ i) i) ≤ (1 + E) ^ N := by
              refine (prod_le_of_mvpoly_poly_lem_20 _ _).trans ?_
              calc ∏ i, IsMvpolyPolySuppLePred4 (Mat.charmatrix (σ i) i)
                  ≤ ∏ _i : Fin (AdjoinRoot.powerBasis' M.monic).dim, (1 + E) :=
                    Finset.prod_le_prod₀ (fun i _ => mvpoly_poly_supp_le_lem_44 _) fun i _ => hchar _ _
                _ = (1 + E) ^ N := by simp [hN]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
            · simpa [hs] using mvpoly_poly_tot_deg_le_lem_206
            · simpa [hs, Units.smul_def, mvpoly_poly_supp_le_lem_56] using mvpoly_poly_tot_deg_le_lem_206
      _ = N.factorial * (1 + E) ^ N := by simp [hN, Fintype.card_perm, Fintype.card_fin]
  have hδ : (N : ℝ) ≤ δ := by exact_mod_cast M.degree
  have h_step_hyp_22894 : ∀ x : ℝ, 0 ≤ x → x + 1 ≤ Real.exp x := fun x _ => by linarith [Real.add_one_le_exp x]
  have h_le_hyp_196 : H ≤ Real.exp (2 + 6 * δ + Λ) := by
    have hs := exp_le_lem_288 M.sized.1
    push_cast at hs
    have h_step_hyp_36490 : (2 : ℝ) * δ ^ 3 + 1 ≤ Real.exp (1 + 3 * δ) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have core_arithmetic_eq_lem_3242 : ((δ : ℝ) + 1) ^ 3 ≤ Real.exp (3 * δ) := by
        rw [show (3 : ℝ) * δ = ((3 : ℕ) : ℝ) * δ by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (h_step_hyp_22894 _ (by positivity)) 3
      calc (2 : ℝ) * δ ^ 3 + 1 ≤ 2 * (δ + 1) ^ 3 := by
            rw [← sub_nonneg]; ring_nf; positivity
        _ ≤ Real.exp 1 * Real.exp (3 * δ) := mul_le_mul h2 core_arithmetic_eq_lem_3242 (by positivity) (by positivity)
        _ = Real.exp (1 + 3 * δ) := (Real.exp_add _ _).symm
    calc H ≤ (2 * (δ : ℝ) ^ 3 + 1) ^ 2 * Real.exp Λ := hs
      _ ≤ Real.exp (1 + 3 * δ) ^ 2 * Real.exp Λ := by gcongr
      _ = Real.exp (2 + 6 * δ + Λ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have h_eq_hyp_76 : IsMvpolyPolySuppLePred4 A ≤ Real.exp (2 * m + L) := by
    calc IsMvpolyPolySuppLePred4 A ≤ ((m : ℝ) + 1) ^ 2 * Real.exp L := by exact_mod_cast exp_le_lem_288 hA
      _ ≤ Real.exp m ^ 2 * Real.exp L := by gcongr; exact h_step_hyp_22894 _ (by positivity)
      _ = Real.exp (2 * m + L) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  set c : ℝ := 3 + 6 * δ + Λ with hc
  set F : ℝ := 1 + 2 * m + L + (m + N) * c with hF
  have h_exp_le_hyp_82 : 1 + H ≤ Real.exp c := by
    rw [hc, show (3 : ℝ) + 6 * δ + Λ = 1 + (2 + 6 * δ + Λ) by ring]
    exact exp_le_lem_130 (by positivity) h_le_hyp_196
  have h_exp_le_hyp_70 : 1 + E ≤ Real.exp F := by
    rw [hF, show (1 : ℝ) + 2 * m + L + (m + N) * c = 1 + (2 * m + L + (m + N) * c) by ring]
    refine exp_le_lem_130 (by positivity) ?_
    calc E ≤ Real.exp (2 * m + L) * Real.exp c ^ (m + N) :=
          mul_le_mul h_eq_hyp_76 (pow_le_pow_left₀ (zero_le_one.trans h_mem_hyp_1742) h_exp_le_hyp_82 _)
            (pow_nonneg (zero_le_one.trans h_mem_hyp_1742) _) (Real.exp_pos _).le
      _ = Real.exp (2 * m + L + (m + N) * c) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have h_le_hyp_9768 : (N.factorial : ℝ) ≤ Real.exp (N * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (by positivity) (by linarith [h_step_hyp_22894 N (by positivity)]) N
      _ = Real.exp (N * N) := by rw [← Real.exp_nat_mul]
  have h_sum_hyp_276 : (N.factorial : ℝ) * (1 + E) ^ N ≤ Real.exp ((m + δ + 2) ^ 5 * (L + Λ + 1)) := by
    calc (N.factorial : ℝ) * (1 + E) ^ N ≤ Real.exp (N * N) * Real.exp F ^ N :=
          mul_le_mul h_le_hyp_9768 (pow_le_pow_left₀ (by positivity) h_exp_le_hyp_70 N) (by positivity) (Real.exp_pos _).le
      _ = Real.exp (N * N + N * F) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ Real.exp ((m + δ + 2) ^ 5 * (L + Λ + 1)) :=
          Real.exp_le_exp.mpr (core_arithmetic_le_lem_6780 (by positivity) hδ (by positivity) hL hΛ)
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp (by positivity))
    ((coeff_le_of_mvpoly_poly_lem_24 _ j k).trans (diff_det_eq_of_matrix_lem_6.trans h_sum_hyp_276))

end Arithmetic2.PlaneModel
