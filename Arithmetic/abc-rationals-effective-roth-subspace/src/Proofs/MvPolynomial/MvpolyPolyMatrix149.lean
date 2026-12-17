import Proofs.MvPolynomial.MvpolyPolyAlgHom53

noncomputable section
namespace aux_sym_4781.AuxNs1710.aux_sym_7744
open aux_sym_5167
open D Polynomial

variable {F : Type} [Field F]

private def aux_sym_7418 (n : ℕ) (P : (AuxStruct153 F)[X]) : Prop :=
  P.natDegree ≤ n ∧ ∀ i ≤ n, (P.coeff i).IsHomogeneous (n - i)

private theorem aux_lem_17237 (n : ℕ) : aux_sym_7418 n (0 : (AuxStruct153 F)[X]) :=
  ⟨by simp, fun i _ => by rw [coeff_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _⟩

private theorem aux_lem_14003 {n : ℕ} {P Q : (AuxStruct153 F)[X]} (hP : aux_sym_7418 n P) (hQ : aux_sym_7418 n Q) : aux_sym_7418 n (P + Q) :=
  ⟨natDegree_add_le_of_degree_le hP.1 hQ.1, fun i hi => by
    rw [coeff_add]; exact (hP.2 i hi).add (hQ.2 i hi)⟩

private theorem poly_lem_94 {n : ℕ} {P : (AuxStruct153 F)[X]} (c : AuxStruct153 F) (hc : c.IsHomogeneous 0) (hP : aux_sym_7418 n P) :
    aux_sym_7418 n (Polynomial.C c * P) :=
  ⟨(natDegree_C_mul_le _ _).trans hP.1, fun i hi => by
    rw [coeff_C_mul]
    have h := hc.mul (hP.2 i hi)
    rwa [zero_add] at h⟩

private theorem aux_lem_18987 {m n : ℕ} {P Q : (AuxStruct153 F)[X]} (hP : aux_sym_7418 m P) (hQ : aux_sym_7418 n Q) :
    aux_sym_7418 (m + n) (P * Q) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hP.1 hQ.1), fun i _ => ?_⟩
  rw [coeff_mul]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : x.1 ≤ m
  · by_cases h2 : x.2 ≤ n
    · have h := (hP.2 _ h1).mul (hQ.2 _ h2)
      rwa [show m - x.1 + (n - x.2) = m + n - i by omega] at h
    · rw [coeff_eq_zero_of_natDegree_lt (hQ.1.trans_lt (not_le.mp h2)), mul_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_eq_zero_of_natDegree_lt (hP.1.trans_lt (not_le.mp h1)), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem aux_sym_7558 : aux_sym_7418 0 (1 : (AuxStruct153 F)[X]) :=
  ⟨by simp, fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [coeff_one_zero]
    exact MvPolynomial.isHomogeneous_one _ _⟩

private theorem aux_lem_27786 {n : ℕ} {P : (AuxStruct153 F)[X]} (hP : aux_sym_7418 n P) (k : ℕ) : aux_sym_7418 (k * n) (P ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact aux_sym_7558
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact aux_lem_18987 ih hP

private theorem poly_lem_23 : aux_sym_7418 1 (Polynomial.X : (AuxStruct153 F)[X]) := by
  refine ⟨natDegree_X_le, fun i hi => ?_⟩
  interval_cases i
  · rw [coeff_X_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_X_one]; exact MvPolynomial.isHomogeneous_one _ _

private theorem poly_lem_57 (A c : AuxStruct153 F) (hA : A.IsHomogeneous 1) (hc : c.IsHomogeneous 0) :
    aux_sym_7418 1 (Polynomial.C A + Polynomial.C c * Polynomial.X) := by
  refine ⟨by rw [add_comm]; exact natDegree_linear_le, fun i hi => ?_⟩
  interval_cases i
  · simpa using hA
  · simpa using hc

private theorem mvpoly_poly_lem (u : F) : aux_sym_7418 1
    (Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X) :=
  poly_lem_57 _ _ (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_C _ _)

private theorem mvpoly_poly_lem_56 (v : F) : aux_sym_7418 1 (Polynomial.C (MvPolynomial.X 1) + Polynomial.C
    (MvPolynomial.C v) * Polynomial.X) :=
  poly_lem_57 _ _ (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_C _ _)

private theorem mvpoly_poly_eq_lem_103 (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    aux_sym_7565 u v (MvPolynomial.monomial s c) = Polynomial.C (MvPolynomial.C c) *
      (((Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X) ^ s
          0 * Polynomial.X ^ s 1) *
        (Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X) ^ s
            2) := by
  rw [aux_sym_7565, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
  simp only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem mvpoly_lem_91 (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    aux_sym_7418 (s 0 + s 1 + s 2) (aux_sym_7565 u v (MvPolynomial.monomial s c)) := by
  rw [mvpoly_poly_eq_lem_103]
  refine poly_lem_94 _ (MvPolynomial.isHomogeneous_C _ _) ?_
  have h := aux_lem_18987 (aux_lem_18987 (aux_lem_27786 (mvpoly_poly_lem u) (s 0)) (aux_lem_27786 poly_lem_23 (s 1)))
    (aux_lem_27786 (mvpoly_poly_lem_56 v) (s 2))
  simpa only [mul_one] using h

private theorem coeff_lem_27 (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    (aux_sym_7565 u v (MvPolynomial.monomial s c)).coeff (s 0 + s 1 + s 2) =
      MvPolynomial.C (MvPolynomial.eval ![u, 1, v] (MvPolynomial.monomial s c)) := by
  have h0 := (aux_lem_27786 (mvpoly_poly_lem u) (s 0)).1
  have h1 := (aux_lem_27786 (poly_lem_23 (F := F)) (s 1)).1
  have h2 := (aux_lem_27786 (mvpoly_poly_lem_56 v) (s 2)).1
  have p0 := coeff_pow_of_natDegree_le (m := s 0) (mvpoly_poly_lem u).1
  have p2 := coeff_pow_of_natDegree_le (m := s 2) (mvpoly_poly_lem_56 v).1
  rw [mul_one] at h0 h1 h2 p0 p2
  rw [mvpoly_poly_eq_lem_103, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le
      (natDegree_mul_le.trans (add_le_add h0 h1)) h2,
    coeff_mul_add_eq_of_natDegree_le h0 h1, p0, p2, coeff_X_pow_self, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, one_ne_zero, ite_false, zero_add,
      mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow,
    map_mul, map_pow]

theorem of_mvpoly_eval_lem_10 {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) : AuxNs781 1 N (aux_sym_864 G u v) := by
  classical
  have hsum : aux_sym_7565 u v G = ∑ s ∈ G.support, aux_sym_7565 u v (MvPolynomial.monomial s (G.coeff s)) := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  have aux_sym_8921 : ∀ s ∈ G.support, s 0 + s 1 + s 2 = N := fun s hs => by
    have h := hH (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
  have hW : aux_sym_7418 N (aux_sym_7565 u v G) := by
    rw [hsum]
    refine Finset.sum_induction _ (aux_sym_7418 N) (fun _ _ => aux_lem_14003) (aux_lem_17237 N) fun s hs => ?_
    rw [← aux_sym_8921 s hs]
    exact mvpoly_lem_91 u v s _
  have hlead : (aux_sym_7565 u v G).coeff N = MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G) := by
    rw [hsum, finsetSum_coeff]
    conv_rhs => rw [G.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← aux_sym_8921 s hs, coeff_lem_27]
  have hM : aux_sym_7418 N (aux_sym_864 G u v) := poly_lem_94 _ (MvPolynomial.isHomogeneous_C _ _) hW
  have aux_sym_3753 : (aux_sym_864 G u v).coeff N = 1 := by
    rw [aux_sym_864, coeff_C_mul, hlead, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have aux_sym_1276 : (aux_sym_864 G u v).natDegree = N :=
    natDegree_eq_of_le_of_coeff_ne_zero hM.1 (by rw [aux_sym_3753]; exact one_ne_zero)
  refine ⟨?_, aux_sym_1276, fun i hi => ?_⟩
  · show (aux_sym_864 G u v).leadingCoeff = 1
    rw [leadingCoeff, aux_sym_1276, aux_sym_3753]
  · rw [one_mul]
    exact hM.2 i hi

end aux_sym_4781.AuxNs1710.aux_sym_7744
