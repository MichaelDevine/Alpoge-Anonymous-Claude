module
public import Proofs.WittSubspace.WittSubspaceNs66RationalMvpolyPoly66

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open Polynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsNs52 Arithmetic2.V.CombinatoricsGraphNs30

section norm
variable {σ : Type}

private def IsMvpolyPolySuppLePred22 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem combinatorics_graph_le_of_mvpoly_poly_lem_58 (P Q : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (P + Q) ≤ IsMvpolyPolySuppLePred22 P + IsMvpolyPolySuppLePred22 Q := by
  classical
  have hP : IsMvpolyPolySuppLePred22 P = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  have hQ : IsMvpolyPolySuppLePred22 Q = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  calc IsMvpolyPolySuppLePred22 (P + Q) = ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_subset MvPolynomial.support_add fun a _ ha => by
          rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = IsMvpolyPolySuppLePred22 P + IsMvpolyPolySuppLePred22 Q := by rw [Finset.sum_add_distrib, hP, hQ]

private theorem sum_le_of_mvpoly_poly_lem_34 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, IsMvpolyPolySuppLePred22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsMvpolyPolySuppLePred22]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (combinatorics_graph_le_of_mvpoly_poly_lem_58 _ _).trans (Nat.add_le_add_left ih _)

private theorem mvpoly_poly_supp_le_lem_102 (d : σ →₀ ℕ) (r : ℤ) :
    IsMvpolyPolySuppLePred22 (MvPolynomial.monomial d r) = r.natAbs := by
  classical
  by_cases h : r = 0 <;> simp [IsMvpolyPolySuppLePred22, MvPolynomial.support_monomial, h]

private theorem mvpoly_poly_eq_lem_566 (r : ℤ) :
    IsMvpolyPolySuppLePred22 (MvPolynomial.C r : MvPolynomial σ ℤ) = r.natAbs := by
  rw [MvPolynomial.C_apply, mvpoly_poly_supp_le_lem_102]

private theorem mvpoly_poly_eq_lem_2614 : IsMvpolyPolySuppLePred22 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← MvPolynomial.C_1, mvpoly_poly_eq_lem_566]
  rfl

private theorem mvpoly_poly_eq_lem_1924 (n : ℕ) : IsMvpolyPolySuppLePred22 (n : MvPolynomial σ ℤ) = n := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), mvpoly_poly_eq_lem_566, Int.natAbs_natCast]

private theorem mvpoly_poly_supp_le_lem_70 (P : MvPolynomial σ ℤ) : IsMvpolyPolySuppLePred22 (-P) = IsMvpolyPolySuppLePred22 P := by
  simp [IsMvpolyPolySuppLePred22, MvPolynomial.support_neg]

private theorem combinatorics_graph_le_of_mvpoly_poly_lem_24 (P Q : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (P * Q) ≤ IsMvpolyPolySuppLePred22 P * IsMvpolyPolySuppLePred22 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [MvPolynomial.monomial_mul_monomial]
  rw [h]
  refine (sum_le_of_mvpoly_poly_lem_34 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => sum_le_of_mvpoly_poly_lem_34 _ _).trans_eq ?_
  simp only [mvpoly_poly_supp_le_lem_102, Int.natAbs_mul]
  rw [IsMvpolyPolySuppLePred22, IsMvpolyPolySuppLePred22, Finset.sum_mul_sum]

private theorem prod_le_of_mvpoly_poly_lem_28 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, IsMvpolyPolySuppLePred22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, mvpoly_poly_eq_lem_2614]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (combinatorics_graph_le_of_mvpoly_poly_lem_24 _ _).trans (Nat.mul_le_mul_left _ ih)

end norm

section h_step_hyp_27098
variable (N : ℕ)

private def IsMvpolyPolyLtPred38 (j : ℕ) : MvPolynomial (Fin N) ℤ :=
  if h : j < N then MvPolynomial.X ⟨j, h⟩ else if j = N then 1 else 0

private def IsMvpolyPolyAbsLePred4 (j : ℕ) : MvPolynomial (Fin N) ℤ := if j ≤ N then IsMvpolyPolyLtPred38 N (N - j) else 0

private def mvpolyPolyMvpolyDef_322 : ℕ → MvPolynomial (Fin N) ℤ
  | 0 => N
  | m + 1 => -((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * IsMvpolyPolyAbsLePred4 N (m + 1) -
      ∑ i ∈ Finset.range m, IsMvpolyPolyAbsLePred4 N (i + 1) * mvpolyPolyMvpolyDef_322 (m - i)

private def IsMvpolyPolyCoeffLePred14 (E : ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ f : Fin E → Fin (N + 1),
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * IsMvpolyPolyLtPred38 N (f t + 1)) *
      mvpolyPolyMvpolyDef_322 N (∑ t, ((f t : ℕ) + 1))

end h_step_hyp_27098

section evaluation
open Arithmetic2.V.CombinatoricsGraphNs30
variable {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S)

private theorem coeff_prod_eq_lem_26 {k : ℕ} (hk : k ≤ N) :
    (∏ i, (X - C (ε i))).coeff k =
      (-1) ^ (N - k) * (Finset.univ.val.map ε).esymm (N - k) := by
  have h : ∏ i, (X - C (ε i)) = ((Finset.univ.val.map ε).map fun t => X - C t).prod := by
    rw [Multiset.map_map]
    rfl
  rw [h, Multiset.prod_X_sub_C_coeff _ (by simpa using hk)]
  simp

private theorem mvpoly_poly_coeff_le_lem_130 : (∏ i, (X - C (ε i))).natDegree ≤ N :=
  (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => natDegree_X_sub_C_le (ε i)).trans (by simp)

private theorem mvpoly_poly_coeff_eq_lem_82 (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (IsMvpolyPolyLtPred38 N j) =
      (∏ i, (X - C (ε i))).coeff j := by
  unfold IsMvpolyPolyLtPred38
  split_ifs with h h'
  · simp
  · subst h'
    rw [coeff_prod_eq_lem_26 ε le_rfl]
    simp
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt
      ((mvpoly_poly_coeff_le_lem_130 ε).trans_lt (by omega))]

private theorem mvpoly_poly_coeff_eq_zero_lem_66 {j : ℕ} (hj : N < j) : (Finset.univ.val.map ε).esymm j = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using hj)]
  simp

private theorem mvpoly_poly_coeff_eq_lem_22 (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (IsMvpolyPolyAbsLePred4 N j) =
      (-1) ^ j * (Finset.univ.val.map ε).esymm j := by
  unfold IsMvpolyPolyAbsLePred4
  split_ifs with h
  · rw [mvpoly_poly_coeff_eq_lem_82, coeff_prod_eq_lem_26 ε (Nat.sub_le N j), Nat.sub_sub_self h]
  · rw [map_zero, mvpoly_poly_coeff_eq_zero_lem_66 ε (by omega), mul_zero]

private theorem sum_mem_lem_54 {M : Type} [AddCommMonoid M] (m : ℕ) (F : ℕ × ℕ → M) :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) with a.1 ∈ Set.Ioo 0 (m + 1), F a =
      ∑ i ∈ Finset.range m, F (i + 1, m - i) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Set.mem_Ioo, lt_self_iff_false, false_and, and_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.mp hi]

private theorem matrix_linear_ne_of_mvpoly_poly_lem (m : ℕ) :
    ∑ i, ε i ^ (m + 1) =
      -((m + 1 : ℕ) : S) * ((-1) ^ (m + 1) * (Finset.univ.val.map ε).esymm (m + 1)) -
        ∑ i ∈ Finset.range m,
          (-1) ^ (i + 1) * (Finset.univ.val.map ε).esymm (i + 1) * ∑ l, ε l ^ (m - i) := by
  have h := congrArg (MvPolynomial.aeval ε)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℤ (m + 1) m.succ_pos)
  rw [sum_mem_lem_54] at h
  simp only [MvPolynomial.psum, map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  rw [h]
  ring

private theorem mvpoly_poly_coeff_eq_lem_174 (k : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (mvpolyPolyMvpolyDef_322 N k) =
      ∑ i, ε i ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [mvpolyPolyMvpolyDef_322]
    | succ m =>
      rw [mvpolyPolyMvpolyDef_322, matrix_linear_ne_of_mvpoly_poly_lem ε m]
      simp only [map_sub, map_mul, map_neg, map_natCast, map_sum, mvpoly_poly_coeff_eq_lem_22]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih (m - i) (by omega)]

private theorem sum_eq_lem_38 (j : Fin N) :
    mvpolyPolyIdealDef ε j = ∑ n : Fin (N + 1), (((n : ℕ) + 1 : ℕ) : S) *
      (∏ i, (X - C (ε i))).coeff ((n : ℕ) + 1) * ε j ^ ((n : ℕ) + 1) := by
  have hd : (derivative (∏ i, (X - C (ε i)))).natDegree < N + 1 :=
    (natDegree_derivative_le _).trans_lt (by have := mvpoly_poly_coeff_le_lem_130 ε; omega)
  rw [mvpolyPolyIdealDef, eval_eq_sum_range' hd, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

private theorem val_eq_lem_100 (E : ℕ) : WittMvpolyPolyStruct34 E (IsMvpolyPolyCoeffLePred14 N E) := by
  intro S _ ε
  simp only [IsMvpolyPolyCoeffLePred14, map_sum, map_mul, map_prod, map_natCast, mvpoly_poly_coeff_eq_lem_82,
    mvpoly_poly_coeff_eq_lem_174, sum_eq_lem_38, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.prod_const E, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end evaluation

section polynomial_rings_prop_of_finrank_lem
variable (N : ℕ)

private theorem mvpoly_poly_tot_deg_eq_zero_lem_2 (n : ℕ) : (n : MvPolynomial (Fin N) ℤ).totalDegree = 0 := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin N) ℤ), MvPolynomial.totalDegree_C]

private theorem mvpoly_poly_tot_deg_le_lem_246 (j : ℕ) : (IsMvpolyPolyLtPred38 N j).totalDegree ≤ 1 := by
  unfold IsMvpolyPolyLtPred38
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp
  · simp

private theorem mvpoly_poly_tot_deg_le_lem_138 (j : ℕ) : IsMvpolyPolySuppLePred22 (IsMvpolyPolyLtPred38 N j) ≤ 1 := by
  unfold IsMvpolyPolyLtPred38
  split_ifs
  · rw [MvPolynomial.X, mvpoly_poly_supp_le_lem_102]
    rfl
  · rw [mvpoly_poly_eq_lem_2614]
  · simp [IsMvpolyPolySuppLePred22]

private theorem tot_deg_le_lem_44 (j : ℕ) : (IsMvpolyPolyAbsLePred4 N j).totalDegree ≤ 1 := by
  unfold IsMvpolyPolyAbsLePred4
  split_ifs
  · exact mvpoly_poly_tot_deg_le_lem_246 N _
  · simp

private theorem tot_deg_le_lem_64 (j : ℕ) : IsMvpolyPolySuppLePred22 (IsMvpolyPolyAbsLePred4 N j) ≤ 1 := by
  unfold IsMvpolyPolyAbsLePred4
  split_ifs
  · exact mvpoly_poly_tot_deg_le_lem_138 N _
  · simp [IsMvpolyPolySuppLePred22]

private theorem mvpoly_poly_tot_deg_le_lem_44 (k : ℕ) : (mvpolyPolyMvpolyDef_322 N k).totalDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [mvpolyPolyMvpolyDef_322, mvpoly_poly_tot_deg_eq_zero_lem_2]
    | succ m =>
      rw [mvpolyPolyMvpolyDef_322]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg, mvpoly_poly_tot_deg_eq_zero_lem_2]
        have := tot_deg_le_lem_44 N (m + 1)
        omega
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := tot_deg_le_lem_44 N (i + 1)
        have h2 := ih (m - i) (by omega)
        omega

private theorem polynomial_rings_le_lem_542 (k : ℕ) :
    IsMvpolyPolySuppLePred22 (mvpolyPolyMvpolyDef_322 N k) ≤ (N + 1) * (k + 1).factorial := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [mvpolyPolyMvpolyDef_322, mvpoly_poly_eq_lem_1924]
    | succ m =>
      have hsum : IsMvpolyPolySuppLePred22 (∑ i ∈ Finset.range m, IsMvpolyPolyAbsLePred4 N (i + 1) * mvpolyPolyMvpolyDef_322 N (m - i)) ≤
          m * ((N + 1) * (m + 1).factorial) := by
        refine (sum_le_of_mvpoly_poly_lem_34 _ _).trans ((Finset.sum_le_card_nsmul _ _
          ((N + 1) * (m + 1).factorial) fun i hi => ?_).trans (by simp))
        refine (combinatorics_graph_le_of_mvpoly_poly_lem_24 _ _).trans ?_
        calc IsMvpolyPolySuppLePred22 (IsMvpolyPolyAbsLePred4 N (i + 1)) * IsMvpolyPolySuppLePred22 (mvpolyPolyMvpolyDef_322 N (m - i))
            ≤ 1 * ((N + 1) * (m - i + 1).factorial) :=
              Nat.mul_le_mul (tot_deg_le_lem_64 N _) (ih _ (by omega))
          _ ≤ (N + 1) * (m + 1).factorial := by
              rw [one_mul]
              exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
      have h_eq_hyp_6100 :
          IsMvpolyPolySuppLePred22 (-((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * IsMvpolyPolyAbsLePred4 N (m + 1)) ≤ m + 1 := by
        refine (combinatorics_graph_le_of_mvpoly_poly_lem_24 _ _).trans ?_
        rw [mvpoly_poly_supp_le_lem_70, mvpoly_poly_eq_lem_1924]
        simpa using Nat.mul_le_mul_left (m + 1) (tot_deg_le_lem_64 N (m + 1))
      rw [mvpolyPolyMvpolyDef_322, sub_eq_add_neg]
      refine (combinatorics_graph_le_of_mvpoly_poly_lem_58 _ _).trans ?_
      rw [mvpoly_poly_supp_le_lem_70, Nat.factorial_succ (m + 1)]
      have hf := Nat.self_le_factorial (m + 1)
      generalize (m + 1).factorial = F at hf hsum ⊢
      nlinarith

private theorem mvpoly_poly_tot_deg_le_lem_8 {E : ℕ} (f : Fin E → Fin (N + 1)) :
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * IsMvpolyPolyLtPred38 N (f t + 1)).totalDegree ≤ E ∧
      IsMvpolyPolySuppLePred22 (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * IsMvpolyPolyLtPred38 N (f t + 1)) ≤
        (N + 1) ^ E ∧ ∑ t, ((f t : ℕ) + 1) ≤ E * (N + 1) := by
  refine ⟨(MvPolynomial.totalDegree_finsetProd _ _).trans ?_,
    (prod_le_of_mvpoly_poly_lem_28 _ _).trans ?_, (Finset.sum_le_card_nsmul _ _ (N + 1) fun t _ => ?_).trans ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [mvpoly_poly_tot_deg_eq_zero_lem_2, zero_add]
    exact mvpoly_poly_tot_deg_le_lem_246 N _
  · refine (Finset.prod_le_pow_card _ _ (N + 1) fun t _ => ?_).trans (by simp)
    refine (combinatorics_graph_le_of_mvpoly_poly_lem_24 _ _).trans ?_
    rw [mvpoly_poly_eq_lem_1924]
    have := (f t).isLt
    have := mvpoly_poly_tot_deg_le_lem_138 N ((f t : ℕ) + 1)
    nlinarith
  · exact Nat.succ_le_of_lt (f t).isLt
  · simp

private theorem tot_deg_le_lem_16 (E : ℕ) :
    (IsMvpolyPolyCoeffLePred14 N E).totalDegree ≤ E + E * (N + 1) := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => ?_)
  obtain ⟨h1, -, h3⟩ := mvpoly_poly_tot_deg_le_lem_8 N f
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := mvpoly_poly_tot_deg_le_lem_44 N (∑ t, ((f t : ℕ) + 1))
  omega

private theorem polynomial_rings_le_lem_1796 (E : ℕ) :
    IsMvpolyPolySuppLePred22 (IsMvpolyPolyCoeffLePred14 N E) ≤
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) := by
  refine (sum_le_of_mvpoly_poly_lem_34 _ _).trans ((Finset.sum_le_card_nsmul _ _
    ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) fun f _ => ?_).trans (by simp))
  obtain ⟨-, h2, h3⟩ := mvpoly_poly_tot_deg_le_lem_8 N f
  refine (combinatorics_graph_le_of_mvpoly_poly_lem_24 _ _).trans (Nat.mul_le_mul h2 ?_)
  exact (polynomial_rings_le_lem_542 N _).trans
    (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.succ_le_succ h3)))

private theorem polynomial_rings_le_lem_202 (N E : ℕ) :
    E + E * (N + 1) ≤ (N + E + 2) ^ 5 ∧
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) ≤
        2 ^ (N + E + 2) ^ 5 := by
  have hN : N + 1 ≤ N + E + 2 := by omega
  have hE : E + 1 ≤ N + E + 2 := by omega
  have hA : (N + 1) * E ≤ (N + E + 2) * (N + E + 2) := Nat.mul_le_mul hN (by omega)
  have hK : E * (N + 1) + 1 ≤ (N + E + 2) * (N + E + 2) := by nlinarith
  have h_subset_hyp_216 : (E * (N + 1) + 1) * (E * (N + 1) + 1) ≤
      (N + E + 2) * (N + E + 2) * ((N + E + 2) * (N + E + 2)) := Nat.mul_le_mul hK hK
  generalize hc : N + E + 2 = c at hN hE hA hK h_subset_hyp_216 ⊢
  have norm_le_lem_26 : 2 ≤ c := by omega
  have h_step_hyp_13280 : 2 * 2 ≤ c * c := Nat.mul_le_mul norm_le_lem_26 norm_le_lem_26
  have hcc : 2 * c ≤ c * c := Nat.mul_le_mul_right c norm_le_lem_26
  have h_le_hyp_5664 : 4 * (c * c) ≤ c * c * (c * c) := Nat.mul_le_mul_right (c * c) h_step_hyp_13280
  have h4 : 2 * (c * c) + c ≤ c * c * (c * c) := by linarith
  have h5 : c * c * (c * c) * 2 ≤ c ^ 5 := by
    have : c ^ 5 = c * c * (c * c) * c := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ norm_le_lem_26
  refine ⟨by nlinarith, ?_⟩
  have h2 : ∀ n : ℕ, n ≤ 2 ^ n := fun n => Nat.lt_two_pow_self.le
  calc _ ≤ (2 ^ (N + 1)) ^ E * ((2 ^ (N + 1)) ^ E *
        (2 ^ (N + 1) * (2 ^ (E * (N + 1) + 1)) ^ (E * (N + 1) + 1))) := by
        gcongr
        · exact h2 _
        · exact h2 _
        · exact h2 _
        · exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (h2 _) _)
    _ = 2 ^ ((N + 1) * E + ((N + 1) * E +
        ((N + 1) + (E * (N + 1) + 1) * (E * (N + 1) + 1)))) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ c ^ 5 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private theorem polynomial_rings_le_lem_1648 (a b : ℕ) : (b + 2) ^ 5 ≤ coreArithmeticDef_1626 a b := by
  unfold coreArithmeticDef_1626
  calc (b + 2) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 5 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))

private theorem polynomial_rings_le_lem_1680 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (b : ℕ) : G b ≤ G' b := by
  obtain ⟨⟨hmono, h_le_hyp_5482⟩, h_eq_hyp_32⟩ := h
  have hle : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (h_le_hyp_5482 x)
    unfold coreArithmeticDef_1626
    exact (by omega : x ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
  have h_step_hyp_28920 := hmono.monotone_iterate_of_le_map (hle b)
  calc G b = G^[1] b := rfl
    _ ≤ G^[9] b := h_step_hyp_28920 (by norm_num : 1 ≤ 9)
    _ ≤ G' b := h_eq_hyp_32 b

end polynomial_rings_prop_of_finrank_lem

theorem CombinatoricsGraphNs718.polynomial_rings_le_lem_354 : MatrixLinearNs1300 IsMvpolyPolyExistsPred22 := by
  intro a G G' hS N E
  have hG : (N + E + 2) ^ 5 ≤ G' (N + E) :=
    (polynomial_rings_le_lem_1648 a (N + E)).trans ((hS.1.2 (N + E)).trans (polynomial_rings_le_lem_1680 hS (N + E)))
  obtain ⟨IsPolyCoeffNatDegLePred6, hnorm⟩ := polynomial_rings_le_lem_202 N E
  refine ⟨IsMvpolyPolyCoeffLePred14 N E, ⟨?_, ?_⟩, val_eq_lem_100 E⟩
  · exact (tot_deg_le_lem_16 N E).trans (IsPolyCoeffNatDegLePred6.trans hG)
  · exact (polynomial_rings_le_lem_1796 N E).trans
      (hnorm.trans (Nat.pow_le_pow_right (by norm_num) hG))

end Arithmetic2.V.WittSubspaceNs66
