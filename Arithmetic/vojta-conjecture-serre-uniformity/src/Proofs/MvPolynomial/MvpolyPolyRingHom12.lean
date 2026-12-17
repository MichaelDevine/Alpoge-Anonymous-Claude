module
public import Proofs.WittVector.WittNumberFieldMvpoly14

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open Polynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs207 aux_sym_5167.V.aux_sym_280

section norm
variable {σ : Type}

private def mvpolyCoeffSumDef_22 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem le_of_mvpoly_lem_168 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  have hP : mvpolyCoeffSumDef_22 P = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  have hQ : mvpolyCoeffSumDef_22 Q = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  calc mvpolyCoeffSumDef_22 (P + Q) = ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_subset MvPolynomial.support_add fun a _ ha => by
          rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by rw [Finset.sum_add_distrib, hP, hQ]

private theorem sum_le_of_mvpoly_finset_lem_10 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyCoeffSumDef_22]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (le_of_mvpoly_lem_168 _ _).trans (Nat.add_le_add_left ih _)

private theorem aux_lem_17249 (d : σ →₀ ℕ) (r : ℤ) :
    mvpolyCoeffSumDef_22 (MvPolynomial.monomial d r) = r.natAbs := by
  classical
  by_cases h : r = 0 <;> simp [mvpolyCoeffSumDef_22, MvPolynomial.support_monomial, h]

private theorem mvpoly_eq_lem_47 (r : ℤ) :
    mvpolyCoeffSumDef_22 (MvPolynomial.C r : MvPolynomial σ ℤ) = r.natAbs := by
  rw [MvPolynomial.C_apply, aux_lem_17249]

private theorem mvpoly_eq_lem_236 : mvpolyCoeffSumDef_22 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← MvPolynomial.C_1, mvpoly_eq_lem_47]
  rfl

private theorem mvpoly_eq_lem_177 (n : ℕ) : mvpolyCoeffSumDef_22 (n : MvPolynomial σ ℤ) = n := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), mvpoly_eq_lem_47, Int.natAbs_natCast]

private theorem eq_of_mvpoly_lem_107 (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_22 (-P) = mvpolyCoeffSumDef_22 P := by
  simp [mvpolyCoeffSumDef_22, MvPolynomial.support_neg]

private theorem le_of_mvpoly_lem_61 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P * Q) ≤ mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [MvPolynomial.monomial_mul_monomial]
  rw [h]
  refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => sum_le_of_mvpoly_finset_lem_10 _ _).trans_eq ?_
  simp only [aux_lem_17249, Int.natAbs_mul]
  rw [mvpolyCoeffSumDef_22, mvpolyCoeffSumDef_22, Finset.sum_mul_sum]

private theorem prod_le_of_mvpoly_finset_lem_11 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvpolyCoeffSumDef_22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, mvpoly_eq_lem_236]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (le_of_mvpoly_lem_61 _ _).trans (Nat.mul_le_mul_left _ ih)

end norm

section h_step_23961
variable (N : ℕ)

private def auxDef_11681 (j : ℕ) : MvPolynomial (Fin N) ℤ :=
  if h : j < N then MvPolynomial.X ⟨j, h⟩ else if j = N then 1 else 0

private def mvpolyDef_184 (j : ℕ) : MvPolynomial (Fin N) ℤ := if j ≤ N then auxDef_11681 N (N - j) else 0

private def mvpolyFinsetSumDef_12 : ℕ → MvPolynomial (Fin N) ℤ
  | 0 => N
  | m + 1 => -((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvpolyDef_184 N (m + 1) -
      ∑ i ∈ Finset.range m, mvpolyDef_184 N (i + 1) * mvpolyFinsetSumDef_12 (m - i)

private def mvpolySumProdDef_3 (E : ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ f : Fin E → Fin (N + 1),
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * auxDef_11681 N (f t + 1)) *
      mvpolyFinsetSumDef_12 N (∑ t, ((f t : ℕ) + 1))

end h_step_23961

section evaluation
open aux_sym_5167.V.aux_sym_280
variable {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S)

private theorem finset_coeff_lem {k : ℕ} (hk : k ≤ N) :
    (∏ i, (X - C (ε i))).coeff k =
      (-1) ^ (N - k) * (Finset.univ.val.map ε).esymm (N - k) := by
  have h : ∏ i, (X - C (ε i)) = ((Finset.univ.val.map ε).map fun t => X - C t).prod := by
    rw [Multiset.map_map]
    rfl
  rw [h, Multiset.prod_X_sub_C_coeff _ (by simpa using hk)]
  simp

private theorem poly_prod_le_lem : (∏ i, (X - C (ε i))).natDegree ≤ N :=
  (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => natDegree_X_sub_C_le (ε i)).trans (by simp)

private theorem mvpoly_coeff_lem_6 (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (auxDef_11681 N j) =
      (∏ i, (X - C (ε i))).coeff j := by
  unfold auxDef_11681
  split_ifs with h h'
  · simp
  · subst h'
    rw [finset_coeff_lem ε le_rfl]
    simp
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt
      ((poly_prod_le_lem ε).trans_lt (by omega))]

private theorem finset_eq_zero_lem_15 {j : ℕ} (hj : N < j) : (Finset.univ.val.map ε).esymm j = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using hj)]
  simp

private theorem mvpoly_finset_lem (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (mvpolyDef_184 N j) =
      (-1) ^ j * (Finset.univ.val.map ε).esymm j := by
  unfold mvpolyDef_184
  split_ifs with h
  · rw [mvpoly_coeff_lem_6, finset_coeff_lem ε (Nat.sub_le N j), Nat.sub_sub_self h]
  · rw [map_zero, finset_eq_zero_lem_15 ε (by omega), mul_zero]

private theorem finset_sum_mem_lem_2 {M : Type} [AddCommMonoid M] (m : ℕ) (F : ℕ × ℕ → M) :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) with a.1 ∈ Set.Ioo 0 (m + 1), F a =
      ∑ i ∈ Finset.range m, F (i + 1, m - i) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Set.mem_Ioo, lt_self_iff_false, false_and, and_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.mp hi]

private theorem aux_sym_962 (m : ℕ) :
    ∑ i, ε i ^ (m + 1) =
      -((m + 1 : ℕ) : S) * ((-1) ^ (m + 1) * (Finset.univ.val.map ε).esymm (m + 1)) -
        ∑ i ∈ Finset.range m,
          (-1) ^ (i + 1) * (Finset.univ.val.map ε).esymm (i + 1) * ∑ l, ε l ^ (m - i) := by
  have h := congrArg (MvPolynomial.aeval ε)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℤ (m + 1) m.succ_pos)
  rw [finset_sum_mem_lem_2] at h
  simp only [MvPolynomial.psum, map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  rw [h]
  ring

private theorem mvpoly_coeff_lem_11 (k : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (mvpolyFinsetSumDef_12 N k) =
      ∑ i, ε i ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [mvpolyFinsetSumDef_12]
    | succ m =>
      rw [mvpolyFinsetSumDef_12, aux_sym_962 ε m]
      simp only [map_sub, map_mul, map_neg, map_natCast, map_sum, mvpoly_finset_lem]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih (m - i) (by omega)]

private theorem sum_lem_8 (j : Fin N) :
    aux_sym_257 ε j = ∑ n : Fin (N + 1), (((n : ℕ) + 1 : ℕ) : S) *
      (∏ i, (X - C (ε i))).coeff ((n : ℕ) + 1) * ε j ^ ((n : ℕ) + 1) := by
  have hd : (derivative (∏ i, (X - C (ε i)))).natDegree < N + 1 :=
    (natDegree_derivative_le _).trans_lt (by have := poly_prod_le_lem ε; omega)
  rw [aux_sym_257, eval_eq_sum_range' hd, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

private theorem aux_lem_5785 (E : ℕ) : mvpolyCoeffAevalDef_4 E (mvpolySumProdDef_3 N E) := by
  intro S _ ε
  simp only [mvpolySumProdDef_3, map_sum, map_mul, map_prod, map_natCast, mvpoly_coeff_lem_6,
    mvpoly_coeff_lem_11, sum_lem_8, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.prod_const E, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end evaluation

section aux_sym_5639
variable (N : ℕ)

private theorem mvpoly_eq_zero_lem_5 (n : ℕ) : (n : MvPolynomial (Fin N) ℤ).totalDegree = 0 := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin N) ℤ), MvPolynomial.totalDegree_C]

private theorem mvpoly_le_lem_319 (j : ℕ) : (auxDef_11681 N j).totalDegree ≤ 1 := by
  unfold auxDef_11681
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp
  · simp

private theorem aux_le_lem_5250 (j : ℕ) : mvpolyCoeffSumDef_22 (auxDef_11681 N j) ≤ 1 := by
  unfold auxDef_11681
  split_ifs
  · rw [MvPolynomial.X, aux_lem_17249]
    rfl
  · rw [mvpoly_eq_lem_236]
  · simp [mvpolyCoeffSumDef_22]

private theorem mvpoly_le_lem_92 (j : ℕ) : (mvpolyDef_184 N j).totalDegree ≤ 1 := by
  unfold mvpolyDef_184
  split_ifs
  · exact mvpoly_le_lem_319 N _
  · simp

private theorem aux_le_lem_3445 (j : ℕ) : mvpolyCoeffSumDef_22 (mvpolyDef_184 N j) ≤ 1 := by
  unfold mvpolyDef_184
  split_ifs
  · exact aux_le_lem_5250 N _
  · simp [mvpolyCoeffSumDef_22]

private theorem mvpoly_le_lem_56 (k : ℕ) : (mvpolyFinsetSumDef_12 N k).totalDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [mvpolyFinsetSumDef_12, mvpoly_eq_zero_lem_5]
    | succ m =>
      rw [mvpolyFinsetSumDef_12]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg, mvpoly_eq_zero_lem_5]
        have := mvpoly_le_lem_92 N (m + 1)
        omega
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := mvpoly_le_lem_92 N (i + 1)
        have h2 := ih (m - i) (by omega)
        omega

private theorem aux_le_lem_2917 (k : ℕ) :
    mvpolyCoeffSumDef_22 (mvpolyFinsetSumDef_12 N k) ≤ (N + 1) * (k + 1).factorial := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [mvpolyFinsetSumDef_12, mvpoly_eq_lem_177]
    | succ m =>
      have hsum : mvpolyCoeffSumDef_22 (∑ i ∈ Finset.range m, mvpolyDef_184 N (i + 1) * mvpolyFinsetSumDef_12 N (m - i)) ≤
          m * ((N + 1) * (m + 1).factorial) := by
        refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans ((Finset.sum_le_card_nsmul _ _
          ((N + 1) * (m + 1).factorial) fun i hi => ?_).trans (by simp))
        refine (le_of_mvpoly_lem_61 _ _).trans ?_
        calc mvpolyCoeffSumDef_22 (mvpolyDef_184 N (i + 1)) * mvpolyCoeffSumDef_22 (mvpolyFinsetSumDef_12 N (m - i))
            ≤ 1 * ((N + 1) * (m - i + 1).factorial) :=
              Nat.mul_le_mul (aux_le_lem_3445 N _) (ih _ (by omega))
          _ ≤ (N + 1) * (m + 1).factorial := by
              rw [one_mul]
              exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
      have h_step_35130 :
          mvpolyCoeffSumDef_22 (-((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvpolyDef_184 N (m + 1)) ≤ m + 1 := by
        refine (le_of_mvpoly_lem_61 _ _).trans ?_
        rw [eq_of_mvpoly_lem_107, mvpoly_eq_lem_177]
        simpa using Nat.mul_le_mul_left (m + 1) (aux_le_lem_3445 N (m + 1))
      rw [mvpolyFinsetSumDef_12, sub_eq_add_neg]
      refine (le_of_mvpoly_lem_168 _ _).trans ?_
      rw [eq_of_mvpoly_lem_107, Nat.factorial_succ (m + 1)]
      have hf := Nat.self_le_factorial (m + 1)
      generalize (m + 1).factorial = F at hf hsum ⊢
      nlinarith

private theorem mvpoly_sum_le_lem {E : ℕ} (f : Fin E → Fin (N + 1)) :
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * auxDef_11681 N (f t + 1)).totalDegree ≤ E ∧
      mvpolyCoeffSumDef_22 (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * auxDef_11681 N (f t + 1)) ≤
        (N + 1) ^ E ∧ ∑ t, ((f t : ℕ) + 1) ≤ E * (N + 1) := by
  refine ⟨(MvPolynomial.totalDegree_finsetProd _ _).trans ?_,
    (prod_le_of_mvpoly_finset_lem_11 _ _).trans ?_, (Finset.sum_le_card_nsmul _ _ (N + 1) fun t _ => ?_).trans ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [mvpoly_eq_zero_lem_5, zero_add]
    exact mvpoly_le_lem_319 N _
  · refine (Finset.prod_le_pow_card _ _ (N + 1) fun t _ => ?_).trans (by simp)
    refine (le_of_mvpoly_lem_61 _ _).trans ?_
    rw [mvpoly_eq_lem_177]
    have := (f t).isLt
    have := aux_le_lem_5250 N ((f t : ℕ) + 1)
    nlinarith
  · exact Nat.succ_le_of_lt (f t).isLt
  · simp

private theorem mvpoly_le_lem_33 (E : ℕ) :
    (mvpolySumProdDef_3 N E).totalDegree ≤ E + E * (N + 1) := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => ?_)
  obtain ⟨h1, -, h3⟩ := mvpoly_sum_le_lem N f
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := mvpoly_le_lem_56 N (∑ t, ((f t : ℕ) + 1))
  omega

private theorem aux_le_lem_9763 (E : ℕ) :
    mvpolyCoeffSumDef_22 (mvpolySumProdDef_3 N E) ≤
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) := by
  refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans ((Finset.sum_le_card_nsmul _ _
    ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) fun f _ => ?_).trans (by simp))
  obtain ⟨-, h2, h3⟩ := mvpoly_sum_le_lem N f
  refine (le_of_mvpoly_lem_61 _ _).trans (Nat.mul_le_mul h2 ?_)
  exact (aux_le_lem_2917 N _).trans
    (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.succ_le_succ h3)))

private theorem aux_le_lem_974 (N E : ℕ) :
    E + E * (N + 1) ≤ (N + E + 2) ^ 5 ∧
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) ≤
        2 ^ (N + E + 2) ^ 5 := by
  have hN : N + 1 ≤ N + E + 2 := by omega
  have hE : E + 1 ≤ N + E + 2 := by omega
  have hA : (N + 1) * E ≤ (N + E + 2) * (N + E + 2) := Nat.mul_le_mul hN (by omega)
  have hK : E * (N + 1) + 1 ≤ (N + E + 2) * (N + E + 2) := by nlinarith
  have h_step_48209 : (E * (N + 1) + 1) * (E * (N + 1) + 1) ≤
      (N + E + 2) * (N + E + 2) * ((N + E + 2) * (N + E + 2)) := Nat.mul_le_mul hK hK
  generalize hc : N + E + 2 = c at hN hE hA hK h_step_48209 ⊢
  have aux_sym_514 : 2 ≤ c := by omega
  have h_step_11716 : 2 * 2 ≤ c * c := Nat.mul_le_mul aux_sym_514 aux_sym_514
  have hcc : 2 * c ≤ c * c := Nat.mul_le_mul_right c aux_sym_514
  have h_step_20334 : 4 * (c * c) ≤ c * c * (c * c) := Nat.mul_le_mul_right (c * c) h_step_11716
  have h4 : 2 * (c * c) + c ≤ c * c * (c * c) := by linarith
  have h5 : c * c * (c * c) * 2 ≤ c ^ 5 := by
    have : c ^ 5 = c * c * (c * c) * c := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ aux_sym_514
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

private theorem aux_le_lem_9032 (a b : ℕ) : (b + 2) ^ 5 ≤ aux_sym_6031 a b := by
  unfold aux_sym_6031
  calc (b + 2) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 5 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))

private theorem aux_le_lem_9241 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (b : ℕ) : G b ≤ G' b := by
  obtain ⟨⟨hmono, h_step_19720⟩, h_step_256⟩ := h
  have hle : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (h_step_19720 x)
    unfold aux_sym_6031
    exact (by omega : x ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
  have h_step_25556 := hmono.monotone_iterate_of_le_map (hle b)
  calc G b = G^[1] b := rfl
    _ ≤ G^[9] b := h_step_25556 (by norm_num : 1 ≤ 9)
    _ ≤ G' b := h_step_256 b

end aux_sym_5639

theorem AuxNs4522.aux_lem_6105 : AuxNs3273 mvpolyDef_20 := by
  intro a G G' hS N E
  have hG : (N + E + 2) ^ 5 ≤ G' (N + E) :=
    (aux_le_lem_9032 a (N + E)).trans ((hS.1.2 (N + E)).trans (aux_le_lem_9241 hS (N + E)))
  obtain ⟨aux_sym_8921, hnorm⟩ := aux_le_lem_974 N E
  refine ⟨mvpolySumProdDef_3 N E, ⟨?_, ?_⟩, aux_lem_5785 E⟩
  · exact (mvpoly_le_lem_33 N E).trans (aux_sym_8921.trans hG)
  · exact (aux_le_lem_9763 N E).trans
      (hnorm.trans (Nat.pow_le_pow_right (by norm_num) hG))

end aux_sym_5167.V.AuxNs391
