module

public import Proofs.MvPolynomial.MvpolyIdealPrime

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

namespace AuxNs2550

private def auxDef_7197 (n : ℕ) (e : List ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => e.getD i 0

private lemma eq_of_list_lem_80 (n : ℕ) (e : List ℕ) (i : Fin n) : auxDef_7197 n e i = e.getD i 0 := rfl

private lemma prod_eq_of_list_lem_11 (n : ℕ) (t : List ℕ × ℤ) :
    C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0 = monomial (auxDef_7197 n t.1) t.2 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  rfl

private lemma aux_eq_zero_lem_850 (n : ℕ) : aux_sym_131 n [] = 0 := by simp [aux_sym_131]

private lemma prod_eq_of_list_lem_15 (n : ℕ) (t : List ℕ × ℤ) (c : AuxNs2550) :
    aux_sym_131 n (t :: c) = C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0 + aux_sym_131 n c := by
  simp only [aux_sym_131, List.map_cons, List.sum_cons]

private lemma eq_of_list_lem_101 (n : ℕ) (t : List ℕ × ℤ) (c : AuxNs2550) :
    aux_sym_131 n (t :: c) = monomial (auxDef_7197 n t.1) t.2 + aux_sym_131 n c := by
  rw [prod_eq_of_list_lem_15, prod_eq_of_list_lem_11]

private lemma aux_eq_lem_3240 (n : ℕ) (p q : AuxNs2550) :
    aux_sym_131 n (p ++ q) = aux_sym_131 n p + aux_sym_131 n q := by
  simp [aux_sym_131]

private lemma list_lt_lem_10 (m i : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).getD i 0 = if i < m then f i else 0 := by
  by_cases h : i < m <;> simp [List.getD_eq_getElem?_getD, h]

private lemma list_eq_lem_29 (i j : ℕ) :
    (List.replicate i 0 ++ [1]).getD j 0 = if j = i then 1 else 0 := by
  rcases lt_trichotomy j i with h | rfl | h
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_replicate (x := 0) h]
    simp [h.ne]
  · rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    simp [h.ne']

private lemma lt_of_list_lem_4 (e : List ℕ) (n j : ℕ) :
    (e.take n).getD j 0 = if j < n then e.getD j 0 else 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> simp

private lemma eq_of_list_lem_91 (e f : List ℕ) (i : ℕ) :
    (listDef_41 e f).getD i 0 = e.getD i 0 + f.getD i 0 := by
  unfold listDef_41
  rw [list_lt_lem_10]
  split_ifs with h
  · rfl
  · simp only [lt_max_iff, not_or, not_lt] at h
    rw [List.getD_eq_default _ _ h.1, List.getD_eq_default _ _ h.2]

private lemma eq_of_list_lem_7 (n : ℕ) (e f : List ℕ) :
    auxDef_7197 n (listDef_41 e f) = auxDef_7197 n e + auxDef_7197 n f := by
  ext i
  rw [Finsupp.add_apply, eq_of_list_lem_80, eq_of_list_lem_80, eq_of_list_lem_80, eq_of_list_lem_91]

private lemma finsupp_list_eq_lem (n i : ℕ) (hi : i < n) :
    auxDef_7197 n (List.replicate i 0 ++ [1]) = Finsupp.single ⟨i, hi⟩ 1 := by
  ext j
  rw [eq_of_list_lem_80, list_eq_lem_29, Finsupp.single_apply]
  simp [Fin.ext_iff, eq_comm]

private lemma aux_eq_lem_7614 (n : ℕ) (p q : AuxNs2550) :
    (add p q).aux_sym_131 n = p.aux_sym_131 n + q.aux_sym_131 n :=
  aux_eq_lem_3240 n p q

private lemma aux_eq_lem_15096 (n : ℕ) (p : AuxNs2550) : (aux_sym_191 p).aux_sym_131 n = -p.aux_sym_131 n := by
  induction p with
  | nil => simp [aux_sym_191, aux_eq_zero_lem_850]
  | cons t p ih =>
    have : aux_sym_191 (t :: p) = (t.1, -t.2) :: aux_sym_191 p := rfl
    rw [this, eq_of_list_lem_101, ih, eq_of_list_lem_101, neg_add, map_neg]

private lemma aux_eq_lem_2790 (n : ℕ) (p q : AuxNs2550) :
    (aux_sym_60 p q).aux_sym_131 n = p.aux_sym_131 n - q.aux_sym_131 n := by
  rw [aux_sym_60, aux_eq_lem_7614, aux_eq_lem_15096, sub_eq_add_neg]

private lemma of_list_lem_35 (n : ℕ) (s : List ℕ × ℤ) (q : AuxNs2550) :
    aux_sym_131 n (q.map fun t => (listDef_41 s.1 t.1, s.2 * t.2)) =
      monomial (auxDef_7197 n s.1) s.2 * aux_sym_131 n q := by
  induction q with
  | nil => simp [aux_eq_zero_lem_850]
  | cons t q ih =>
    rw [List.map_cons, eq_of_list_lem_101, eq_of_list_lem_101, ih, mul_add, monomial_mul_monomial, eq_of_list_lem_7]

private lemma aux_eq_lem_16608 (n : ℕ) (p q : AuxNs2550) :
    (mul p q).aux_sym_131 n = p.aux_sym_131 n * q.aux_sym_131 n := by
  induction p with
  | nil => simp [mul, aux_eq_zero_lem_850]
  | cons s p ih =>
    rw [mul, List.flatMap_cons, aux_eq_lem_3240, ← mul, ih, of_list_lem_35, eq_of_list_lem_101, add_mul]

private lemma aux_eq_lem_8160 (n : ℕ) (a : ℤ) : (const a).aux_sym_131 n = C a := by
  simp [const, aux_sym_131]

private lemma aux_eq_lem_7799 (n : ℕ) (p : AuxNs2550) (k : ℕ) : (pow p k).aux_sym_131 n = p.aux_sym_131 n ^ k := by
  induction k with
  | zero => simp [pow, aux_eq_lem_8160]
  | succ k ih => rw [pow, aux_eq_lem_16608, ih, pow_succ']

private lemma aux_eq_lem_2340 (n i : ℕ) (hi : i < n) : (aux_sym_353 i).aux_sym_131 n = X ⟨i, hi⟩ := by
  rw [aux_sym_353, eq_of_list_lem_101, aux_eq_zero_lem_850, add_zero, finsupp_list_eq_lem n i hi]
  rfl


private lemma finsupp_list_eq_lem_2 (n i : ℕ) (hi : i < n) (e : List ℕ) :
    auxDef_7197 n ((List.range (max e.length (i + 1))).map
      (fun j => if j = i then e.getD j 0 - 1 else e.getD j 0)) =
      auxDef_7197 n e - Finsupp.single ⟨i, hi⟩ 1 := by
  ext j
  rw [eq_of_list_lem_80, list_lt_lem_10, Finsupp.tsub_apply, eq_of_list_lem_80, Finsupp.single_apply]
  have key : (⟨i, hi⟩ : Fin n) = j ↔ (j : ℕ) = i := by rw [Fin.ext_iff, eq_comm]
  simp only [key]
  by_cases hj : (j : ℕ) = i
  · simp [hj]
  · split_ifs with hl
    · simp
    · simp only [lt_max_iff, not_or, not_lt] at hl
      rw [List.getD_eq_default _ _ hl.1]
      simp

private lemma mvpoly_eq_lem_208 (n i : ℕ) (hi : i < n) (p : AuxNs2550) :
    (AuxNs2550.aux_decl_121 i p).aux_sym_131 n = MvPolynomial.pderiv ⟨i, hi⟩ (p.aux_sym_131 n) := by
  induction p with
  | nil => simp [AuxNs2550.aux_decl_121, aux_eq_zero_lem_850]
  | cons t p ih =>
    rw [AuxNs2550.aux_decl_121, List.map_cons, ← AuxNs2550.aux_decl_121, eq_of_list_lem_101, eq_of_list_lem_101, map_add, ih,
      MvPolynomial.pderiv_monomial, finsupp_list_eq_lem_2 n i hi]
    rfl

private lemma aux_eq_lem_5143 (n : ℕ) (p : AuxNs2550) :
    (trunc n p).aux_sym_131 (n + 1) = rename Fin.castSucc (p.aux_sym_131 n) := by
  induction p with
  | nil => simp [trunc, aux_eq_zero_lem_850]
  | cons t p ih =>
    rw [trunc, List.map_cons, ← trunc, prod_eq_of_list_lem_15, prod_eq_of_list_lem_15, ih, map_add]
    congr 1
    rw [Fin.prod_univ_castSucc]
    simp only [lt_of_list_lem_4, Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_irrefl,
      ite_false, pow_zero, mul_one, map_mul, rename_C, map_prod, map_pow, rename_X]

private lemma list_prod_eq_lem_2 (n i : ℕ) (hi : i < n) (a : ℤ) :
    C a * ∏ j : Fin n, X j ^ (List.replicate i 0 ++ [1]).getD j 0 = C a * X ⟨i, hi⟩ := by
  have h := prod_eq_of_list_lem_11 n (List.replicate i 0 ++ [1], a)
  simp only at h
  rw [h, finsupp_list_eq_lem n i hi, C_mul_X_eq_monomial]

private lemma sum_eq_of_list_lem_12 (n : ℕ) (lam : List ℤ) (h : lam.length = n) :
    (aux_decl_186 lam).aux_sym_131 n = ∑ l : Fin n, C (lam.getD l 0) * X l := by
  subst h
  rw [aux_decl_186, ← List.map_coe_finRange_eq_range, List.map_map, Fin.sum_univ_def]
  unfold aux_sym_131
  rw [List.map_map]
  apply congrArg
  apply List.map_congr_left
  intro l _
  exact list_prod_eq_lem_2 _ _ l.2 _

private lemma aeval_sum_of_list_lem (n : ℕ) (lam : List ℤ) (p : AuxNs2550) (h : lam.length = n) :
    (listDef_36 n lam p).aux_sym_131 n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.aux_sym_131 (n + 1)) := by
  induction p with
  | nil => simp [listDef_36, aux_eq_zero_lem_850]
  | cons t p ih =>
    rw [listDef_36, List.flatMap_cons, aux_eq_lem_3240, ← listDef_36, ih, aux_eq_lem_16608, aux_eq_lem_7799,
      sum_eq_of_list_lem_12 n lam h, prod_eq_of_list_lem_15, aux_eq_zero_lem_850, add_zero, prod_eq_of_list_lem_15, map_add]
    congr 1
    rw [Fin.prod_univ_castSucc]
    simp only [lt_of_list_lem_4, Fin.is_lt, ite_true, Fin.val_castSucc, Fin.val_last, map_mul, aeval_C,
      map_prod, map_pow, aeval_X, Fin.lastCases_castSucc, Fin.lastCases_last, algebraMap_eq]
    rw [mul_assoc]

private lemma sum_eq_of_list_lem_10 (n : ℕ) (l : List (AuxNs2550 × AuxNs2550)) :
    (aux_decl_468 l).aux_sym_131 n = (l.map fun x => x.1.aux_sym_131 n * x.2.aux_sym_131 n).sum := by
  induction l with
  | nil => simp [aux_decl_468, aux_eq_zero_lem_850]
  | cons x l ih =>
    have : aux_decl_468 (x :: l) = add (mul x.1 x.2) (aux_decl_468 l) := rfl
    rw [this, aux_eq_lem_7614, aux_eq_lem_16608, ih, List.map_cons, List.sum_cons]


private lemma coeff_eq_of_list_lem_2 (n : ℕ) (t : List ℕ × ℤ) (c : AuxNs2550) (m : Fin n →₀ ℕ) :
    (aux_sym_131 n (t :: c)).coeff m = (if auxDef_7197 n t.1 = m then t.2 else 0) + (aux_sym_131 n c).coeff m := by
  rw [eq_of_list_lem_101]
  simp [coeff_monomial]

private lemma list_iff_lem_10 (n : ℕ) (e f : List ℕ) :
    ((List.range n).all fun i => e.getD i 0 == f.getD i 0) = true ↔
      auxDef_7197 n e = auxDef_7197 n f := by
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq, Finsupp.ext_iff, eq_of_list_lem_80]
  exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩

private lemma coeff_eq_of_list_lem (n : ℕ) (c : AuxNs2550) (e : List ℕ) :
    auxDef_1910 n c e = (aux_sym_131 n c).coeff (auxDef_7197 n e) := by
  induction c with
  | nil => simp [auxDef_1910, aux_eq_zero_lem_850]
  | cons t c ih =>
    rw [coeff_eq_of_list_lem_2, ← ih]
    unfold auxDef_1910
    rw [List.filter_cons]
    by_cases h : auxDef_7197 n t.1 = auxDef_7197 n e
    · simp only [list_iff_lem_10, h, ↓reduceIte, List.map_cons, List.sum_cons]
    · simp only [list_iff_lem_10, h, ↓reduceIte, zero_add]

private lemma of_coeff_lem_10 (n : ℕ) (c : AuxNs2550) (m : Fin n →₀ ℕ)
    (h : (aux_sym_131 n c).coeff m ≠ 0) : ∃ t ∈ c, auxDef_7197 n t.1 = m := by
  induction c with
  | nil => simp [aux_eq_zero_lem_850] at h
  | cons t c ih =>
    rw [coeff_eq_of_list_lem_2] at h
    by_cases ht : auxDef_7197 n t.1 = m
    · exact ⟨t, List.mem_cons_self, ht⟩
    · simp only [ht, ↓reduceIte, zero_add] at h
      obtain ⟨s, hs, e⟩ := ih h
      exact ⟨s, List.mem_cons_of_mem _ hs, e⟩

private lemma aux_iff_lem_1732 (n : ℕ) (p q : AuxNs2550) : auxDef_6451 n p q = true ↔ p.aux_sym_131 n = q.aux_sym_131 n := by
  unfold auxDef_6451
  rw [List.all_eq_true]
  simp only [beq_iff_eq, coeff_eq_of_list_lem]
  constructor
  · intro h
    ext m
    by_contra aux_sym_8036
    have aux_sym_6598 : (aux_sym_131 n p).coeff m ≠ 0 ∨ (aux_sym_131 n q).coeff m ≠ 0 := by
      by_contra h'
      push Not at h'
      exact aux_sym_8036 (h'.1.trans h'.2.symm)
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ p ++ q, auxDef_7197 n t.1 = m := by
      rcases aux_sym_6598 with h1 | h1
      · obtain ⟨t, ht, e⟩ := of_coeff_lem_10 n p m h1
        exact ⟨t, List.mem_append_left _ ht, e⟩
      · obtain ⟨t, ht, e⟩ := of_coeff_lem_10 n q m h1
        exact ⟨t, List.mem_append_right _ ht, e⟩
    exact aux_sym_8036 (h t ht)
  · intro h t _
    rw [h]

private lemma aux_eq_lem_837 (n : ℕ) (ok : ℕ → Bool) (p : AuxNs2550) (h : listDef_14 n ok p = true) :
    ∀ v ∈ (p.aux_sym_131 n).vars, ok v = true := by
  intro v aux_sym_6589
  rw [mem_vars_iff_mem_support] at aux_sym_6589
  obtain ⟨d, hd, h_step_35170⟩ := aux_sym_6589
  obtain ⟨t, ht, rfl⟩ := of_coeff_lem_10 n p d (mem_support_iff.1 hd)
  unfold listDef_14 at h
  rw [List.all_eq_true] at h
  have h1 := h t ht
  rw [List.all_eq_true] at h1
  have h2 := h1 v (List.mem_range.2 v.2)
  rw [Finsupp.mem_support_iff, eq_of_list_lem_80] at h_step_35170
  rw [Bool.or_eq_true, beq_iff_eq] at h2
  exact h2.resolve_right h_step_35170

private lemma aux_lt_lem_1091 (n : ℕ) (i : Fin n) (d : ℕ) (p : AuxNs2550) (hd : 0 < d)
    (h : ∀ t ∈ p, t.1.getD i 0 < d) : (p.aux_sym_131 n).degreeOf i < d := by
  rw [degreeOf_lt_iff hd]
  intro m hm
  obtain ⟨t, ht, rfl⟩ := of_coeff_lem_10 n p m (mem_support_iff.1 hm)
  exact h t ht

private lemma sum_eq_of_list_lem_6 (e : List ℕ) (n : ℕ) : (e.take n).sum = ∑ i : Fin n, e.getD i 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.take_add_one, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, List.getD_eq_getElem?_getD]
    cases e[n]? <;> simp

private lemma mvpoly_le_lem_244 (n : ℕ) (p : AuxNs2550) :
    (p.aux_sym_131 n).totalDegree ≤ size n p := by
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  obtain ⟨t, ht, rfl⟩ := of_coeff_lem_10 n p m (mem_support_iff.1 hm)
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [eq_of_list_lem_80]
  rw [← sum_eq_of_list_lem_6]
  unfold size
  exact le_trans (Nat.le_add_right _ _) (List.le_sum_of_mem (List.mem_map_of_mem ht))

private lemma coeff_le_lem_47 (n : ℕ) (p : AuxNs2550) (a : Fin n →₀ ℕ) :
    |(p.aux_sym_131 n).coeff a| ≤ size n p := by
  induction p with
  | nil => simp [aux_eq_zero_lem_850, size]
  | cons t p ih =>
    have hs : size n (t :: p) = (t.1.take n).sum + t.2.natAbs + size n p := by
      simp only [size, List.map_cons, List.sum_cons]
    rw [coeff_eq_of_list_lem_2, hs, Nat.cast_add, Nat.cast_add]
    have h1 : |(if auxDef_7197 n t.1 = a then t.2 else 0)| ≤ (t.2.natAbs : ℤ) := by
      split_ifs
      · exact (Int.abs_eq_natAbs _).le
      · simp
    have h2 : (0 : ℤ) ≤ ((t.1.take n).sum : ℕ) := Nat.cast_nonneg _
    have h3 := abs_add_le (if auxDef_7197 n t.1 = a then t.2 else 0) ((aux_sym_131 n p).coeff a)
    linarith

end AuxNs2550

open AuxNs2550 in
theorem aux_lem_2635 : AuxNs6066 :=
  ⟨aux_eq_lem_7614, aux_eq_lem_2790, aux_eq_lem_16608, aux_eq_lem_7799, aux_eq_lem_8160, aux_eq_lem_2340, mvpoly_eq_lem_208,
    fun n lam p h => aeval_sum_of_list_lem n lam p h, aux_eq_lem_5143, sum_eq_of_list_lem_10, aux_iff_lem_1732,
    aux_eq_lem_837, fun n p => ⟨mvpoly_le_lem_244 n p, coeff_le_lem_47 n p⟩,
    fun n i d p hd h => aux_lt_lem_1091 n i d p hd h⟩

end aux_sym_5167.aux_sym_6953
