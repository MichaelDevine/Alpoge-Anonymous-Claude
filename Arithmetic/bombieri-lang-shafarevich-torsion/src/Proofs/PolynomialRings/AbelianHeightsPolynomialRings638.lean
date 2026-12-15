module

public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsNs810

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

namespace PolynomialRingsNs810

private def polynomialRingsDef_638 (n : ℕ) (e : List ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => e.getD i 0

private lemma prod_eq_lem_270 (n : ℕ) (e : List ℕ) (i : Fin n) : polynomialRingsDef_638 n e i = e.getD i 0 := rfl

private lemma polynomial_rings_eq_of_prod_lem_4 (n : ℕ) (t : List ℕ × ℤ) :
    C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0 = monomial (polynomialRingsDef_638 n t.1) t.2 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  rfl

private lemma prod_eq_zero_lem_2 (n : ℕ) : mvpolyPolyProdDef n [] = 0 := by simp [mvpolyPolyProdDef]

private lemma polynomial_rings_prop_of_prod_lem_16 (n : ℕ) (t : List ℕ × ℤ) (c : PolynomialRingsNs810) :
    mvpolyPolyProdDef n (t :: c) = C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0 + mvpolyPolyProdDef n c := by
  simp only [mvpolyPolyProdDef, List.map_cons, List.sum_cons]

private lemma polynomial_rings_eq_lem_4704 (n : ℕ) (t : List ℕ × ℤ) (c : PolynomialRingsNs810) :
    mvpolyPolyProdDef n (t :: c) = monomial (polynomialRingsDef_638 n t.1) t.2 + mvpolyPolyProdDef n c := by
  rw [polynomial_rings_prop_of_prod_lem_16, polynomial_rings_eq_of_prod_lem_4]

private lemma polynomial_rings_eq_lem_1330 (n : ℕ) (p q : PolynomialRingsNs810) :
    mvpolyPolyProdDef n (p ++ q) = mvpolyPolyProdDef n p + mvpolyPolyProdDef n q := by
  simp [mvpolyPolyProdDef]

private lemma polynomial_rings_lt_lem_182 (m i : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).getD i 0 = if i < m then f i else 0 := by
  by_cases h : i < m <;> simp [List.getD_eq_getElem?_getD, h]

private lemma polynomial_rings_eq_lem_4884 (i j : ℕ) :
    (List.replicate i 0 ++ [1]).getD j 0 = if j = i then 1 else 0 := by
  rcases lt_trichotomy j i with h | rfl | h
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_replicate (x := 0) h]
    simp [h.ne]
  · rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    simp [h.ne']

private lemma polynomial_rings_lt_lem_124 (e : List ℕ) (n j : ℕ) :
    (e.take n).getD j 0 = if j < n then e.getD j 0 else 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> simp

private lemma polynomial_rings_eq_lem_4192 (e f : List ℕ) (i : ℕ) :
    (polynomialRingsDef_554 e f).getD i 0 = e.getD i 0 + f.getD i 0 := by
  unfold polynomialRingsDef_554
  rw [polynomial_rings_lt_lem_182]
  split_ifs with h
  · rfl
  · simp only [lt_max_iff, not_or, not_lt] at h
    rw [List.getD_eq_default _ _ h.1, List.getD_eq_default _ _ h.2]

private lemma polynomial_rings_eq_lem_300 (n : ℕ) (e f : List ℕ) :
    polynomialRingsDef_638 n (polynomialRingsDef_554 e f) = polynomialRingsDef_638 n e + polynomialRingsDef_638 n f := by
  ext i
  rw [Finsupp.add_apply, prod_eq_lem_270, prod_eq_lem_270, prod_eq_lem_270, polynomial_rings_eq_lem_4192]

private lemma polynomial_rings_eq_lem_2110 (n i : ℕ) (hi : i < n) :
    polynomialRingsDef_638 n (List.replicate i 0 ++ [1]) = Finsupp.single ⟨i, hi⟩ 1 := by
  ext j
  rw [prod_eq_lem_270, polynomial_rings_eq_lem_4884, Finsupp.single_apply]
  simp [Fin.ext_iff, eq_comm]

private lemma polynomial_rings_eq_lem_3380 (n : ℕ) (p q : PolynomialRingsNs810) :
    (add p q).mvpolyPolyProdDef n = p.mvpolyPolyProdDef n + q.mvpolyPolyProdDef n :=
  polynomial_rings_eq_lem_1330 n p q

private lemma abs_eq_lem_1404 (n : ℕ) (p : PolynomialRingsNs810) : (mvpoly_poly_eq_lem_14 p).mvpolyPolyProdDef n = -p.mvpolyPolyProdDef n := by
  induction p with
  | nil => simp [mvpoly_poly_eq_lem_14, prod_eq_zero_lem_2]
  | cons t p ih =>
    have : mvpoly_poly_eq_lem_14 (t :: p) = (t.1, -t.2) :: mvpoly_poly_eq_lem_14 p := rfl
    rw [this, polynomial_rings_eq_lem_4704, ih, polynomial_rings_eq_lem_4704, neg_add, map_neg]

private lemma polynomial_rings_eq_lem_1106 (n : ℕ) (p q : PolynomialRingsNs810) :
    (core_arithmetic_prop_lem_12 p q).mvpolyPolyProdDef n = p.mvpolyPolyProdDef n - q.mvpolyPolyProdDef n := by
  rw [core_arithmetic_prop_lem_12, polynomial_rings_eq_lem_3380, abs_eq_lem_1404, sub_eq_add_neg]

private lemma polynomial_rings_eq_lem_4022 (n : ℕ) (s : List ℕ × ℤ) (q : PolynomialRingsNs810) :
    mvpolyPolyProdDef n (q.map fun t => (polynomialRingsDef_554 s.1 t.1, s.2 * t.2)) =
      monomial (polynomialRingsDef_638 n s.1) s.2 * mvpolyPolyProdDef n q := by
  induction q with
  | nil => simp [prod_eq_zero_lem_2]
  | cons t q ih =>
    rw [List.map_cons, polynomial_rings_eq_lem_4704, polynomial_rings_eq_lem_4704, ih, mul_add, monomial_mul_monomial, polynomial_rings_eq_lem_300]

private lemma polynomial_rings_eq_lem_7426 (n : ℕ) (p q : PolynomialRingsNs810) :
    (mul p q).mvpolyPolyProdDef n = p.mvpolyPolyProdDef n * q.mvpolyPolyProdDef n := by
  induction p with
  | nil => simp [mul, prod_eq_zero_lem_2]
  | cons s p ih =>
    rw [mul, List.flatMap_cons, polynomial_rings_eq_lem_1330, ← mul, ih, polynomial_rings_eq_lem_4022, polynomial_rings_eq_lem_4704, add_mul]

private lemma polynomial_rings_eq_lem_3662 (n : ℕ) (a : ℤ) : (const a).mvpolyPolyProdDef n = C a := by
  simp [const, mvpolyPolyProdDef]

private lemma abs_lt_lem_238 (n : ℕ) (p : PolynomialRingsNs810) (k : ℕ) : (pow p k).mvpolyPolyProdDef n = p.mvpolyPolyProdDef n ^ k := by
  induction k with
  | zero => simp [pow, polynomial_rings_eq_lem_3662]
  | succ k ih => rw [pow, polynomial_rings_eq_lem_7426, ih, pow_succ']

private lemma polynomial_rings_lt_lem_32 (n i : ℕ) (hi : i < n) : (polynomialRingsDef_42 i).mvpolyPolyProdDef n = X ⟨i, hi⟩ := by
  rw [polynomialRingsDef_42, polynomial_rings_eq_lem_4704, prod_eq_zero_lem_2, add_zero, polynomial_rings_eq_lem_2110 n i hi]
  rfl


private lemma polynomial_rings_eq_lem_6024 (n i : ℕ) (hi : i < n) (e : List ℕ) :
    polynomialRingsDef_638 n ((List.range (max e.length (i + 1))).map
      (fun j => if j = i then e.getD j 0 - 1 else e.getD j 0)) =
      polynomialRingsDef_638 n e - Finsupp.single ⟨i, hi⟩ 1 := by
  ext j
  rw [prod_eq_lem_270, polynomial_rings_lt_lem_182, Finsupp.tsub_apply, prod_eq_lem_270, Finsupp.single_apply]
  have key : (⟨i, hi⟩ : Fin n) = j ↔ (j : ℕ) = i := by rw [Fin.ext_iff, eq_comm]
  simp only [key]
  by_cases hj : (j : ℕ) = i
  · simp [hj]
  · split_ifs with hl
    · simp
    · simp only [lt_max_iff, not_or, not_lt] at hl
      rw [List.getD_eq_default _ _ hl.1]
      simp

private lemma deriv_eq_of_mvpoly_poly_lem_198 (n i : ℕ) (hi : i < n) (p : PolynomialRingsNs810) :
    (PolynomialRingsNs810.mvpoly_poly_eq_of_computable_lem i p).mvpolyPolyProdDef n = MvPolynomial.pderiv ⟨i, hi⟩ (p.mvpolyPolyProdDef n) := by
  induction p with
  | nil => simp [PolynomialRingsNs810.mvpoly_poly_eq_of_computable_lem, prod_eq_zero_lem_2]
  | cons t p ih =>
    rw [PolynomialRingsNs810.mvpoly_poly_eq_of_computable_lem, List.map_cons, ← PolynomialRingsNs810.mvpoly_poly_eq_of_computable_lem, polynomial_rings_eq_lem_4704, polynomial_rings_eq_lem_4704, map_add, ih,
      MvPolynomial.pderiv_monomial, polynomial_rings_eq_lem_6024 n i hi]
    rfl

private lemma polynomial_rings_eq_lem_2234 (n : ℕ) (p : PolynomialRingsNs810) :
    (trunc n p).mvpolyPolyProdDef (n + 1) = rename Fin.castSucc (p.mvpolyPolyProdDef n) := by
  induction p with
  | nil => simp [trunc, prod_eq_zero_lem_2]
  | cons t p ih =>
    rw [trunc, List.map_cons, ← trunc, polynomial_rings_prop_of_prod_lem_16, polynomial_rings_prop_of_prod_lem_16, ih, map_add]
    congr 1
    rw [Fin.prod_univ_castSucc]
    simp only [polynomial_rings_lt_lem_124, Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_irrefl,
      ite_false, pow_zero, mul_one, map_mul, rename_C, map_prod, map_pow, rename_X]

private lemma polynomial_rings_eq_of_prod_lem_2 (n i : ℕ) (hi : i < n) (a : ℤ) :
    C a * ∏ j : Fin n, X j ^ (List.replicate i 0 ++ [1]).getD j 0 = C a * X ⟨i, hi⟩ := by
  have h := polynomial_rings_eq_of_prod_lem_4 n (List.replicate i 0 ++ [1], a)
  simp only at h
  rw [h, polynomial_rings_eq_lem_2110 n i hi, C_mul_X_eq_monomial]

private lemma polynomial_rings_prop_of_sum_lem_30 (n : ℕ) (lam : List ℤ) (h : lam.length = n) :
    (polynomialRingsDef_18 lam).mvpolyPolyProdDef n = ∑ l : Fin n, C (lam.getD l 0) * X l := by
  subst h
  rw [polynomialRingsDef_18, ← List.map_coe_finRange_eq_range, List.map_map, Fin.sum_univ_def]
  unfold mvpolyPolyProdDef
  rw [List.map_map]
  apply congrArg
  apply List.map_congr_left
  intro l _
  exact polynomial_rings_eq_of_prod_lem_2 _ _ l.2 _

private lemma sum_eq_lem_1904 (n : ℕ) (lam : List ℤ) (p : PolynomialRingsNs810) (h : lam.length = n) :
    (polynomialRingsDef_478 n lam p).mvpolyPolyProdDef n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.mvpolyPolyProdDef (n + 1)) := by
  induction p with
  | nil => simp [polynomialRingsDef_478, prod_eq_zero_lem_2]
  | cons t p ih =>
    rw [polynomialRingsDef_478, List.flatMap_cons, polynomial_rings_eq_lem_1330, ← polynomialRingsDef_478, ih, polynomial_rings_eq_lem_7426, abs_lt_lem_238,
      polynomial_rings_prop_of_sum_lem_30 n lam h, polynomial_rings_prop_of_prod_lem_16, prod_eq_zero_lem_2, add_zero, polynomial_rings_prop_of_prod_lem_16, map_add]
    congr 1
    rw [Fin.prod_univ_castSucc]
    simp only [polynomial_rings_lt_lem_124, Fin.is_lt, ite_true, Fin.val_castSucc, Fin.val_last, map_mul, aeval_C,
      map_prod, map_pow, aeval_X, Fin.lastCases_castSucc, Fin.lastCases_last, algebraMap_eq]
    rw [mul_assoc]

private lemma polynomial_rings_eq_lem_3056 (n : ℕ) (l : List (PolynomialRingsNs810 × PolynomialRingsNs810)) :
    (polynomialRingsDef_58 l).mvpolyPolyProdDef n = (l.map fun x => x.1.mvpolyPolyProdDef n * x.2.mvpolyPolyProdDef n).sum := by
  induction l with
  | nil => simp [polynomialRingsDef_58, prod_eq_zero_lem_2]
  | cons x l ih =>
    have : polynomialRingsDef_58 (x :: l) = add (mul x.1 x.2) (polynomialRingsDef_58 l) := rfl
    rw [this, polynomial_rings_eq_lem_3380, polynomial_rings_eq_lem_7426, ih, List.map_cons, List.sum_cons]


private lemma coeff_eq_lem_780 (n : ℕ) (t : List ℕ × ℤ) (c : PolynomialRingsNs810) (m : Fin n →₀ ℕ) :
    (mvpolyPolyProdDef n (t :: c)).coeff m = (if polynomialRingsDef_638 n t.1 = m then t.2 else 0) + (mvpolyPolyProdDef n c).coeff m := by
  rw [polynomial_rings_eq_lem_4704]
  simp [coeff_monomial]

private lemma polynomial_rings_iff_lem_350 (n : ℕ) (e f : List ℕ) :
    ((List.range n).all fun i => e.getD i 0 == f.getD i 0) = true ↔
      polynomialRingsDef_638 n e = polynomialRingsDef_638 n f := by
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq, Finsupp.ext_iff, prod_eq_lem_270]
  exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩

private lemma coeff_eq_lem_26 (n : ℕ) (c : PolynomialRingsNs810) (e : List ℕ) :
    polynomialRingsDef_182 n c e = (mvpolyPolyProdDef n c).coeff (polynomialRingsDef_638 n e) := by
  induction c with
  | nil => simp [polynomialRingsDef_182, prod_eq_zero_lem_2]
  | cons t c ih =>
    rw [coeff_eq_lem_780, ← ih]
    unfold polynomialRingsDef_182
    rw [List.filter_cons]
    by_cases h : polynomialRingsDef_638 n t.1 = polynomialRingsDef_638 n e
    · simp only [polynomial_rings_iff_lem_350, h, ↓reduceIte, List.map_cons, List.sum_cons]
    · simp only [polynomial_rings_iff_lem_350, h, ↓reduceIte, zero_add]

private lemma polynomial_rings_exists_of_coeff_lem_4 (n : ℕ) (c : PolynomialRingsNs810) (m : Fin n →₀ ℕ)
    (h : (mvpolyPolyProdDef n c).coeff m ≠ 0) : ∃ t ∈ c, polynomialRingsDef_638 n t.1 = m := by
  induction c with
  | nil => simp [prod_eq_zero_lem_2] at h
  | cons t c ih =>
    rw [coeff_eq_lem_780] at h
    by_cases ht : polynomialRingsDef_638 n t.1 = m
    · exact ⟨t, List.mem_cons_self, ht⟩
    · simp only [ht, ↓reduceIte, zero_add] at h
      obtain ⟨s, hs, e⟩ := ih h
      exact ⟨s, List.mem_cons_of_mem _ hs, e⟩

private lemma coeff_iff_lem_82 (n : ℕ) (p q : PolynomialRingsNs810) : polynomialRingsDef_572 n p q = true ↔ p.mvpolyPolyProdDef n = q.mvpolyPolyProdDef n := by
  unfold polynomialRingsDef_572
  rw [List.all_eq_true]
  simp only [beq_iff_eq, coeff_eq_lem_26]
  constructor
  · intro h
    ext m
    by_contra coeff_ne_zero_of_val_lem
    have matrix_eq_of_mvpoly_poly_lem_14 : (mvpolyPolyProdDef n p).coeff m ≠ 0 ∨ (mvpolyPolyProdDef n q).coeff m ≠ 0 := by
      by_contra h'
      push Not at h'
      exact coeff_ne_zero_of_val_lem (h'.1.trans h'.2.symm)
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ p ++ q, polynomialRingsDef_638 n t.1 = m := by
      rcases matrix_eq_of_mvpoly_poly_lem_14 with h1 | h1
      · obtain ⟨t, ht, e⟩ := polynomial_rings_exists_of_coeff_lem_4 n p m h1
        exact ⟨t, List.mem_append_left _ ht, e⟩
      · obtain ⟨t, ht, e⟩ := polynomial_rings_exists_of_coeff_lem_4 n q m h1
        exact ⟨t, List.mem_append_right _ ht, e⟩
    exact coeff_ne_zero_of_val_lem (h t ht)
  · intro h t _
    rw [h]

private lemma polynomial_rings_mem_lem_30 (n : ℕ) (ok : ℕ → Bool) (p : PolynomialRingsNs810) (h : absDef_58 n ok p = true) :
    ∀ v ∈ (p.mvpolyPolyProdDef n).vars, ok v = true := by
  intro v core_arithmetic_eq_lem_15176
  rw [mem_vars_iff_mem_support] at core_arithmetic_eq_lem_15176
  obtain ⟨d, hd, h_eq_hyp_6104⟩ := core_arithmetic_eq_lem_15176
  obtain ⟨t, ht, rfl⟩ := polynomial_rings_exists_of_coeff_lem_4 n p d (mem_support_iff.1 hd)
  unfold absDef_58 at h
  rw [List.all_eq_true] at h
  have h1 := h t ht
  rw [List.all_eq_true] at h1
  have h2 := h1 v (List.mem_range.2 v.2)
  rw [Finsupp.mem_support_iff, prod_eq_lem_270] at h_eq_hyp_6104
  rw [Bool.or_eq_true, beq_iff_eq] at h2
  exact h2.resolve_right h_eq_hyp_6104

private lemma deg_lt_lem_34 (n : ℕ) (i : Fin n) (d : ℕ) (p : PolynomialRingsNs810) (hd : 0 < d)
    (h : ∀ t ∈ p, t.1.getD i 0 < d) : (p.mvpolyPolyProdDef n).degreeOf i < d := by
  rw [degreeOf_lt_iff hd]
  intro m hm
  obtain ⟨t, ht, rfl⟩ := polynomial_rings_exists_of_coeff_lem_4 n p m (mem_support_iff.1 hm)
  exact h t ht

private lemma tot_deg_abs_le_of_sum_lem (e : List ℕ) (n : ℕ) : (e.take n).sum = ∑ i : Fin n, e.getD i 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.take_add_one, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, List.getD_eq_getElem?_getD]
    cases e[n]? <;> simp

private lemma tot_deg_le_lem_136 (n : ℕ) (p : PolynomialRingsNs810) :
    (p.mvpolyPolyProdDef n).totalDegree ≤ size n p := by
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  obtain ⟨t, ht, rfl⟩ := polynomial_rings_exists_of_coeff_lem_4 n p m (mem_support_iff.1 hm)
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [prod_eq_lem_270]
  rw [← tot_deg_abs_le_of_sum_lem]
  unfold size
  exact le_trans (Nat.le_add_right _ _) (List.le_sum_of_mem (List.mem_map_of_mem ht))

private lemma coeff_abs_le_lem_58 (n : ℕ) (p : PolynomialRingsNs810) (a : Fin n →₀ ℕ) :
    |(p.mvpolyPolyProdDef n).coeff a| ≤ size n p := by
  induction p with
  | nil => simp [prod_eq_zero_lem_2, size]
  | cons t p ih =>
    have hs : size n (t :: p) = (t.1.take n).sum + t.2.natAbs + size n p := by
      simp only [size, List.map_cons, List.sum_cons]
    rw [coeff_eq_lem_780, hs, Nat.cast_add, Nat.cast_add]
    have h1 : |(if polynomialRingsDef_638 n t.1 = a then t.2 else 0)| ≤ (t.2.natAbs : ℤ) := by
      split_ifs
      · exact (Int.abs_eq_natAbs _).le
      · simp
    have h2 : (0 : ℤ) ≤ ((t.1.take n).sum : ℕ) := Nat.cast_nonneg _
    have h3 := abs_add_le (if polynomialRingsDef_638 n t.1 = a then t.2 else 0) ((mvpolyPolyProdDef n p).coeff a)
    linarith

end PolynomialRingsNs810

open PolynomialRingsNs810 in
theorem polynomial_rings_eq_lem_538 : MatrixLinearNs2574 :=
  ⟨polynomial_rings_eq_lem_3380, polynomial_rings_eq_lem_1106, polynomial_rings_eq_lem_7426, abs_lt_lem_238, polynomial_rings_eq_lem_3662, polynomial_rings_lt_lem_32, deriv_eq_of_mvpoly_poly_lem_198,
    fun n lam p h => sum_eq_lem_1904 n lam p h, polynomial_rings_eq_lem_2234, polynomial_rings_eq_lem_3056, coeff_iff_lem_82,
    polynomial_rings_mem_lem_30, fun n p => ⟨tot_deg_le_lem_136 n p, coeff_abs_le_lem_58 n p⟩,
    fun n i d p hd h => deg_lt_lem_34 n i d p hd h⟩

end Arithmetic2.AbelianHeights
