import Proofs.ArtinGalois.LinearRecurrenceNs142ConvexMeasureCone

namespace LinearRecurrenceNs142.ArtinGaloisNs1542

open LinearRecurrenceNatNs8 Polynomial

theorem sum_mem_lem_1318 {M : Type} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, Finset.sum_range_succ, ← ih]; simp

noncomputable def ev (f : List AlgebraicNumbers) (z : AlgebraicNumbers) : AlgebraicNumbers :=
  ((List.range f.length).map fun i => f.getD i 0 * z ^ i).sum

noncomputable def matrix_linear_eq_of_mvpoly_poly_lem_274 {R : Type} [Semiring R] (f : List R) : R[X] :=
  ∑ i ∈ Finset.range f.length, monomial i (f.getD i 0)

theorem coeff_nat_deg_le_lem_106 {R : Type} [Semiring R] (f : List R) (i : ℕ) : (matrix_linear_eq_of_mvpoly_poly_lem_274 f).coeff i = f.getD i 0 := by
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_274, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]

theorem coeff_nat_deg_iff_lem_8 {R : Type} [Semiring R] (f : List R) : (matrix_linear_eq_of_mvpoly_poly_lem_274 f).natDegree ≤ f.length - 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    rw [coeff_nat_deg_le_lem_106, List.getD_eq_default _ _ (by omega)]

theorem artin_galois_iff_lem_594 {R : Type} [Semiring R] {f : List R} : matrix_linear_eq_of_mvpoly_poly_lem_274 f ≠ 0 ↔ ∃ a ∈ f, a ≠ 0 := by
  rw [← not_iff_not, not_not]
  push Not
  constructor
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [← List.getD_eq_getElem _ 0 hi, ← coeff_nat_deg_le_lem_106, h, coeff_zero]
  · intro h
    ext i
    rw [coeff_nat_deg_le_lem_106, coeff_zero]
    by_cases hi : i < f.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact h _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]

theorem artin_galois_eq_lem_9922 (f : List AlgebraicNumbers) (z : AlgebraicNumbers) : (matrix_linear_eq_of_mvpoly_poly_lem_274 f).eval z = ev f z := by
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_274, ev, eval_finsetSum, eval_monomial, sum_mem_lem_1318]

theorem artin_galois_eq_lem_22 (c : AlgebraicNumbers) (L : List AlgebraicNumbers) (z : AlgebraicNumbers) :
    (C c * (L.map fun w => X - C w).prod).eval z = c * (L.map fun w => z - w).prod := by
  simp [eval_list_prod, Function.comp_def]

theorem artin_galois_iff_lem_432 {f L : List AlgebraicNumbers} {c : AlgebraicNumbers} (hc : c ≠ 0) (hL : L.length ≤ f.length)
    (h : ∀ i ∈ List.range (f.length + 1), ev f i = c * (L.map fun w => (i : AlgebraicNumbers) - w).prod)
    (z : AlgebraicNumbers) : z ∈ L ↔ ev f z = 0 := by
  have hd : (C c * (L.map fun w => X - C w).prod).natDegree ≤ f.length := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_list_prod_le _).trans (le_trans ?_ hL))
    simp [Function.comp_def]
  have : matrix_linear_eq_of_mvpoly_poly_lem_274 f = C c * (L.map fun w => X - C w).prod := by
    refine eq_of_degree_sub_lt_of_eval_index_eq (Finset.range (f.length + 1))
      (v := fun i : ℕ => (i : AlgebraicNumbers)) Nat.cast_injective.injOn ?_ fun i hi => ?_
    · refine lt_of_le_of_lt degree_le_natDegree ?_
      have := natDegree_sub_le (matrix_linear_eq_of_mvpoly_poly_lem_274 f) (C c * (L.map fun w => X - C w).prod)
      have := coeff_nat_deg_iff_lem_8 f
      rw [Finset.card_range, Nat.cast_lt]
      omega
    · rw [artin_galois_eq_lem_9922, artin_galois_eq_lem_22]
      exact h i (by simpa using hi)
  rw [← artin_galois_eq_lem_9922, this, artin_galois_eq_lem_22]
  simp only [mul_eq_zero, hc, false_or, List.prod_eq_zero_iff, List.mem_map, sub_eq_zero]
  simp

theorem artin_galois_ne_zero_lem_574 {f : List AlgebraicNumbers} (hf : ∃ a ∈ f, a ≠ 0) : ∃ x : AlgebraicNumbers × List AlgebraicNumbers, x.1 ≠ 0 ∧
    x.2.length ≤ f.length ∧
    ∀ i ∈ List.range (f.length + 1), ev f i = x.1 * (x.2.map fun w => (i : AlgebraicNumbers) - w).prod := by
  have h0 := artin_galois_iff_lem_594.2 hf
  refine ⟨((matrix_linear_eq_of_mvpoly_poly_lem_274 f).leadingCoeff, (matrix_linear_eq_of_mvpoly_poly_lem_274 f).roots.toList), leadingCoeff_ne_zero.2 h0, ?_, fun i _ => ?_⟩
  · have := card_roots' (matrix_linear_eq_of_mvpoly_poly_lem_274 f)
    have := coeff_nat_deg_iff_lem_8 f
    simp only [Multiset.length_toList]
    omega
  · rw [← artin_galois_eq_lem_9922, (IsAlgClosed.splits (matrix_linear_eq_of_mvpoly_poly_lem_274 f)).eval_eq_prod_roots]
    simp

variable [Primcodable AlgebraicNumbers]

@[fun_prop] theorem computable_eq_lem_1182 [ComputableTypeclass] {A : Type} [Primcodable A] {f : A → List AlgebraicNumbers} {z : A → AlgebraicNumbers}
    (hf : Computable f) (hz : Computable z) : Computable fun a => ev (f a) (z a) := by
  unfold ev
  fun_prop

theorem computable_iff_lem_16 [ComputableTypeclass] : ∃ R : List AlgebraicNumbers → List AlgebraicNumbers, Computable R ∧
    ∀ f, (∃ a ∈ f, a ≠ 0) → ∀ z, z ∈ R f ↔ ev f z = 0 := by
  obtain ⟨F, h1, h2⟩ := core_arithmetic_exists_lem_312 (r := fun (f : List AlgebraicNumbers) (x : AlgebraicNumbers × List AlgebraicNumbers) =>
      (∃ a ∈ f, a ≠ 0) → x.1 ≠ 0 ∧ x.2.length ≤ f.length ∧
      ∀ i ∈ List.range (f.length + 1), ev f i = x.1 * (x.2.map fun w => (i : AlgebraicNumbers) - w).prod)
    (computable_iff_lem_10 (computable_exists_lem_16 (r := fun _ (a : AlgebraicNumbers) => a ≠ 0) (computable_eq_lem_590 (by fun_prop) (by fun_prop)).not (by fun_prop))
      (computable_eq_lem_1214 (computable_eq_lem_590 (by fun_prop) (by fun_prop)).not (computable_eq_lem_1214 (computable_le_lem_16 (by fun_prop) (by fun_prop))
        (computable_mem_lem_4 (r := fun (y : List AlgebraicNumbers × AlgebraicNumbers × List AlgebraicNumbers) (i : ℕ) =>
            ev y.1 i = y.2.1 * (y.2.2.map fun w => (i : AlgebraicNumbers) - w).prod)
          (computable_eq_lem_590 (by fun_prop) (by fun_prop)) (computable_eq_lem_14 (f := fun y : List AlgebraicNumbers × AlgebraicNumbers × List AlgebraicNumbers => y.1.length + 1) (by fun_prop))))))
    fun f => by
      by_cases hf : ∃ a ∈ f, a ≠ 0
      · obtain ⟨x, hx⟩ := artin_galois_ne_zero_lem_574 hf
        exact ⟨x, fun _ => hx⟩
      · exact ⟨(0, []), fun h => (hf h).elim⟩
  exact ⟨fun f => (F f).2, by fun_prop, fun f hf =>
    artin_galois_iff_lem_432 (h2 f hf).1 (h2 f hf).2.1 (h2 f hf).2.2⟩

omit [Primcodable AlgebraicNumbers] in
theorem artin_galois_eq_lem_5718 (f : List ℤ) (z : AlgebraicNumbers) : aeval z (matrix_linear_eq_of_mvpoly_poly_lem_274 f) = ev (f.map fun a : ℤ => (a : AlgebraicNumbers)) z := by
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_274, ev, map_sum, aeval_monomial, sum_mem_lem_1318, List.length_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  simp [this]

omit [Primcodable AlgebraicNumbers] in
theorem artin_galois_iff_lem_624 {b : ℕ} {z : AlgebraicNumbers} : z ∈ CoreArithmeticNs1004 b ↔ ∃ f ∈ IsLinearRecurrenceIffPred (CoreArithmeticInjNs2.computable_eq_lem_550 b) (b + 1),
    (∃ a ∈ f, a ≠ 0) ∧ ev (f.map fun a : ℤ => (a : AlgebraicNumbers)) z = 0 := by
  constructor
  · rintro ⟨g, h0, h1, h2, h3⟩
    have hg : matrix_linear_eq_of_mvpoly_poly_lem_274 ((List.range (b + 1)).map g.coeff) = g := by
      ext i
      rw [coeff_nat_deg_le_lem_106]
      by_cases hi : i < b + 1
      · simp [hi]
      · rw [List.getD_eq_default _ _ (by simpa using hi), coeff_eq_zero_of_natDegree_lt (by omega)]
    refine ⟨(List.range (b + 1)).map g.coeff, linear_recurrence_iff_lem_106.2 ⟨by simp, ?_⟩,
      artin_galois_iff_lem_594.1 (by rwa [hg]), by rw [← artin_galois_eq_lem_5718, hg, h3]⟩
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact CoreArithmeticInjNs2.core_arithmetic_iff_lem_354.2 (h2 i)
  · rintro ⟨f, hf, h0, h3⟩
    obtain ⟨h1, h2⟩ := linear_recurrence_iff_lem_106.1 hf
    refine ⟨matrix_linear_eq_of_mvpoly_poly_lem_274 f, artin_galois_iff_lem_594.2 h0, (coeff_nat_deg_iff_lem_8 f).trans (by omega), fun i => ?_,
      by rw [artin_galois_eq_lem_5718, h3]⟩
    rw [coeff_nat_deg_le_lem_106]
    by_cases hi : i < f.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact CoreArithmeticInjNs2.core_arithmetic_iff_lem_354.1 (h2 _ (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
      simp

omit [Primcodable AlgebraicNumbers] in
theorem artin_galois_exists_lem_144 (z : AlgebraicNumbers) : ∃ b, z ∈ CoreArithmeticNs1004 b := by
  have h : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicNumbers).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨g, h0, h1⟩ := h
  refine ⟨g.natDegree + ∑ i ∈ g.support, (g.coeff i).natAbs, g, h0, by omega, fun i => ?_, h1⟩
  by_cases hi : i ∈ g.support
  · exact (Finset.single_le_sum (f := fun i => (g.coeff i).natAbs) (fun _ _ => Nat.zero_le _)
      hi).trans (Nat.le_add_left _ _)
  · simp [notMem_support_iff.1 hi]

omit [Primcodable AlgebraicNumbers] in
theorem abs_exists_lem_528 (xs : List AlgebraicNumbers) : ∃ b, ∀ z ∈ xs, z ∈ CoreArithmeticNs1004 b := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨b', hb'⟩ := artin_galois_exists_lem_144 x
    refine ⟨max b b', fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact artin_galois_mem_lem_1138 (le_max_right _ _) hb'
    · exact artin_galois_mem_lem_1138 (le_max_left _ _) (hb z hz)

omit [Primcodable AlgebraicNumbers] in
theorem artin_galois_iff_lem_828 (g : AlgebraicNumbers → AlgebraicNumbers) (fixed xs artinGaloisDef_1116 : List AlgebraicNumbers) :
    (fixed ++ xs).map g = fixed ++ artinGaloisDef_1116 ↔ (∀ z ∈ fixed, g z = z) ∧ xs.map g = artinGaloisDef_1116 := by
  rw [List.map_append]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    exact ⟨by simpa using (List.map_inj_left (g := id)).1 (by simpa using h1), h2⟩
  · rintro ⟨h1, rfl⟩
    rw [(List.map_inj_left (g := id)).2 h1, List.map_id]

omit [Primcodable AlgebraicNumbers] in
theorem artin_galois_eq_lem_5522 {α z : AlgebraicNumbers} : z ∈ gen α ↔ ∀ g : RingAut AlgebraicNumbers, g α = α → g z = z := by
  refine ⟨fun h g hg => abs_iff_lem_164.2 hg z h, fun h => ?_⟩
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  rw [← InfiniteGalois.fixedField_fixingSubgroup (gen α), IntermediateField.mem_fixedField_iff]
  intro g hg
  exact h g.toRingEquiv ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg α
    (IntermediateField.mem_adjoin_simple_self ℚ α))

end LinearRecurrenceNs142.ArtinGaloisNs1542
