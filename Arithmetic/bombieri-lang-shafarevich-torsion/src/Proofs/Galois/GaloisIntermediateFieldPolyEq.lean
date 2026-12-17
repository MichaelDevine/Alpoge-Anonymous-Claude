import Proofs.Galois.GaloisIntermediateFieldNumberField13

namespace aux_sym_9224.AuxNs3469

open aux_sym_7783 Polynomial

theorem finset_list_eq_lem_6 {M : Type} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, Finset.sum_range_succ, ← ih]; simp

noncomputable def ev (f : List aux_sym_4014) (z : aux_sym_4014) : aux_sym_4014 :=
  ((List.range f.length).map fun i => f.getD i 0 * z ^ i).sum

noncomputable def aux_sym_5331 {R : Type} [Semiring R] (f : List R) : R[X] :=
  ∑ i ∈ Finset.range f.length, monomial i (f.getD i 0)

theorem coeff_lem_57 {R : Type} [Semiring R] (f : List R) (i : ℕ) : (aux_sym_5331 f).coeff i = f.getD i 0 := by
  simp only [aux_sym_5331, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]

theorem poly_le_of_list_lem {R : Type} [Semiring R] (f : List R) : (aux_sym_5331 f).natDegree ≤ f.length - 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    rw [coeff_lem_57, List.getD_eq_default _ _ (by omega)]

theorem aux_lem_23658 {R : Type} [Semiring R] {f : List R} : aux_sym_5331 f ≠ 0 ↔ ∃ a ∈ f, a ≠ 0 := by
  rw [← not_iff_not, not_not]
  push Not
  constructor
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [← List.getD_eq_getElem _ 0 hi, ← coeff_lem_57, h, coeff_zero]
  · intro h
    ext i
    rw [coeff_lem_57, coeff_zero]
    by_cases hi : i < f.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact h _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]

theorem eval_eq_lem_125 (f : List aux_sym_4014) (z : aux_sym_4014) : (aux_sym_5331 f).eval z = ev f z := by
  simp only [aux_sym_5331, ev, eval_finsetSum, eval_monomial, finset_list_eq_lem_6]

theorem eval_prod_eq_of_list_lem (c : aux_sym_4014) (L : List aux_sym_4014) (z : aux_sym_4014) :
    (C c * (L.map fun w => X - C w).prod).eval z = c * (L.map fun w => z - w).prod := by
  simp [eval_list_prod, Function.comp_def]

theorem iff_of_list_prod_lem {f L : List aux_sym_4014} {c : aux_sym_4014} (hc : c ≠ 0) (hL : L.length ≤ f.length)
    (h : ∀ i ∈ List.range (f.length + 1), ev f i = c * (L.map fun w => (i : aux_sym_4014) - w).prod)
    (z : aux_sym_4014) : z ∈ L ↔ ev f z = 0 := by
  have hd : (C c * (L.map fun w => X - C w).prod).natDegree ≤ f.length := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_list_prod_le _).trans (le_trans ?_ hL))
    simp [Function.comp_def]
  have : aux_sym_5331 f = C c * (L.map fun w => X - C w).prod := by
    refine eq_of_degree_sub_lt_of_eval_index_eq (Finset.range (f.length + 1))
      (v := fun i : ℕ => (i : aux_sym_4014)) Nat.cast_injective.injOn ?_ fun i hi => ?_
    · refine lt_of_le_of_lt degree_le_natDegree ?_
      have := natDegree_sub_le (aux_sym_5331 f) (C c * (L.map fun w => X - C w).prod)
      have := poly_le_of_list_lem f
      rw [Finset.card_range, Nat.cast_lt]
      omega
    · rw [eval_eq_lem_125, eval_prod_eq_of_list_lem]
      exact h i (by simpa using hi)
  rw [← eval_eq_lem_125, this, eval_prod_eq_of_list_lem]
  simp only [mul_eq_zero, hc, false_or, List.prod_eq_zero_iff, List.mem_map, sub_eq_zero]
  simp

theorem aux_lem_21353 {f : List aux_sym_4014} (hf : ∃ a ∈ f, a ≠ 0) : ∃ x : aux_sym_4014 × List aux_sym_4014, x.1 ≠ 0 ∧
    x.2.length ≤ f.length ∧
    ∀ i ∈ List.range (f.length + 1), ev f i = x.1 * (x.2.map fun w => (i : aux_sym_4014) - w).prod := by
  have h0 := aux_lem_23658.2 hf
  refine ⟨((aux_sym_5331 f).leadingCoeff, (aux_sym_5331 f).roots.toList), leadingCoeff_ne_zero.2 h0, ?_, fun i _ => ?_⟩
  · have := card_roots' (aux_sym_5331 f)
    have := poly_le_of_list_lem f
    simp only [Multiset.length_toList]
    omega
  · rw [← eval_eq_lem_125, (IsAlgClosed.splits (aux_sym_5331 f)).eval_eq_prod_roots]
    simp

variable [Primcodable aux_sym_4014]

@[fun_prop] theorem aux_lem_29786 [ComputableClass] {A : Type} [Primcodable A] {f : A → List aux_sym_4014} {z : A → aux_sym_4014}
    (hf : Computable f) (hz : Computable z) : Computable fun a => ev (f a) (z a) := by
  unfold ev
  fun_prop

theorem computable_list_iff_lem_6 [ComputableClass] : ∃ R : List aux_sym_4014 → List aux_sym_4014, Computable R ∧
    ∀ f, (∃ a ∈ f, a ≠ 0) → ∀ z, z ∈ R f ↔ ev f z = 0 := by
  obtain ⟨F, h1, h2⟩ := aux_lem_6996 (r := fun (f : List aux_sym_4014) (x : aux_sym_4014 × List aux_sym_4014) =>
      (∃ a ∈ f, a ≠ 0) → x.1 ≠ 0 ∧ x.2.length ≤ f.length ∧
      ∀ i ∈ List.range (f.length + 1), ev f i = x.1 * (x.2.map fun w => (i : aux_sym_4014) - w).prod)
    (aux_lem_13042 (aux_lem_10112 (r := fun _ (a : aux_sym_4014) => a ≠ 0) (aux_eq_lem_7371 (by fun_prop) (by fun_prop)).not (by fun_prop))
      (aux_lem_30575 (aux_eq_lem_7371 (by fun_prop) (by fun_prop)).not (aux_lem_30575 (aux_sym_5684 (by fun_prop) (by fun_prop))
        (mem_of_computable_list_lem (r := fun (y : List aux_sym_4014 × aux_sym_4014 × List aux_sym_4014) (i : ℕ) =>
            ev y.1 i = y.2.1 * (y.2.2.map fun w => (i : aux_sym_4014) - w).prod)
          (aux_eq_lem_7371 (by fun_prop) (by fun_prop)) (aux_lem_230 (f := fun y : List aux_sym_4014 × aux_sym_4014 × List aux_sym_4014 => y.1.length + 1) (by fun_prop))))))
    fun f => by
      by_cases hf : ∃ a ∈ f, a ≠ 0
      · obtain ⟨x, hx⟩ := aux_lem_21353 hf
        exact ⟨x, fun _ => hx⟩
      · exact ⟨(0, []), fun h => (hf h).elim⟩
  exact ⟨fun f => (F f).2, by fun_prop, fun f hf =>
    iff_of_list_prod_lem (h2 f hf).1 (h2 f hf).2.1 (h2 f hf).2.2⟩

omit [Primcodable aux_sym_4014] in
theorem aeval_lem_42 (f : List ℤ) (z : aux_sym_4014) : aeval z (aux_sym_5331 f) = ev (f.map fun a : ℤ => (a : aux_sym_4014)) z := by
  simp only [aux_sym_5331, ev, map_sum, aeval_monomial, finset_list_eq_lem_6, List.length_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  simp [this]

omit [Primcodable aux_sym_4014] in
theorem aux_iff_lem_1572 {b : ℕ} {z : aux_sym_4014} : z ∈ AuxNs1833 b ↔ ∃ f ∈ aux_sym_6779 (aux_sym_7730.aux_sym_4728 b) (b + 1),
    (∃ a ∈ f, a ≠ 0) ∧ ev (f.map fun a : ℤ => (a : aux_sym_4014)) z = 0 := by
  constructor
  · rintro ⟨g, h0, h1, h2, h3⟩
    have hg : aux_sym_5331 ((List.range (b + 1)).map g.coeff) = g := by
      ext i
      rw [coeff_lem_57]
      by_cases hi : i < b + 1
      · simp [hi]
      · rw [List.getD_eq_default _ _ (by simpa using hi), coeff_eq_zero_of_natDegree_lt (by omega)]
    refine ⟨(List.range (b + 1)).map g.coeff, iff_of_list_lem_9.2 ⟨by simp, ?_⟩,
      aux_lem_23658.1 (by rwa [hg]), by rw [← aeval_lem_42, hg, h3]⟩
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact aux_sym_7730.aux_iff_lem_639.2 (h2 i)
  · rintro ⟨f, hf, h0, h3⟩
    obtain ⟨h1, h2⟩ := iff_of_list_lem_9.1 hf
    refine ⟨aux_sym_5331 f, aux_lem_23658.2 h0, (poly_le_of_list_lem f).trans (by omega), fun i => ?_,
      by rw [aeval_lem_42, h3]⟩
    rw [coeff_lem_57]
    by_cases hi : i < f.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact aux_sym_7730.aux_iff_lem_639.1 (h2 _ (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
      simp

omit [Primcodable aux_sym_4014] in
theorem aux_lem_4669 (z : aux_sym_4014) : ∃ b, z ∈ AuxNs1833 b := by
  have h : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ aux_sym_4014).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨g, h0, h1⟩ := h
  refine ⟨g.natDegree + ∑ i ∈ g.support, (g.coeff i).natAbs, g, h0, by omega, fun i => ?_, h1⟩
  by_cases hi : i ∈ g.support
  · exact (Finset.single_le_sum (f := fun i => (g.coeff i).natAbs) (fun _ _ => Nat.zero_le _)
      hi).trans (Nat.le_add_left _ _)
  · simp [notMem_support_iff.1 hi]

omit [Primcodable aux_sym_4014] in
theorem mem_of_list_lem_67 (xs : List aux_sym_4014) : ∃ b, ∀ z ∈ xs, z ∈ AuxNs1833 b := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨b', hb'⟩ := aux_lem_4669 x
    refine ⟨max b b', fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact aux_subset_lem_188 (le_max_right _ _) hb'
    · exact aux_subset_lem_188 (le_max_left _ _) (hb z hz)

omit [Primcodable aux_sym_4014] in
theorem iff_of_list_lem_10 (g : aux_sym_4014 → aux_sym_4014) (fixed xs aux_sym_7479 : List aux_sym_4014) :
    (fixed ++ xs).map g = fixed ++ aux_sym_7479 ↔ (∀ z ∈ fixed, g z = z) ∧ xs.map g = aux_sym_7479 := by
  rw [List.map_append]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    exact ⟨by simpa using (List.map_inj_left (g := id)).1 (by simpa using h1), h2⟩
  · rintro ⟨h1, rfl⟩
    rw [(List.map_inj_left (g := id)).2 h1, List.map_id]

omit [Primcodable aux_sym_4014] in
theorem aux_iff_lem_1152 {α z : aux_sym_4014} : z ∈ gen α ↔ ∀ g : RingAut aux_sym_4014, g α = α → g z = z := by
  refine ⟨fun h g hg => aux_iff_lem_1544.2 hg z h, fun h => ?_⟩
  have : IsAlgClosure ℚ aux_sym_4014 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ aux_sym_4014 := IsAlgClosure.isGalois ℚ aux_sym_4014
  rw [← InfiniteGalois.fixedField_fixingSubgroup (gen α), IntermediateField.mem_fixedField_iff]
  intro g hg
  exact h g.toRingEquiv ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg α
    (IntermediateField.mem_adjoin_simple_self ℚ α))

end aux_sym_9224.AuxNs3469
