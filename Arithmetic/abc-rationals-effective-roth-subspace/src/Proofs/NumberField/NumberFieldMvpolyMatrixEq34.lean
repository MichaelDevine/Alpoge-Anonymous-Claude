import Mathlib

noncomputable section

namespace aux_sym_4781

open NumberField

section
variable {F : Type} [Field F] [NumberField F]

private theorem aux_lem_17714 (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

theorem aux_le_lem_3442 (x : 𝓞 F) : 0 ≤ house (x : F) :=
  house_nonneg _

theorem aux_sym_7307 (x y : 𝓞 F) :
    house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  push_cast
  exact house_add_le _ _

theorem aux_le_lem_9513 (x y : 𝓞 F) :
    house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  push_cast
  exact house_mul_le _ _

theorem aux_eq_lem_6054 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  push_cast
  exact aux_lem_17714 _

theorem aux_eq_zero_lem_58 : house (0 : F) = 0 := by
  simp [house]

theorem aux_eq_lem_3208 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

end

section

theorem aux_le_lem_9123 {F : Type} [Field F] [NumberField F] (u v : F) :
    house (u - v) ≤ house u + house v := by
  simpa only [sub_eq_add_neg, aux_lem_17714] using house_add_le u (-v)

theorem card_sum_le_of_number_field_lem {F : Type} [Field F] [NumberField F] {ι : Type} (s : Finset ι)
    (f : ι → 𝓞 F) {B : ℝ} (h : ∀ i ∈ s, house ((f i : 𝓞 F) : F) ≤ B) :
    house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ s.card * B := by
  push_cast
  refine (house_sum_le_sum_house _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul s _ B h

end

section
variable {F : Type} [Field F] [NumberField F]

theorem aux_eq_lem_12985 (n : ℕ) : house (n : F) = n := by
  simpa using house_intCast (K := F) n

theorem log_eq_zero_lem_3 {x : F} (h : house x ≤ 1) : Real.log (max 1 (house x)) = 0 := by
  rw [max_eq_left h, Real.log_one]

theorem aux_sym_3276 {x L : ℝ} (h : Real.log (max 1 x) ≤ L) : x ≤ Real.exp L :=
  (le_max_right 1 x).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)

theorem log_le_of_exp_lem_30 {x : F} {B : ℝ} (hB : 0 ≤ B) (h : house x ≤ Real.exp B) :
    Real.log (max 1 (house x)) ≤ B :=
  (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp hB) h)

theorem log_le_lem_122 (x y : F) :
    Real.log (max 1 (house (x * y))) ≤ Real.log (max 1 (house x)) + Real.log (max 1 (house y)) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact (house_mul_le x y).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem log_card_le_of_finset_lem {ι : Type} (s : Finset ι) (f : ι → F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house (f i))) ≤ b) :
    Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ b + s.card := by
  refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by positivity)) ?_)
  calc house (∑ i ∈ s, f i) ≤ s.card * Real.exp b := by
        refine (house_sum_le_sum_house s f).trans ?_
        simpa using Finset.sum_le_card_nsmul s _ _ fun i hi ↦ aux_sym_3276 (h i hi)
    _ ≤ Real.exp s.card * Real.exp b := by
        gcongr
        linarith [Real.add_one_le_exp (s.card : ℝ)]
    _ = Real.exp (b + s.card) := by rw [← Real.exp_add, add_comm]

theorem log_le_lem_251 {x y : F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house x)) ≤ b)
    (hy : Real.log (max 1 (house y)) ≤ b) : Real.log (max 1 (house (x + y))) ≤ b + 2 := by
  simpa [Fin.sum_univ_two] using
    log_card_le_of_finset_lem Finset.univ ![x, y] hb (by simp [Fin.forall_fin_two, hx, hy])

theorem log_le_lem_648 (n : ℕ) : Real.log (max 1 (house (n : F))) ≤ n := by
  rw [aux_eq_lem_12985, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp n.cast_nonneg) (by linarith [Real.add_one_le_exp (n : ℝ)])

theorem log_eq_zero_lem_5 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by
  simp [aux_eq_zero_lem_58]

theorem log_le_lem_643 (n : ℕ) :
    Real.log (max 1 (house (((n : 𝓞 F) + 1 : 𝓞 F) : F))) ≤ n + 1 := by
  simpa using log_le_lem_648 (F := F) (n + 1)

def mvpolyCoeffSumDef_5 (p : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

theorem le_of_mvpoly_lem_67 (p : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ mvpolyCoeffSumDef_5 p :=
  Finset.sum_nonneg fun _ _ ↦ house_nonneg _

theorem coeff_sum_eq_of_mvpoly_lem_63 (p : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : p.support ⊆ s) :
    mvpolyCoeffSumDef_5 p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 hm]
  simp [aux_eq_zero_lem_58]

theorem coeff_le_of_mvpoly_lem_4 (p : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ mvpolyCoeffSumDef_5 p := by
  rw [coeff_sum_eq_of_mvpoly_lem_63 p (Finset.subset_insert m p.support)]
  exact Finset.single_le_sum (f := fun m ↦ house ((p.coeff m : 𝓞 F) : F))
    (fun _ _ ↦ house_nonneg _) (Finset.mem_insert_self m _)

theorem mvpoly_eq_zero_lem_34 : mvpolyCoeffSumDef_5 (0 : MvPolynomial (Fin 2) (𝓞 F)) = 0 := by
  simp [mvpolyCoeffSumDef_5]

theorem mvpoly_eq_lem_169 (m : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    mvpolyCoeffSumDef_5 (MvPolynomial.monomial m c) = house (c : F) := by
  rw [coeff_sum_eq_of_mvpoly_lem_63 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton]
  simp

theorem mvpoly_le_lem_65 : mvpolyCoeffSumDef_5 (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, mvpoly_eq_lem_169]
  simp [aux_eq_lem_3208]

theorem le_of_mvpoly_lem_11 (p q : MvPolynomial (Fin 2) (𝓞 F)) :
    mvpolyCoeffSumDef_5 (p + q) ≤ mvpolyCoeffSumDef_5 p + mvpolyCoeffSumDef_5 q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_63 (p + q) MvPolynomial.support_add,
    coeff_sum_eq_of_mvpoly_lem_63 p Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_63 q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ ↦ by simpa using aux_sym_7307 (p.coeff m) (q.coeff m)

theorem eq_of_mvpoly_lem_21 (p : MvPolynomial (Fin 2) (𝓞 F)) :
    mvpolyCoeffSumDef_5 (-p) = mvpolyCoeffSumDef_5 p := by
  simp only [mvpolyCoeffSumDef_5, MvPolynomial.support_neg, MvPolynomial.coeff_neg, aux_eq_lem_6054]

theorem aux_sym_2366 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    mvpolyCoeffSumDef_5 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_5 (f i) :=
  Finset.le_sum_of_subadditive _ mvpoly_eq_zero_lem_34.le le_of_mvpoly_lem_11 s f

theorem le_of_mvpoly_lem_90 (p q : MvPolynomial (Fin 2) (𝓞 F)) :
    mvpolyCoeffSumDef_5 (p * q) ≤ mvpolyCoeffSumDef_5 p * mvpolyCoeffSumDef_5 q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial]
  refine (aux_sym_2366 _ _).trans ?_
  rw [mvpolyCoeffSumDef_5, mvpolyCoeffSumDef_5, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ (aux_sym_2366 _ _).trans ?_
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [mvpoly_eq_lem_169]
  exact aux_le_lem_9513 _ _

theorem prod_le_of_mvpoly_finset_lem_12 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    mvpolyCoeffSumDef_5 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvpolyCoeffSumDef_5 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_le_lem_65
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (le_of_mvpoly_lem_90 _ _).trans
      (mul_le_mul_of_nonneg_left ih (le_of_mvpoly_lem_67 _))

theorem le_of_mvpoly_lem_17 (u : ℤˣ) (p : MvPolynomial (Fin 2) (𝓞 F)) :
    mvpolyCoeffSumDef_5 (u • p) ≤ mvpolyCoeffSumDef_5 p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, eq_of_mvpoly_lem_21]

omit [NumberField F] in
theorem card_le_of_mvpoly_lem_9 (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ}
    (hp : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ 2 := by
  calc p.support.card ≤ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m ↦ (m 0, m 1)) (fun m hm ↦ ?_) fun m _ m' _ h ↦ ?_
        · have h1 := (MvPolynomial.le_totalDegree hm).trans hp
          rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two] at h1
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · ext i
          fin_cases i
          exacts [congrArg Prod.fst h, congrArg Prod.snd h]
    _ = (D + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]

theorem exp_le_of_mvpoly_log_lem (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ} {L : ℝ}
    (hp : p.totalDegree ≤ D)
    (hL : ∀ m, Real.log (max 1 (house ((p.coeff m : 𝓞 F) : F))) ≤ L) :
    mvpolyCoeffSumDef_5 p ≤ ((D + 1) ^ 2 : ℕ) * Real.exp L := by
  calc mvpolyCoeffSumDef_5 p ≤ p.support.card • Real.exp L :=
        Finset.sum_le_card_nsmul _ _ _ fun m _ ↦ aux_sym_3276 (hL m)
    _ ≤ _ := by
        rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast card_le_of_mvpoly_lem_9 p hp

def coeffSumDef_2 (p : MvPolynomial (Fin 2) F) : ℝ := ∑ e ∈ p.support, house (p.coeff e)

theorem aux_le_lem_2046 (p : MvPolynomial (Fin 2) F) : 0 ≤ coeffSumDef_2 p :=
  Finset.sum_nonneg fun _ _ ↦ house_nonneg _

theorem coeff_sum_eq_of_mvpoly_lem_58 (p : MvPolynomial (Fin 2) F) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : p.support ⊆ s) :
    coeffSumDef_2 p = ∑ e ∈ s, house (p.coeff e) := by
  refine Finset.sum_subset hs fun e _ he ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 he, aux_eq_zero_lem_58]

theorem coeff_le_lem_19 (p : MvPolynomial (Fin 2) F) (e : Fin 2 →₀ ℕ) :
    house (p.coeff e) ≤ coeffSumDef_2 p := by
  rw [coeff_sum_eq_of_mvpoly_lem_58 p (Finset.subset_insert e p.support)]
  exact Finset.single_le_sum (f := fun e ↦ house (p.coeff e)) (fun _ _ ↦ house_nonneg _)
    (Finset.mem_insert_self e _)

theorem mvpoly_eq_lem_17 (e : Fin 2 →₀ ℕ) (c : F) :
    coeffSumDef_2 (MvPolynomial.monomial e c) = house c := by
  rw [coeff_sum_eq_of_mvpoly_lem_58 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton]
  simp

theorem aux_le_lem_2549 (p q : MvPolynomial (Fin 2) F) :
    coeffSumDef_2 (p + q) ≤ coeffSumDef_2 p + coeffSumDef_2 q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_58 (p + q) MvPolynomial.support_add,
    coeff_sum_eq_of_mvpoly_lem_58 p Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_58 q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ ↦ by simpa using house_add_le (p.coeff e) (q.coeff e)

theorem aux_eq_zero_lem_712 : coeffSumDef_2 (0 : MvPolynomial (Fin 2) F) = 0 := by
  simp [coeffSumDef_2]

theorem aux_sym_7141 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) F) :
    coeffSumDef_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffSumDef_2 (f i) :=
  Finset.le_sum_of_subadditive _ aux_eq_zero_lem_712.le aux_le_lem_2549 s f

theorem aux_le_lem_5221 (p q : MvPolynomial (Fin 2) F) :
    coeffSumDef_2 (p * q) ≤ coeffSumDef_2 p * coeffSumDef_2 q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial]
  refine (aux_sym_7141 _ _).trans ?_
  rw [coeffSumDef_2, coeffSumDef_2, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ (aux_sym_7141 _ _).trans ?_
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [mvpoly_eq_lem_17]
  exact house_mul_le _ _

theorem aux_le_lem_8068 : coeffSumDef_2 (1 : MvPolynomial (Fin 2) F) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, mvpoly_eq_lem_17, aux_eq_lem_3208]

theorem aux_le_lem_3822 (p : MvPolynomial (Fin 2) F) (k : ℕ) :
    coeffSumDef_2 (p ^ k) ≤ coeffSumDef_2 p ^ k := by
  induction k with
  | zero => simpa using aux_le_lem_8068
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (aux_le_lem_5221 _ _).trans (mul_le_mul_of_nonneg_right ih (aux_le_lem_2046 _))

theorem mvpoly_eq_lem_174 (c : F) (i : Fin 2) :
    coeffSumDef_2 (MvPolynomial.C c * MvPolynomial.X i) = house c := by
  rw [MvPolynomial.C_mul_X_eq_monomial, mvpoly_eq_lem_17]

theorem mvpoly_eq_lem_172 (i : Fin 2) : coeffSumDef_2 (MvPolynomial.X i : MvPolynomial (Fin 2) F) = 1 := by
  rw [MvPolynomial.X, mvpoly_eq_lem_17, aux_eq_lem_3208]

theorem mvpoly_le_lem_330 (j : ℕ) :
    coeffSumDef_2 (MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) ≤ 1 + j := by
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg]
  refine (aux_le_lem_2549 _ _).trans ?_
  rw [mvpoly_eq_lem_172, mvpoly_eq_lem_174, aux_lem_17714, aux_eq_lem_12985]

theorem det_le_of_matrix_lem_5 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ (𝓞 F)) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ i j, house ((M i j : 𝓞 F) : F) ≤ c) :
    house ((M.det : 𝓞 F) : F) ≤ (Fintype.card κ).factorial * c ^ Fintype.card κ := by
  have aux_sym_6395 : ((M.det : 𝓞 F) : F) = (M.map (algebraMap (𝓞 F) F)).det := RingHom.map_det _ M
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ ↦ ?_
  rw [canonicalEmbedding.apply_at, aux_sym_6395, ← place_apply]
  have := Matrix.det_le (abv := place φ) fun i j ↦ (norm_embedding_le_house _ φ).trans (h i j)
  rwa [nsmul_eq_mul] at this

theorem norm_lem_24 (x : 𝓞 F) : x ∣ ((Algebra.norm ℤ x : ℤ) : 𝓞 F) := by
  have h := Ideal.absNorm_mem (Ideal.span {x})
  rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton, ← Int.cast_natCast,
    Int.natCast_natAbs] at h
  rcases abs_choice (Algebra.norm ℤ x) with e | e <;> rw [e] at h
  · exact h
  · simpa using h.neg_right

end

end aux_sym_4781
