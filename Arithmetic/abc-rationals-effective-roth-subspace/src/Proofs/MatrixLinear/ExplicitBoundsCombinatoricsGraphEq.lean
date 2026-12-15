import Mathlib

noncomputable section

namespace ExplicitBounds

open NumberField

section
variable {F : Type} [Field F] [NumberField F]

private theorem combinatorics_graph_eq_lem_3242 (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

theorem combinatorics_graph_eq_zero_lem_210 (x : 𝓞 F) : 0 ≤ house (x : F) :=
  house_nonneg _

theorem combinatorics_graph_le_lem_2054 (x y : 𝓞 F) :
    house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  push_cast
  exact house_add_le _ _

theorem combinatorics_graph_le_lem_2788 (x y : 𝓞 F) :
    house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  push_cast
  exact house_mul_le _ _

theorem mvpoly_poly_eq_lem_970 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  push_cast
  exact combinatorics_graph_eq_lem_3242 _

theorem witt_subspace_eq_zero_lem_18 : house (0 : F) = 0 := by
  simp [house]

theorem witt_subspace_le_lem_220 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

end

section

theorem matrix_linear_le_lem_2126 {F : Type} [Field F] [NumberField F] (u v : F) :
    house (u - v) ≤ house u + house v := by
  simpa only [sub_eq_add_neg, combinatorics_graph_eq_lem_3242] using house_add_le u (-v)

theorem card_sum_le_lem_114 {F : Type} [Field F] [NumberField F] {ι : Type} (s : Finset ι)
    (f : ι → 𝓞 F) {B : ℝ} (h : ∀ i ∈ s, house ((f i : 𝓞 F) : F) ≤ B) :
    house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ s.card * B := by
  push_cast
  refine (house_sum_le_sum_house _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul s _ B h

end

section
variable {F : Type} [Field F] [NumberField F]

theorem combinatorics_graph_eq_lem_4902 (n : ℕ) : house (n : F) = n := by
  simpa using house_intCast (K := F) n

theorem log_eq_zero_lem_6 {x : F} (h : house x ≤ 1) : Real.log (max 1 (house x)) = 0 := by
  rw [max_eq_left h, Real.log_one]

theorem mvpoly_poly_log_le_lem_4 {x L : ℝ} (h : Real.log (max 1 x) ≤ L) : x ≤ Real.exp L :=
  (le_max_right 1 x).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)

theorem log_le_of_exp_lem_52 {x : F} {B : ℝ} (hB : 0 ≤ B) (h : house x ≤ Real.exp B) :
    Real.log (max 1 (house x)) ≤ B :=
  (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp hB) h)

theorem log_le_lem_238 (x y : F) :
    Real.log (max 1 (house (x * y))) ≤ Real.log (max 1 (house x)) + Real.log (max 1 (house y)) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact (house_mul_le x y).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem log_card_sum_le_lem_10 {ι : Type} (s : Finset ι) (f : ι → F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house (f i))) ≤ b) :
    Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ b + s.card := by
  refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by positivity)) ?_)
  calc house (∑ i ∈ s, f i) ≤ s.card * Real.exp b := by
        refine (house_sum_le_sum_house s f).trans ?_
        simpa using Finset.sum_le_card_nsmul s _ _ fun i hi ↦ mvpoly_poly_log_le_lem_4 (h i hi)
    _ ≤ Real.exp s.card * Real.exp b := by
        gcongr
        linarith [Real.add_one_le_exp (s.card : ℝ)]
    _ = Real.exp (b + s.card) := by rw [← Real.exp_add, add_comm]

theorem log_le_lem_512 {x y : F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house x)) ≤ b)
    (hy : Real.log (max 1 (house y)) ≤ b) : Real.log (max 1 (house (x + y))) ≤ b + 2 := by
  simpa [Fin.sum_univ_two] using
    log_card_sum_le_lem_10 Finset.univ ![x, y] hb (by simp [Fin.forall_fin_two, hx, hy])

theorem log_le_lem_1200 (n : ℕ) : Real.log (max 1 (house (n : F))) ≤ n := by
  rw [combinatorics_graph_eq_lem_4902, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp n.cast_nonneg) (by linarith [Real.add_one_le_exp (n : ℝ)])

theorem log_eq_zero_lem_18 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by
  simp [witt_subspace_eq_zero_lem_18]

theorem log_le_lem_1190 (n : ℕ) :
    Real.log (max 1 (house (((n : 𝓞 F) + 1 : 𝓞 F) : F))) ≤ n + 1 := by
  simpa using log_le_lem_1200 (F := F) (n + 1)

def IsMvpolyPolySuppLePred2 (p : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

theorem mvpoly_poly_supp_le_lem_84 (p : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ IsMvpolyPolySuppLePred2 p :=
  Finset.sum_nonneg fun _ _ ↦ house_nonneg _

theorem coeff_sum_mem_of_mvpoly_poly_lem_56 (p : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : p.support ⊆ s) :
    IsMvpolyPolySuppLePred2 p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 hm]
  simp [witt_subspace_eq_zero_lem_18]

theorem coeff_le_of_mvpoly_poly_lem_2 (p : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ IsMvpolyPolySuppLePred2 p := by
  rw [coeff_sum_mem_of_mvpoly_poly_lem_56 p (Finset.subset_insert m p.support)]
  exact Finset.single_le_sum (f := fun m ↦ house ((p.coeff m : 𝓞 F) : F))
    (fun _ _ ↦ house_nonneg _) (Finset.mem_insert_self m _)

theorem mvpoly_poly_eq_zero_lem_156 : IsMvpolyPolySuppLePred2 (0 : MvPolynomial (Fin 2) (𝓞 F)) = 0 := by
  simp [IsMvpolyPolySuppLePred2]

theorem mvpoly_poly_eq_lem_1834 (m : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    IsMvpolyPolySuppLePred2 (MvPolynomial.monomial m c) = house (c : F) := by
  rw [coeff_sum_mem_of_mvpoly_poly_lem_56 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton]
  simp

theorem mvpoly_poly_le_lem_54 : IsMvpolyPolySuppLePred2 (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, mvpoly_poly_eq_lem_1834]
  simp [witt_subspace_le_lem_220]

theorem matrix_linear_le_of_mvpoly_poly_lem_6 (p q : MvPolynomial (Fin 2) (𝓞 F)) :
    IsMvpolyPolySuppLePred2 (p + q) ≤ IsMvpolyPolySuppLePred2 p + IsMvpolyPolySuppLePred2 q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_56 (p + q) MvPolynomial.support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_56 p Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_56 q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ ↦ by simpa using combinatorics_graph_le_lem_2054 (p.coeff m) (q.coeff m)

theorem matrix_linear_eq_of_mvpoly_poly_lem_56 (p : MvPolynomial (Fin 2) (𝓞 F)) :
    IsMvpolyPolySuppLePred2 (-p) = IsMvpolyPolySuppLePred2 p := by
  simp only [IsMvpolyPolySuppLePred2, MvPolynomial.support_neg, MvPolynomial.coeff_neg, mvpoly_poly_eq_lem_970]

theorem sum_le_of_mvpoly_poly_lem_20 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    IsMvpolyPolySuppLePred2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, IsMvpolyPolySuppLePred2 (f i) :=
  Finset.le_sum_of_subadditive _ mvpoly_poly_eq_zero_lem_156.le matrix_linear_le_of_mvpoly_poly_lem_6 s f

theorem matrix_linear_le_of_mvpoly_poly_lem_24 (p q : MvPolynomial (Fin 2) (𝓞 F)) :
    IsMvpolyPolySuppLePred2 (p * q) ≤ IsMvpolyPolySuppLePred2 p * IsMvpolyPolySuppLePred2 q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial]
  refine (sum_le_of_mvpoly_poly_lem_20 _ _).trans ?_
  rw [IsMvpolyPolySuppLePred2, IsMvpolyPolySuppLePred2, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ (sum_le_of_mvpoly_poly_lem_20 _ _).trans ?_
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [mvpoly_poly_eq_lem_1834]
  exact combinatorics_graph_le_lem_2788 _ _

theorem prod_le_of_mvpoly_poly_lem_30 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    IsMvpolyPolySuppLePred2 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, IsMvpolyPolySuppLePred2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_le_lem_54
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (matrix_linear_le_of_mvpoly_poly_lem_24 _ _).trans
      (mul_le_mul_of_nonneg_left ih (mvpoly_poly_supp_le_lem_84 _))

theorem matrix_linear_le_of_mvpoly_poly_lem_8 (u : ℤˣ) (p : MvPolynomial (Fin 2) (𝓞 F)) :
    IsMvpolyPolySuppLePred2 (u • p) ≤ IsMvpolyPolySuppLePred2 p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, matrix_linear_eq_of_mvpoly_poly_lem_56]

omit [NumberField F] in
theorem card_supp_le_of_mvpoly_poly_lem_24 (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ}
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

theorem exp_le_of_mvpoly_poly_lem_2 (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ} {L : ℝ}
    (hp : p.totalDegree ≤ D)
    (hL : ∀ m, Real.log (max 1 (house ((p.coeff m : 𝓞 F) : F))) ≤ L) :
    IsMvpolyPolySuppLePred2 p ≤ ((D + 1) ^ 2 : ℕ) * Real.exp L := by
  calc IsMvpolyPolySuppLePred2 p ≤ p.support.card • Real.exp L :=
        Finset.sum_le_card_nsmul _ _ _ fun m _ ↦ mvpoly_poly_log_le_lem_4 (hL m)
    _ ≤ _ := by
        rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast card_supp_le_of_mvpoly_poly_lem_24 p hp

def IsMvpolyPolySuppLePred4 (p : MvPolynomial (Fin 2) F) : ℝ := ∑ e ∈ p.support, house (p.coeff e)

theorem mvpoly_poly_supp_le_lem_44 (p : MvPolynomial (Fin 2) F) : 0 ≤ IsMvpolyPolySuppLePred4 p :=
  Finset.sum_nonneg fun _ _ ↦ house_nonneg _

theorem coeff_sum_mem_of_mvpoly_poly_lem_52 (p : MvPolynomial (Fin 2) F) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : p.support ⊆ s) :
    IsMvpolyPolySuppLePred4 p = ∑ e ∈ s, house (p.coeff e) := by
  refine Finset.sum_subset hs fun e _ he ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 he, witt_subspace_eq_zero_lem_18]

theorem coeff_le_of_mvpoly_poly_lem_24 (p : MvPolynomial (Fin 2) F) (e : Fin 2 →₀ ℕ) :
    house (p.coeff e) ≤ IsMvpolyPolySuppLePred4 p := by
  rw [coeff_sum_mem_of_mvpoly_poly_lem_52 p (Finset.subset_insert e p.support)]
  exact Finset.single_le_sum (f := fun e ↦ house (p.coeff e)) (fun _ _ ↦ house_nonneg _)
    (Finset.mem_insert_self e _)

theorem mvpoly_poly_supp_le_lem_16 (e : Fin 2 →₀ ℕ) (c : F) :
    IsMvpolyPolySuppLePred4 (MvPolynomial.monomial e c) = house c := by
  rw [coeff_sum_mem_of_mvpoly_poly_lem_52 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton]
  simp

theorem polynomial_rings_le_of_mvpoly_poly_lem_38 (p q : MvPolynomial (Fin 2) F) :
    IsMvpolyPolySuppLePred4 (p + q) ≤ IsMvpolyPolySuppLePred4 p + IsMvpolyPolySuppLePred4 q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_52 (p + q) MvPolynomial.support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_52 p Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_52 q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ ↦ by simpa using house_add_le (p.coeff e) (q.coeff e)

theorem mvpoly_poly_eq_zero_lem_114 : IsMvpolyPolySuppLePred4 (0 : MvPolynomial (Fin 2) F) = 0 := by
  simp [IsMvpolyPolySuppLePred4]

theorem sum_le_of_mvpoly_poly_lem_44 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) F) :
    IsMvpolyPolySuppLePred4 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, IsMvpolyPolySuppLePred4 (f i) :=
  Finset.le_sum_of_subadditive _ mvpoly_poly_eq_zero_lem_114.le polynomial_rings_le_of_mvpoly_poly_lem_38 s f

theorem polynomial_rings_le_of_mvpoly_poly_lem_82 (p q : MvPolynomial (Fin 2) F) :
    IsMvpolyPolySuppLePred4 (p * q) ≤ IsMvpolyPolySuppLePred4 p * IsMvpolyPolySuppLePred4 q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial]
  refine (sum_le_of_mvpoly_poly_lem_44 _ _).trans ?_
  rw [IsMvpolyPolySuppLePred4, IsMvpolyPolySuppLePred4, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ (sum_le_of_mvpoly_poly_lem_44 _ _).trans ?_
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [mvpoly_poly_supp_le_lem_16]
  exact house_mul_le _ _

theorem mvpoly_poly_le_lem_268 : IsMvpolyPolySuppLePred4 (1 : MvPolynomial (Fin 2) F) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, mvpoly_poly_supp_le_lem_16, witt_subspace_le_lem_220]

theorem polynomial_rings_le_of_mvpoly_poly_lem_54 (p : MvPolynomial (Fin 2) F) (k : ℕ) :
    IsMvpolyPolySuppLePred4 (p ^ k) ≤ IsMvpolyPolySuppLePred4 p ^ k := by
  induction k with
  | zero => simpa using mvpoly_poly_le_lem_268
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans (mul_le_mul_of_nonneg_right ih (mvpoly_poly_supp_le_lem_44 _))

theorem mvpoly_poly_eq_lem_1912 (c : F) (i : Fin 2) :
    IsMvpolyPolySuppLePred4 (MvPolynomial.C c * MvPolynomial.X i) = house c := by
  rw [MvPolynomial.C_mul_X_eq_monomial, mvpoly_poly_supp_le_lem_16]

theorem mvpoly_poly_le_lem_256 (i : Fin 2) : IsMvpolyPolySuppLePred4 (MvPolynomial.X i : MvPolynomial (Fin 2) F) = 1 := by
  rw [MvPolynomial.X, mvpoly_poly_supp_le_lem_16, witt_subspace_le_lem_220]

theorem mvpoly_poly_le_lem_320 (j : ℕ) :
    IsMvpolyPolySuppLePred4 (MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) ≤ 1 + j := by
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg]
  refine (polynomial_rings_le_of_mvpoly_poly_lem_38 _ _).trans ?_
  rw [mvpoly_poly_le_lem_256, mvpoly_poly_eq_lem_1912, combinatorics_graph_eq_lem_3242, combinatorics_graph_eq_lem_4902]

theorem det_le_of_matrix_lem_10 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ (𝓞 F)) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ i j, house ((M i j : 𝓞 F) : F) ≤ c) :
    house ((M.det : 𝓞 F) : F) ≤ (Fintype.card κ).factorial * c ^ Fintype.card κ := by
  have diff_det_eq_of_matrix_lem_6 : ((M.det : 𝓞 F) : F) = (M.map (algebraMap (𝓞 F) F)).det := RingHom.map_det _ M
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ ↦ ?_
  rw [canonicalEmbedding.apply_at, diff_det_eq_of_matrix_lem_6, ← place_apply]
  have := Matrix.det_le (abv := place φ) fun i j ↦ (norm_embedding_le_house _ φ).trans (h i j)
  rwa [nsmul_eq_mul] at this

theorem matrix_linear_dvd_lem_76 (x : 𝓞 F) : x ∣ ((Algebra.norm ℤ x : ℤ) : 𝓞 F) := by
  have h := Ideal.absNorm_mem (Ideal.span {x})
  rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton, ← Int.cast_natCast,
    Int.natCast_natAbs] at h
  rcases abs_choice (Algebra.norm ℤ x) with e | e <;> rw [e] at h
  · exact h
  · simpa using h.neg_right

end

end ExplicitBounds
