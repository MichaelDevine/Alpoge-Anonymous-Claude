module
public import Proofs.WittSubspace.WittSubspaceNs82WittSubspace336

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField Arithmetic2.WittSubspaceNs70

namespace PolynomialRingsNs928
variable {F : Type} [Field F] [NumberField F]

theorem log_height_ne_zero_lem_4 (x : 𝓞 F) : 0 ≤ logHeightFinrankDef_2 x := Real.log_nonneg (le_max_left _ _)

theorem polynomial_rings_le_lem_316 (x y : 𝓞 F) : logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    push_cast
    exact house_mul_le _ _
  unfold logHeightFinrankDef_2
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem combinatorics_graph_eq_lem_1380 (x : 𝓞 F) : logHeightFinrankDef_2 (-x) = logHeightFinrankDef_2 x := by
  unfold logHeightFinrankDef_2 house
  push_cast
  rw [map_neg, norm_neg]

theorem combinatorics_graph_eq_lem_2140 (n : ℤ) : logHeightFinrankDef_2 (n : 𝓞 F) = artinGaloisDef n := by
  have h : ((n : 𝓞 F) : F) = (n : F) := map_intCast (algebraMap (𝓞 F) F) n
  unfold logHeightFinrankDef_2 artinGaloisDef
  rw [h, house_intCast, Int.cast_abs]

theorem witt_subspace_eq_zero_lem_246 : logHeightFinrankDef_2 (1 : 𝓞 F) = 0 := by
  have h := combinatorics_graph_eq_lem_2140 (F := F) 1
  push_cast at h
  rw [h]
  simp [artinGaloisDef]

theorem log_height_eq_zero_lem_14 : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  have h := combinatorics_graph_eq_lem_2140 (F := F) 0
  push_cast at h
  rw [h]
  simp [artinGaloisDef]

theorem abs_le_lem_486 (x : 𝓞 F) (n : ℕ) : logHeightFinrankDef_2 (x ^ n) ≤ n * logHeightFinrankDef_2 x := by
  induction n with
  | zero => simp [witt_subspace_eq_zero_lem_246]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [polynomial_rings_le_lem_316 (x ^ n) x]

theorem log_le_lem_1324 (n : ℤ) : 0 ≤ artinGaloisDef n := Real.log_nonneg (le_max_left _ _)

section PolynomialRingsNs232
variable {R : Type} [CommRing R] {r : ℕ}

abbrev injDef_40 (r : ℕ) : Fin 2 → CoreArithmeticNs2806 r := ![CoreArithmeticNs2806.coreArithmeticDef_472, CoreArithmeticNs2806.mvpolyPolyDerivDef]

theorem mvpoly_poly_inj_lt_lem : Function.Injective (injDef_40 r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem polynomial_rings_eq_of_mvpoly_poly_lem_624 (G : MvPolynomial (Fin 2) R) : mvpolyPolyDef_66 R r G = rename (injDef_40 r) G := by
  unfold mvpolyPolyDef_66
  rw [rename_eq_aeval]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem coeff_exists_of_mvpoly_poly_lem_14 (G : MvPolynomial (Fin 2) R) (c : CoreArithmeticNs2806 r →₀ ℕ) :
    (mvpolyPolyDef_66 R r G).coeff c = 0 ∨ ∃ u, (mvpolyPolyDef_66 R r G).coeff c = G.coeff u := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_624]
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (injDef_40 r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ mvpoly_poly_inj_lt_lem G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)

theorem coeff_eq_zero_of_mvpoly_poly_lem_6 (G : MvPolynomial (Fin 2) R) (c : CoreArithmeticNs2806 r →₀ ℕ) (x : CoreArithmeticNs2806 r)
    (hx : x ∉ Set.range (injDef_40 r)) (hc : c x ≠ 0) : (mvpolyPolyDef_66 R r G).coeff c = 0 := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_624]
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc

theorem polynomial_rings_lt_lem_112 : (CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem : CoreArithmeticNs2806 r) ∉ Set.range (injDef_40 r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

theorem mvpoly_poly_sum_lt_lem : (CoreArithmeticNs2806.IsCombinatoricsGraphLtPred14 : CoreArithmeticNs2806 r) ∉ Set.range (injDef_40 r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

theorem mvpoly_poly_sum_mem_lem_4 {ι : Type} (s : Finset ι) (f : ι → CoreArithmeticNs2806 r) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial (CoreArithmeticNs2806 r) R) = monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]

end PolynomialRingsNs232

theorem coeff_le_of_mvpoly_poly_lem_8 {r : ℕ} (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, logHeightFinrankDef_2 (G.coeff c) ≤ o) (c : CoreArithmeticNs2806 r →₀ ℕ) : logHeightFinrankDef_2 ((mvpolyPolyDef_66 (𝓞 F) r G).coeff c) ≤ o := by
  rcases coeff_exists_of_mvpoly_poly_lem_14 G c with h | ⟨u, h⟩
  · rw [h, log_height_eq_zero_lem_14]
    exact ho
  · rw [h]
    exact hG u

theorem coeff_le_of_mvpoly_poly_lem_48 {r : ℕ} (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, logHeightFinrankDef_2 (G.coeff c) ≤ o) (α : 𝓞 F) (m : CoreArithmeticNs2806 r →₀ ℕ) (x : CoreArithmeticNs2806 r)
    (hx : x ∉ Set.range (injDef_40 r)) (hm : m x ≠ 0) (c : CoreArithmeticNs2806 r →₀ ℕ) :
    logHeightFinrankDef_2 ((C α * mvpolyPolyDef_66 (𝓞 F) r G - monomial m 1).coeff c) ≤ logHeightFinrankDef_2 α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [coeff_eq_zero_of_mvpoly_poly_lem_6 G m x hx hm, mul_zero, zero_sub, combinatorics_graph_eq_lem_1380, witt_subspace_eq_zero_lem_246]
    linarith [log_height_ne_zero_lem_4 α]
  · rw [sub_zero]
    linarith [polynomial_rings_le_lem_316 α ((mvpolyPolyDef_66 (𝓞 F) r G).coeff c), coeff_le_of_mvpoly_poly_lem_8 G ho hG c]

end PolynomialRingsNs928

open PolynomialRingsNs928 in
theorem polynomial_rings_le_lem_998 : PolynomialRingsNs928 := by
  intro F _ _ r K' G s₀ n₀ M o hr ho hG hs hn hM i c
  have hs1 : artinGaloisDef s₀ ≤ o := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    nlinarith [log_le_lem_1324 s₀]
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [mvpolyPolyAbsDef_2, Matrix.cons_val_zero]
    rw [← C_pow, X_pow_eq_monomial, ← pow_one (X CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem), X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine (coeff_le_of_mvpoly_poly_lem_48 G ho hG _ _ CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem polynomial_rings_lt_lem_112 ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · have := abs_le_lem_486 (s₀ : 𝓞 F) r
      rw [combinatorics_graph_eq_lem_2140] at this
      linarith
  · simp only [mvpolyPolyAbsDef_2, Matrix.cons_val_one]
    rw [mvpolyPolyProdDef_48, mvpoly_poly_sum_mem_lem_4, ← pow_one (X CoreArithmeticNs2806.IsCombinatoricsGraphLtPred14), X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine (coeff_le_of_mvpoly_poly_lem_48 G ho hG _ _ CoreArithmeticNs2806.IsCombinatoricsGraphLtPred14 mvpoly_poly_sum_lt_lem ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · rw [combinatorics_graph_eq_lem_2140]
      linarith
  · simp only [mvpolyPolyAbsDef_2, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← pow_one (X CoreArithmeticNs2806.zeta), ← pow_one (X CoreArithmeticNs2806.beta), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul, coeff_sub, coeff_monomial, coeff_C]
    split_ifs with h1 h2 h2
    · subst h1
      have := congrArg (fun m : CoreArithmeticNs2806 r →₀ ℕ => m CoreArithmeticNs2806.zeta) h2
      simp at this
    · rw [sub_zero, witt_subspace_eq_zero_lem_246]
      linarith
    · rw [zero_sub, combinatorics_graph_eq_lem_1380, combinatorics_graph_eq_lem_2140]
      linarith
    · rw [sub_zero, log_height_eq_zero_lem_14]
      linarith
  · simp only [mvpolyPolyAbsDef_2, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [mvpolyPolyProdDef_18, mvpoly_poly_sum_mem_lem_4, ← pow_one (X CoreArithmeticNs2806.lead), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul, coeff_sub, coeff_monomial, coeff_monomial]
    split_ifs <;> simp only [sub_self, sub_zero, zero_sub, combinatorics_graph_eq_lem_1380, witt_subspace_eq_zero_lem_246, log_height_eq_zero_lem_14] <;> linarith
  · simp only [mvpolyPolyAbsDef_2, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    have matrix_linear_le_lem_250 (p q : MvPolynomial (CoreArithmeticNs2806 r) (𝓞 F)) : (p + q).coeff c = p.coeff c + q.coeff c := by simp
    rw [← pow_one (X CoreArithmeticNs2806.wittSubspaceDef_140), ← pow_one (X CoreArithmeticNs2806.coreArithmeticDef_472), ← pow_one (X CoreArithmeticNs2806.wittSubspaceDef_288),
      ← pow_one (X CoreArithmeticNs2806.mvpolyPolyDerivDef), X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul_monomial, monomial_mul_monomial, one_mul, coeff_sub, matrix_linear_le_lem_250, coeff_monomial, coeff_monomial, coeff_C]
    split_ifs with h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7
    · have := congrArg (fun m : CoreArithmeticNs2806 r →₀ ℕ => m CoreArithmeticNs2806.wittSubspaceDef_140) (h1.trans h2.symm)
      simp at this
    · have := congrArg (fun m : CoreArithmeticNs2806 r →₀ ℕ => m CoreArithmeticNs2806.wittSubspaceDef_140) (h1.trans h2.symm)
      simp at this
    · have := congrArg (fun m : CoreArithmeticNs2806 r →₀ ℕ => m CoreArithmeticNs2806.wittSubspaceDef_140) (h1.trans h4.symm)
      simp at this
    · rw [add_zero, sub_zero, witt_subspace_eq_zero_lem_246]
      linarith
    · have := congrArg (fun m : CoreArithmeticNs2806 r →₀ ℕ => m CoreArithmeticNs2806.wittSubspaceDef_288) (h5.trans core_arithmetic_eq_lem_23628.symm)
      simp at this
    · rw [zero_add, sub_zero, witt_subspace_eq_zero_lem_246]
      linarith
    · rw [add_zero, zero_sub, combinatorics_graph_eq_lem_1380, combinatorics_graph_eq_lem_2140]
      linarith
    · rw [add_zero, sub_zero, log_height_eq_zero_lem_14]
      linarith

end Arithmetic2.WittSubspaceNs82
