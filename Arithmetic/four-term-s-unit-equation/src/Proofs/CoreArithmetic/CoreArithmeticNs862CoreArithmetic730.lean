import Proofs.CoreArithmetic.CoreArithmeticNs862PrimeExists40

noncomputable section
namespace Arithmetic2.CoreArithmeticNs862
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven

variable {K F : Type} [Field K] [Field F] [Algebra K F] (E : Derivation K F F) (u θ η : Fin 4 → F) (δ : F → F)
def coreArithmeticDef_730 (i j : Fin 4) : F := artinGaloisDef_26 E (u i) - artinGaloisDef_26 E (u j)
def mvpolyPolyIdealDef_138 (i j : Fin 4) : F := coreArithmeticDef_730 E u i j - (θ i - θ j)
def absSumAbsDef (i : Fin 4) : F := -u i / u 3
def absDef_14 : F := coreArithmeticDef_730 E u 0 3 - coreArithmeticDef_730 E u 1 3 + coreArithmeticDef_730 E u 2 3
def matrix_linear_le_of_matrix_lem_2 (x y : F) : F := x * E y - y * E x
def core_arithmetic_eq_lem_10620 (i j : Fin 4) : F := η i - η j + δ (mvpolyPolyIdealDef_138 E u θ i j)
def CoreArithmeticNs3660 : F := matrix_linear_le_of_matrix_lem_2 E (coreArithmeticDef_730 E u 1 3) (coreArithmeticDef_730 E u 2 3)
def MatrixLinearNs2444 : F := δ (absDef_14 E u) * CoreArithmeticNs3660 E u - core_arithmetic_eq_lem_10620 E u θ η δ 1 3 * matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 2 3) +
  core_arithmetic_eq_lem_10620 E u θ η δ 2 3 * matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 1 3)
def coreArithmeticDef_2554 : F := coreArithmeticDef_730 E u 1 3 * core_arithmetic_eq_lem_10620 E u θ η δ 2 3 - coreArithmeticDef_730 E u 2 3 * core_arithmetic_eq_lem_10620 E u θ η δ 1 3
def IsSubmoduleIffPred42 (i : Fin 4) : F := δ (absSumAbsDef u i) / absSumAbsDef u i - coreArithmeticDef_2554 E u θ η δ / CoreArithmeticNs3660 E u * coreArithmeticDef_730 E u i 3
def coreArithmeticDef_1412 : F := MatrixLinearNs2444 E u θ η δ + CoreArithmeticNs3660 E u * absDef_14 E u * IsSubmoduleIffPred42 E u θ η δ 0 / 7
def CoreArithmeticNs820 : F := δ (absSumAbsDef u 0) / absSumAbsDef u 0 * coreArithmeticDef_730 E u 1 3 - δ (absSumAbsDef u 1) / absSumAbsDef u 1 * coreArithmeticDef_730 E u 0 3
def coreArithmeticDef_378 : F := matrix_linear_le_of_matrix_lem_2 E (coreArithmeticDef_730 E u 1 3) (coreArithmeticDef_730 E u 0 3) + coreArithmeticDef_730 E u 0 3 * coreArithmeticDef_730 E u 1 3 * (coreArithmeticDef_730 E u 0 3 - coreArithmeticDef_730 E u 1 3)
def MatrixLinearNs332 : F := coreArithmeticDef_378 E u - 6 / 7 * coreArithmeticDef_730 E u 1 3 * mvpolyPolyIdealDef_138 E u θ 0 3 ^ 2
def coreArithmeticDef_610 : F := absSumAbsDef u 0 * absSumAbsDef u 1 / absSumAbsDef u 2 ^ 3
def coreArithmeticDef_26 {α : Type} (m : Fin 4) (x : Fin 4 → α) : Fin 4 → α :=
  ![x, ![x 1, x 0, x 3, x 2], ![x 2, x 3, x 0, x 1], ![x 3, x 2, x 1, x 0]] m
structure PolynomialRingsNs280 : Prop where
  sum : u 0 + u 1 + u 2 + u 3 = 0
  ne : ∀ i, u i ≠ 0
  mvpolyPolyDef_720 : θ 0 + θ 2 = θ 1 + θ 3
  measurableDef_2 : η 0 + η 2 = η 1 + η 3
  IsAbelianHeightsLePred24 : ∀ i, E (θ i) = 0
variable {E u θ η δ} {w : Valuation F Γ}
theorem card_prod_ne_zero_lem {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (i : Fin 4) : P i := by
  fin_cases i
  exacts [a, b, c, d]
theorem core_arithmetic_eq_lem_7298 {α : Type} {P : α → Prop} {x : Fin 4 → α} (h : ∀ i, P (x i)) : ∀ m i, P (coreArithmeticDef_26 m x i) :=
  card_prod_ne_zero_lem h (card_prod_ne_zero_lem (h 1) (h 0) (h 3) (h 2)) (card_prod_ne_zero_lem (h 2) (h 3) (h 0) (h 1)) (card_prod_ne_zero_lem (h 3) (h 2) (h 1) (h 0))
theorem core_arithmetic_ne_lem_212 {α : Type} (x : Fin 4 → α) (m i : Fin 4) : coreArithmeticDef_26 m x i = x (coreArithmeticDef_26 m id i) := by
  fin_cases m <;> fin_cases i <;> rfl
theorem core_arithmetic_ne_lem_228 : ∀ m i j : Fin 4, i ≠ j → coreArithmeticDef_26 m id i ≠ coreArithmeticDef_26 m id j := by decide
theorem core_arithmetic_eq_lem_7190 : ∀ m : Fin 4, coreArithmeticDef_26 m id 0 = m := by decide
namespace PolynomialRingsNs280
variable (h : PolynomialRingsNs280 E u θ η)
include h
theorem coreArithmeticDef_26 (m : Fin 4) : PolynomialRingsNs280 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) := by
  refine ⟨?_, core_arithmetic_eq_lem_7298 (P := (· ≠ 0)) h.ne m, ?_, ?_, core_arithmetic_eq_lem_7298 (P := fun x => E x = 0) h.IsAbelianHeightsLePred24 m⟩ <;> fin_cases m <;>
    simp [CoreArithmeticNs862.coreArithmeticDef_26] <;>
    first | linear_combination h.sum | linear_combination h.mvpolyPolyDef_720 | linear_combination -h.mvpolyPolyDef_720 | linear_combination h.measurableDef_2 | linear_combination -h.measurableDef_2
theorem matrixLinearDef_936 (i : Fin 4) : absSumAbsDef u i ≠ 0 := div_ne_zero (neg_ne_zero.2 (h.ne i)) (h.ne 3)
theorem core_arithmetic_eq_lem_8922 (i : Fin 4) : artinGaloisDef_26 E (absSumAbsDef u i) = coreArithmeticDef_730 E u i 3 := by
  rw [absSumAbsDef, core_arithmetic_eq_zero_lem_898 (neg_ne_zero.2 (h.ne i)) (h.ne 3), map_neg, neg_div_neg_eq]; rfl
theorem IsPolynomialRingsExistsPred178 (i : Fin 4) : E (absSumAbsDef u i) = absSumAbsDef u i * coreArithmeticDef_730 E u i 3 := by rw [← h.core_arithmetic_eq_lem_8922, artinGaloisDef_26, mul_div_cancel₀ _ (h.matrixLinearDef_936 i)]
theorem core_arithmetic_eq_lem_20154 (i : Fin 4) : E (u i) = u i * artinGaloisDef_26 E (u i) := by rw [artinGaloisDef_26, mul_div_cancel₀ _ (h.ne i)]
theorem abelianHeightsDef_526 : absSumAbsDef u 0 + absSumAbsDef u 1 + absSumAbsDef u 2 = 1 := by
  have := h.ne 3
  simp only [absSumAbsDef]; field_simp; linear_combination -h.sum
theorem matrixDef_4 : absSumAbsDef u 0 * coreArithmeticDef_730 E u 0 3 + absSumAbsDef u 1 * coreArithmeticDef_730 E u 1 3 + absSumAbsDef u 2 * coreArithmeticDef_730 E u 2 3 = 0 := by
  simpa only [map_add, h.IsPolynomialRingsExistsPred178, Derivation.map_one_eq_zero] using congrArg E h.abelianHeightsDef_526
theorem matrix_linear_eq_lem_20 : absSumAbsDef u 0 * (E (coreArithmeticDef_730 E u 0 3) + coreArithmeticDef_730 E u 0 3 ^ 2) + absSumAbsDef u 1 * (E (coreArithmeticDef_730 E u 1 3) + coreArithmeticDef_730 E u 1 3 ^ 2) +
    absSumAbsDef u 2 * (E (coreArithmeticDef_730 E u 2 3) + coreArithmeticDef_730 E u 2 3 ^ 2) = 0 := by
  have := congrArg E h.matrixDef_4
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h.IsPolynomialRingsExistsPred178, map_zero] at this
  linear_combination this
theorem ArtinGaloisNs2132 (i j : Fin 4) : E (mvpolyPolyIdealDef_138 E u θ i j) = E (coreArithmeticDef_730 E u i j) := by
  rw [mvpolyPolyIdealDef_138, map_sub, map_sub E (θ i), h.IsAbelianHeightsLePred24, h.IsAbelianHeightsLePred24, sub_zero, sub_zero]
theorem core_arithmetic_eq_lem_1894 : mvpolyPolyIdealDef_138 E u θ 0 3 = absDef_14 E u + mvpolyPolyIdealDef_138 E u θ 1 3 - mvpolyPolyIdealDef_138 E u θ 2 3 := by
  simp only [mvpolyPolyIdealDef_138, absDef_14]; linear_combination -h.mvpolyPolyDef_720
theorem core_arithmetic_eq_lem_4492 (m : Fin 4) : coreArithmeticDef_610 (CoreArithmeticNs862.coreArithmeticDef_26 m u) * coreArithmeticDef_378 E (CoreArithmeticNs862.coreArithmeticDef_26 m u) ^ 4 = coreArithmeticDef_610 u * coreArithmeticDef_378 E u ^ 4 := by
  have a1 := congrArg E h.sum
  simp only [map_add, h.core_arithmetic_eq_lem_20154, map_zero] at a1
  have a2 := congrArg E a1
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h.core_arithmetic_eq_lem_20154, map_zero] at a2
  have key : ∀ i j : Fin 4, ∑ k, u k * ((artinGaloisDef_26 E (u i) * (artinGaloisDef_26 E (u j) ^ 2 + E (artinGaloisDef_26 E (u j))) -
      artinGaloisDef_26 E (u j) * (artinGaloisDef_26 E (u i) ^ 2 + E (artinGaloisDef_26 E (u i)))) + (artinGaloisDef_26 E (u i) ^ 2 + E (artinGaloisDef_26 E (u i)) -
      (artinGaloisDef_26 E (u j) ^ 2 + E (artinGaloisDef_26 E (u j)))) * artinGaloisDef_26 E (u k) + (artinGaloisDef_26 E (u j) - artinGaloisDef_26 E (u i)) * (artinGaloisDef_26 E (u k) ^ 2 + E (artinGaloisDef_26 E (u k)))) = 0 :=
    fun i j => by
      rw [Fin.sum_univ_four]
      linear_combination (artinGaloisDef_26 E (u i) * (artinGaloisDef_26 E (u j) ^ 2 + E (artinGaloisDef_26 E (u j))) -
        artinGaloisDef_26 E (u j) * (artinGaloisDef_26 E (u i) ^ 2 + E (artinGaloisDef_26 E (u i)))) * h.sum + (artinGaloisDef_26 E (u i) ^ 2 + E (artinGaloisDef_26 E (u i)) -
        (artinGaloisDef_26 E (u j) ^ 2 + E (artinGaloisDef_26 E (u j)))) * a1 + (artinGaloisDef_26 E (u j) - artinGaloisDef_26 E (u i)) * a2
  simp only [Fin.sum_univ_four] at key
  have e : coreArithmeticDef_378 E (CoreArithmeticNs862.coreArithmeticDef_26 m u) = CoreArithmeticNs862.coreArithmeticDef_26 m u 2 * coreArithmeticDef_378 E u / u 2 := by
    rw [eq_div_iff (h.ne 2)]
    revert m
    refine card_prod_ne_zero_lem ?_ ?_ ?_ ?_ <;> simp only [CoreArithmeticNs862.coreArithmeticDef_26, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, coreArithmeticDef_378, matrix_linear_le_of_matrix_lem_2, coreArithmeticDef_730, map_sub]
    · ring
    · linear_combination key 0 1
    · linear_combination key 1 3
    · linear_combination -key 0 3
  have := h.ne 0; have := h.ne 1; have := h.ne 2; have := h.ne 3
  refine (congrArg (fun z => coreArithmeticDef_610 (CoreArithmeticNs862.coreArithmeticDef_26 m u) * z ^ 4) e).trans ?_
  clear e
  revert m
  refine card_prod_ne_zero_lem ?_ ?_ ?_ ?_ <;> simp only [CoreArithmeticNs862.coreArithmeticDef_26, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, coreArithmeticDef_610, absSumAbsDef] <;> field_simp
end PolynomialRingsNs280

theorem mvpoly_poly_tot_deg_le_lem_236 (h : ConvexMeasureNs14 2 w δ) : δ 0 = 0 := by simpa using h.add 0 0
theorem matrix_linear_eq_of_lin_indep_matrix_lem_10 (h : ConvexMeasureNs14 2 w δ) {x y z : F} (a : w x ≤ w z) (b : w y ≤ w z) :
    ∃ r ∈ w.valuationSubring, δ (x + y) = δ x + δ y + 2 * z * r := by
  obtain ⟨r, hr, e⟩ := prime_exists_lem_40 (x := δ (x + y) - δ x - δ y) (y := 2 * z) ((h.add x y).trans (by
    rw [map_mul, Nat.cast_ofNat]; exact mul_le_mul' le_rfl (max_le a b)))
  exact ⟨r, hr, by linear_combination e⟩
theorem tot_deg_le_of_mvpoly_poly_lem_84 (h : ConvexMeasureNs14 2 w δ) {x y z : F} (a : w x ≤ w z) (b : w y ≤ w z) :
    ∃ r ∈ w.valuationSubring, δ (x - y) = δ x - δ y + 2 * z * r := by
  obtain ⟨r, hr, e⟩ := matrix_linear_eq_of_lin_indep_matrix_lem_10 h (w.map_sub_le a b) b
  rw [sub_add_cancel] at e
  exact ⟨-r, neg_mem hr, by linear_combination -e⟩
theorem mvpoly_poly_tot_deg_le_lem_190 (h : ConvexMeasureNs14 2 w δ) {y z : F} (b : w y ≤ w z) : ∃ r ∈ w.valuationSubring, δ (-y) = -δ y + 2 * z * r := by
  simpa [mvpoly_poly_tot_deg_le_lem_236 h] using tot_deg_le_of_mvpoly_poly_lem_84 h (x := 0) (by simp) b
theorem combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h : ConvexMeasureNs14 2 w δ) (x y : F) : ∃ r ∈ w.valuationSubring, δ (x * y) = x * δ y + y * δ x + 2 * (x * y) * r := by
  obtain ⟨r, hr, e⟩ := prime_exists_lem_40 (x := δ (x * y) - x * δ y - y * δ x) (y := 2 * (x * y)) ((h.mul x y).trans_eq (by
    rw [map_mul, map_mul, Nat.cast_ofNat]))
  exact ⟨r, hr, by linear_combination e⟩
theorem core_arithmetic_eq_lem_12712 (h2 : w 2 < 1) {x y : F} (a : w y = 1) (b : w (x - y) ≤ w 2) : w x = 1 :=
  (w.map_eq_of_sub_lt ((b.trans_lt h2).trans_eq a.symm)).trans a

variable (E u θ η w) in
structure ArtinGaloisNs1088 (x : F) : Prop extends PolynomialRingsNs280 E u θ η where
  two : w 2 < 1
  val_mem_fld : x ∈ w.valuationSubring
  convexMeasureDef_464 : w (absSumAbsDef u 0) = w (x ^ 28)
  g1 : w (absSumAbsDef u 1) = 1
  g2 : w (absSumAbsDef u 2) = 1
  un : ∀ i j, i ≠ j → w (θ i - θ j) = 1
  p1 : w (mvpolyPolyIdealDef_138 E u θ 1 3) ≤ w 2
  p2 : w (mvpolyPolyIdealDef_138 E u θ 2 3) ≤ w 2
  logSuppCoeffDef : w (x ^ 4 * absDef_14 E u) ≤ w 2
namespace ArtinGaloisNs1088
variable [CharZero F] {x : F} (h : ArtinGaloisNs1088 E u θ η w x)
include h
omit [CharZero F] in
theorem val_mem_lem_44 : (7 : F)⁻¹ ∈ w.valuationSubring :=
  complex_analytic_prop_lem_94 (core_arithmetic_eq_lem_12712 h.two w.map_one (core_arithmetic_le_lem_5160 (r := 3) (ofNat_mem _ _) (by norm_num)))
omit [CharZero F] in
theorem polynomial_rings_le_lem_12 : w (coreArithmeticDef_730 E u 1 3) = 1 := core_arithmetic_eq_lem_12712 h.two (h.un 1 3 (by decide)) h.p1
omit [CharZero F] in
theorem mvpoly_poly_eq_lem_1986 : w (coreArithmeticDef_730 E u 2 3) = 1 := core_arithmetic_eq_lem_12712 h.two (h.un 2 3 (by decide)) h.p2
omit [CharZero F] in
theorem tensorLiouvilleDef_20 : w (x ^ 4 * mvpolyPolyIdealDef_138 E u θ 0 3) ≤ w 2 := by
  rw [h.toPolynomialRingsNs280.core_arithmetic_eq_lem_1894, mul_sub, mul_add]
  exact w.map_sub_le (w.map_add_le h.logSuppCoeffDef ((core_arithmetic_le_lem_5160 (pow_mem h.val_mem_fld 4) (mul_comm _ _)).trans h.p1))
    ((core_arithmetic_le_lem_5160 (pow_mem h.val_mem_fld 4) (mul_comm _ _)).trans h.p2)
variable (hz : w (x ^ 7 * MatrixLinearNs332 E u θ) ≤ w 8)
include hz
theorem abelianHeightsDef_240 : w (CoreArithmeticNs3660 E u - -(coreArithmeticDef_730 E u 1 3 * coreArithmeticDef_730 E u 2 3 * (coreArithmeticDef_730 E u 2 3 - coreArithmeticDef_730 E u 1 3))) ≤ w 2 := by
  obtain ⟨r, hr, e1⟩ := prime_exists_lem_40 h.convexMeasureDef_464.le
  obtain ⟨s, hs, e2⟩ := prime_exists_lem_40 h.tensorLiouvilleDef_20
  obtain ⟨t, ht, matrix_linear_eq_lem_9940⟩ := prime_exists_lem_40 hz
  have := h.val_mem_fld; have := h.val_mem_lem_44
  have coreArithmeticDef_1982 : coreArithmeticDef_730 E u 1 3 ∈ w.valuationSubring := h.polynomial_rings_le_lem_12.le
  · rw [← one_mul (w _), ← h.g2, ← map_mul]
    refine core_arithmetic_le_lem_5160 (r := -(r * (4 * x ^ 21 * t + 12 * 7⁻¹ * coreArithmeticDef_730 E u 1 3 * x ^ 20 * s ^ 2))) (by vr) ?_
    simp only [MatrixLinearNs332, coreArithmeticDef_378, CoreArithmeticNs3660, matrix_linear_le_of_matrix_lem_2] at matrix_linear_eq_lem_9940 ⊢
    linear_combination coreArithmeticDef_730 E u 1 3 * h.toPolynomialRingsNs280.matrix_linear_eq_lem_20 - (E (coreArithmeticDef_730 E u 1 3) + coreArithmeticDef_730 E u 1 3 ^ 2) * h.toPolynomialRingsNs280.matrixDef_4 -
      (coreArithmeticDef_730 E u 1 3 * E (coreArithmeticDef_730 E u 0 3) - coreArithmeticDef_730 E u 0 3 * E (coreArithmeticDef_730 E u 1 3) + coreArithmeticDef_730 E u 0 3 * coreArithmeticDef_730 E u 1 3 * (coreArithmeticDef_730 E u 0 3 - coreArithmeticDef_730 E u 1 3)) * e1 -
      r * x ^ 21 * matrix_linear_eq_lem_9940 - r * x ^ 20 * (6 / 7 * coreArithmeticDef_730 E u 1 3) * (x ^ 4 * mvpolyPolyIdealDef_138 E u θ 0 3 + 2 * s) * e2
theorem MatrixLinearNs328 : w (CoreArithmeticNs3660 E u) = 1 := core_arithmetic_eq_lem_12712 h.two (by
  rw [Valuation.map_neg, map_mul, map_mul, h.polynomial_rings_le_lem_12, h.mvpoly_poly_eq_lem_1986, core_arithmetic_eq_lem_12712 h.two (h.un 2 1 (by decide))
    ((congrArg w (by simp only [mvpolyPolyIdealDef_138]; ring)).trans_le (w.map_sub_le h.p2 h.p1)), one_mul, one_mul]) (h.abelianHeightsDef_240 hz)
theorem PolynomialRingsNs244 : x ^ 7 * (matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 1 3) - coreArithmeticDef_730 E u 1 3 * absDef_14 E u * coreArithmeticDef_730 E u 0 3 / 7) ∈ w.valuationSubring ∧
    x ^ 7 * (matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 2 3) - coreArithmeticDef_730 E u 2 3 * absDef_14 E u * coreArithmeticDef_730 E u 0 3 / 7) ∈ w.valuationSubring := by
  have := h.val_mem_fld; have := h.val_mem_lem_44; have := complex_analytic_prop_lem_94 h.polynomial_rings_le_lem_12
  have coreArithmeticDef_1982 : coreArithmeticDef_730 E u 1 3 ∈ w.valuationSubring := h.polynomial_rings_le_lem_12.le
  have IsCoreArithmeticLePred324 : coreArithmeticDef_730 E u 2 3 ∈ w.valuationSubring := h.mvpoly_poly_eq_lem_1986.le
  have artinGaloisDef_192 : CoreArithmeticNs3660 E u ∈ w.valuationSubring := (h.MatrixLinearNs328 hz).le
  have matrix_linear_mem_lem_1936 : x ^ 7 * MatrixLinearNs332 E u θ ∈ w.valuationSubring := hz.trans (show (8 : F) ∈ w.valuationSubring by vr)
  have core_arithmetic_eq_lem_11810 : x ^ 4 * absDef_14 E u ∈ w.valuationSubring := h.logSuppCoeffDef.trans h.two.le
  have h_mem_hyp_1224 : θ 0 - θ 3 ∈ w.valuationSubring := (h.un 0 3 (by decide)).le
  have a0 : coreArithmeticDef_730 E u 1 3 ≠ 0 := fun z => by simpa [z] using h.polynomial_rings_le_lem_12
  have c1 : x ^ 7 * (matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 1 3) - coreArithmeticDef_730 E u 1 3 * absDef_14 E u * coreArithmeticDef_730 E u 0 3 / 7) ∈ w.valuationSubring := by
    rw [show x ^ 7 * (matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 1 3) - coreArithmeticDef_730 E u 1 3 * absDef_14 E u * coreArithmeticDef_730 E u 0 3 / 7) = -(x ^ 7 * MatrixLinearNs332 E u θ) -
      x ^ 7 * CoreArithmeticNs3660 E u - coreArithmeticDef_730 E u 1 3 * 7⁻¹ * x ^ 3 * ((6 * coreArithmeticDef_730 E u 1 3 + coreArithmeticDef_730 E u 2 3 - 12 * (θ 0 - θ 3)) *
        (x ^ 4 * absDef_14 E u + x ^ 4 * (coreArithmeticDef_730 E u 1 3 - coreArithmeticDef_730 E u 2 3)) + 6 * x ^ 4 * (θ 0 - θ 3) ^ 2) by
      simp only [MatrixLinearNs332, coreArithmeticDef_378, CoreArithmeticNs3660, matrix_linear_le_of_matrix_lem_2, absDef_14, mvpolyPolyIdealDef_138, map_add, map_sub]; ring]
    vr
  refine ⟨c1, ?_⟩
  rw [show x ^ 7 * (matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 2 3) - coreArithmeticDef_730 E u 2 3 * absDef_14 E u * coreArithmeticDef_730 E u 0 3 / 7) = (coreArithmeticDef_730 E u 1 3)⁻¹ *
    (coreArithmeticDef_730 E u 2 3 * (x ^ 7 * (matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 1 3) - coreArithmeticDef_730 E u 1 3 * absDef_14 E u * coreArithmeticDef_730 E u 0 3 / 7)) +
      x ^ 3 * (x ^ 4 * absDef_14 E u) * CoreArithmeticNs3660 E u) by simp only [CoreArithmeticNs3660, matrix_linear_le_of_matrix_lem_2]; field_simp; ring]
  vr
theorem shift {δ' : F → F} {φ : F} (hc : ∀ g, w (δ' g - δ g - φ * E g) ≤ w 2 * w g) :
    w (IsSubmoduleIffPred42 E u θ η δ' 1 - IsSubmoduleIffPred42 E u θ η δ 1) ≤ w 2 ∧ w (x ^ 7 * (coreArithmeticDef_1412 E u θ η δ' - coreArithmeticDef_1412 E u θ η δ)) ≤ w 4 ∧
      (x = 1 → w (MatrixLinearNs2444 E u θ η δ' - MatrixLinearNs2444 E u θ η δ) ≤ w 4) ∧ w (CoreArithmeticNs820 E u δ' - CoreArithmeticNs820 E u δ) ≤ w 2 * max 1 (w (coreArithmeticDef_730 E u 0 3)) := by
  have f : ∀ g, ∃ r ∈ w.valuationSubring, δ' g = δ g + φ * E g + 2 * g * r := fun g => by
    obtain ⟨r, hr, e⟩ := prime_exists_lem_40 ((hc g).trans_eq (map_mul w _ _).symm)
    exact ⟨r, hr, by linear_combination e⟩
  obtain ⟨abelianHeightsDef_526, _, e0⟩ := f (absDef_14 E u)
  obtain ⟨r1, _, e1⟩ := f (mvpolyPolyIdealDef_138 E u θ 1 3)
  obtain ⟨r2, _, e2⟩ := f (mvpolyPolyIdealDef_138 E u θ 2 3)
  obtain ⟨matrix_linear_le_lem_238, _, matrix_linear_eq_lem_9940⟩ := f (absSumAbsDef u 0)
  obtain ⟨matrix_linear_le_lem_1950, _, matrix_linear_eq_lem_662⟩ := f (absSumAbsDef u 1)
  obtain ⟨s1, _, f1⟩ := prime_exists_lem_40 h.p1
  obtain ⟨s2, _, f2⟩ := prime_exists_lem_40 h.p2
  obtain ⟨s0, _, linear_recurrence_eq_lem_96⟩ := prime_exists_lem_40 h.logSuppCoeffDef
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := h.PolynomialRingsNs244 hz
  have := h.val_mem_fld; have := h.val_mem_lem_44; have := complex_analytic_prop_lem_94 (h.MatrixLinearNs328 hz)
  have coreArithmeticDef_1982 : coreArithmeticDef_730 E u 1 3 ∈ w.valuationSubring := h.polynomial_rings_le_lem_12.le
  have IsCoreArithmeticLePred324 : coreArithmeticDef_730 E u 2 3 ∈ w.valuationSubring := h.mvpoly_poly_eq_lem_1986.le
  have artinGaloisDef_192 : CoreArithmeticNs3660 E u ∈ w.valuationSubring := (h.MatrixLinearNs328 hz).le
  have M0 : CoreArithmeticNs3660 E u ≠ 0 := fun z => by simpa [z] using h.MatrixLinearNs328 hz
  rw [h.toPolynomialRingsNs280.ArtinGaloisNs2132] at e1 e2
  have d1 : core_arithmetic_eq_lem_10620 E u θ η δ' 1 3 = core_arithmetic_eq_lem_10620 E u θ η δ 1 3 + φ * E (coreArithmeticDef_730 E u 1 3) + 4 * s1 * r1 := by
    simp only [core_arithmetic_eq_lem_10620]; linear_combination e1 + 2 * r1 * f1
  have d2 : core_arithmetic_eq_lem_10620 E u θ η δ' 2 3 = core_arithmetic_eq_lem_10620 E u θ η δ 2 3 + φ * E (coreArithmeticDef_730 E u 2 3) + 4 * s2 * r2 := by
    simp only [core_arithmetic_eq_lem_10620]; linear_combination e2 + 2 * r2 * f2
  have d3 : ∀ {i r}, δ' (absSumAbsDef u i) = δ (absSumAbsDef u i) + φ * E (absSumAbsDef u i) + 2 * absSumAbsDef u i * r →
      δ' (absSumAbsDef u i) / absSumAbsDef u i = δ (absSumAbsDef u i) / absSumAbsDef u i + φ * coreArithmeticDef_730 E u i 3 + 2 * r := fun {i r} e => by
    have := h.toPolynomialRingsNs280.matrixLinearDef_936 i
    rw [e, h.toPolynomialRingsNs280.IsPolynomialRingsExistsPred178]; field_simp
  have derivDef_48 : coreArithmeticDef_2554 E u θ η δ' / CoreArithmeticNs3660 E u = coreArithmeticDef_2554 E u θ η δ / CoreArithmeticNs3660 E u + φ +
      4 * (coreArithmeticDef_730 E u 1 3 * s2 * r2 - coreArithmeticDef_730 E u 2 3 * s1 * r1) * (CoreArithmeticNs3660 E u)⁻¹ := by
    field_simp
    simp only [coreArithmeticDef_2554, d1, d2, CoreArithmeticNs3660, matrix_linear_le_of_matrix_lem_2]; ring
  have matrixLinearDef_724 : MatrixLinearNs2444 E u θ η δ' = MatrixLinearNs2444 E u θ η δ + 2 * absDef_14 E u * abelianHeightsDef_526 * CoreArithmeticNs3660 E u - 4 * s1 * r1 * matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 2 3) +
      4 * s2 * r2 * matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 1 3) := by simp only [MatrixLinearNs2444, e0, d1, d2, CoreArithmeticNs3660, matrix_linear_le_of_matrix_lem_2]; ring
  refine ⟨core_arithmetic_le_lem_5160 (r := matrix_linear_le_lem_1950 - 2 * (coreArithmeticDef_730 E u 1 3 * s2 * r2 - coreArithmeticDef_730 E u 2 3 * s1 * r1) * (CoreArithmeticNs3660 E u)⁻¹ * coreArithmeticDef_730 E u 1 3) (by vr)
    (by simp only [IsSubmoduleIffPred42, d3 matrix_linear_eq_lem_662, derivDef_48]; ring), core_arithmetic_le_lem_5160 (r := x ^ 3 * s0 * CoreArithmeticNs3660 E u * (abelianHeightsDef_526 + matrix_linear_le_lem_238 * 7⁻¹) - s1 * r1 *
      (x ^ 7 * (matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 2 3) - coreArithmeticDef_730 E u 2 3 * absDef_14 E u * coreArithmeticDef_730 E u 0 3 / 7)) + s2 * r2 *
      (x ^ 7 * (matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 1 3) - coreArithmeticDef_730 E u 1 3 * absDef_14 E u * coreArithmeticDef_730 E u 0 3 / 7))) (by vr) ?_, ?_, ?_⟩
  · simp only [coreArithmeticDef_1412, IsSubmoduleIffPred42, d3 matrix_linear_eq_lem_9940, derivDef_48, matrixLinearDef_724]
    linear_combination 2 * x ^ 3 * CoreArithmeticNs3660 E u * (abelianHeightsDef_526 + matrix_linear_le_lem_238 * 7⁻¹) * linear_recurrence_eq_lem_96 - 4 / 7 * x ^ 7 * absDef_14 E u * coreArithmeticDef_730 E u 0 3 *
      (coreArithmeticDef_730 E u 1 3 * s2 * r2 - coreArithmeticDef_730 E u 2 3 * s1 * r1) * mul_inv_cancel₀ M0
  · rintro rfl
    refine core_arithmetic_le_lem_5160 (r := s0 * abelianHeightsDef_526 * CoreArithmeticNs3660 E u - s1 * r1 *
      (1 ^ 7 * (matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 2 3) - coreArithmeticDef_730 E u 2 3 * absDef_14 E u * coreArithmeticDef_730 E u 0 3 / 7)) + s2 * r2 *
      (1 ^ 7 * (matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 1 3) - coreArithmeticDef_730 E u 1 3 * absDef_14 E u * coreArithmeticDef_730 E u 0 3 / 7)) + 7⁻¹ * (2 * s0) *
      (2 * s0 + coreArithmeticDef_730 E u 1 3 - coreArithmeticDef_730 E u 2 3) * (coreArithmeticDef_730 E u 1 3 * s2 * r2 - coreArithmeticDef_730 E u 2 3 * s1 * r1)) (by vr) ?_
    rw [matrixLinearDef_724, ← linear_recurrence_eq_lem_96]
    have : coreArithmeticDef_730 E u 0 3 = absDef_14 E u + coreArithmeticDef_730 E u 1 3 - coreArithmeticDef_730 E u 2 3 := by rw [absDef_14]; ring
    linear_combination 2 * abelianHeightsDef_526 * CoreArithmeticNs3660 E u * linear_recurrence_eq_lem_96 + 4 / 7 * absDef_14 E u * (coreArithmeticDef_730 E u 1 3 * s2 * r2 - coreArithmeticDef_730 E u 2 3 * s1 * r1) * this
  · rw [show CoreArithmeticNs820 E u δ' - CoreArithmeticNs820 E u δ = 2 * (matrix_linear_le_lem_238 * coreArithmeticDef_730 E u 1 3 - coreArithmeticDef_730 E u 0 3 * matrix_linear_le_lem_1950) by simp only [CoreArithmeticNs820, d3 matrix_linear_eq_lem_9940, d3 matrix_linear_eq_lem_662]; ring, map_mul]
    exact mul_le_mul' le_rfl (w.map_sub_le (le_max_of_le_left (show _ ∈ w.valuationSubring by vr))
      (le_max_of_le_right (core_arithmetic_le_lem_5160 (by assumption) rfl)))
end ArtinGaloisNs1088
theorem ArtinGaloisNs1088.core_arithmetic_le_lem_4662 [CharZero F] (h : ArtinGaloisNs1088 E u θ η w 1) (hz : w (1 ^ 7 * MatrixLinearNs332 E u θ) ≤ w 8) (ap : ConvexMeasureNs14 2 w δ) (m : Fin 4) :
    w (MatrixLinearNs2444 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) δ - MatrixLinearNs2444 E u θ η δ) ≤ w 4 := by
  have logSuppCoeffDef : w (absDef_14 E u) ≤ w 2 := by simpa using h.logSuppCoeffDef
  have := h.val_mem_lem_44
  have coreArithmeticDef_1982 : coreArithmeticDef_730 E u 1 3 ∈ w.valuationSubring := h.polynomial_rings_le_lem_12.le
  have IsCoreArithmeticLePred324 : coreArithmeticDef_730 E u 2 3 ∈ w.valuationSubring := h.mvpoly_poly_eq_lem_1986.le
  have artinGaloisDef_192 : CoreArithmeticNs3660 E u ∈ w.valuationSubring := (h.MatrixLinearNs328 hz).le
  have core_arithmetic_eq_lem_11810 : absDef_14 E u ∈ w.valuationSubring := logSuppCoeffDef.trans h.two.le
  have n : ∀ {y}, y ∈ w.valuationSubring → 1 ^ 7 * (matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) y - y * absDef_14 E u * coreArithmeticDef_730 E u 0 3 / 7) ∈ w.valuationSubring →
      matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) y ∈ w.valuationSubring := fun {y} a b => by
    have : y * absDef_14 E u * (absDef_14 E u + coreArithmeticDef_730 E u 1 3 - coreArithmeticDef_730 E u 2 3) * 7⁻¹ ∈ w.valuationSubring := by vr
    convert add_mem b this using 1
    simp only [absDef_14]; ring
  have n1 := n coreArithmeticDef_1982 (h.PolynomialRingsNs244 hz).1
  have polynomial_rings_not_lem_24 := n IsCoreArithmeticLePred324 (h.PolynomialRingsNs244 hz).2
  have witt_subspace_eq_lem_336 := w.map_sub_le logSuppCoeffDef h.p2
  have core_arithmetic_exists_lem_182 := w.map_add_le witt_subspace_eq_lem_336 h.p1
  have matrix_linear_ne_zero_lem_334 := w.map_sub_le core_arithmetic_exists_lem_182 h.p2
  obtain ⟨r1, _, e1⟩ := tot_deg_le_of_mvpoly_poly_lem_84 ap logSuppCoeffDef h.p2
  obtain ⟨r2, _, e2⟩ := matrix_linear_eq_of_lin_indep_matrix_lem_10 ap witt_subspace_eq_lem_336 h.p1
  obtain ⟨matrix_linear_le_lem_238, _, matrix_linear_eq_lem_9940⟩ := tot_deg_le_of_mvpoly_poly_lem_84 ap core_arithmetic_exists_lem_182 h.p2
  obtain ⟨matrix_linear_le_lem_1950, _, matrix_linear_eq_lem_662⟩ := mvpoly_poly_tot_deg_le_lem_190 ap logSuppCoeffDef
  obtain ⟨val_fld_864, _, matrix_linear_eq_lem_8308⟩ := mvpoly_poly_tot_deg_le_lem_190 ap h.p1
  obtain ⟨prop_fld_2136, _, core_arithmetic_eq_lem_18972⟩ := mvpoly_poly_tot_deg_le_lem_190 ap h.p2
  obtain ⟨prop_fld_1418, _, h_eq_hyp_5750⟩ := mvpoly_poly_tot_deg_le_lem_190 ap witt_subspace_eq_lem_336
  obtain ⟨prop_fld_2338, _, witt_subspace_eq_lem_2668⟩ := mvpoly_poly_tot_deg_le_lem_190 ap matrix_linear_ne_zero_lem_334
  have mvpolyPolyDef_720 := h.mvpolyPolyDef_720
  have measurableDef_2 : η 0 = η 1 + η 3 - η 2 := by linear_combination h.measurableDef_2
  have key : ∀ (m : Fin 4) (g p q r : F), r ∈ w.valuationSubring → absDef_14 E (coreArithmeticDef_26 m u) = g → mvpolyPolyIdealDef_138 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) 1 3 = p →
      mvpolyPolyIdealDef_138 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) 2 3 = q → δ g * CoreArithmeticNs3660 E (coreArithmeticDef_26 m u) - (coreArithmeticDef_26 m η 1 - coreArithmeticDef_26 m η 3 + δ p) * matrix_linear_le_of_matrix_lem_2 E g (coreArithmeticDef_730 E (coreArithmeticDef_26 m u) 2 3) +
        (coreArithmeticDef_26 m η 2 - coreArithmeticDef_26 m η 3 + δ q) * matrix_linear_le_of_matrix_lem_2 E g (coreArithmeticDef_730 E (coreArithmeticDef_26 m u) 1 3) - MatrixLinearNs2444 E u θ η δ = 4 * r →
      w (MatrixLinearNs2444 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) δ - MatrixLinearNs2444 E u θ η δ) ≤ w 4 := by
    rintro m _ _ _ r hr rfl rfl rfl e
    exact core_arithmetic_le_lem_5160 hr e
  revert m
  refine card_prod_ne_zero_lem (by simp [coreArithmeticDef_26]) ?_ ?_ ?_
  · refine key 1 (-absDef_14 E u) (absDef_14 E u - mvpolyPolyIdealDef_138 E u θ 2 3 + mvpolyPolyIdealDef_138 E u θ 1 3 - mvpolyPolyIdealDef_138 E u θ 2 3) (-mvpolyPolyIdealDef_138 E u θ 2 3)
      (-(matrix_linear_le_lem_1950 * (CoreArithmeticNs3660 E u + matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 2 3))) - (r1 + r2 + matrix_linear_le_lem_238) * matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 2 3) -
        prop_fld_2136 * (matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 1 3) - 2 * matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 2 3))) (by vr)
      (by simp only [CoreArithmeticNs862.coreArithmeticDef_26, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, absDef_14, coreArithmeticDef_730]; ring) (by simp only [CoreArithmeticNs862.coreArithmeticDef_26, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, absDef_14, mvpolyPolyIdealDef_138, coreArithmeticDef_730]; linear_combination -mvpolyPolyDef_720) (by simp only [CoreArithmeticNs862.coreArithmeticDef_26, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, mvpolyPolyIdealDef_138, coreArithmeticDef_730]; ring) ?_
    rw [matrix_linear_eq_lem_662, matrix_linear_eq_lem_9940, e2, e1, core_arithmetic_eq_lem_18972, MatrixLinearNs2444, core_arithmetic_eq_lem_10620, core_arithmetic_eq_lem_10620]
    generalize δ (absDef_14 E u) = d0, δ (mvpolyPolyIdealDef_138 E u θ 1 3) = d1, δ (mvpolyPolyIdealDef_138 E u θ 2 3) = d2
    simp only [CoreArithmeticNs862.coreArithmeticDef_26, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, CoreArithmeticNs3660, matrix_linear_le_of_matrix_lem_2, absDef_14, coreArithmeticDef_730, measurableDef_2, map_sub, map_add, map_neg]; ring
  · refine key 2 (absDef_14 E u) (-mvpolyPolyIdealDef_138 E u θ 1 3) (absDef_14 E u - mvpolyPolyIdealDef_138 E u θ 2 3)
      (val_fld_864 * matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 2 3) - r1 * matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 1 3)) (by vr)
      (by simp only [CoreArithmeticNs862.coreArithmeticDef_26, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, absDef_14, coreArithmeticDef_730]; ring) (by simp only [CoreArithmeticNs862.coreArithmeticDef_26, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, mvpolyPolyIdealDef_138, coreArithmeticDef_730]; ring) (by simp only [CoreArithmeticNs862.coreArithmeticDef_26, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, absDef_14, mvpolyPolyIdealDef_138, coreArithmeticDef_730]; linear_combination -mvpolyPolyDef_720) ?_
    rw [matrix_linear_eq_lem_8308, e1, MatrixLinearNs2444, core_arithmetic_eq_lem_10620, core_arithmetic_eq_lem_10620]
    generalize δ (absDef_14 E u) = d0, δ (mvpolyPolyIdealDef_138 E u θ 1 3) = d1, δ (mvpolyPolyIdealDef_138 E u θ 2 3) = d2
    simp only [CoreArithmeticNs862.coreArithmeticDef_26, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, CoreArithmeticNs3660, matrix_linear_le_of_matrix_lem_2, absDef_14, coreArithmeticDef_730, measurableDef_2, map_sub, map_add, map_neg]; ring
  · refine key 3 (-absDef_14 E u) (-(absDef_14 E u - mvpolyPolyIdealDef_138 E u θ 2 3 + mvpolyPolyIdealDef_138 E u θ 1 3 - mvpolyPolyIdealDef_138 E u θ 2 3)) (-(absDef_14 E u - mvpolyPolyIdealDef_138 E u θ 2 3))
      (matrix_linear_le_lem_1950 * (matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 2 3) - matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 1 3) - CoreArithmeticNs3660 E u) +
        (prop_fld_2338 - r1 - r2 - matrix_linear_le_lem_238) * matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 2 3) +
        (prop_fld_1418 - r1) * (matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 1 3) - 2 * matrix_linear_le_of_matrix_lem_2 E (absDef_14 E u) (coreArithmeticDef_730 E u 2 3))) (by vr)
      (by simp only [CoreArithmeticNs862.coreArithmeticDef_26, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, absDef_14, coreArithmeticDef_730]; ring) (by simp only [CoreArithmeticNs862.coreArithmeticDef_26, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, absDef_14, mvpolyPolyIdealDef_138, coreArithmeticDef_730]; linear_combination mvpolyPolyDef_720)
      (by simp only [CoreArithmeticNs862.coreArithmeticDef_26, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, absDef_14, mvpolyPolyIdealDef_138, coreArithmeticDef_730]; linear_combination mvpolyPolyDef_720) ?_
    rw [matrix_linear_eq_lem_662, witt_subspace_eq_lem_2668, h_eq_hyp_5750, matrix_linear_eq_lem_9940, e2, e1, MatrixLinearNs2444, core_arithmetic_eq_lem_10620, core_arithmetic_eq_lem_10620]
    generalize δ (absDef_14 E u) = d0, δ (mvpolyPolyIdealDef_138 E u θ 1 3) = d1, δ (mvpolyPolyIdealDef_138 E u θ 2 3) = d2
    simp only [CoreArithmeticNs862.coreArithmeticDef_26, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, CoreArithmeticNs3660, matrix_linear_le_of_matrix_lem_2, absDef_14, coreArithmeticDef_730, measurableDef_2, map_sub, map_add, map_neg]; ring

end Arithmetic2.CoreArithmeticNs862
