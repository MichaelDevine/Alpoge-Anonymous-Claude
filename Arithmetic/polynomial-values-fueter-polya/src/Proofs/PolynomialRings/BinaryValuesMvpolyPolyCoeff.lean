module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
open MvPolynomial Finsupp

namespace PolynomialRingsNs2072

theorem mvpoly_poly_coeff_eq_lem_76 {m n : Fin 2 →₀ ℕ} (h0 : m 0 = n 0) (h1 : m 1 = n 1) : m = n := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem polynomial_rings_iff_lem_20 (m : Fin 2 →₀ ℕ) : 3 * wt (2 / 3) m = ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) := by
  simp only [wt]; push_cast; ring

theorem polynomial_rings_iff_lem_52 (m : Fin 2 →₀ ℕ) : wt (2 / 3) m ≤ 4 ↔ 2 * m 0 + 3 * m 1 ≤ 12 := by
  have h := polynomial_rings_iff_lem_20 m
  constructor
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) ≤ 12 := by linarith
    exact_mod_cast this
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) ≤ 12 := by exact_mod_cast hw
    linarith

theorem combinatorics_graph_iff_lem_284 (m : Fin 2 →₀ ℕ) : wt (2 / 3) m = 4 ↔ 2 * m 0 + 3 * m 1 = 12 := by
  have h := polynomial_rings_iff_lem_20 m
  constructor
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) = 12 := by linarith
    exact_mod_cast this
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) = 12 := by exact_mod_cast hw
    linarith

abbrev polynomialRingsDef_688 : Fin 2 →₀ ℕ := single 0 6

abbrev polynomialRingsDef_1162 : Fin 2 →₀ ℕ := single 0 3 + single 1 2

abbrev polynomialRingsDef_968 : Fin 2 →₀ ℕ := single 1 4

theorem polynomial_rings_eq_lem_3296 {m : Fin 2 →₀ ℕ} (h : 2 * m 0 + 3 * m 1 = 12) :
    m = polynomialRingsDef_688 ∨ m = polynomialRingsDef_1162 ∨ m = polynomialRingsDef_968 := by
  rcases (by omega : (m 0 = 6 ∧ m 1 = 0) ∨ (m 0 = 3 ∧ m 1 = 2) ∨ (m 0 = 0 ∧ m 1 = 4))
    with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl (mvpoly_poly_coeff_eq_lem_76 (by simp [h0]) (by simp [h1]))
  · exact Or.inr (Or.inl (mvpoly_poly_coeff_eq_lem_76 (by simp [h0]) (by simp [h1])))
  · exact Or.inr (Or.inr (mvpoly_poly_coeff_eq_lem_76 (by simp [h0]) (by simp [h1])))

theorem poly_coeff_eq_lem_48 (f : BinaryPolynomial) : core_arithmetic_eq_lem_258 f (2 / 3) 4 = Polynomial.C (f.coeff polynomialRingsDef_688) * Polynomial.X ^ 6 +
    Polynomial.C (f.coeff polynomialRingsDef_1162) * Polynomial.X ^ 3 + Polynomial.C (f.coeff polynomialRingsDef_968) := by
  classical
  have hW : ∀ m ∈ ({polynomialRingsDef_688, polynomialRingsDef_1162, polynomialRingsDef_968} : Finset (Fin 2 →₀ ℕ)),
      wt (2 / 3) m = 4 := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [combinatorics_graph_iff_lem_284]
    rcases hm with rfl | rfl | rfl <;> simp
  unfold core_arithmetic_eq_lem_258
  rw [Finset.sum_subset (s₂ := ({polynomialRingsDef_688, polynomialRingsDef_1162, polynomialRingsDef_968} : Finset (Fin 2 →₀ ℕ)))]
  · rw [Finset.sum_insert
      (by simp [Finset.mem_insert, Finset.mem_singleton, Finsupp.ext_iff, Fin.forall_fin_two]),
      Finset.sum_insert (by simp [Finset.mem_singleton, Finsupp.ext_iff, Fin.forall_fin_two]),
      Finset.sum_singleton]
    simp [Polynomial.C_mul_X_pow_eq_monomial, add_assoc]
  · intro m hm
    rw [Finset.mem_filter, combinatorics_graph_iff_lem_284] at hm
    rcases polynomial_rings_eq_lem_3296 hm.2 with rfl | rfl | rfl <;> simp
  · intro m hm hm'
    have : m ∉ f.support := fun hs => hm' (Finset.mem_filter.2 ⟨hs, hW m hm⟩)
    rw [MvPolynomial.mem_support_iff, not_not] at this
    simp [this]

theorem polynomial_rings_ne_zero_of_poly_lem (polynomial_rings_prop_lem_1164 matrix_linear_eq_lem_12938 c0 : ℚ) (a : ℝ) (ha : 0 < a)
    (hm : ((Polynomial.C polynomial_rings_prop_lem_1164 * Polynomial.X ^ 6 + Polynomial.C matrix_linear_eq_lem_12938 * Polynomial.X ^ 3 +
      Polynomial.C c0).map (algebraMap ℚ ℝ)).rootMultiplicity a = 2) :
    matrix_linear_eq_lem_12938 ≠ 0 ∧ ((-2 * c0 / matrix_linear_eq_lem_12938 : ℚ) : ℝ) = a ^ 3 := by
  set p := (Polynomial.C polynomial_rings_prop_lem_1164 * Polynomial.X ^ 6 + Polynomial.C matrix_linear_eq_lem_12938 * Polynomial.X ^ 3 +
      Polynomial.C c0).map (algebraMap ℚ ℝ) with hp
  have hp0 : p ≠ 0 := by
    intro h; rw [h, Polynomial.rootMultiplicity_zero] at hm; exact absurd hm (by norm_num)
  have h2 := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp0).1 (by rw [hm]; norm_num)
  obtain ⟨he, hd⟩ := h2
  simp only [hp, Polynomial.IsRoot, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add,
    Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C,
    add_zero, eq_ratCast] at he hd
  push_cast at he hd
  have matrix_linear_eq_lem_2406 : a ^ 2 ≠ 0 := by positivity
  have hk : 3 * a ^ 2 * (2 * (polynomial_rings_prop_lem_1164 : ℝ) * a ^ 3 + matrix_linear_eq_lem_12938) = 0 := by linear_combination hd
  have hk' : 2 * (polynomial_rings_prop_lem_1164 : ℝ) * a ^ 3 + matrix_linear_eq_lem_12938 = 0 := by
    rcases mul_eq_zero.1 hk with h | h
    · exact absurd h (by positivity)
    · exact h
  have hc3 : matrix_linear_eq_lem_12938 ≠ 0 := by
    intro h3
    have h_eq_hyp_9622 : (matrix_linear_eq_lem_12938 : ℝ) = 0 := by exact_mod_cast h3
    have core_arithmetic_eq_lem_23628 : (polynomial_rings_prop_lem_1164 : ℝ) = 0 := by
      have : (polynomial_rings_prop_lem_1164 : ℝ) * (2 * a ^ 3) = 0 := by linear_combination hk' - h_eq_hyp_9622
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (by positivity)
    have h0 : (c0 : ℝ) = 0 := by linear_combination he - a ^ 6 * core_arithmetic_eq_lem_23628 - a ^ 3 * h_eq_hyp_9622
    apply hp0
    have h_step_hyp_52756 : polynomial_rings_prop_lem_1164 = 0 := by exact_mod_cast core_arithmetic_eq_lem_23628
    have h0q : c0 = 0 := by exact_mod_cast h0
    rw [hp, h_step_hyp_52756, h3, h0q]; simp
  refine ⟨hc3, ?_⟩
  have h_ne_zero_hyp_168 : (matrix_linear_eq_lem_12938 : ℝ) ≠ 0 := by exact_mod_cast hc3
  have key : -2 * (c0 : ℝ) = matrix_linear_eq_lem_12938 * a ^ 3 := by linear_combination (-2) * he + a ^ 3 * hk'
  push_cast
  rw [key]; field_simp

theorem polynomial_rings_eq_lem_4058 (r : ℚ) : (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) : BinaryPolynomial) =
    monomial (single 0 3 + single 1 1) 1 - monomial (single 1 3) r := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial,
    show (X 1 : BinaryPolynomial) = monomial (single 1 1) 1 from rfl, mul_sub,
    monomial_mul_monomial, monomial_mul_monomial,
    add_comm (single 1 1), ← single_add]
  norm_num

end PolynomialRingsNs2072

open PolynomialRingsNs2072 in
theorem polynomial_rings_eq_lem_3076 : IsDerivSuppExistsPred := by
  intro f a htop ha hm
  rw [sumDef_10, poly_coeff_eq_lem_48] at hm
  obtain ⟨hc3, hr⟩ := polynomial_rings_ne_zero_of_poly_lem _ _ _ a ha hm
  have hc : 2 * f.coeff polynomialRingsDef_1162 ≠ 0 := mul_ne_zero two_ne_zero hc3
  have hw : ∀ n ∈ f.support, 2 * n 0 + 3 * n 1 ≤ 12 := fun n hn => (polynomial_rings_iff_lem_52 n).1 (htop.1 n hn)
  refine ⟨2 * f.coeff polynomialRingsDef_1162, -2 * f.coeff polynomialRingsDef_968 / f.coeff polynomialRingsDef_1162,
    C (1 / (2 * f.coeff polynomialRingsDef_1162)) * pderiv 1 f -
      X 1 * (X 0 ^ 3 - C (-2 * f.coeff polynomialRingsDef_968 / f.coeff polynomialRingsDef_1162) * X 1 ^ 2),
    hc, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < ((-2 * f.coeff polynomialRingsDef_968 / f.coeff polynomialRingsDef_1162 : ℚ) : ℝ) := hr ▸ pow_pos ha 3
    exact_mod_cast this
  · intro m hm'
    by_contra hlt
    apply (MvPolynomial.mem_support_iff.1 hm')
    rw [coeff_sub, coeff_C_mul, coeff_pderiv, polynomial_rings_eq_lem_4058, coeff_sub, coeff_monomial, coeff_monomial]
    have coeff_ne_zero_of_val_lem : (single 1 3 : Fin 2 →₀ ℕ) ≠ single 0 3 + single 1 1 := fun h => by
      simpa using congrArg (fun n => n 0) h
    by_cases h_eq_hyp_32 : 2 * m 0 + 3 * m 1 = 9
    · rcases (by omega : (m 0 = 3 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 3)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hm1 : m = single 0 3 + single 1 1 := mvpoly_poly_coeff_eq_lem_76 (by simp [h0]) (by simp [h1])
        have he : single 0 3 + single 1 1 + single 1 1 = polynomialRingsDef_1162 := mvpoly_poly_coeff_eq_lem_76 (by simp) (by simp)
        rw [hm1, he, ite_eq_left rfl, ite_eq_right coeff_ne_zero_of_val_lem]
        simp only [Finsupp.add_apply, single_eq_same, single_apply]
        field_simp
        norm_num
      · have hm1 : m = single 1 3 := mvpoly_poly_coeff_eq_lem_76 (by simp [h0]) (by simp [h1])
        have he : single 1 3 + single 1 1 = polynomialRingsDef_968 := mvpoly_poly_coeff_eq_lem_76 (by simp) (by simp)
        rw [hm1, he, ite_eq_left rfl, ite_eq_right (Ne.symm coeff_ne_zero_of_val_lem)]
        simp only [single_eq_same]
        field_simp
        norm_num
        ring
    · have hz : f.coeff (m + single 1 1) = 0 := by
        by_contra h
        have := hw _ (MvPolynomial.mem_support_iff.2 h)
        simp at this
        omega
      have hn1 : single 0 3 + single 1 1 ≠ m := fun h => h_eq_hyp_32 (by subst h; simp)
      have hn2 : single 1 3 ≠ m := fun h => h_eq_hyp_32 (by subst h; simp)
      rw [hz, ite_eq_right hn1, ite_eq_right hn2]
      simp
  · have hsub : ∀ x y : BinaryPolynomial, x + (y - x) = y := fun x y => by ring
    rw [hsub, ← mul_assoc, ← C_mul, mul_one_div_cancel hc, C_1,    one_mul]

end Arithmetic2.Deduction.BinaryValues
