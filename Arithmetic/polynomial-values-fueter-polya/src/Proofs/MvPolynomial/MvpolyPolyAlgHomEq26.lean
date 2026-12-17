module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
open MvPolynomial Finsupp

namespace MvpolyPolyNs79

theorem aux_lem_10768 {m n : Fin 2 →₀ ℕ} (h0 : m 0 = n 0) (h1 : m 1 = n 1) : m = n := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem aux_eq_lem_487 (m : Fin 2 →₀ ℕ) : 3 * wt (2 / 3) m = ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) := by
  simp only [wt]; push_cast; ring

theorem aux_iff_lem_212 (m : Fin 2 →₀ ℕ) : wt (2 / 3) m ≤ 4 ↔ 2 * m 0 + 3 * m 1 ≤ 12 := by
  have h := aux_eq_lem_487 m
  constructor
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) ≤ 12 := by linarith
    exact_mod_cast this
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) ≤ 12 := by exact_mod_cast hw
    linarith

theorem aux_iff_lem_1324 (m : Fin 2 →₀ ℕ) : wt (2 / 3) m = 4 ↔ 2 * m 0 + 3 * m 1 = 12 := by
  have h := aux_eq_lem_487 m
  constructor
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) = 12 := by linarith
    exact_mod_cast this
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) = 12 := by exact_mod_cast hw
    linarith

abbrev auxDef_7794 : Fin 2 →₀ ℕ := single 0 6

abbrev auxDef_13076 : Fin 2 →₀ ℕ := single 0 3 + single 1 2

abbrev auxDef_10883 : Fin 2 →₀ ℕ := single 1 4

theorem aux_sym_5114 {m : Fin 2 →₀ ℕ} (h : 2 * m 0 + 3 * m 1 = 12) :
    m = auxDef_7794 ∨ m = auxDef_13076 ∨ m = auxDef_10883 := by
  rcases (by omega : (m 0 = 6 ∧ m 1 = 0) ∨ (m 0 = 3 ∧ m 1 = 2) ∨ (m 0 = 0 ∧ m 1 = 4))
    with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl (aux_lem_10768 (by simp [h0]) (by simp [h1]))
  · exact Or.inr (Or.inl (aux_lem_10768 (by simp [h0]) (by simp [h1])))
  · exact Or.inr (Or.inr (aux_lem_10768 (by simp [h0]) (by simp [h1])))

theorem aux_eq_lem_13588 (f : aux_sym_3199) : aux_decl_391 f (2 / 3) 4 = Polynomial.C (f.coeff auxDef_7794) * Polynomial.X ^ 6 +
    Polynomial.C (f.coeff auxDef_13076) * Polynomial.X ^ 3 + Polynomial.C (f.coeff auxDef_10883) := by
  classical
  have hW : ∀ m ∈ ({auxDef_7794, auxDef_13076, auxDef_10883} : Finset (Fin 2 →₀ ℕ)),
      wt (2 / 3) m = 4 := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [aux_iff_lem_1324]
    rcases hm with rfl | rfl | rfl <;> simp
  unfold aux_decl_391
  rw [Finset.sum_subset (s₂ := ({auxDef_7794, auxDef_13076, auxDef_10883} : Finset (Fin 2 →₀ ℕ)))]
  · rw [Finset.sum_insert
      (by simp [Finset.mem_insert, Finset.mem_singleton, Finsupp.ext_iff, Fin.forall_fin_two]),
      Finset.sum_insert (by simp [Finset.mem_singleton, Finsupp.ext_iff, Fin.forall_fin_two]),
      Finset.sum_singleton]
    simp [Polynomial.C_mul_X_pow_eq_monomial, add_assoc]
  · intro m hm
    rw [Finset.mem_filter, aux_iff_lem_1324] at hm
    rcases aux_sym_5114 hm.2 with rfl | rfl | rfl <;> simp
  · intro m hm hm'
    have : m ∉ f.support := fun hs => hm' (Finset.mem_filter.2 ⟨hs, hW m hm⟩)
    rw [MvPolynomial.mem_support_iff, not_not] at this
    simp [this]

theorem ne_zero_of_poly_alg_hom_lem_2 (aux_sym_6327 aux_sym_10146 c0 : ℚ) (a : ℝ) (ha : 0 < a)
    (hm : ((Polynomial.C aux_sym_6327 * Polynomial.X ^ 6 + Polynomial.C aux_sym_10146 * Polynomial.X ^ 3 +
      Polynomial.C c0).map (algebraMap ℚ ℝ)).rootMultiplicity a = 2) :
    aux_sym_10146 ≠ 0 ∧ ((-2 * c0 / aux_sym_10146 : ℚ) : ℝ) = a ^ 3 := by
  set p := (Polynomial.C aux_sym_6327 * Polynomial.X ^ 6 + Polynomial.C aux_sym_10146 * Polynomial.X ^ 3 +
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
  have aux_sym_2090 : a ^ 2 ≠ 0 := by positivity
  have hk : 3 * a ^ 2 * (2 * (aux_sym_6327 : ℝ) * a ^ 3 + aux_sym_10146) = 0 := by linear_combination hd
  have hk' : 2 * (aux_sym_6327 : ℝ) * a ^ 3 + aux_sym_10146 = 0 := by
    rcases mul_eq_zero.1 hk with h | h
    · exact absurd h (by positivity)
    · exact h
  have hc3 : aux_sym_10146 ≠ 0 := by
    intro h3
    have h_step_54981 : (aux_sym_10146 : ℝ) = 0 := by exact_mod_cast h3
    have aux_sym_10106 : (aux_sym_6327 : ℝ) = 0 := by
      have : (aux_sym_6327 : ℝ) * (2 * a ^ 3) = 0 := by linear_combination hk' - h_step_54981
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (by positivity)
    have h0 : (c0 : ℝ) = 0 := by linear_combination he - a ^ 6 * aux_sym_10106 - a ^ 3 * h_step_54981
    apply hp0
    have h_step_46714 : aux_sym_6327 = 0 := by exact_mod_cast aux_sym_10106
    have h0q : c0 = 0 := by exact_mod_cast h0
    rw [hp, h_step_46714, h3, h0q]; simp
  refine ⟨hc3, ?_⟩
  have h_step_5009 : (aux_sym_10146 : ℝ) ≠ 0 := by exact_mod_cast hc3
  have key : -2 * (c0 : ℝ) = aux_sym_10146 * a ^ 3 := by linear_combination (-2) * he + a ^ 3 * hk'
  push_cast
  rw [key]; field_simp

theorem aux_lem_18326 (r : ℚ) : (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) : aux_sym_3199) =
    monomial (single 0 3 + single 1 1) 1 - monomial (single 1 3) r := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial,
    show (X 1 : aux_sym_3199) = monomial (single 1 1) 1 from rfl, mul_sub,
    monomial_mul_monomial, monomial_mul_monomial,
    add_comm (single 1 1), ← single_add]
  norm_num

end MvpolyPolyNs79

open MvpolyPolyNs79 in
theorem aux_sym_4767 : mvpolyDef_121 := by
  intro f a htop ha hm
  rw [aux_sym_199, aux_eq_lem_13588] at hm
  obtain ⟨hc3, hr⟩ := ne_zero_of_poly_alg_hom_lem_2 _ _ _ a ha hm
  have hc : 2 * f.coeff auxDef_13076 ≠ 0 := mul_ne_zero two_ne_zero hc3
  have hw : ∀ n ∈ f.support, 2 * n 0 + 3 * n 1 ≤ 12 := fun n hn => (aux_iff_lem_212 n).1 (htop.1 n hn)
  refine ⟨2 * f.coeff auxDef_13076, -2 * f.coeff auxDef_10883 / f.coeff auxDef_13076,
    C (1 / (2 * f.coeff auxDef_13076)) * pderiv 1 f -
      X 1 * (X 0 ^ 3 - C (-2 * f.coeff auxDef_10883 / f.coeff auxDef_13076) * X 1 ^ 2),
    hc, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < ((-2 * f.coeff auxDef_10883 / f.coeff auxDef_13076 : ℚ) : ℝ) := hr ▸ pow_pos ha 3
    exact_mod_cast this
  · intro m hm'
    by_contra hlt
    apply (MvPolynomial.mem_support_iff.1 hm')
    rw [coeff_sub, coeff_C_mul, coeff_pderiv, aux_lem_18326, coeff_sub, coeff_monomial, coeff_monomial]
    have aux_sym_8036 : (single 1 3 : Fin 2 →₀ ℕ) ≠ single 0 3 + single 1 1 := fun h => by
      simpa using congrArg (fun n => n 0) h
    by_cases h_step_256 : 2 * m 0 + 3 * m 1 = 9
    · rcases (by omega : (m 0 = 3 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 3)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hm1 : m = single 0 3 + single 1 1 := aux_lem_10768 (by simp [h0]) (by simp [h1])
        have he : single 0 3 + single 1 1 + single 1 1 = auxDef_13076 := aux_lem_10768 (by simp) (by simp)
        rw [hm1, he, ite_eq_left rfl, ite_eq_right aux_sym_8036]
        simp only [Finsupp.add_apply, single_eq_same, single_apply]
        field_simp
        norm_num
      · have hm1 : m = single 1 3 := aux_lem_10768 (by simp [h0]) (by simp [h1])
        have he : single 1 3 + single 1 1 = auxDef_10883 := aux_lem_10768 (by simp) (by simp)
        rw [hm1, he, ite_eq_left rfl, ite_eq_right (Ne.symm aux_sym_8036)]
        simp only [single_eq_same]
        field_simp
        norm_num
        ring
    · have hz : f.coeff (m + single 1 1) = 0 := by
        by_contra h
        have := hw _ (MvPolynomial.mem_support_iff.2 h)
        simp at this
        omega
      have hn1 : single 0 3 + single 1 1 ≠ m := fun h => h_step_256 (by subst h; simp)
      have hn2 : single 1 3 ≠ m := fun h => h_step_256 (by subst h; simp)
      rw [hz, ite_eq_right hn1, ite_eq_right hn2]
      simp
  · have hsub : ∀ x y : aux_sym_3199, x + (y - x) = y := fun x y => by ring
    rw [hsub, ← mul_assoc, ← C_mul, mul_one_div_cancel hc, C_1,    one_mul]

end aux_sym_5167.AuxNs288.AuxNs4518
