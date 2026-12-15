import Mathlib
import Proofs.CombinatoricsGraph.PMatrixLinearNs1222

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.P.CoreArithmeticNs888

open Filter Topology Polynomial

noncomputable section

theorem core_arithmetic_eq_lem_22014 (f : CoreArithmeticNs16) (g : ℂ → ℂ) (h : ((g : ℂ → ℂ) : MatrixLinearNs1222) = (f : MatrixLinearNs1222)) :
    polynomial_rings_eq_lem_74 f =ᶠ[𝓝 0] g :=
  Germ.coe_eq.mp (by rw [combinatorics_graph_exists_lem_274, h])

theorem core_arithmetic_eq_lem_14782 (f g : CoreArithmeticNs16) : polynomial_rings_eq_lem_74 (f + g) =ᶠ[𝓝 0] polynomial_rings_eq_lem_74 f + polynomial_rings_eq_lem_74 g :=
  core_arithmetic_eq_lem_22014 _ _ (by rw [Germ.coe_add, combinatorics_graph_exists_lem_274, combinatorics_graph_exists_lem_274]; rfl)

theorem core_arithmetic_eq_lem_10568 (f g : CoreArithmeticNs16) : polynomial_rings_eq_lem_74 (f * g) =ᶠ[𝓝 0] polynomial_rings_eq_lem_74 f * polynomial_rings_eq_lem_74 g :=
  core_arithmetic_eq_lem_22014 _ _ (by rw [Germ.coe_mul, combinatorics_graph_exists_lem_274, combinatorics_graph_exists_lem_274]; rfl)

theorem core_arithmetic_eq_lem_15018 (f : CoreArithmeticNs16) (k : ℕ) : polynomial_rings_eq_lem_74 (f ^ k) =ᶠ[𝓝 0] polynomial_rings_eq_lem_74 f ^ k :=
  core_arithmetic_eq_lem_22014 _ _ (by rw [Germ.coe_pow, combinatorics_graph_exists_lem_274]; exact (SubmonoidClass.coe_pow f k).symm)

theorem core_arithmetic_eq_lem_1190 (c : ℂ) : polynomial_rings_eq_lem_74 (CoreArithmeticNs16.const c) =ᶠ[𝓝 0] fun _ => c := core_arithmetic_eq_lem_22014 _ _ rfl

theorem sum_mem_lem_1936 : polynomial_rings_eq_lem_74 (0 : CoreArithmeticNs16) =ᶠ[𝓝 0] 0 := core_arithmetic_eq_lem_22014 _ _ rfl

theorem sum_mem_lem_1286 {ι : Type*} (s : Finset ι) (f : ι → CoreArithmeticNs16) :
    polynomial_rings_eq_lem_74 (∑ i ∈ s, f i) =ᶠ[𝓝 0] ∑ i ∈ s, polynomial_rings_eq_lem_74 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sum_mem_lem_1936
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (core_arithmetic_eq_lem_14782 _ _).trans (EventuallyEq.add EventuallyEq.rfl ih)

def IsPolyCoeffNatDegLePred6 (G : Polynomial (Polynomial ℂ)) : ℕ :=
  ∑ j ∈ Finset.range (G.natDegree + 1), (G.coeff j).natDegree

theorem coeff_nat_deg_le_of_poly_lem_2 (G : Polynomial (Polynomial ℂ)) (j : ℕ) :
    (G.coeff j).natDegree ≤ IsPolyCoeffNatDegLePred6 G := by
  by_cases hj : j ≤ G.natDegree
  · exact Finset.single_le_sum (f := fun j => (G.coeff j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hj)]
    simp

def IsPolyCoeffNatDegNeZeroPred (p : Polynomial ℂ) (D : ℕ) (a b : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (D + 1), p.coeff l * a ^ l * b ^ (D - l)

theorem core_arithmetic_eq_of_poly_nat_deg_lem (p : Polynomial ℂ) (D : ℕ) (hp : p.natDegree ≤ D) (a b : ℂ) (hb : b ≠ 0) :
    IsPolyCoeffNatDegNeZeroPred p D a b = b ^ D * p.eval (a / b) := by
  rw [IsPolyCoeffNatDegNeZeroPred, eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [← pow_sub_mul_pow b hl', div_pow]
  field_simp

def polyCoeffSumDef_2 (p : Polynomial ℂ) (D : ℕ) (A B : CoreArithmeticNs16) : CoreArithmeticNs16 :=
  ∑ l ∈ Finset.range (D + 1), CoreArithmeticNs16.const (p.coeff l) * A ^ l * B ^ (D - l)

theorem core_arithmetic_eq_of_poly_lem_2 (p : Polynomial ℂ) (D : ℕ) (A B : CoreArithmeticNs16) :
    polynomial_rings_eq_lem_74 (polyCoeffSumDef_2 p D A B) =ᶠ[𝓝 0] fun t => IsPolyCoeffNatDegNeZeroPred p D (polynomial_rings_eq_lem_74 A t) (polynomial_rings_eq_lem_74 B t) := by
  have h_abs_hyp_36 : ∀ l ∈ Finset.range (D + 1),
      ∀ᶠ t in 𝓝 (0 : ℂ), polynomial_rings_eq_lem_74 (CoreArithmeticNs16.const (p.coeff l) * A ^ l * B ^ (D - l)) t =
        p.coeff l * polynomial_rings_eq_lem_74 A t ^ l * polynomial_rings_eq_lem_74 B t ^ (D - l) := by
    intro l _
    filter_upwards [core_arithmetic_eq_lem_10568 (CoreArithmeticNs16.const (p.coeff l) * A ^ l) (B ^ (D - l)),
      core_arithmetic_eq_lem_10568 (CoreArithmeticNs16.const (p.coeff l)) (A ^ l), core_arithmetic_eq_lem_1190 (p.coeff l), core_arithmetic_eq_lem_15018 A l,
      core_arithmetic_eq_lem_15018 B (D - l)] with t h1 h2 h3 h4 h5
    simp only [Pi.mul_apply, Pi.pow_apply] at h1 h2 h4 h5
    rw [h1, h2, h3, h4, h5]
  filter_upwards [sum_mem_lem_1286 (Finset.range (D + 1))
      (fun l => CoreArithmeticNs16.const (p.coeff l) * A ^ l * B ^ (D - l)),
    (Filter.eventually_all_finset _).2 h_abs_hyp_36] with t h1 h2
  rw [polyCoeffSumDef_2, h1, Finset.sum_apply, IsPolyCoeffNatDegNeZeroPred]
  exact Finset.sum_congr rfl h2

def artin_galois_eq_lem_1890 (G : Polynomial (Polynomial ℂ)) (A B : CoreArithmeticNs16) : Polynomial CoreArithmeticNs16 :=
  ∑ j ∈ Finset.range (G.natDegree + 1), Polynomial.C (polyCoeffSumDef_2 (G.coeff j) (IsPolyCoeffNatDegLePred6 G) A B) * X ^ j

theorem coeff_nat_deg_le_of_poly_lem_14 (G : Polynomial (Polynomial ℂ)) (A B : CoreArithmeticNs16) (j : ℕ) :
    (artin_galois_eq_lem_1890 G A B).coeff j = if j ≤ G.natDegree then polyCoeffSumDef_2 (G.coeff j) (IsPolyCoeffNatDegLePred6 G) A B else 0 := by
  simp only [artin_galois_eq_lem_1890, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem nat_deg_le_of_poly_lem_10 (G : Polynomial (Polynomial ℂ)) (A B : CoreArithmeticNs16) :
    (artin_galois_eq_lem_1890 G A B).natDegree ≤ G.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_nat_deg_le_of_poly_lem_14, if_neg (not_le.mpr hN)]

def WittSubspaceNs386 (A B : CoreArithmeticNs16) : Prop :=
  ∀ p : Polynomial ℂ, p ≠ 0 → ∃ᶠ t in 𝓝 (0 : ℂ), polynomial_rings_eq_lem_74 B t ≠ 0 ∧ p.eval (polynomial_rings_eq_lem_74 A t / polynomial_rings_eq_lem_74 B t) ≠ 0

theorem core_arithmetic_ne_zero_of_poly_nat_deg_lem {A B : CoreArithmeticNs16} (h_eq_hyp_3928 : WittSubspaceNs386 A B) {p : Polynomial ℂ} (hp : p ≠ 0) {D : ℕ}
    (hD : p.natDegree ≤ D) : polyCoeffSumDef_2 p D A B ≠ 0 := by
  intro h0
  have h1 := core_arithmetic_eq_of_poly_lem_2 p D A B
  rw [h0] at h1
  obtain ⟨t, ⟨hb, matrix_linear_eq_of_mvpoly_poly_lem_12⟩, h2⟩ := ((h_eq_hyp_3928 p hp).and_eventually (h1.symm.trans sum_mem_lem_1936)).exists
  simp only [Pi.zero_apply] at h2
  rw [core_arithmetic_eq_of_poly_nat_deg_lem p D hD _ _ hb] at h2
  exact mul_ne_zero (pow_ne_zero D hb) matrix_linear_eq_of_mvpoly_poly_lem_12 h2

theorem core_arithmetic_ne_zero_of_poly_lem {A B : CoreArithmeticNs16} (h_eq_hyp_3928 : WittSubspaceNs386 A B) {G : Polynomial (Polynomial ℂ)} (hG : G ≠ 0) :
    artin_galois_eq_lem_1890 G A B ≠ 0 := by
  intro h
  have h1 := congrArg (fun F => Polynomial.coeff F G.natDegree) h
  simp only [coeff_nat_deg_le_of_poly_lem_14, le_refl, if_true, coeff_zero] at h1
  exact core_arithmetic_ne_zero_of_poly_nat_deg_lem h_eq_hyp_3928 (leadingCoeff_ne_zero.mpr hG) (coeff_nat_deg_le_of_poly_lem_2 G _) h1

theorem core_arithmetic_ne_zero_of_poly_lem_4 (G : Polynomial (Polynomial ℂ)) (A B : CoreArithmeticNs16) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x y : ℂ, polynomial_rings_eq_lem_74 B t ≠ 0 → x = polynomial_rings_eq_lem_74 A t / polynomial_rings_eq_lem_74 B t → evalEval x y G = 0 →
      (matrix_linear_eventually_of_cont_lem (artin_galois_eq_lem_1890 G A B) t).IsRoot y := by
  have hj : ∀ j ∈ Finset.range (G.natDegree + 1), ∀ᶠ t in 𝓝 (0 : ℂ),
      polynomial_rings_eq_lem_74 ((artin_galois_eq_lem_1890 G A B).coeff j) t = IsPolyCoeffNatDegNeZeroPred (G.coeff j) (IsPolyCoeffNatDegLePred6 G) (polynomial_rings_eq_lem_74 A t) (polynomial_rings_eq_lem_74 B t) := by
    intro j hj
    rw [coeff_nat_deg_le_of_poly_lem_14, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    exact core_arithmetic_eq_of_poly_lem_2 _ _ _ _
  filter_upwards [(Filter.eventually_all_finset _).2 hj, sum_mem_lem_1936] with t h1 h0 x y hb hx hG
  have h_eq_hyp_4166 := nat_deg_le_of_poly_lem_10 G A B
  have e1 : (matrix_linear_eventually_of_cont_lem (artin_galois_eq_lem_1890 G A B) t).eval y =
      ∑ j ∈ Finset.range (G.natDegree + 1), polynomial_rings_eq_lem_74 ((artin_galois_eq_lem_1890 G A B).coeff j) t * y ^ j := by
    rw [matrix_linear_eventually_of_cont_lem, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h_eq_hyp_4166)) ?_
    intro j _ hj
    have : (artin_galois_eq_lem_1890 G A B).natDegree < j := by
      simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
    rw [coeff_eq_zero_of_natDegree_lt this, h0, Pi.zero_apply, zero_mul]
  have e2 : evalEval x y G =
      ∑ j ∈ Finset.range (G.natDegree + 1), (G.coeff j).eval x * y ^ j := by
    rw [evalEval, eval_eq_sum_range (p := G), eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow]
  show (matrix_linear_eventually_of_cont_lem (artin_galois_eq_lem_1890 G A B) t).eval y = 0
  rw [e1, Finset.sum_congr rfl (fun j hj => by rw [h1 j hj])]
  have matrix_linear_eq_lem_9940 : ∑ j ∈ Finset.range (G.natDegree + 1),
      IsPolyCoeffNatDegNeZeroPred (G.coeff j) (IsPolyCoeffNatDegLePred6 G) (polynomial_rings_eq_lem_74 A t) (polynomial_rings_eq_lem_74 B t) * y ^ j = polynomial_rings_eq_lem_74 B t ^ IsPolyCoeffNatDegLePred6 G * evalEval x y G := by
    rw [e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [core_arithmetic_eq_of_poly_nat_deg_lem _ _ (coeff_nat_deg_le_of_poly_lem_2 G j) _ _ hb, hx]
    ring
  rw [matrix_linear_eq_lem_9940, hG, mul_zero]

end

end PolynomialRingsNs360.P.CoreArithmeticNs888
