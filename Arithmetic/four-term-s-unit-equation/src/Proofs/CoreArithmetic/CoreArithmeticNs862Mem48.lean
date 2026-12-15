import Proofs.CoreArithmetic.CoreArithmeticNs862CoreArithmetic730
import Proofs.CoreArithmetic.ArtinGaloisNs780ArtinGaloisLe

noncomputable section
namespace Arithmetic2.CoreArithmeticNs862
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven ArtinGaloisNs780

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {S : CoreArithmeticNs212 2 K F D} {f g : F}
theorem val_mem_lem_48 (a : f ∈ S.polynomial_rings_lt_lem_158.valuationSubring) (b : g ∈ S.polynomial_rings_lt_lem_158.valuationSubring) : matrixLinearDef_666 S (f + g) = matrixLinearDef_666 S f + matrixLinearDef_666 S g := matrix_linear_mem_lem_1624 a b
theorem val_mem_lem_2 (a : f ∈ S.polynomial_rings_lt_lem_158.valuationSubring) (b : g ∈ S.polynomial_rings_lt_lem_158.valuationSubring) : matrixLinearDef_666 S (f - g) = matrixLinearDef_666 S f - matrixLinearDef_666 S g := matrix_linear_mem_lem_964 a b
theorem diff_eq_lem_124 (a : f ∈ S.polynomial_rings_lt_lem_158.valuationSubring) (b : g ∈ S.polynomial_rings_lt_lem_158.valuationSubring) : matrixLinearDef_666 S (f * g) = matrixLinearDef_666 S f * matrixLinearDef_666 S g := matrix_linear_mem_lem_1366 a b
theorem submoduleMatrixMatrixDef (a : f ∈ S.polynomial_rings_lt_lem_158.valuationSubring) (n : ℕ) : matrixLinearDef_666 S (f ^ n) = matrixLinearDef_666 S f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, matrix_linear_mem_lem_1402]
  | succ n ih => rw [pow_succ, pow_succ, diff_eq_lem_124 (pow_mem a n) a, ih]
theorem core_arithmetic_eq_zero_lem_174 : matrixLinearDef_666 S 2 = 0 := core_arithmetic_eq_zero_lem_802 norm_ne_zero_lem_56
theorem core_arithmetic_eq_zero_lem_902 : matrixLinearDef_666 S 0 = 0 := core_arithmetic_eq_zero_lem_802 (by simp)
theorem matrix_linear_le_lem_1004 : (2 : CoreArithmeticNs2294 S) = 0 := by
  rw [← one_add_one_eq_two, ← matrix_linear_mem_lem_1402, ← val_mem_lem_48 (one_mem _) (one_mem _), one_add_one_eq_two, core_arithmetic_eq_zero_lem_174]
theorem polynomial_rings_exists_lem_588 {w : Valuation F Γ} (a : w (f ^ 2) ≤ 1) : f ∈ w.valuationSubring :=
  (pow_le_one_iff_of_nonneg (a := w f) zero_le' two_ne_zero).1 ((map_pow _ _ _).symm.trans_le a)
variable [CharZero F] {δ q : F → F} (ap : ConvexMeasureNs14 2 S.polynomial_rings_lt_lem_158 δ) (fr : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 δ q)
omit [CharZero F] in
include fr in
theorem val_exists_lem_44 (a : f ∈ S.polynomial_rings_lt_lem_158.valuationSubring) : q f ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (fr.bound f).trans (pow_le_one' a 2)
include ap fr
theorem val_exists_lem_66 (a : f ∈ S.polynomial_rings_lt_lem_158.valuationSubring) (b : g ∈ S.polynomial_rings_lt_lem_158.valuationSubring) : ∃ r ∈ S.polynomial_rings_lt_lem_158.valuationSubring,
    δ (f + g) = δ f + δ g + 2 * r ∧ matrixLinearDef_666 S r ^ 2 = matrixLinearDef_666 S (q (f + g)) + matrixLinearDef_666 S (q f) + matrixLinearDef_666 S (q g) + matrixLinearDef_666 S f * matrixLinearDef_666 S g := by
  obtain ⟨r, hr, e⟩ := matrix_linear_eq_of_lin_indep_matrix_lem_10 ap (z := 1) (a.trans_eq S.polynomial_rings_lt_lem_158.map_one.symm) (b.trans_eq S.polynomial_rings_lt_lem_158.map_one.symm)
  have h := core_arithmetic_eq_zero_lem_802 ((fr.add f g).trans_lt (mul_lt_one_of_lt_of_le norm_ne_zero_lem_56 (pow_le_one' (max_le a b) 2)))
  have := val_exists_lem_44 fr a; have := val_exists_lem_44 fr b; have := val_exists_lem_44 fr (add_mem a b)
  rw [show (δ (f + g) - δ f - δ g) / 2 = r by linear_combination e / 2] at h
  simp (disch := vr) only [val_mem_lem_48, val_mem_lem_2, diff_eq_lem_124, submoduleMatrixMatrixDef, core_arithmetic_eq_zero_lem_174, core_arithmetic_eq_zero_lem_902, matrix_linear_mem_lem_1402] at h
  exact ⟨r, hr, by linear_combination e, by c2 (matrix_linear_le_lem_1004 (S := S)), h⟩
theorem matrix_linear_le_lem_816 (a : f ∈ S.polynomial_rings_lt_lem_158.valuationSubring) (b : g ∈ S.polynomial_rings_lt_lem_158.valuationSubring) : ∃ r ∈ S.polynomial_rings_lt_lem_158.valuationSubring,
    δ (f * g) = f * δ g + g * δ f + 2 * r ∧
      matrixLinearDef_666 S r ^ 2 = matrixLinearDef_666 S (q (f * g)) + matrixLinearDef_666 S f ^ 2 * matrixLinearDef_666 S (q g) + matrixLinearDef_666 S g ^ 2 * matrixLinearDef_666 S (q f) := by
  obtain ⟨r, hr, e⟩ : ∃ r ∈ S.polynomial_rings_lt_lem_158.valuationSubring, δ (f * g) = f * δ g + g * δ f + 2 * r := by
    obtain ⟨r, hr, e⟩ := combinatorics_graph_prop_of_mvpoly_poly_lem_126 ap f g
    exact ⟨f * g * r, by vr, by linear_combination e⟩
  have h := core_arithmetic_eq_zero_lem_802 ((fr.mul f g).trans_lt (mul_lt_one_of_lt_of_le norm_ne_zero_lem_56 (pow_le_one' (mul_le_one' a b) 2)))
  have := val_exists_lem_44 fr a; have := val_exists_lem_44 fr b; have := val_exists_lem_44 fr (mul_mem a b)
  rw [show (δ (f * g) - f * δ g - g * δ f) / 2 = r by linear_combination e / 2] at h
  simp (disch := vr) only [val_mem_lem_48, val_mem_lem_2, diff_eq_lem_124, submoduleMatrixMatrixDef, core_arithmetic_eq_zero_lem_174, core_arithmetic_eq_zero_lem_902, matrix_linear_mem_lem_1402] at h
  exact ⟨r, hr, e, by c2 (matrix_linear_le_lem_1004 (S := S)), h⟩
theorem val_exists_lem_106 {s t n k : F} (a : g ∈ S.polynomial_rings_lt_lem_158.valuationSubring) (b : t ∈ S.polynomial_rings_lt_lem_158.valuationSubring)
    (c : k ∈ S.polynomial_rings_lt_lem_158.valuationSubring) (hs : s * s = t) (hk : 2 * s * δ s = n + 2 * k) : ∃ r ∈ S.polynomial_rings_lt_lem_158.valuationSubring,
    δ (g * t) = g * n + t * δ g + 2 * r ∧
      matrixLinearDef_666 S r ^ 2 = matrixLinearDef_666 S (q (g * t)) + matrixLinearDef_666 S t ^ 2 * matrixLinearDef_666 S (q g) + matrixLinearDef_666 S g ^ 2 * matrixLinearDef_666 S k ^ 2 := by
  have schemesCurvesDef_228 : s ∈ S.polynomial_rings_lt_lem_158.valuationSubring := polynomial_rings_exists_lem_588 (by rw [pow_two, hs]; exact b)
  obtain ⟨r, hr, e1, e2⟩ := matrix_linear_le_lem_816 ap fr a b
  obtain ⟨r', hr', matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := matrix_linear_le_lem_816 ap fr schemesCurvesDef_228 schemesCurvesDef_228
  rw [hs] at matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  refine ⟨r + g * (k + r'), by vr, by linear_combination e1 + g * matrix_linear_eq_lem_9940 + g * hk, ?_⟩
  simp (disch := vr) only [val_mem_lem_48, val_mem_lem_2, diff_eq_lem_124, submoduleMatrixMatrixDef, core_arithmetic_eq_zero_lem_174, core_arithmetic_eq_zero_lem_902, matrix_linear_mem_lem_1402]
  c2 (matrix_linear_le_lem_1004 (S := S)), e2 + matrixLinearDef_666 S g ^ 2 * matrix_linear_eq_lem_662
variable {u θ η s k : Fin 4 → F} (h : ArtinGaloisNs1088 E u θ η S.polynomial_rings_lt_lem_158 1) (hz : S.polynomial_rings_lt_lem_158 (1 ^ 7 * MatrixLinearNs332 E u θ) ≤ S.polynomial_rings_lt_lem_158 8)
  (hs : ∀ i, s i * s i = θ i - θ 3 ∧ 2 * s i * δ (s i) = η i - η 3 + 2 * k i ∧ k i ∈ S.polynomial_rings_lt_lem_158.valuationSubring)
  (hH : S.polynomial_rings_lt_lem_158 (sum_eq_lem_32 E δ q (absSumAbsDef u 0) (absSumAbsDef u 1)) < 1 ∧ S.polynomial_rings_lt_lem_158 (sum_eq_lem_32 E δ q (absSumAbsDef u 1) (absSumAbsDef u 2)) < 1)
omit ap fr [CharZero F] in
include h in
theorem matrix_linear_le_lem_16 : (∀ i, S.polynomial_rings_lt_lem_158 (absSumAbsDef u i) = 1) ∧ ∀ i, i ≠ 3 → S.polynomial_rings_lt_lem_158 (mvpolyPolyIdealDef_138 E u θ i 3) ≤ S.polynomial_rings_lt_lem_158 2 ∧ S.polynomial_rings_lt_lem_158 (coreArithmeticDef_730 E u i 3) = 1 ∧
    matrixLinearDef_666 S (coreArithmeticDef_730 E u i 3) = matrixLinearDef_666 S (θ i - θ 3) := by
  refine ⟨card_prod_ne_zero_lem (by simpa using h.convexMeasureDef_464) h.g1 h.g2 (by simp [absSumAbsDef, h.ne]), fun i hi => ?_⟩
  have a : S.polynomial_rings_lt_lem_158 (mvpolyPolyIdealDef_138 E u θ i 3) ≤ S.polynomial_rings_lt_lem_158 2 := card_prod_ne_zero_lem (P := fun i => S.polynomial_rings_lt_lem_158 (mvpolyPolyIdealDef_138 E u θ i 3) ≤ S.polynomial_rings_lt_lem_158 2) (by simpa using h.tensorLiouvilleDef_20)
    h.p1 h.p2 (by simp [mvpolyPolyIdealDef_138, coreArithmeticDef_730]) i
  have b := core_arithmetic_eq_lem_12712 h.two (h.un i 3 hi) a
  exact ⟨a, b, (matrix_linear_iff_lem_860 b.le (h.un i 3 hi).le).2 (a.trans_lt h.two)⟩
omit ap in
include h in
theorem val_exists_lem_160 {i j : Fin 4} (hi : i ≠ 3) (hj : j ≠ 3) (H : S.polynomial_rings_lt_lem_158 (sum_eq_lem_32 E δ q (absSumAbsDef u i) (absSumAbsDef u j)) < 1) :
    ∃ r ∈ S.polynomial_rings_lt_lem_158.valuationSubring, IsSubmoduleIffPred42 E u θ η δ i * coreArithmeticDef_730 E u j 3 - IsSubmoduleIffPred42 E u θ η δ j * coreArithmeticDef_730 E u i 3 = 2 * r ∧
      matrixLinearDef_666 S r ^ 2 = matrixLinearDef_666 S (q (absSumAbsDef u i) * (absSumAbsDef u i)⁻¹ ^ 2) * matrixLinearDef_666 S (θ j - θ 3) ^ 2 +
        matrixLinearDef_666 S (q (absSumAbsDef u j) * (absSumAbsDef u j)⁻¹ ^ 2) * matrixLinearDef_666 S (θ i - θ 3) ^ 2 + matrixLinearDef_666 S (θ i - θ 3) * matrixLinearDef_666 S (θ j - θ 3) := by
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_le_lem_16 h
  have a : ∀ i, q (absSumAbsDef u i) * (absSumAbsDef u i)⁻¹ ^ 2 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := fun i =>
    mul_mem (val_exists_lem_44 fr (u1 i).le) (pow_mem (complex_analytic_prop_lem_94 (u1 i)) 2)
  have a1 := a i
  have a2 := a j
  have mvpoly_poly_eq_lem_1986 : coreArithmeticDef_730 E u i 3 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (core_arithmetic_eq_lem_20322 i hi).2.1.le
  have polynomial_rings_eq_lem_4406 : coreArithmeticDef_730 E u j 3 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (core_arithmetic_eq_lem_20322 j hj).2.1.le
  rw [sum_eq_lem_32, h.toPolynomialRingsNs280.core_arithmetic_eq_lem_8922, h.toPolynomialRingsNs280.core_arithmetic_eq_lem_8922, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow] at H
  rw [← (core_arithmetic_eq_lem_20322 i hi).2.2, ← (core_arithmetic_eq_lem_20322 j hj).2.2]
  generalize q (absSumAbsDef u i) * (absSumAbsDef u i)⁻¹ ^ 2 = x at *
  generalize q (absSumAbsDef u j) * (absSumAbsDef u j)⁻¹ ^ 2 = y at *
  have h_mem_hyp_1760 : combinatoricsGraphDef_306 E δ (absSumAbsDef u i) (absSumAbsDef u j) ∈ S.polynomial_rings_lt_lem_158.valuationSubring := polynomial_rings_exists_lem_588 (by
    exact (congrArg S.polynomial_rings_lt_lem_158 (by ring)).trans_le (S.polynomial_rings_lt_lem_158.map_sub_le H.le
      (show x * coreArithmeticDef_730 E u j 3 ^ 2 + y * coreArithmeticDef_730 E u i 3 ^ 2 + coreArithmeticDef_730 E u i 3 * coreArithmeticDef_730 E u j 3 ∈ S.polynomial_rings_lt_lem_158.valuationSubring by vr)))
  have H' := core_arithmetic_eq_zero_lem_802 H
  simp (disch := vr) only [val_mem_lem_48, val_mem_lem_2, diff_eq_lem_124, submoduleMatrixMatrixDef, core_arithmetic_eq_zero_lem_174, core_arithmetic_eq_zero_lem_902, matrix_linear_mem_lem_1402] at H'
  refine ⟨_, h_mem_hyp_1760, ?_, by c2 (matrix_linear_le_lem_1004 (S := S)), H'⟩
  have := h.toPolynomialRingsNs280.matrixLinearDef_936 i; have := h.toPolynomialRingsNs280.matrixLinearDef_936 j
  simp only [combinatoricsGraphDef_306, symbol, IsSubmoduleIffPred42, h.toPolynomialRingsNs280.IsPolynomialRingsExistsPred178]
  generalize coreArithmeticDef_2554 E u θ η δ / CoreArithmeticNs3660 E u = ρ
  field_simp; ring
include h hz hs
theorem sum_eq_of_matrix_lem_2 : ∃ r ∈ S.polynomial_rings_lt_lem_158.valuationSubring, absSumAbsDef u 0 * MatrixLinearNs2444 E u θ η δ * (CoreArithmeticNs3660 E u)⁻¹ +
    coreArithmeticDef_730 E u 0 3 * absSumAbsDef u 0 * IsSubmoduleIffPred42 E u θ η δ 0 + coreArithmeticDef_730 E u 1 3 * absSumAbsDef u 1 * IsSubmoduleIffPred42 E u θ η δ 1 + coreArithmeticDef_730 E u 2 3 * absSumAbsDef u 2 * IsSubmoduleIffPred42 E u θ η δ 2 = 2 * r ∧
    matrixLinearDef_666 S r ^ 2 = matrixLinearDef_666 S (absSumAbsDef u 0) * matrixLinearDef_666 S (θ 0 - θ 3) * (matrixLinearDef_666 S (absSumAbsDef u 1) * matrixLinearDef_666 S (θ 1 - θ 3)) +
      (matrixLinearDef_666 S (absSumAbsDef u 0) * matrixLinearDef_666 S (θ 0 - θ 3) + matrixLinearDef_666 S (absSumAbsDef u 1) * matrixLinearDef_666 S (θ 1 - θ 3)) * (matrixLinearDef_666 S (absSumAbsDef u 2) * matrixLinearDef_666 S (θ 2 - θ 3)) +
      matrixLinearDef_666 S (θ 0 - θ 3) ^ 2 * matrixLinearDef_666 S (q (absSumAbsDef u 0)) + matrixLinearDef_666 S (θ 1 - θ 3) ^ 2 * matrixLinearDef_666 S (q (absSumAbsDef u 1)) +
      matrixLinearDef_666 S (θ 2 - θ 3) ^ 2 * matrixLinearDef_666 S (q (absSumAbsDef u 2)) + matrixLinearDef_666 S (absSumAbsDef u 0) ^ 2 * matrixLinearDef_666 S (k 0) ^ 2 + matrixLinearDef_666 S (absSumAbsDef u 1) ^ 2 * matrixLinearDef_666 S (k 1) ^ 2 +
      matrixLinearDef_666 S (absSumAbsDef u 2) ^ 2 * matrixLinearDef_666 S (k 2) ^ 2 := by
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_le_lem_16 h
  have matrixLinearDef_936 : absSumAbsDef u 0 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (u1 0).le
  have g1 : absSumAbsDef u 1 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (u1 1).le
  have g2 : absSumAbsDef u 2 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (u1 2).le
  have t0 : θ 0 - θ 3 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (h.un 0 3 (by decide)).le
  have t1 : θ 1 - θ 3 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (h.un 1 3 (by decide)).le
  have t2 : θ 2 - θ 3 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (h.un 2 3 (by decide)).le
  obtain ⟨abelianHeightsDef_526, _, a0, matrix_linear_eq_lem_4104⟩ := val_exists_lem_106 ap fr matrixLinearDef_936 t0 (hs 0).2.2 (hs 0).1 (hs 0).2.1
  obtain ⟨r1, _, a1, mvpoly_poly_eq_lem_1986⟩ := val_exists_lem_106 ap fr g1 t1 (hs 1).2.2 (hs 1).1 (hs 1).2.1
  obtain ⟨r2, _, a2, polynomial_rings_eq_lem_4406⟩ := val_exists_lem_106 ap fr g2 t2 (hs 2).2.2 (hs 2).1 (hs 2).2.1
  obtain ⟨matrix_linear_le_lem_238, _, a3, polynomial_rings_eq_lem_3516⟩ := val_exists_lem_66 ap fr (mul_mem matrixLinearDef_936 t0) (mul_mem g1 t1)
  obtain ⟨matrix_linear_le_lem_1950, _, polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_690⟩ := val_exists_lem_66 ap fr (add_mem (mul_mem matrixLinearDef_936 t0) (mul_mem g1 t1)) (mul_mem g2 t2)
  have p : ∀ i, i ≠ 3 → S.polynomial_rings_lt_lem_158 (absSumAbsDef u i * mvpolyPolyIdealDef_138 E u θ i 3) ≤ S.polynomial_rings_lt_lem_158 2 ∧ ∃ r ∈ S.polynomial_rings_lt_lem_158.valuationSubring, δ (absSumAbsDef u i * mvpolyPolyIdealDef_138 E u θ i 3) =
      absSumAbsDef u i * δ (mvpolyPolyIdealDef_138 E u θ i 3) + mvpolyPolyIdealDef_138 E u θ i 3 * δ (absSumAbsDef u i) + 4 * r := fun i hi => by
    have c : S.polynomial_rings_lt_lem_158 (absSumAbsDef u i * mvpolyPolyIdealDef_138 E u θ i 3) ≤ S.polynomial_rings_lt_lem_158 2 := by rw [map_mul, u1, one_mul]; exact (core_arithmetic_eq_lem_20322 i hi).1
    obtain ⟨r, hr, e⟩ := combinatorics_graph_prop_of_mvpoly_poly_lem_126 ap (absSumAbsDef u i) (mvpolyPolyIdealDef_138 E u θ i 3)
    obtain ⟨r', hr', e'⟩ := prime_exists_lem_40 c
    exact ⟨c, r' * r, mul_mem hr' hr, by linear_combination e + 2 * r * e'⟩
  obtain ⟨p0, s0, _, c0⟩ := p 0 (by decide)
  obtain ⟨p1, s1, _, c1⟩ := p 1 (by decide)
  obtain ⟨p2, s2, _, h_le_hyp_13938⟩ := p 2 (by decide)
  have core_arithmetic_ne_zero_lem_70 := S.polynomial_rings_lt_lem_158.map_add_le p0 p1
  have matrix_linear_le_lem_512 := S.polynomial_rings_lt_lem_158.map_add_le core_arithmetic_ne_zero_lem_70 p2
  have logSuppCoeffDef : S.polynomial_rings_lt_lem_158 (absDef_14 E u) ≤ S.polynomial_rings_lt_lem_158 2 := by simpa using h.logSuppCoeffDef
  obtain ⟨witt_subspace_eq_lem_2272, _, matrix_linear_eq_lem_12938⟩ := matrix_linear_eq_of_lin_indep_matrix_lem_10 ap p0 p1
  obtain ⟨witt_subspace_eq_lem_3180, _, combinatoricsGraphDef_634⟩ := matrix_linear_eq_of_lin_indep_matrix_lem_10 ap core_arithmetic_ne_zero_lem_70 p2
  obtain ⟨witt_subspace_le_lem_560, _, combinatoricsGraphDef_290⟩ := mvpoly_poly_tot_deg_le_lem_190 ap matrix_linear_le_lem_512
  obtain ⟨core_arithmetic_eq_lem_5898, _, polynomial_rings_prop_lem_1164⟩ := matrix_linear_eq_of_lin_indep_matrix_lem_10 ap logSuppCoeffDef h.p1
  obtain ⟨val_mem_lem_44, _, matrix_linear_prop_lem_1382⟩ := tot_deg_le_of_mvpoly_poly_lem_84 ap (S.polynomial_rings_lt_lem_158.map_add_le logSuppCoeffDef h.p1) h.p2
  rw [← h.toPolynomialRingsNs280.core_arithmetic_eq_lem_1894] at matrix_linear_prop_lem_1382
  have h_le_hyp_10430 : -(absSumAbsDef u 0 * mvpolyPolyIdealDef_138 E u θ 0 3 + absSumAbsDef u 1 * mvpolyPolyIdealDef_138 E u θ 1 3 + absSumAbsDef u 2 * mvpolyPolyIdealDef_138 E u θ 2 3) =
      absSumAbsDef u 0 * (θ 0 - θ 3) + absSumAbsDef u 1 * (θ 1 - θ 3) + absSumAbsDef u 2 * (θ 2 - θ 3) := by
    simp only [mvpolyPolyIdealDef_138]; linear_combination -h.toPolynomialRingsNs280.matrixDef_4
  rw [← Valuation.map_neg, h_le_hyp_10430] at matrix_linear_le_lem_512
  rw [h_le_hyp_10430] at combinatoricsGraphDef_290
  rw [core_arithmetic_eq_zero_lem_802 ((fr.bound _).trans_lt (pow_lt_one₀ zero_le' (matrix_linear_le_lem_512.trans_lt h.two) two_ne_zero))] at polynomial_rings_exists_lem_690
  have M0 : CoreArithmeticNs3660 E u ≠ 0 := fun z => by simpa [z] using h.MatrixLinearNs328 hz
  refine ⟨2 * (witt_subspace_le_lem_560 - witt_subspace_eq_lem_3180 - witt_subspace_eq_lem_2272 - s0 - s1 - s2 - absSumAbsDef u 0 * (core_arithmetic_eq_lem_5898 + val_mem_lem_44)) - (abelianHeightsDef_526 + r1 + r2 + matrix_linear_le_lem_238 + matrix_linear_le_lem_1950), by vr, ?_, ?_⟩
  · have e : absSumAbsDef u 0 * (δ (absDef_14 E u) + core_arithmetic_eq_lem_10620 E u θ η δ 1 3 - core_arithmetic_eq_lem_10620 E u θ η δ 2 3) + absSumAbsDef u 1 * core_arithmetic_eq_lem_10620 E u θ η δ 1 3 +
        absSumAbsDef u 2 * core_arithmetic_eq_lem_10620 E u θ η δ 2 3 + coreArithmeticDef_730 E u 0 3 * δ (absSumAbsDef u 0) + coreArithmeticDef_730 E u 1 3 * δ (absSumAbsDef u 1) + coreArithmeticDef_730 E u 2 3 * δ (absSumAbsDef u 2) =
        2 * (2 * (witt_subspace_le_lem_560 - witt_subspace_eq_lem_3180 - witt_subspace_eq_lem_2272 - s0 - s1 - s2 - absSumAbsDef u 0 * (core_arithmetic_eq_lem_5898 + val_mem_lem_44)) - (abelianHeightsDef_526 + r1 + r2 + matrix_linear_le_lem_238 + matrix_linear_le_lem_1950)) := by
      have o : ∀ i, coreArithmeticDef_730 E u i 3 = mvpolyPolyIdealDef_138 E u θ i 3 + (θ i - θ 3) := fun i => by rw [mvpolyPolyIdealDef_138]; ring
      simp only [core_arithmetic_eq_lem_10620, o]
      linear_combination combinatoricsGraphDef_290 - combinatoricsGraphDef_634 - matrix_linear_eq_lem_12938 - c0 - c1 - h_le_hyp_13938 - absSumAbsDef u 0 * (polynomial_rings_prop_lem_1164 + matrix_linear_prop_lem_1382 + h.measurableDef_2) - (a0 + a1 + a2 + a3 + polynomial_rings_le_lem_1128)
    have matrix_linear_eq_lem_13958 : ∀ i, absSumAbsDef u i * IsSubmoduleIffPred42 E u θ η δ i = δ (absSumAbsDef u i) - coreArithmeticDef_2554 E u θ η δ * (CoreArithmeticNs3660 E u)⁻¹ * coreArithmeticDef_730 E u i 3 * absSumAbsDef u i := fun i => by
      have := h.toPolynomialRingsNs280.matrixLinearDef_936 i
      rw [IsSubmoduleIffPred42]; field_simp
    have eL : CoreArithmeticNs3660 E u * (absSumAbsDef u 0 * (δ (absDef_14 E u) + core_arithmetic_eq_lem_10620 E u θ η δ 1 3 - core_arithmetic_eq_lem_10620 E u θ η δ 2 3) + absSumAbsDef u 1 * core_arithmetic_eq_lem_10620 E u θ η δ 1 3 +
        absSumAbsDef u 2 * core_arithmetic_eq_lem_10620 E u θ η δ 2 3) = absSumAbsDef u 0 * MatrixLinearNs2444 E u θ η δ - coreArithmeticDef_2554 E u θ η δ *
        (absSumAbsDef u 0 * coreArithmeticDef_730 E u 0 3 ^ 2 + absSumAbsDef u 1 * coreArithmeticDef_730 E u 1 3 ^ 2 + absSumAbsDef u 2 * coreArithmeticDef_730 E u 2 3 ^ 2) := by
      rw [MatrixLinearNs2444]
      generalize δ (absDef_14 E u) = dg
      simp only [coreArithmeticDef_2554, CoreArithmeticNs3660, matrix_linear_le_of_matrix_lem_2, absDef_14, map_add, map_sub]
      linear_combination (coreArithmeticDef_730 E u 1 3 * core_arithmetic_eq_lem_10620 E u θ η δ 2 3 - coreArithmeticDef_730 E u 2 3 * core_arithmetic_eq_lem_10620 E u θ η δ 1 3) * h.toPolynomialRingsNs280.matrix_linear_eq_lem_20 +
        (core_arithmetic_eq_lem_10620 E u θ η δ 1 3 * E (coreArithmeticDef_730 E u 2 3) - core_arithmetic_eq_lem_10620 E u θ η δ 2 3 * E (coreArithmeticDef_730 E u 1 3)) * h.toPolynomialRingsNs280.matrixDef_4
    linear_combination e + coreArithmeticDef_730 E u 0 3 * matrix_linear_eq_lem_13958 0 + coreArithmeticDef_730 E u 1 3 * matrix_linear_eq_lem_13958 1 + coreArithmeticDef_730 E u 2 3 * matrix_linear_eq_lem_13958 2 - (CoreArithmeticNs3660 E u)⁻¹ * eL +
      (absSumAbsDef u 0 * (δ (absDef_14 E u) + core_arithmetic_eq_lem_10620 E u θ η δ 1 3 - core_arithmetic_eq_lem_10620 E u θ η δ 2 3) + absSumAbsDef u 1 * core_arithmetic_eq_lem_10620 E u θ η δ 1 3 +
        absSumAbsDef u 2 * core_arithmetic_eq_lem_10620 E u θ η δ 2 3) * mul_inv_cancel₀ M0
  · generalize θ 0 - θ 3 = x0, θ 1 - θ 3 = x1, θ 2 - θ 3 = core_arithmetic_le_lem_5742 at *
    simp (disch := vr) only [val_mem_lem_48, val_mem_lem_2, diff_eq_lem_124, submoduleMatrixMatrixDef, core_arithmetic_eq_zero_lem_174, core_arithmetic_eq_zero_lem_902, matrix_linear_mem_lem_1402] at polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 ⊢
    c2 (matrix_linear_le_lem_1004 (S := S)), matrix_linear_eq_lem_4104 + mvpoly_poly_eq_lem_1986 + polynomial_rings_eq_lem_4406 + polynomial_rings_eq_lem_3516 + polynomial_rings_exists_lem_690
omit ap fr hz hs [CharZero F] in
theorem poly_eq_lem_2 : ∃ z, matrixLinearDef_666 S (θ 0 - θ 3) = matrixLinearDef_666 S (θ 1 - θ 3) + matrixLinearDef_666 S (θ 2 - θ 3) ∧
    ∀ i, i ≠ 3 → matrixLinearDef_666 S (θ i - θ 3) ≠ 0 ∧ matrixLinearDef_666 S (absSumAbsDef u i) = 1 + matrixLinearDef_666 S (θ i - θ 3) * z := by
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_le_lem_16 h
  have two := matrix_linear_le_lem_1004 (S := S)
  have n : ∀ i, i ≠ 3 → matrixLinearDef_666 S (θ i - θ 3) ≠ 0 := fun i hi z => ((matrix_linear_eq_zero_lem_638 (h.un i 3 hi).le).1 z).ne (h.un i 3 hi)
  have matrixLinearDef_936 : absSumAbsDef u 0 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (u1 0).le
  have g1 : absSumAbsDef u 1 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (u1 1).le
  have g2 : absSumAbsDef u 2 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (u1 2).le
  have artin_galois_eq_lem_252 : coreArithmeticDef_730 E u 0 3 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (core_arithmetic_eq_lem_20322 0 (by decide)).2.1.le
  have matrix_linear_le_lem_2040 : coreArithmeticDef_730 E u 1 3 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := h.polynomial_rings_le_lem_12.le
  have polynomial_rings_le_lem_1078 : coreArithmeticDef_730 E u 2 3 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := h.mvpoly_poly_eq_lem_1986.le
  have a0 := congrArg (matrixLinearDef_666 S) h.toPolynomialRingsNs280.abelianHeightsDef_526
  have a1 := congrArg (matrixLinearDef_666 S) h.toPolynomialRingsNs280.matrixDef_4
  have a2 := matrix_linear_mem_lem_964 (h.un 1 3 (by decide)).le (h.un 2 3 (by decide)).le
  rw [show θ 1 - θ 3 - (θ 2 - θ 3) = θ 0 - θ 3 by linear_combination -h.mvpolyPolyDef_720] at a2
  simp (disch := vr) only [val_mem_lem_48, val_mem_lem_2, diff_eq_lem_124, submoduleMatrixMatrixDef, core_arithmetic_eq_zero_lem_174, core_arithmetic_eq_zero_lem_902, matrix_linear_mem_lem_1402] at a0 a1
  rw [(core_arithmetic_eq_lem_20322 0 (by decide)).2.2, (core_arithmetic_eq_lem_20322 1 (by decide)).2.2, (core_arithmetic_eq_lem_20322 2 (by decide)).2.2] at a1
  obtain ⟨z, hz⟩ : ∃ z, matrixLinearDef_666 S (absSumAbsDef u 1) = 1 + matrixLinearDef_666 S (θ 1 - θ 3) * z :=
    ⟨(matrixLinearDef_666 S (absSumAbsDef u 1) - 1) / matrixLinearDef_666 S (θ 1 - θ 3), by rw [mul_div_cancel₀ _ (n 1 (by decide))]; ring⟩
  have e2 : matrixLinearDef_666 S (absSumAbsDef u 2) = 1 + matrixLinearDef_666 S (θ 2 - θ 3) * z := mul_left_cancel₀ (n 1 (by decide)) (by
    c2 two, a1 + matrixLinearDef_666 S (absSumAbsDef u 0) * a2 + (matrixLinearDef_666 S (θ 1 - θ 3) + matrixLinearDef_666 S (θ 2 - θ 3)) * a0 + matrixLinearDef_666 S (θ 2 - θ 3) * hz)
  exact ⟨z, by c2 two, a2, fun i hi => ⟨n i hi, card_prod_ne_zero_lem (P := fun i => i ≠ 3 → matrixLinearDef_666 S (absSumAbsDef u i) = 1 + matrixLinearDef_666 S (θ i - θ 3) * z)
    (fun _ => by c2 two, a0 + hz + e2 + z * a2) (fun _ => hz) (fun _ => e2) (fun c => (c rfl).elim) i hi⟩⟩
include hH
theorem matrixDef_808 {y : F} {z : CoreArithmeticNs2294 S} (e0 : matrixLinearDef_666 S (θ 0 - θ 3) = matrixLinearDef_666 S (θ 1 - θ 3) + matrixLinearDef_666 S (θ 2 - θ 3))
    (complexAnalyticDef_58 : ∀ i, i ≠ 3 → matrixLinearDef_666 S (θ i - θ 3) ≠ 0 ∧ matrixLinearDef_666 S (absSumAbsDef u i) = 1 + matrixLinearDef_666 S (θ i - θ 3) * z)
    (h2 : 2 * y ∈ S.polynomial_rings_lt_lem_158.valuationSubring) (hL : MatrixLinearNs2444 E u θ η δ * y ∈ S.polynomial_rings_lt_lem_158.valuationSubring)
    (hA : IsSubmoduleIffPred42 E u θ η δ 1 * y ∈ S.polynomial_rings_lt_lem_158.valuationSubring) :
    (matrixLinearDef_666 S (θ 1 - θ 3) * matrixLinearDef_666 S (absSumAbsDef u 0) * matrixLinearDef_666 S (MatrixLinearNs2444 E u θ η δ * y) * matrixLinearDef_666 S (CoreArithmeticNs3660 E u)⁻¹) ^ 2 =
      z ^ 2 * ((matrixLinearDef_666 S (θ 0 - θ 3) * matrixLinearDef_666 S (θ 1 - θ 3) * matrixLinearDef_666 S (θ 2 - θ 3)) ^ 2 *
        (matrixLinearDef_666 S (IsSubmoduleIffPred42 E u θ η δ 1 * y) ^ 2 + matrixLinearDef_666 S (2 * y) ^ 2 * matrixLinearDef_666 S (q (absSumAbsDef u 1) * (absSumAbsDef u 1)⁻¹ ^ 2))) +
      (matrixLinearDef_666 S (2 * y) * matrixLinearDef_666 S (θ 1 - θ 3)) ^ 2 * (matrixLinearDef_666 S (θ 0 - θ 3) * matrixLinearDef_666 S (θ 1 - θ 3) * matrixLinearDef_666 S (θ 2 - θ 3) *
        (z + matrixLinearDef_666 S (θ 1 - θ 3) * z ^ 2) + (matrixLinearDef_666 S (k 0) * matrixLinearDef_666 S (absSumAbsDef u 0) + matrixLinearDef_666 S (k 1) * matrixLinearDef_666 S (absSumAbsDef u 1) +
          matrixLinearDef_666 S (k 2) * matrixLinearDef_666 S (absSumAbsDef u 2)) ^ 2) := by
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_le_lem_16 h
  obtain ⟨r, _, a, b⟩ := sum_eq_of_matrix_lem_2 ap fr h hz hs
  obtain ⟨r1, _, a1, mvpoly_poly_eq_lem_1986⟩ := val_exists_lem_160 (η := η) fr h (by decide) (by decide) hH.1
  obtain ⟨r2, _, a2, polynomial_rings_eq_lem_4406⟩ := val_exists_lem_160 (η := η) fr h (by decide) (by decide) hH.2
  have eq : ∀ i, matrixLinearDef_666 S (q (absSumAbsDef u i)) = matrixLinearDef_666 S (absSumAbsDef u i) ^ 2 * matrixLinearDef_666 S (q (absSumAbsDef u i) * (absSumAbsDef u i)⁻¹ ^ 2) := fun i => by
    have := h.toPolynomialRingsNs280.matrixLinearDef_936 i
    rw [← submoduleMatrixMatrixDef (u1 i).le, ← diff_eq_lem_124 (pow_mem (u1 i).le 2) (mul_mem (val_exists_lem_44 fr (u1 i).le) (pow_mem (complex_analytic_prop_lem_94 (u1 i)) 2))]
    congr 1; field_simp
  have matrixLinearDef_936 : absSumAbsDef u 0 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (u1 0).le
  have g1 : absSumAbsDef u 1 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (u1 1).le
  have g2 : absSumAbsDef u 2 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (u1 2).le
  have artin_galois_eq_lem_252 : coreArithmeticDef_730 E u 0 3 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (core_arithmetic_eq_lem_20322 0 (by decide)).2.1.le
  have matrix_linear_le_lem_2040 : coreArithmeticDef_730 E u 1 3 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := h.polynomial_rings_le_lem_12.le
  have polynomial_rings_le_lem_1078 : coreArithmeticDef_730 E u 2 3 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := h.mvpoly_poly_eq_lem_1986.le
  have h_mem_hyp_4180 := complex_analytic_prop_lem_94 (h.MatrixLinearNs328 hz)
  have c := congrArg (matrixLinearDef_666 S) (show coreArithmeticDef_730 E u 1 3 * absSumAbsDef u 0 * (MatrixLinearNs2444 E u θ η δ * y) * (CoreArithmeticNs3660 E u)⁻¹ =
    2 * y * (coreArithmeticDef_730 E u 1 3 * r - coreArithmeticDef_730 E u 0 3 * absSumAbsDef u 0 * r1 + coreArithmeticDef_730 E u 2 3 * absSumAbsDef u 2 * r2) - IsSubmoduleIffPred42 E u θ η δ 1 * y *
      (coreArithmeticDef_730 E u 0 3 ^ 2 * absSumAbsDef u 0 + coreArithmeticDef_730 E u 1 3 ^ 2 * absSumAbsDef u 1 + coreArithmeticDef_730 E u 2 3 ^ 2 * absSumAbsDef u 2) by
    linear_combination y * (coreArithmeticDef_730 E u 1 3 * a - coreArithmeticDef_730 E u 0 3 * absSumAbsDef u 0 * a1 + coreArithmeticDef_730 E u 2 3 * absSumAbsDef u 2 * a2))
  generalize 2 * y = x1, MatrixLinearNs2444 E u θ η δ * y = core_arithmetic_le_lem_5742, IsSubmoduleIffPred42 E u θ η δ 1 * y = core_arithmetic_le_lem_5916 at *
  simp (disch := vr) only [val_mem_lem_48, val_mem_lem_2, diff_eq_lem_124, submoduleMatrixMatrixDef, core_arithmetic_eq_zero_lem_174, core_arithmetic_eq_zero_lem_902, matrix_linear_mem_lem_1402] at c
  rw [(core_arithmetic_eq_lem_20322 0 (by decide)).2.2, (core_arithmetic_eq_lem_20322 1 (by decide)).2.2, (core_arithmetic_eq_lem_20322 2 (by decide)).2.2] at c
  rw [eq, eq, eq] at b
  rw [c]
  rw [(complexAnalyticDef_58 0 (by decide)).2, (complexAnalyticDef_58 1 (by decide)).2, (complexAnalyticDef_58 2 (by decide)).2, e0] at *
  generalize matrixLinearDef_666 S (θ 1 - θ 3) = t1, matrixLinearDef_666 S (θ 2 - θ 3) = t2 at *
  c2 (matrix_linear_le_lem_1004 (S := S)), matrixLinearDef_666 S x1 ^ 2 * (t1 ^ 2 * b + ((t1 + t2) * (1 + (t1 + t2) * z)) ^ 2 * mvpoly_poly_eq_lem_1986 + (t2 * (1 + t2 * z)) ^ 2 * polynomial_rings_eq_lem_4406)

end Arithmetic2.CoreArithmeticNs862
