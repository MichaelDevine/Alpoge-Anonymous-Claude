module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
namespace PolynomialRingsNs1030
open MvPolynomial

theorem deriv_eq_of_mvpoly_poly_lem_230 (p : MvPolynomial (Fin 2) ℝ) :
    pderiv 0 (pderiv 1 p) = pderiv 1 (pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k h =>
    fin_cases k <;> simp [h] <;> ring

theorem deriv_eq_of_mvpoly_poly_lem_96 (L : Fin 2 → MvPolynomial (Fin 2) ℝ) (α β : ℝ)
    (hL : ∀ k, aeval L (pderiv 0 (X k : MvPolynomial (Fin 2) ℝ)) =
      α • pderiv 0 (L k) + β • pderiv 1 (L k))
    (g : MvPolynomial (Fin 2) ℝ) :
    aeval L (pderiv 0 g) = α • pderiv 0 (aeval L g) + β • pderiv 1 (aeval L g) := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq, smul_add]; abel
  | mul_X p k h =>
    rw [pderiv_mul, map_add, map_mul, map_mul, h, hL k]
    simp only [map_mul, aeval_X, pderiv_mul, smul_eq_C_mul]
    ring

theorem mvpoly_poly_deriv_eq_lem_140 (a b a' b' α β : ℝ) (h0 : α - β * a = 1) (h1 : α - β * a' = 0)
    (g : MvPolynomial (Fin 2) ℝ) :
    aeval ![(X 0 : MvPolynomial (Fin 2) ℝ) - C a * X 1 - C b, X 0 - C a' * X 1 - C b']
        (pderiv 0 g) =
      α • pderiv 0 (aeval ![(X 0 : MvPolynomial (Fin 2) ℝ) - C a * X 1 - C b,
        X 0 - C a' * X 1 - C b'] g) +
      β • pderiv 1 (aeval ![(X 0 : MvPolynomial (Fin 2) ℝ) - C a * X 1 - C b,
        X 0 - C a' * X 1 - C b'] g) := by
  refine deriv_eq_of_mvpoly_poly_lem_96
    (![X 0 - C a * X 1 - C b, X 0 - C a' * X 1 - C b'] : Fin 2 → MvPolynomial (Fin 2) ℝ) α β ?_ g
  intro k
  fin_cases k
  · simp only [smul_eq_C_mul]
    simp only [Fin.isValue, aeval_eq_bind₁, Fin.zero_eta, pderiv_X, Pi.single_eq_same, map_one,
      Matrix.cons_val_zero, map_sub, Derivation.leibniz, ne_eq, one_ne_zero, not_false_eq_true,
      Pi.single_eq_of_ne, smul_eq_mul, mul_zero, derivation_C, add_zero, sub_zero, mul_one,
      zero_ne_one, zero_sub, mul_neg]
    rw [← C_mul, ← C_neg, ← C_add, ← C_1]
    congr 1
    linarith
  · simp only [smul_eq_C_mul]
    simp only [Fin.isValue, aeval_eq_bind₁, Fin.mk_one, pderiv_X, ne_eq, one_ne_zero,
      not_false_eq_true, Pi.single_eq_of_ne, map_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_sub, Pi.single_eq_same, Derivation.leibniz, smul_eq_mul, mul_zero, derivation_C, add_zero,
      sub_zero, mul_one, zero_ne_one, zero_sub, mul_neg]
    rw [← C_mul, ← C_neg, ← C_add, ← C_0]
    congr 1
    linarith

theorem deriv_eq_of_mvpoly_poly_lem_196 (L : Fin 2 → MvPolynomial (Fin 2) ℝ) (α β : ℝ)
    (hD : ∀ g : MvPolynomial (Fin 2) ℝ,
      aeval L (pderiv 0 g) = α • pderiv 0 (aeval L g) + β • pderiv 1 (aeval L g))
    (m : ℕ) (g : MvPolynomial (Fin 2) ℝ) :
    aeval L ((pderiv 0)^[m] g) =
      ((α • (pderiv (R := ℝ) (0 : Fin 2)).toLinearMap +
        β • (pderiv (R := ℝ) (1 : Fin 2)).toLinearMap) ^ m) (aeval L g) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', hD, ih, pow_succ', Module.End.mul_apply]
    simp

theorem deriv_prop_of_mvpoly_poly_lem_10 (α β : ℝ) (m : ℕ) (g : MvPolynomial (Fin 2) ℝ) :
    ((α • (pderiv (R := ℝ) (0 : Fin 2)).toLinearMap +
        β • (pderiv (R := ℝ) (1 : Fin 2)).toLinearMap) ^ m) g =
      ∑ i ∈ Finset.range (m + 1),
        (α ^ i * β ^ (m - i) * (m.choose i : ℝ)) • (pderiv 0)^[i] ((pderiv 1)^[m - i] g) := by
  have hc : Commute (pderiv (R := ℝ) (0 : Fin 2)).toLinearMap
      (pderiv (R := ℝ) (1 : Fin 2)).toLinearMap :=
    LinearMap.ext fun p => deriv_eq_of_mvpoly_poly_lem_230 p
  rw [((hc.smul_left α).smul_right β).add_pow]
  simp only [LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_pow, smul_pow]
  simp only [Module.End.mul_apply, Module.End.natCast_apply, LinearMap.smul_apply,
    Module.End.pow_apply, map_nsmul, map_smul, Derivation.coeFn_coe]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
  congr 1
  ring

theorem polynomial_rings_eq_of_mvpoly_poly_lem_706 (x : Fin 2 → ℝ) (L : Fin 2 → MvPolynomial (Fin 2) ℝ)
    (q : MvPolynomial (Fin 2) ℝ) : eval x (aeval L q) = eval (fun i => eval x (L i)) q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p k h => rw [map_mul, map_mul, map_mul, h, aeval_X, eval_X]

theorem deriv_eq_lem_374 (k : Fin 2) (n : ℕ) (g : BinaryPolynomial) :
    map (algebraMap ℚ ℝ) ((pderiv k)^[n] g) = (pderiv k)^[n] (map (algebraMap ℚ ℝ) g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, pderiv_map]

theorem polynomial_rings_eq_lem_3326 (g : BinaryPolynomial) (z : ℤ × ℤ) :
    eval ![(z.1 : ℝ), (z.2 : ℝ)] (map (algebraMap ℚ ℝ) g) = (val g z : ℝ) := by
  induction g using MvPolynomial.induction_on with
  | C r => simp [val, ev]
  | add p q hp hq =>
    simp only [val, ev, map_add, Rat.cast_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p k h =>
    simp only [val, ev, map_mul, Rat.cast_mul, map_X, eval_X] at h ⊢
    rw [h]
    fin_cases k <;> simp

theorem deriv_abs_le_of_mvpoly_poly_lem (f : BinaryPolynomial) (F : MvPolynomial (Fin 2) ℝ) (a b a' b' : ℝ) (ha : a' ≠ a)
    (hF : map (algebraMap ℚ ℝ) f = aeval ![X 0 - C a * X 1 - C b, X 0 - C a' * X 1 - C b'] F)
    (C ε : ℝ) (hC : 0 ≤ C) (z : ℤ × ℤ)
    (hz : ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C * matrix_linear_le_lem_4 z ^ ε) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|)
    (m : ℕ) :
    |eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b'] ((pderiv 0)^[m] F)| ≤
      ((|a'| + 1) / |a' - a| * C * matrix_linear_le_lem_4 z ^ (1 + ε)) ^ m * |(val f z : ℝ)| := by
  have hd : a' - a ≠ 0 := sub_ne_zero.mpr ha
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = a' / (a' - a) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 / (a' - a) := ⟨_, rfl⟩
  have h0 : α - β * a = 1 := by rw [hα, hβ]; field_simp
  have h1 : α - β * a' = 0 := by rw [hα, hβ]; field_simp; ring
  have matrix_linear_exists_lem_288 : (![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b'] : Fin 2 → ℝ) =
      fun i => eval ![(z.1 : ℝ), (z.2 : ℝ)]
        ((![(X 0 : MvPolynomial (Fin 2) ℝ) - MvPolynomial.C a * X 1 - MvPolynomial.C b,
          X 0 - MvPolynomial.C a' * X 1 - MvPolynomial.C b']) i) := by
    ext i
    fin_cases i <;> simp
  have key : eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b'] ((pderiv 0)^[m] F) =
      ∑ i ∈ Finset.range (m + 1), (α ^ i * β ^ (m - i) * (m.choose i : ℝ)) *
        (val ((pderiv 0)^[i] ((pderiv 1)^[m - i] f)) z : ℝ) := by
    rw [matrix_linear_exists_lem_288, ← polynomial_rings_eq_of_mvpoly_poly_lem_706,
      deriv_eq_of_mvpoly_poly_lem_196 _ α β (mvpoly_poly_deriv_eq_lem_140 a b a' b' α β h0 h1) m F, ← hF,
      deriv_prop_of_mvpoly_poly_lem_10, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eval, ← deriv_eq_lem_374, ← deriv_eq_lem_374, polynomial_rings_eq_lem_3326]
  have hA : 0 < matrix_linear_le_lem_4 z := by unfold matrix_linear_le_lem_4; positivity
  have hV : 1 + |(z.2 : ℝ)| ≤ matrix_linear_le_lem_4 z := by unfold matrix_linear_le_lem_4; linarith [abs_nonneg (z.1 : ℝ)]
  have hU : 1 + |(z.1 : ℝ)| ≤ matrix_linear_le_lem_4 z := by unfold matrix_linear_le_lem_4; linarith [abs_nonneg (z.2 : ℝ)]
  have hK : 0 ≤ C * matrix_linear_le_lem_4 z ^ ε := mul_nonneg hC (Real.rpow_nonneg hA.le ε)
  have hw : ∀ i ∈ Finset.range (m + 1),
      |(val ((pderiv 0)^[i] ((pderiv 1)^[m - i] f)) z : ℝ)| ≤
        (C * matrix_linear_le_lem_4 z ^ ε) ^ m * matrix_linear_le_lem_4 z ^ m * |(val f z : ℝ)| := by
    intro i hi
    have core_arithmetic_eq_of_has_deriv_lem : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e : matrix_linear_le_lem_4 z ^ i * matrix_linear_le_lem_4 z ^ (m - i) = matrix_linear_le_lem_4 z ^ m := by
      rw [← pow_add, Nat.add_sub_cancel' core_arithmetic_eq_of_has_deriv_lem]
    calc _ ≤ (C * matrix_linear_le_lem_4 z ^ ε) ^ (i + (m - i)) * (1 + |(z.2 : ℝ)|) ^ i *
          (1 + |(z.1 : ℝ)|) ^ (m - i) * |(val f z : ℝ)| := hz i (m - i)
      _ ≤ (C * matrix_linear_le_lem_4 z ^ ε) ^ (i + (m - i)) * matrix_linear_le_lem_4 z ^ i * matrix_linear_le_lem_4 z ^ (m - i) * |(val f z : ℝ)| := by
          have := pow_nonneg hK (i + (m - i))
          gcongr
      _ = (C * matrix_linear_le_lem_4 z ^ ε) ^ m * matrix_linear_le_lem_4 z ^ m * |(val f z : ℝ)| := by
          rw [Nat.add_sub_cancel' core_arithmetic_eq_of_has_deriv_lem, ← e]
          ring
  have hs : |α| + |β| = (|a'| + 1) / |a' - a| := by
    rw [hα, hβ, abs_div, abs_div, abs_one, add_div]
  have hr : matrix_linear_le_lem_4 z ^ (1 + ε) = matrix_linear_le_lem_4 z * matrix_linear_le_lem_4 z ^ ε := by
    rw [Real.rpow_add hA, Real.rpow_one]
  rw [key]
  calc _ ≤ ∑ i ∈ Finset.range (m + 1), |(α ^ i * β ^ (m - i) * (m.choose i : ℝ)) *
          (val ((pderiv 0)^[i] ((pderiv 1)^[m - i] f)) z : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1), (|α| ^ i * |β| ^ (m - i) * (m.choose i : ℝ)) *
          ((C * matrix_linear_le_lem_4 z ^ ε) ^ m * matrix_linear_le_lem_4 z ^ m * |(val f z : ℝ)|) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (hw i hi) (by positivity)
    _ = (|α| + |β|) ^ m * ((C * matrix_linear_le_lem_4 z ^ ε) ^ m * matrix_linear_le_lem_4 z ^ m * |(val f z : ℝ)|) := by
        rw [add_pow, Finset.sum_mul]
    _ = _ := by
        rw [hs, hr]
        simp only [mul_pow]
        ring

end PolynomialRingsNs1030
end Arithmetic2.Deduction.BinaryValues
