module
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic1070

@[expose] public section

namespace Corollaries

open PowerSeries

private def PolynomialRingsDegreesNs (p : (Polynomial ℚ)⟦X⟧) (e : ℤ) : Prop :=
  ∀ m i : ℕ, (m : ℤ) + e < i → (coeff m p).coeff i = 0

private lemma PolynomialRingsDegreesNs.mono {p : (Polynomial ℚ)⟦X⟧} {e f : ℤ} (hp : PolynomialRingsDegreesNs p e) (h : e ≤ f) :
    PolynomialRingsDegreesNs p f :=
  fun m i hi => hp m i (by omega)

private lemma PolynomialRingsDegreesNs.add {p q : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : PolynomialRingsDegreesNs p e) (hq : PolynomialRingsDegreesNs q e) :
    PolynomialRingsDegreesNs (p + q) e := by
  intro m i hi
  rw [map_add, Polynomial.coeff_add, hp m i hi, hq m i hi, add_zero]

private lemma PolynomialRingsDegreesNs.core_arithmetic_prop_lem_12 {p q : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : PolynomialRingsDegreesNs p e) (hq : PolynomialRingsDegreesNs q e) :
    PolynomialRingsDegreesNs (p - q) e := by
  intro m i hi
  rw [map_sub, Polynomial.coeff_sub, hp m i hi, hq m i hi, sub_zero]

private lemma PolynomialRingsDegreesNs.mul {p q : (Polynomial ℚ)⟦X⟧} {e f g : ℤ} (hp : PolynomialRingsDegreesNs p e) (hq : PolynomialRingsDegreesNs q f)
    (h : e + f ≤ g) : PolynomialRingsDegreesNs (p * q) g := by
  intro m i hi
  rw [coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hy' := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
  by_cases h1 : (x.1 : ℤ) + e < y.1
  · rw [hp _ _ h1, zero_mul]
  · rw [hq x.2 y.2 (by omega), mul_zero]

private lemma PolynomialRingsDegreesNs.mvpoly_poly_eq_lem : PolynomialRingsDegreesNs 1 0 := by
  intro m i hi
  rw [coeff_one]
  split_ifs
  · exact Polynomial.coeff_one.trans (ite_eq_right_iff.2 fun h => absurd h (by omega))
  · rfl

private lemma PolynomialRingsDegreesNs.pow {p : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : PolynomialRingsDegreesNs p e) (n : ℕ) {g : ℤ}
    (h : (n : ℤ) * e ≤ g) : PolynomialRingsDegreesNs (p ^ n) g := by
  induction n generalizing g with
  | zero => exact PolynomialRingsDegreesNs.mvpoly_poly_eq_lem.mono (by simpa using h)
  | succ n ih =>
    rw [pow_succ]
    exact (ih le_rfl).mul hp (by push_cast at h ⊢; linarith)

private lemma PolynomialRingsDegreesNs.poly_coeff_eq_lem_52 (q : ℚ) : PolynomialRingsDegreesNs (C (Polynomial.C q)) 0 := by
  intro m i hi
  rw [coeff_C]
  split_ifs
  · rw [Polynomial.coeff_C, ite_eq_right_iff.2 fun h => absurd h (by omega)]
  · rfl

private lemma PolynomialRingsDegreesNs.poly_coeff_eq_lem_16 : PolynomialRingsDegreesNs (C (Polynomial.X : Polynomial ℚ)) 1 := by
  intro m i hi
  rw [coeff_C]
  split_ifs
  · rw [Polynomial.coeff_X, ite_eq_right_iff.2 fun h => absurd h (by omega)]
  · rfl

private lemma PolynomialRingsDegreesNs.X : PolynomialRingsDegreesNs (X : (Polynomial ℚ)⟦X⟧) (-1) := by
  intro m i hi
  rw [coeff_X]
  split_ifs with hm
  · subst hm
    exact Polynomial.coeff_one.trans (ite_eq_right_iff.2 fun h => absurd h (by omega))
  · rfl

private lemma PolynomialRingsDegreesNs.mvpoly_poly_deriv_mem_lem {p : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : PolynomialRingsDegreesNs p e) :
    PolynomialRingsDegreesNs (d⁄dX p) (e + 1) := by
  intro m i hi
  rw [coeff_derivative]
  have hc : ((m : Polynomial ℚ) + 1) = Polynomial.C ((m : ℚ) + 1) := by simp
  rw [hc, Polynomial.coeff_mul_C, hp (m + 1) i (by push_cast; omega), zero_mul]

private lemma PolynomialRingsDegreesNs.linear_recurrence_eq_lem_8 (k : ℕ) [k.AtLeastTwo] :
    PolynomialRingsDegreesNs (OfNat.ofNat k : (Polynomial ℚ)⟦X⟧) 0 := by
  have h : (OfNat.ofNat k : (Polynomial ℚ)⟦X⟧) = C (Polynomial.C (OfNat.ofNat k : ℚ)) := by
    rw [map_ofNat Polynomial.C k, map_ofNat C k]
  rw [h]
  exact PolynomialRingsDegreesNs.poly_coeff_eq_lem_52 _

theorem poly_coeff_eq_zero_lem_6 {s r₁ r₀ : ℚ} {ψ : (Polynomial ℚ)⟦X⟧}
    (hψ : ∀ m i, m ≤ i → (coeff m ψ).coeff i = 0) :
    ∀ m i, m ≤ i + 1 → (coeff m (coreArithmeticDef_1070 (Polynomial.C s) (Polynomial.C r₁)
      (Polynomial.C r₀) Polynomial.X ψ)).coeff i = 0 := by
  have h0 : PolynomialRingsDegreesNs ψ (-1) := fun m i hi => hψ m i (by omega)
  have h1 := h0.mvpoly_poly_deriv_mem_lem
  have h2 := h1.mvpoly_poly_deriv_mem_lem
  have h3 := h2.mvpoly_poly_deriv_mem_lem
  have hXs : PolynomialRingsDegreesNs (X + C (Polynomial.C s)) 0 :=
    (PolynomialRingsDegreesNs.X.mono (by norm_num)).add (PolynomialRingsDegreesNs.poly_coeff_eq_lem_52 s)
  have hB : PolynomialRingsDegreesNs (X ^ 2 * (X + C (Polynomial.C s)) ^ 2) (-2) :=
    (PolynomialRingsDegreesNs.X.pow 2 le_rfl).mul (hXs.pow 2 le_rfl) (by norm_num)
  have hu : PolynomialRingsDegreesNs (C Polynomial.X * ψ) 0 := PolynomialRingsDegreesNs.poly_coeff_eq_lem_16.mul h0 (by norm_num)
  have hY : PolynomialRingsDegreesNs (ψ ^ 2 * (C Polynomial.X * ψ + C (Polynomial.C s)) ^ 2) (-2) :=
    (h0.pow 2 le_rfl).mul ((hu.add (PolynomialRingsDegreesNs.poly_coeff_eq_lem_52 s)).pow 2 le_rfl) (by norm_num)
  have hA : PolynomialRingsDegreesNs (2 * d⁄dX ψ * d⁄dX (d⁄dX (d⁄dX ψ)) - 3 * d⁄dX (d⁄dX ψ) ^ 2) 2 :=
    ((((PolynomialRingsDegreesNs.linear_recurrence_eq_lem_8 2).mul h1 (g := 0) (by norm_num)).mul h3 (by norm_num))).core_arithmetic_prop_lem_12
      ((PolynomialRingsDegreesNs.linear_recurrence_eq_lem_8 3).mul (h2.pow 2 le_rfl) (by norm_num))
  have hR : PolynomialRingsDegreesNs ((C Polynomial.X * ψ) ^ 2 + C (Polynomial.C r₁) * (C Polynomial.X * ψ) +
      C (Polynomial.C r₀)) 0 :=
    ((hu.pow 2 (g := 0) (by norm_num)).add
      ((PolynomialRingsDegreesNs.poly_coeff_eq_lem_52 r₁).mul hu (g := 0) (by norm_num))).add (PolynomialRingsDegreesNs.poly_coeff_eq_lem_52 r₀)
  have hR' : PolynomialRingsDegreesNs (X ^ 2 + C (Polynomial.C r₁) * X + C (Polynomial.C r₀)) 0 :=
    (((PolynomialRingsDegreesNs.X.pow 2 (g := 0) (by norm_num)).add
      ((PolynomialRingsDegreesNs.poly_coeff_eq_lem_52 r₁).mul PolynomialRingsDegreesNs.X (g := 0) (by norm_num))).add
      (PolynomialRingsDegreesNs.poly_coeff_eq_lem_52 r₀))
  have hD : PolynomialRingsDegreesNs (coreArithmeticDef_1070 (Polynomial.C s) (Polynomial.C r₁) (Polynomial.C r₀)
      Polynomial.X ψ) (-2) := by
    unfold coreArithmeticDef_1070
    refine ((hA.mul hB (g := 0) (by norm_num)).mul hY (g := -2) (by norm_num)).add
      (((h1.pow 4 (g := 0) (by norm_num)).mul hR (g := 0) (by norm_num)).mul hB
        (by norm_num)) |>.core_arithmetic_prop_lem_12 ?_
    exact ((h1.pow 2 (g := 0) (by norm_num)).mul hR' (g := 0) (by norm_num)).mul hY
      (by norm_num)
  intro m i hi
  exact hD m i (by omega)

end Corollaries
