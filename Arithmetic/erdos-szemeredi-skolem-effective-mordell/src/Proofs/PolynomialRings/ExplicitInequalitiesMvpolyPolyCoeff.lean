module
public import Proofs.MatrixLinear.ExplicitInequalitiesSpecialise

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open MvPolynomial Matrix

variable {c B : Type} [CommRing B]

private def IsMvpolyPolyCoeffLePred4 (m : ℤ) : MvPolynomial c B →ₗ[B] MvPolynomial c B :=
  if 0 ≤ m then homogeneousComponent m.toNat else 0

private theorem coeff_deg_eq_of_mvpoly_poly_lem_8 (m : ℤ) (p : MvPolynomial c B) (e : c →₀ ℕ) :
    (IsMvpolyPolyCoeffLePred4 m p).coeff e = if (e.degree : ℤ) = m then p.coeff e else 0 := by
  by_cases hm : 0 ≤ m
  · simp only [IsMvpolyPolyCoeffLePred4, hm, ite_true, coeff_homogeneousComponent]
    congr 1
    exact propext (by omega)
  · rw [ite_eq_right (by omega)]
    simp [IsMvpolyPolyCoeffLePred4, hm]

private theorem matrix_linear_eq_of_mvpoly_poly_lem_566 {f : MvPolynomial c B} {n : ℕ} (hf : f.IsHomogeneous n)
    (m : ℤ) (q : MvPolynomial c B) :
    IsMvpolyPolyCoeffLePred4 (n + m) (f * q) = f * IsMvpolyPolyCoeffLePred4 m q := by
  classical
  ext e
  rw [coeff_deg_eq_of_mvpoly_poly_lem_8, coeff_mul, coeff_mul]
  simp only [coeff_deg_eq_of_mvpoly_poly_lem_8]
  split_ifs with he
  · refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      rw [ite_eq_left (by omega)]
    · simp [hf.coeff_eq_zero hd]
  · refine (Finset.sum_eq_zero fun x hx => ?_).symm
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      rw [ite_eq_right (by omega), mul_zero]
    · simp [hf.coeff_eq_zero hd]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_478 {κ : Type} (t : κ → ℤ) (d : ℤ)
    (v : κ → MvPolynomial c B) (l : κ) :
    mvpolyPolyMvpolyDef_268 t d v l = IsMvpolyPolyCoeffLePred4 (d - t l) (v l) := by
  by_cases h : t l ≤ d <;> simp [mvpolyPolyMvpolyDef_268, IsMvpolyPolyCoeffLePred4, h]

private theorem matrix_linear_eq_of_mvpoly_poly_lem_560 {μ κ : Type} [Fintype κ] {ta : μ → ℤ} {tb : κ → ℤ}
    {D : Matrix μ κ (MvPolynomial c B)} (hD : IsMvpolyPolyPropPred178 ta tb D) (d : ℤ)
    (v : κ → MvPolynomial c B) :
    D *ᵥ mvpolyPolyMvpolyDef_268 tb d v = fun k => IsMvpolyPolyCoeffLePred4 (d - ta k) ((D *ᵥ v) k) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, map_sum, polynomial_rings_eq_of_mvpoly_poly_lem_478]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : D k l = 0
  · simp [h]
  obtain ⟨n, hn, hh⟩ := hD k l h
  rw [show d - ta k = n + (d - tb l) by omega, matrix_linear_eq_of_mvpoly_poly_lem_566 hh]

theorem polynomial_rings_eq_lem_4546 : IsMvpolyPolyMatrixEqZeroPred4 := by
  intro c B μ κ _ _ ta tb D hD v core_arithmetic_eq_lem_15176 d
  rw [matrix_linear_eq_of_mvpoly_poly_lem_560 hD, core_arithmetic_eq_lem_15176]
  funext k
  simp

end Arithmetic2.AbelianHeights.ExplicitInequalities
