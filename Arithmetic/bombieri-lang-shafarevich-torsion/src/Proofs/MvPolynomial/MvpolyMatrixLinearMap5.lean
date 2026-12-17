module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule39

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs3439

open MvPolynomial Matrix

variable {c B : Type} [CommRing B]

private def mvpolyLinearMapDef (m : ℤ) : MvPolynomial c B →ₗ[B] MvPolynomial c B :=
  if 0 ≤ m then homogeneousComponent m.toNat else 0

private theorem coeff_eq_of_mvpoly_lem_76 (m : ℤ) (p : MvPolynomial c B) (e : c →₀ ℕ) :
    (mvpolyLinearMapDef m p).coeff e = if (e.degree : ℤ) = m then p.coeff e else 0 := by
  by_cases hm : 0 ≤ m
  · simp only [mvpolyLinearMapDef, hm, ite_true, coeff_homogeneousComponent]
    congr 1
    exact propext (by omega)
  · rw [ite_eq_right (by omega)]
    simp [mvpolyLinearMapDef, hm]

private theorem eq_of_mvpoly_lem_272 {f : MvPolynomial c B} {n : ℕ} (hf : f.IsHomogeneous n)
    (m : ℤ) (q : MvPolynomial c B) :
    mvpolyLinearMapDef (n + m) (f * q) = f * mvpolyLinearMapDef m q := by
  classical
  ext e
  rw [coeff_eq_of_mvpoly_lem_76, coeff_mul, coeff_mul]
  simp only [coeff_eq_of_mvpoly_lem_76]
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

private theorem eq_of_mvpoly_lem_100 {κ : Type} (t : κ → ℤ) (d : ℤ)
    (v : κ → MvPolynomial c B) (l : κ) :
    mvpolyDef_212 t d v l = mvpolyLinearMapDef (d - t l) (v l) := by
  by_cases h : t l ≤ d <;> simp [mvpolyDef_212, mvpolyLinearMapDef, h]

private theorem eq_of_mvpoly_matrix_lem_34 {μ κ : Type} [Fintype κ] {ta : μ → ℤ} {tb : κ → ℤ}
    {D : Matrix μ κ (MvPolynomial c B)} (hD : mvpolyMatrixDef_21 ta tb D) (d : ℤ)
    (v : κ → MvPolynomial c B) :
    D *ᵥ mvpolyDef_212 tb d v = fun k => mvpolyLinearMapDef (d - ta k) ((D *ᵥ v) k) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, map_sum, eq_of_mvpoly_lem_100]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : D k l = 0
  · simp [h]
  obtain ⟨n, hn, hh⟩ := hD k l h
  rw [show d - ta k = n + (d - tb l) by omega, eq_of_mvpoly_lem_272 hh]

theorem aux_lem_20611 : mvpolyMatrixDef_14 := by
  intro c B μ κ _ _ ta tb D hD v aux_sym_6589 d
  rw [eq_of_mvpoly_matrix_lem_34 hD, aux_sym_6589]
  funext k
  simp

end aux_sym_5167.aux_sym_6953.AuxNs3439
