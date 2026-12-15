module
public import Proofs.PolynomialRings.MatrixLinearNs8PolynomialRingsStruct128

public section

universe u

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MvPolynomial

variable {ι B : Type*} [CommRing B]

private noncomputable def IsMvpolyPolyCoeffLePred4 (m : ℤ) : MvPolynomial ι B →ₗ[B] MvPolynomial ι B :=
  if 0 ≤ m then homogeneousComponent m.toNat else 0

private theorem coeff_deg_eq_of_mvpoly_poly_lem_8 (m : ℤ) (p : MvPolynomial ι B) (e : ι →₀ ℕ) :
    (IsMvpolyPolyCoeffLePred4 m p).coeff e = if (e.degree : ℤ) = m then p.coeff e else 0 := by
  by_cases hm : 0 ≤ m
  · simp only [IsMvpolyPolyCoeffLePred4, hm, ite_true, coeff_homogeneousComponent]
    congr 1
    exact propext (by omega)
  · rw [ite_eq_right (by omega)]
    simp [IsMvpolyPolyCoeffLePred4, hm]

private theorem matrix_linear_eq_of_mvpoly_poly_lem_210 {m : ℤ} {p : MvPolynomial ι B}
    (h : IsMvpolyPolyCoeffLePred4 m p ≠ 0) :
    ∃ n : ℕ, (n : ℤ) = m ∧ (IsMvpolyPolyCoeffLePred4 m p).IsHomogeneous n := by
  by_cases hm : 0 ≤ m
  · refine ⟨m.toNat, by omega, ?_⟩
    simpa only [IsMvpolyPolyCoeffLePred4, hm, ite_true] using homogeneousComponent_isHomogeneous m.toNat p
  · simp [IsMvpolyPolyCoeffLePred4, hm] at h

private theorem matrix_linear_eq_of_mvpoly_poly_lem_566 {f : MvPolynomial ι B} {n : ℕ} (hf : f.IsHomogeneous n)
    (m : ℤ) (q : MvPolynomial ι B) :
    IsMvpolyPolyCoeffLePred4 (n + m) (f * q) = f * IsMvpolyPolyCoeffLePred4 m q := by
  classical
  ext e
  rw [coeff_deg_eq_of_mvpoly_poly_lem_8, coeff_mul, coeff_mul]
  simp only [coeff_deg_eq_of_mvpoly_poly_lem_8]
  split_ifs with he
  · refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.mem_antidiagonal.1 hx]
      rw [ite_eq_left (by omega)]
    · simp [hf.coeff_eq_zero hd]
  · refine (Finset.sum_eq_zero fun x hx => ?_).symm
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.mem_antidiagonal.1 hx]
      rw [ite_eq_right (by omega), mul_zero]
    · simp [hf.coeff_eq_zero hd]

variable {a b : ℕ}

private noncomputable def mvpolyPolyMvpolyDef_268 (t : Fin b → ℤ) (d : ℤ) (v : Fin b → MvPolynomial ι B) :
    Fin b → MvPolynomial ι B :=
  fun l => IsMvpolyPolyCoeffLePred4 (d - t l) (v l)

private def mvpolyPolySuppDef_26 (t : Fin b → ℤ) (v : Fin b → MvPolynomial ι B) : Finset ℤ :=
  Finset.univ.biUnion fun l => (v l).support.image fun e => (e.degree : ℤ) + t l

private theorem sum_mem_of_mvpoly_poly_lem_96 (t : Fin b → ℤ) (v : Fin b → MvPolynomial ι B) :
    ∑ d ∈ mvpolyPolySuppDef_26 t v, mvpolyPolyMvpolyDef_268 t d v = v := by
  funext l
  ext e
  have h_diff_on_diff_eventually_hyp : ∀ d : ℤ, (e.degree : ℤ) = d - t l ↔ e.degree + t l = d := fun d => by omega
  simp only [Finset.sum_apply, coeff_sum, mvpolyPolyMvpolyDef_268, coeff_deg_eq_of_mvpoly_poly_lem_8, h_diff_on_diff_eventually_hyp,
    Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · by_contra coeff_ne_zero_of_val_lem
    exact h (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _,
      Finset.mem_image.2 ⟨e, mem_support_iff.2 (Ne.symm coeff_ne_zero_of_val_lem), rfl⟩⟩)

private theorem matrix_linear_eq_of_mvpoly_poly_lem_560 {D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)}
    {ta : Fin a → ℤ} {tb : Fin b → ℤ}
    (hD : ∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n)
    (d : ℤ) (v : Fin b → MvPolynomial ι B) :
    D.mulVec (mvpolyPolyMvpolyDef_268 tb d v) = mvpolyPolyMvpolyDef_268 ta d (D.mulVec v) := by
  funext k
  simp only [mvpolyPolyMvpolyDef_268, Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : D k l = 0
  · simp [h]
  obtain ⟨n, hn, hh⟩ := hD k l h
  rw [show d - ta k = n + (d - tb l) by omega, matrix_linear_eq_of_mvpoly_poly_lem_566 hh]

theorem matrix_linear_eq_lem_6280 : MvpolyPolyMatrixStruct50.{u} := by
  intro ι B _ _ _ a b D ta tb hD
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (LinearMap.ker D.mulVecLin)
  have det_exists_lem_30 : ∀ v ∈ s, D.mulVec v = 0 := fun v core_arithmetic_eq_lem_15176 => by
    simpa using (hs ▸ Submodule.subset_span core_arithmetic_eq_lem_15176 : v ∈ LinearMap.ker D.mulVecLin)
  let P := s.sigma fun v => mvpolyPolySuppDef_26 tb v
  let e := P.equivFin
  let col : Fin P.card → Fin b → MvPolynomial ι B :=
    fun j => mvpolyPolyMvpolyDef_268 tb (e.symm j).1.2 (e.symm j).1.1
  have hcol : ∀ j, D.mulVec (col j) = 0 := fun j => by
    have core_arithmetic_eq_lem_15176 : (e.symm j).1.1 ∈ s := (Finset.mem_sigma.1 (e.symm j).2).1
    simp only [col, matrix_linear_eq_of_mvpoly_poly_lem_560 hD, det_exists_lem_30 _ core_arithmetic_eq_lem_15176]
    funext k
    simp [mvpolyPolyMvpolyDef_268]
  refine ⟨P.card, fun j => (e.symm j).1.2, Matrix.of fun l j => col j l, ?_, ?_, ?_⟩
  · intro k j h
    obtain ⟨n, hn, hh⟩ := matrix_linear_eq_of_mvpoly_poly_lem_210 h
    exact ⟨n, hn, hh⟩
  · refine Matrix.ext fun k j => ?_
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hcol j) k
  · intro v core_arithmetic_eq_lem_15176
    have hmem : v ∈ Submodule.span (MvPolynomial ι B) (s : Set (Fin b → MvPolynomial ι B)) := by
      rw [hs]
      simpa using core_arithmetic_eq_lem_15176
    obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.1 hmem
    refine ⟨fun j => f (e.symm j).1.1, ?_⟩
    have hsum : ∑ x ∈ s, f x • x = ∑ j, f (e.symm j).1.1 • col j := by
      calc ∑ x ∈ s, f x • x = ∑ x ∈ P, f x.1 • mvpolyPolyMvpolyDef_268 tb x.2 x.1 := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun x _ => ?_
            dsimp only
            rw [← Finset.smul_sum, sum_mem_of_mvpoly_poly_lem_96]
        _ = ∑ j, f (e.symm j).1.1 • col j := by
            rw [← Finset.sum_coe_sort P]
            exact (e.symm.sum_comp fun x => f x.1.1 • mvpolyPolyMvpolyDef_268 tb x.1.2 x.1.1).symm
    rw [hsum]
    funext l
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, col, mul_comm]

end Arithmetic2.AbelianHeights.MatrixLinearNs8
