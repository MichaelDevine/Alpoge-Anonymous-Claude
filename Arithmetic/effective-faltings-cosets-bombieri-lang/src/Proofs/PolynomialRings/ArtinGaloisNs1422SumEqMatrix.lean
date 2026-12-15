module
public import Proofs.PolynomialRings.ArtinGaloisNs1422MvpolyPolyIdeal

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.ArtinGaloisNs1422

open MvPolynomial

namespace PolynomialRingsNs240

variable {K : Type} [Field K] {n : ℕ}

theorem sum_eq_of_matrix_lem_160 (A B : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    mvpolyPolyMatrixDef_76 B (∑ j, C (A i j) * X j) = ∑ k, C ((A * B) i k) * X k := by
  simp only [mvpolyPolyMatrixDef_76, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul, map_sum, mul_assoc]
  exact Finset.sum_comm

theorem polynomial_rings_eq_of_mvpoly_poly_lem_618 (A B : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K) :
    mvpolyPolyMatrixDef_76 B (mvpolyPolyMatrixDef_76 A f) = mvpolyPolyMatrixDef_76 (A * B) f := by
  change (mvpolyPolyMatrixDef_76 B).comp (aeval fun i => ∑ j, C (A i j) * X j) f = _
  rw [comp_aeval]
  simp only [sum_eq_of_matrix_lem_160]
  rfl

theorem matrix_sum_eq_of_mvpoly_poly_lem_6 (f : MvPolynomial (Fin n) K) : mvpolyPolyMatrixDef_76 1 f = f := by
  have h : (fun i : Fin n => ∑ j, C ((1 : Matrix (Fin n) (Fin n) K) i j) * X j) = X := by
    funext i
    simp [Matrix.one_apply, apply_ite C, ite_mul]
  change aeval _ f = f
  rw [h, aeval_X_left_apply]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1012 (A : Matrix (Fin n) (Fin n) K) {f : MvPolynomial (Fin n) K} {m : ℕ}
    (hf : f.IsHomogeneous m) : (mvpolyPolyMatrixDef_76 A f).IsHomogeneous m := by
  have h := hf.aeval (fun i => ∑ j, C (A i j) * X j)
    (fun i => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _)
  rwa [one_mul] at h

theorem sum_eq_of_mvpoly_poly_lem_44 (A : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K) (L : Type) [Field L]
    [Algebra K L] (t : Fin n → L) :
    aeval t (mvpolyPolyMatrixDef_76 A f) = aeval (fun i => ∑ j, algebraMap K L (A i j) * t j) f := by
  rw [mvpolyPolyMatrixDef_76, comp_aeval_apply]
  simp [map_sum, aeval_X]

theorem coeff_eq_of_mvpoly_poly_lem_230 {h : MvPolynomial (Fin n) K} {m : ℕ} (hh : h.IsHomogeneous m) (i : Fin n) :
    eval (Pi.single i 1) h = h.coeff (Finsupp.single i m) := by
  rw [eval_eq']
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ d : Fin n →₀ ℕ, ∏ j, (Pi.single i (1 : K) : Fin n → K) j ^ d j =
      if ∀ j, j ≠ i → d j = 0 then 1 else 0 := by
    intro d
    split_ifs with hd
    · refine Finset.prod_eq_one fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp [hd j hj]
    · obtain ⟨j, hj⟩ := not_forall.mp hd
      obtain ⟨hj, hdj⟩ := Classical.not_imp.mp hj
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hdj])
  simp only [mvpoly_poly_tot_deg_le_lem_206, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Finsupp.single i m)]
  · refine ite_eq_left_iff.mpr fun hn => absurd ?_ hn
    intro j hj
    simp [Ne.symm hj]
  · intro d hd coeff_ne_zero_of_val_lem
    refine ite_eq_right_iff.mpr fun core_arithmetic_eq_lem_7230 => (coeff_ne_zero_of_val_lem ?_).elim
    have hdi : d = Finsupp.single i (d i) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Ne.symm hj, core_arithmetic_eq_lem_7230 j hj]
    have IsPolyCoeffNatDegLePred6 := hh (mem_support_iff.mp hd)
    rw [hdi, Finsupp.weight_single] at IsPolyCoeffNatDegLePred6
    simp only [smul_eq_mul, Pi.one_apply, mul_one] at IsPolyCoeffNatDegLePred6
    rw [hdi, IsPolyCoeffNatDegLePred6]
  · intro hm
    rw [notMem_support_iff.mp hm, ite_self]

end PolynomialRingsNs240

open PolynomialRingsNs240 in
theorem polynomial_rings_eq_lem_620 : PolynomialRingsNs240 := by
  intro K _ n A B f
  refine ⟨polynomial_rings_eq_of_mvpoly_poly_lem_618 A B f, matrix_sum_eq_of_mvpoly_poly_lem_6 f, fun m hf => polynomial_rings_prop_of_mvpoly_poly_lem_1012 A hf,
    fun L _ _ t => sum_eq_of_mvpoly_poly_lem_44 A f L t, fun m h hf => ?_⟩
  have he := sum_eq_of_mvpoly_poly_lem_44 A f K (Pi.single ⟨0, h⟩ 1)
  rw [← coeff_eq_of_mvpoly_poly_lem_230 (polynomial_rings_prop_of_mvpoly_poly_lem_1012 A hf), ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  simpa [Pi.single_apply] using he

end Arithmetic2.AbelianHeightsStateNs.ArtinGaloisNs1422
