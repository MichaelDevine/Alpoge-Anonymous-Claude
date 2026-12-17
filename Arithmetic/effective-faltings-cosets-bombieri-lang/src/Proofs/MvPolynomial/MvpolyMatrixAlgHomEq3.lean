module
public import Proofs.MvPolynomial.MvpolyPolyMatrix120

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs3220

open MvPolynomial

namespace AuxNs815

variable {K : Type} [Field K] {n : ℕ}

theorem sum_eq_of_matrix_lem_41 (A B : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    mvpolyDef_183 B (∑ j, C (A i j) * X j) = ∑ k, C ((A * B) i k) * X k := by
  simp only [mvpolyDef_183, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul, map_sum, mul_assoc]
  exact Finset.sum_comm

theorem eq_of_mvpoly_matrix_lem_11 (A B : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K) :
    mvpolyDef_183 B (mvpolyDef_183 A f) = mvpolyDef_183 (A * B) f := by
  change (mvpolyDef_183 B).comp (aeval fun i => ∑ j, C (A i j) * X j) f = _
  rw [comp_aeval]
  simp only [sum_eq_of_matrix_lem_41]
  rfl

theorem eq_of_mvpoly_lem_218 (f : MvPolynomial (Fin n) K) : mvpolyDef_183 1 f = f := by
  have h : (fun i : Fin n => ∑ j, C ((1 : Matrix (Fin n) (Fin n) K) i j) * X j) = X := by
    funext i
    simp [Matrix.one_apply, apply_ite C, ite_mul]
  change aeval _ f = f
  rw [h, aeval_X_left_apply]

theorem of_mvpoly_matrix_lem_29 (A : Matrix (Fin n) (Fin n) K) {f : MvPolynomial (Fin n) K} {m : ℕ}
    (hf : f.IsHomogeneous m) : (mvpolyDef_183 A f).IsHomogeneous m := by
  have h := hf.aeval (fun i => ∑ j, C (A i j) * X j)
    (fun i => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _)
  rwa [one_mul] at h

theorem alg_hom_aeval_eq_of_mvpoly_lem_16 (A : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K) (L : Type) [Field L]
    [Algebra K L] (t : Fin n → L) :
    aeval t (mvpolyDef_183 A f) = aeval (fun i => ∑ j, algebraMap K L (A i j) * t j) f := by
  rw [mvpolyDef_183, comp_aeval_apply]
  simp [map_sum, aeval_X]

theorem coeff_finsupp_eq_of_mvpoly_lem_25 {h : MvPolynomial (Fin n) K} {m : ℕ} (hh : h.IsHomogeneous m) (i : Fin n) :
    eval (Pi.single i 1) h = h.coeff (Finsupp.single i m) := by
  rw [eval_eq']
  have aux_sym_8200 : ∀ d : Fin n →₀ ℕ, ∏ j, (Pi.single i (1 : K) : Fin n → K) j ^ d j =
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
  simp only [aux_sym_8200, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Finsupp.single i m)]
  · refine ite_eq_left_iff.mpr fun hn => absurd ?_ hn
    intro j hj
    simp [Ne.symm hj]
  · intro d hd aux_sym_8036
    refine ite_eq_right_iff.mpr fun aux_sym_3246 => (aux_sym_8036 ?_).elim
    have hdi : d = Finsupp.single i (d i) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Ne.symm hj, aux_sym_3246 j hj]
    have aux_sym_8921 := hh (mem_support_iff.mp hd)
    rw [hdi, Finsupp.weight_single] at aux_sym_8921
    simp only [smul_eq_mul, Pi.one_apply, mul_one] at aux_sym_8921
    rw [hdi, aux_sym_8921]
  · intro hm
    rw [notMem_support_iff.mp hm, ite_self]

end AuxNs815

open AuxNs815 in
theorem aux_lem_2978 : AuxNs815 := by
  intro K _ n A B f
  refine ⟨eq_of_mvpoly_matrix_lem_11 A B f, eq_of_mvpoly_lem_218 f, fun m hf => of_mvpoly_matrix_lem_29 A hf,
    fun L _ _ t => alg_hom_aeval_eq_of_mvpoly_lem_16 A f L t, fun m h hf => ?_⟩
  have he := alg_hom_aeval_eq_of_mvpoly_lem_16 A f K (Pi.single ⟨0, h⟩ 1)
  rw [← coeff_finsupp_eq_of_mvpoly_lem_25 (of_mvpoly_matrix_lem_29 A hf), ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  simpa [Pi.single_apply] using he

end aux_sym_5167.AuxNs409.AuxNs3220
