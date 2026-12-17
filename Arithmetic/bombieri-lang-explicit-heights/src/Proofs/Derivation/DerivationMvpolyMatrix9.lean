import Proofs.Measure.MeasureIntegrableIntegral13

noncomputable section

open Filter Topology

namespace aux_sym_5167.AuxNs5459.DerivationMvpolyNs21

variable {N : ℕ}

private theorem mvpoly_complex_lem_12 (p : MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) :
    HasStrictFDerivAt (fun z : AuxStruct22 N => MvPolynomial.eval z p)
      (∑ i, MvPolynomial.eval y (MvPolynomial.pderiv i p) •
        (ContinuousLinearMap.proj i : AuxStruct22 N →L[ℂ] ℂ)) y := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasStrictFDerivAt_const (𝕜 := ℂ) a y
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have hX : HasStrictFDerivAt (fun z : AuxStruct22 N => z i) (ContinuousLinearMap.proj i : AuxStruct22 N →L[ℂ] ℂ) y :=
      (ContinuousLinearMap.proj i : AuxStruct22 N →L[ℂ] ℂ).hasStrictFDerivAt
    convert hp.mul hX using 1
    · funext z; simp
    · ext v
      simp [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, Finset.mul_sum, mul_comm]
      simp only [apply_ite (MvPolynomial.eval y), map_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)

theorem mvpoly_complex_lem_5 (p : MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) :
    ∃ L : AuxStruct22 N →L[ℂ] ℂ, HasStrictFDerivAt (fun z : AuxStruct22 N => MvPolynomial.eval z p) L y ∧
      ∀ v, L v = aux_sym_5438 p y ⬝ᵥ v := by
  refine ⟨_, mvpoly_complex_lem_12 p y, fun v => ?_⟩
  simp [aux_sym_5438, dotProduct]

theorem aux_sym_3368 (p : MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) :
    AnalyticAt ℂ (fun z : AuxStruct22 N => MvPolynomial.eval z p) y :=
  AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (AuxStruct22 N)) p y (Set.mem_univ y)

theorem eval_lem {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ) (y : AuxStruct22 N) :
    MvPolynomial.eval (c • y) p = c ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have aux_sym_8921 := hp (MvPolynomial.mem_support_iff.mp hs)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ i, s i = d := by
    rw [← aux_sym_8921]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [this]; ring

theorem eq_of_complex_lem_623 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ) (y : AuxStruct22 N) :
    aux_sym_5438 p (c • y) = c ^ (d - 1) • aux_sym_5438 p y := by
  funext i
  simp only [aux_sym_5438, Pi.smul_apply, smul_eq_mul]
  exact eval_lem hp.pderiv c y

theorem eval_eq_of_mvpoly_complex_lem_31 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (y : AuxStruct22 N) :
    aux_sym_5438 p y ⬝ᵥ y = d * MvPolynomial.eval y p := by
  have h := congrArg (MvPolynomial.eval y) hp.sum_X_mul_pderiv
  simp only [map_sum, map_mul, MvPolynomial.eval_X, nsmul_eq_mul, map_natCast] at h
  rw [← h]
  simp [aux_sym_5438, dotProduct, mul_comm]

end aux_sym_5167.AuxNs5459.DerivationMvpolyNs21
