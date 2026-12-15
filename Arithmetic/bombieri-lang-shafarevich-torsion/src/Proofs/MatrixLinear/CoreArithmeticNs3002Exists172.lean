import Proofs.MatrixLinear.UniformBoundsArtinGaloisNs1316
import Proofs.SchemesCurves.CoreArithmeticNs3002RelSumExists6
import Proofs.PolynomialRings.CoreArithmeticNs3002OnePolynomialRingsEq
set_option autoImplicit false

namespace UniformBounds.CoreArithmeticNs3002
open MatrixLinearNs2160.MatrixLinearNs718.J

theorem val_exists_lem_172 (deriv_sum_eq_of_coeff_lem : UniformBounds.IsAnalyticDerivExistsPred) : UniformBounds.IsCardValIffPred := by
  classical
  intro k K _ _ _ _ fg σ _ _ z D f O _
  refine ⟨?_, fun u i m g γ val_iff_lem_160 un => ⟨?_, fun h => ⟨u, val_mem_lem_6 val_iff_lem_160.2.1 val_iff_lem_160.2.2, h⟩⟩, ?_⟩
  · have key : ∀ b, ∃ u c : K, u ∈ O ∧ (∀ a, D a u = c * D a (z b)) ∧ 1 ≤ ht z O ^ 2 * O.valuation c := fun b => by
      by_cases m : z b ∈ O
      · exact ⟨z b, 1, m, fun a => (one_mul _).symm, by
          rw [map_one, mul_one]
          exact one_le_pow_of_one_le' (le_max_left _ _) 2⟩
      · have z0 : z b ≠ 0 := fun e => m (e ▸ zero_mem O)
        refine ⟨(z b)⁻¹, -(z b)⁻¹ ^ 2, (O.mem_or_inv_mem _).resolve_left m, fun a => (D a).leibniz_inv _, ?_⟩
        have q : O.valuation (z b) ≤ ht z O :=
          le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ b))
        refine le_trans (le_of_eq ?_) (mul_le_mul_left (pow_le_pow_left' q 2) _)
        rw [Valuation.map_neg, ← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ z0, one_pow, map_one]
    choose u c hu hc h1 using key
    refine ⟨u, hu, ?_⟩
    have e : IsDerivExistsPred14 D u = ∏ b, c b := by
      rw [IsDerivExistsPred14, ← Matrix.det_diagonal]
      refine congrArg _ (Matrix.ext fun a b => ?_)
      rw [Matrix.of_apply, hc, f.dual, Matrix.diagonal_apply]
      split_ifs with q
      · rw [q, mul_one]
      · exact mul_zero _
    rw [map_one, pow_one, e, map_prod, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.one_le_prod' fun b _ => h1 b
  · rintro ⟨w, hw, h⟩
    obtain ⟨E, IsConvexMeasureEqPred148⟩ := schemes_curves_eq_lem_4032 val_iff_lem_160.1
    have abs_ne_zero_lem_140 : ∀ a, ∀ c ∈ O, E a c ∈ O := fun a c hc => deriv_sum_eq_of_coeff_lem k K fg σ O u i ((E a).restrictScalars ℤ) val_iff_lem_160 un (by
      rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) _
      · show E a _ ∈ O
        rw [Derivation.map_algebraMap]
        exact zero_mem O
      · show E a _ ∈ O
        rw [IsConvexMeasureEqPred148]
        split_ifs
        · exact one_mem O
        · exact zero_mem O) c trivial hc
    refine h.trans (mul_le_mul_right (pow_le_pow_left' ?_ m) γ)
    rw [schemes_curves_eq_lem_2586 val_iff_lem_160.1 IsConvexMeasureEqPred148 D w, map_mul]
    exact mul_le_of_le_one_right' (matrix_det_le_of_prod_lem w fun s => Finset.prod_le_one' fun b _ =>
      (O.valuation_le_one_iff _).2 (abs_ne_zero_lem_140 _ _ (hw b)))
  · rintro m g γ ⟨u, hu, h⟩
    have IsMatrixLinearLePred76 : ∀ u' : σ → K, (∀ i, u' i ∈ O) → ∃ w : σ → K, (∀ i, w i ∈ O) ∧
        O.valuation (IsDerivExistsPred14 D u) ≤ O.valuation (IsDerivExistsPred14 D w) ∧ O.valuation (IsDerivExistsPred14 D u') ≤ O.valuation (IsDerivExistsPred14 D w) := fun u' hu' => by
      rcases le_total (O.valuation (IsDerivExistsPred14 D u)) (O.valuation (IsDerivExistsPred14 D u')) with q | q
      · exact ⟨u', hu', q, le_rfl⟩
      · exact ⟨u, hu, le_rfl, q⟩
    refine ⟨?_, ?_, fun a γ' q => ⟨u, hu, ?_⟩⟩
    · rintro g' ⟨u', hu', h'⟩
      obtain ⟨w, hw, p, q⟩ := IsMatrixLinearLePred76 u' hu'
      exact ⟨w, hw, O.valuation.map_add_le (h.trans (mul_le_mul_right (pow_le_pow_left' p m) γ))
        (h'.trans (mul_le_mul_right (pow_le_pow_left' q m) γ))⟩
    · rintro m' g' γ' ⟨u', hu', h'⟩
      obtain ⟨w, hw, p, q⟩ := IsMatrixLinearLePred76 u' hu'
      refine ⟨w, hw, ?_⟩
      rw [map_mul, pow_add, mul_mul_mul_comm]
      exact mul_le_mul' (h.trans (mul_le_mul_right (pow_le_pow_left' p m) γ))
        (h'.trans (mul_le_mul_right (pow_le_pow_left' q m') γ'))
    · rw [map_mul]
      exact (mul_le_mul_right h _).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_left q _))

end UniformBounds.CoreArithmeticNs3002
