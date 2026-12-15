import Proofs.MatrixLinear.MatrixLinearNs1040MatrixLinearNs708

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040

variable {k K : Type} [Field k] [Field K] [Algebra k K] {N : ℕ}

theorem deriv_sum_eq_of_mvpoly_poly_lem_36 (D : Derivation k K K) (x : Fin N → K) (G : MvPolynomial (Fin N) k) :
    D (aeval x G) = ∑ l, aeval x (pderiv l G) * D (x l) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hl : ∀ l, aeval x (pderiv l (p * X i)) * D (x l) =
        aeval x (pderiv l p) * D (x l) * x i + (if l = i then aeval x p * D (x i) else 0) := by
      intro l
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : l = i
      · subst h
        simp only [Pi.single_eq_same, smul_eq_mul, mul_one, map_add, map_mul, aeval_X, ite_true]
        ring
      · simp only [Pi.single_apply, smul_eq_mul, map_mul, aeval_X, h, ite_false, mul_zero,
          zero_add, Ne.symm h]
        ring
    rw [Finset.sum_congr rfl fun l _ => hl l, Finset.sum_add_distrib, ← Finset.sum_mul, ← hp]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_mul, aeval_X, Derivation.leibniz,
      smul_eq_mul]
    ring

theorem deriv_sum_eq_zero_of_mvpoly_poly_lem_6 (w : SchemesCurvesStruct252 k K) (x : Fin N → K) {G : MvPolynomial (Fin N) k}
    {e : ℕ} (hG : G.IsHomogeneous e) (h_ne_zero_hyp_1812 : aeval x G = 0) :
    ∑ l, primeDef_18 w (x l) * aeval x (pderiv l G) = 0 := by
  have h1 := deriv_sum_eq_of_mvpoly_poly_lem_36 w.1 x G
  have h2 := congrArg (aeval x) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, aeval_X, map_nsmul, h_ne_zero_hyp_1812, nsmul_zero] at h2
  rw [h_ne_zero_hyp_1812, map_zero] at h1
  simp only [primeDef_18, add_mul, Finset.sum_add_distrib]
  calc ∑ l, w.1 (x l) * aeval x (pderiv l G) + ∑ l, w.2 * x l * aeval x (pderiv l G)
      = (∑ l, aeval x (pderiv l G) * w.1 (x l)) + w.2 * ∑ l, x l * aeval x (pderiv l G) := by
        rw [Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun l _ => mul_comm _ _
        · exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
    _ = 0 := by rw [← h1, h2, mul_zero, add_zero]

variable [Algebra k ℂ]

theorem mvpoly_poly_eq_lem_808 (y : Fin N → ℂ) (F : MvPolynomial (Fin N) k) :
    MvPolynomial.eval y (map (algebraMap k ℂ) F) = aeval y F := by
  rw [eval_map, aeval_def]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_380 {n R : ℕ} {x : Fin N → K} (C₀ : Cone N n)
    (G : Fin C₀.count → MvPolynomial (Fin N) k) (hG : ∀ j, C₀.eqn j = map (algebraMap k ℂ) (G j))
    (h_ne_zero_hyp_1812 : ∀ j, ∃ e, (G j).IsHomogeneous e ∧ aeval x (G j) = 0) {y : Space2 N}
    (hy : ∀ (H : MvPolynomial (Fin N) k) (e : ℕ), H.IsHomogeneous e → aeval x H = 0 → aeval y H = 0)
    {F : Fin R → Fin N → MvPolynomial (Fin N) k} {IsArtinGaloisLtPred82 : ℕ} (hF : ∀ i l, (F i l).IsHomogeneous IsArtinGaloisLtPred82)
    {ν : Fin R → SchemesCurvesStruct252 k K} (h_ne_zero_hyp_1302 : ∀ i l, aeval x (F i l) = primeDef_18 (ν i) (x l)) (c : Space2 R) :
    C₀.ConvexMeasureConeNs6 y (schemes_curves_prop_lem_8 (fun i l => map (algebraMap k ℂ) (F i l)) y c) := by
  intro j
  obtain ⟨e, he, hx⟩ := h_ne_zero_hyp_1812 j
  have hi : ∀ i, ∑ l, aeval y (pderiv l (G j)) * aeval y (F i l) = 0 := by
    intro i
    have hH : (∑ l, F i l * pderiv l (G j)).IsHomogeneous (IsArtinGaloisLtPred82 + (e - 1)) :=
      IsHomogeneous.sum _ _ _ fun l _ => (hF i l).mul he.pderiv
    have h_step_hyp_45232 : aeval x (∑ l, F i l * pderiv l (G j)) = 0 := by
      simp only [map_sum, map_mul, h_ne_zero_hyp_1302]
      exact deriv_sum_eq_zero_of_mvpoly_poly_lem_6 (ν i) x he hx
    have := hy _ _ hH h_step_hyp_45232
    simpa [map_sum, map_mul, mul_comm] using this
  simp only [deriv_sum_eq_lem_42, schemes_curves_prop_lem_8, dotProduct, hG, pderiv_map, mvpoly_poly_eq_lem_808, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  calc ∑ l, aeval y (pderiv l (G j)) * (c i * aeval y (F i l))
      = c i * ∑ l, aeval y (pderiv l (G j)) * aeval y (F i l) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [hi i, mul_zero]

end Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040
