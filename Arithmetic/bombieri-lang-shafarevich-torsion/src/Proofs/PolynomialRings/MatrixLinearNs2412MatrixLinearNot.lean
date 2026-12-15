import Proofs.MatrixLinear.MatrixLinearNs2412PolynomialRingsNs1660
import Proofs.PolynomialRings.MMvpolyPoly862
import Proofs.PolynomialRings.MatrixLinearNs718MatrixLinearNot
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2160.MatrixLinearNs2412
open IsLocalRing Filter ArtinGaloisNs3042 PolynomialRingsNs MatrixLinearNs2160.MatrixLinearNs2412.M
open MatrixLinearNs2160.MatrixLinearNs718 (matrixLinearDef_666)
open MatrixLinearNs2160.MatrixLinearNs718.M (IsPolynomialRingsExistsPred10 matrix_linear_eq_zero_lem_258 convex_measure_mem_lem_12 matrix_linear_mem_lem_1406 polynomial_rings_eq_zero_of_val_sum_lem)
theorem M.matrix_linear_not_lem {V : ℕ → ValuationSubring ArtinGaloisStruct462} (hV : ∀ p : ℕ, p.Prime → (V p).valuation p < 1) : MvpolyPolyPrimeStruct46 V := fun σ _ P i => by
  have := Fintype.ofFinite σ
  obtain ⟨n, n0, h⟩ := irred_ne_zero_of_mvpoly_poly_lem i
  refine (eventually_gt_atTop n).mono fun p l q t e => ?_
  obtain ⟨t', e1, e2⟩ := mvpoly_poly_eq_lem_288 (V p) P fun m => by rw [← e, MvPolynomial.coeff_map]; exact (t.coeff m).2
  rw [MvPolynomial.map_injective _ Subtype.val_injective (e.trans e1.symm), e2]
  exact h p q (Nat.not_dvd_of_pos_of_lt n0 l) _ (hV p q)
theorem M.polynomial_rings_eq_lem_3886 (k K : Type) [Field k] [Field K] [Algebra k K] [r : PolynomialRingsNs1660 k K] : PolynomialRingsNs2058 k K := ⟨r.fg, r.reg⟩
theorem computable_eq_lem_4 {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] : ArtinGaloisStruct8 k := by
  obtain ⟨_, V, _, _, hV⟩ := prime_val_lt_lem_2 k
  refine ⟨fun K _ _ => SchemesCurvesNs410 k V K, IsPolynomialRingsExistsPred10 (.of_forall fun p q => (mvpoly_poly_eq_zero_of_prime_val_lem polynomial_rings_eq_lem_5770 q (hV p q)).1.lt),
    fun K _ _ _ a => IsPolynomialRingsExistsPred10 ((convex_measure_mem_lem_12 (polynomial_rings_eq_lem_964 (polynomial_rings_eq_lem_3886 k K)).2 a).mono fun p h q => h _ (mvpoly_poly_eq_zero_of_prime_val_lem (polynomial_rings_eq_lem_3886 k K) q (hV p q)).1),
    fun K K' _ _ _ _ _ _ α => IsPolynomialRingsExistsPred10 ((prime_val_eventually_lem (polynomial_rings_eq_lem_3886 k K) (matrix_linear_not_lem hV) (polynomial_rings_eq_lem_3886 k K') α).mono fun p h q => h q (hV p q)),
    fun K K' ι _ _ _ _ _ _ _ _ _ g hg => IsPolynomialRingsExistsPred10 ?_, fun K ι _ _ _ _ z hz => IsPolynomialRingsExistsPred10 ?_⟩
  · obtain ⟨f, b⟩ := polynomial_rings_eq_lem_964 (polynomial_rings_eq_lem_3886 k K')
    have := Fintype.ofFinite ι
    filter_upwards [val_sum_eventually_of_lin_indep_lem (polynomial_rings_eq_lem_3886 k K') (matrix_linear_not_lem hV) b (polynomial_rings_eq_lem_3886 k K) hg, eventually_all.2 fun i => convex_measure_mem_lem_12 b (g i)] with p h m q o
    have G := mvpoly_poly_eq_zero_of_prime_val_lem (polynomial_rings_eq_lem_3886 k K') q (hV p q)
    lift g to ι → SchemesCurvesNs410 k V K' p using fun i => m i _ G.1
    exact Fintype.linearIndependent_iff.2 fun c e => polynomial_rings_eq_zero_of_val_sum_lem o.mvpoly_poly_le_lem_86.1 (β := o.β) (fun a k => ((congrArg o.β (matrix_linear_eq_zero_lem_258 _ a)).symm.trans
      (o.mvpoly_poly_le_lem_86.2 a)).trans (matrix_linear_eq_zero_lem_258 _ ⟨_, k⟩)) (fun c _ l i => (h _ G c i).trans_lt l) c ((Finset.sum_congr rfl fun i _ =>
        congrArg (o.β (c i) * ·) (matrix_linear_eq_zero_lem_258 _ (g i)).symm).trans e)
  · obtain ⟨f, b⟩ := polynomial_rings_eq_lem_964 (polynomial_rings_eq_lem_3886 k K)
    filter_upwards [matrix_linear_mem_lem_1406 b (AlgebraicIndependent.restrictScalars (R := ℤ) Int.cast_injective hz)] with p h q o
    replace h := h _ (mvpoly_poly_eq_zero_of_prime_val_lem (polynomial_rings_eq_lem_3886 k K) q (hV p q)).1
    lift z to ι → SchemesCurvesNs410 k V K p using h.mem
    rw [show (matrixLinearDef_666 (SchemesCurvesNs410 k V K p) ∘ fun i => (z i : K)) = _ from funext fun i => matrix_linear_eq_zero_lem_258 _ (z i)]
    let _ : Algebra (ResidueField (SchemesCurvesNs410 k V k p)) (ResidueField (SchemesCurvesNs410 k V K p)) := o.β.toAlgebra
    exact polynomial_rings_prop_lem_2044 h _
end MatrixLinearNs2160.MatrixLinearNs2412
