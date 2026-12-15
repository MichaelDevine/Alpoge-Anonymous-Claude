import Proofs.CoreArithmetic.CCoreArithmeticEqPart7
import Proofs.PolynomialRings.CPolynomialRingsNs64
import Proofs.PolynomialRings.CPolynomialRingsSum
import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.PolynomialRings.Count2PolynomialRingsIff
import Proofs.MatrixLinear.MatrixLinearNs1428ArtinGaloisLt
import Proofs.MatrixLinear.AMatrixZmodMem

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.C
open MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428 MatrixLinearNs2372.Count2 MatrixLinearNs2372.Count2.PolynomialRingsNs410 Matrix MvPolynomial Filter Topology
variable {g : ℕ}

theorem complex_analytic_eq_lem_220 (h_step_hyp_3546 : NormStruct40) (mvpolyPolyDef_574 : ArtinGaloisNs1714.IsCardLePred72) (val_fld_3542 : IsComplexAnalyticEqPred322) (prop_fld_68 : CoreArithmeticNs2978) : TensorLiouvilleNs22 := by
  classical
  rintro g M b - hb ⟨I, _, _, L, K, τ, s, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164, matrix_linear_prop_lem_1382, matrix_linear_prop_lem_1058⟩ δ e V he ⟨𝒢, CoreArithmeticNs3954, rfl⟩ T S v hT hS hc
  have al := MatrixLinearNs2726.A.matrix_linear_eq_lem_5176
  obtain ⟨F, f1, f2⟩ := mvpoly_poly_eq_zero_lem_160 𝒢
  obtain ⟨c, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := core_arithmetic_prop_of_tendsto_lem_2 (g := g)
  obtain ⟨X, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, core_arithmetic_le_lem_2382⟩ := abelian_heights_le_lem_14 al δ e (inj_card_abs_le_lem _ _ ▸ hb)
  have IsMatrixSumEqPred2 : ∀ t, sym (mvpolyPolySuppDef_10 (τ t)) = τ t := fun t => matrix_eq_lem_2478 (combinatoricsGraphDef_290 t).1.1
  have hs : ∀ t, mvpolyPolySuppDef_10 (τ t) ∈ ArtinGaloisNs2080 g := fun t => show sym _ ∈ absDef_314 g from (IsMatrixSumEqPred2 t).symm ▸ (combinatoricsGraphDef_290 t).1
  have cd : Fintype.card (matrixDef_236 g) = 16 * g ^ 4 := by simp; ring
  choose k linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 using fun n : F => (CoreArithmeticNs3954 n.1 (f1 n.2)).1
  choose! tt ht using fun p hp => polynomial_rings_prop_lem_1164 p (hS p hp).2.1
  obtain ⟨_, a1, _, a2, a3⟩ := count_2 (φ := fun (n : F) z => eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym z)) n.1) (cf := fun l a z => eval z (c l a))
    core_arithmetic_eq_lem_23974 al mvpolyPolyDef_574 K (y := fun t => mvpolyPolySuppDef_10 (τ t)) (continuous_pi fun p => matrix_linear_eq_lem_12938.matrix_elem _ _)
    (fun t t' h => combinatoricsGraphDef_634 ((IsMatrixSumEqPred2 t).symm.trans ((congrArg sym h).trans (IsMatrixSumEqPred2 t'))))
    (fun n t => (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
      (val_fld_3542 g fun j => ((i j : ℕ) : ℚ) / M).1.1 _ (hs t))) (fun l a t => AnalyticOnNhd.eval_mvPolynomial _ _ trivial)
    (u := ∑ n : F, fun t => ‖eval (fun i => s t * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ t) i) n.1‖ ^ 2) (sum_mem fun n _ => (al.1 I L 0 _).1 X core_arithmetic_le_lem_5742
      ((h_step_hyp_3546 I L _ 0 _ 0).2.2.1 ((h_step_hyp_3546 I L b δ 0 0).2.2.2.1 _ _ n.1 matrix_linear_prop_lem_1058 ((linear_recurrence_eq_lem_844 n).totalDegree_le.trans (linear_recurrence_eq_lem_320 n)))).2.2.2.1)
    (fun t => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun t => by
      rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
      refine forall_congr' fun n => ?_
      rw [artin_galois_eq_zero_of_mvpoly_poly_lem_26 (linear_recurrence_eq_lem_844 n), IsMatrixSumEqPred2]
      simp [(combinatoricsGraphDef_290 t).2])
    (fun l a => (h_step_hyp_3546 I L b 4 0 0).2.2.2.1 _ (fun (p : complexAnalyticDef_106 g) t => τ t p.1.1 p.1.2) (c l a) (fun p => matrix_linear_prop_lem_1382 _ _) (linear_recurrence_eq_lem_486 l a)) core_arithmetic_le_lem_5916
    (c2 _ .inr X (by omega) (by rw [Fintype.card_sum, cd]; omega)) hT (S.image tt) (fun t a => v (τ t) a.1 a.2)
    (Finset.forall_mem_image.2 fun p hp => by
      rw [linear_recurrence_eq_lem_500, IsMatrixSumEqPred2, ht p hp]
      exact ⟨fun n => (hS p hp).1.2 _ (f1 n.2), (polynomial_rings_iff_lem_468 _ _).1 (hS p hp).2.2.1, fun a => (hS p hp).2.2.2 _ _⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans ((congrArg τ h).trans (ht q hq)), cd, core_arithmetic_le_lem_2382,
        ← inj_card_abs_le_lem]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 core_arithmetic_le_lem_306))) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a1
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 a2
  have := polynomial_rings_prop_of_sum_lem_18 (Q := fun d σ => (∀ P ∈ 𝒢, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ) P = 0) ∧ CoreArithmeticNs2718 (core_arithmetic_eq_lem_8784 d) (MatrixLinearNs192 σ))
    (fun d z h => ⟨f2 _ h.1, (linear_recurrence_eq_lem_500 d z).1 h.2⟩) ((prop_fld_68 g).1.mem_nhds (hs _)) a3
  rw [IsMatrixSumEqPred2, ht p hp, ht q hq] at this
  exact ⟨p, hp, q, hq, polynomial_rings_exists_lem_314 _ _ _ this⟩

end CoreArithmeticNs1418.C
