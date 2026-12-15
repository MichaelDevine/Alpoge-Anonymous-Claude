import Proofs.PolynomialRings.ENormProdLe
import Proofs.ArtinGalois.RArtinGaloisLe
import Proofs.ArtinGalois.MatrixLinearNs790CoreArithmeticNs3878

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280 Filter Topology
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 CoreArithmeticNs1650 MatrixLinearNs1270 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated)
open MatrixLinearNs2372.ComplexAnalyticNs108 (PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 mvpolyPolyDef_574 mvpolyPolyMvpolyDef_4 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 ArtinGaloisClosureNs tensor_liouville_le_lem_2 mvpoly_poly_coeff_ne_zero_lem mvpoly_poly_le_lem_312)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
open MatrixLinearNs2372.ComplexAnalyticNs108.R (artin_galois_le_lem_928 convex_measure_le_lem_1108 polynomial_rings_eq_zero_of_mvpoly_poly_lem_216)

theorem artin_galois_eq_lem_3910 (p1 : MatrixLinearNs2372.CurveReduction.PolynomialRingsNs244) (h3 : MatrixLinearNs2372.CurveReduction.MatrixLinearNs1458) (f2 : MatrixLinearNs790.MatrixLinearNs1124) (artin_galois_le_lem_818 : IsExpNormAbsExistsPred2) : IsPolynomialRingsExistsPred442 := by
  rintro D C ζ hasDerivDef_8 m n ⟨ce, norm_le_lem_740⟩
  obtain ⟨c, hC⟩ := artin_galois_le_lem_818 D C
  obtain ⟨e, he⟩ := artin_galois_le_lem_928 m ce (|c| * (C.r 3 + 1))
  refine ⟨e, fun L _ _ _ I T ξ S X Z ev N Y J g R 𝒮 Γ CoreArithmeticNs2062 hX hY ConvexMeasureNs1758 W hW p hp ⟨q, a, q0, witt_subspace_eq_lem_336, ha⟩ => ?_⟩
  obtain ⟨⟨hz, hr⟩, φ, f1, h_log_le_hyp_206⟩ := ConvexMeasureNs1758.matrix_linear_nonempty_lem_12 p hp
  obtain ⟨hτ, h0, hr⟩ := hr false
  beta_reduce at hτ h0 hr
  generalize R.pt false p.2.1 = x at *
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, mvpoly_poly_le_lem_312]
  have core_arithmetic_eq_lem_15176 : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [MatrixLinearNs2372.CurveReduction.artin_galois_mem_lem_24 φ (natCast_mem _ N) (ConvexMeasureNs1758.bas.2 i), MatrixLinearNs2372.CurveReduction.sum_mem_lem, h_log_le_hyp_206]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := h3 _ L T CoreArithmeticNs2062.basis _ (CoreArithmeticNs2062.hs i).1
      have polynomial_rings_le_lem_1056 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_216 φ (CoreArithmeticNs2062.hs i).artin_galois_le_lem_2152 (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, core_arithmetic_eq_lem_15176] at polynomial_rings_le_lem_1056
      have := MatrixLinearNs2372.CoreArithmeticNs4000.nat_deg_le_of_mvpoly_poly_lem_30 a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (polynomial_rings_le_lem_1128 _ _ (one_le_pow₀ one_le_two) (CoreArithmeticNs2062.hs i) k)).1) _ polynomial_rings_le_lem_1056
      exact ⟨this.1, this.2.trans (a2 ▸ convex_measure_le_lem_1108 CoreArithmeticNs2062 i)⟩
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := MatrixLinearNs2372.CoreArithmeticNs4000.discr_finrank_log_eventually_lem _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast CoreArithmeticNs2062.pos.ne')
  have linear_recurrence_eq_lem_844 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (linear_recurrence_eq_lem_320 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have core_arithmetic_prop_lem_2620 : C.ArtinGaloisNs846 k x := ⟨hτ, linear_recurrence_eq_lem_486, IntermediateField.adjoin_simple_le_iff.2 (hz ▸ linear_recurrence_eq_lem_844 _) hasDerivDef_8.2, fun c c₁ => by
    have := div_mem (linear_recurrence_eq_lem_844 (I.u false c)) (linear_recurrence_eq_lem_844 (I.u false c₁))
    rwa [hr c, hr c₁, linear_recurrence_le_lem, linear_recurrence_le_lem, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : C.PolynomialRingsNs56 k x (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / C.θ 3 x I.c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← linear_recurrence_le_lem, ← hr c, mul_assoc]
    refine ⟨linear_recurrence_eq_lem_320 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have schemesCurvesDef_666 : ∀ x ∈ mvpolyPolyDef_588 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [MatrixLinearNs2372.CurveReduction.artin_galois_eq_lem_2930 _ hx, MatrixLinearNs2372.CurveReduction.artin_galois_eq_lem_2930 _ hx]; rfl
    have mvpoly_poly_eq_lem_1986 := (CoreArithmeticNs2062.hs (I.u false c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [schemesCurvesDef_666 _ (MatrixLinearNs2372.CurveReduction.artin_galois_mem_lem_198 T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [schemesCurvesDef_666 _ (CoreArithmeticNs2062.hs _).artin_galois_le_lem_2152, core_arithmetic_eq_lem_15176] at mvpoly_poly_eq_lem_1986
    have polynomial_rings_eq_lem_4406 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (mvpoly_poly_eq_lem_1986.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := he X Y _ W hX hY hW (by simpa using linear_recurrence_eq_lem_500)
  refine ⟨(norm_le_lem_740 _ k _ core_arithmetic_prop_lem_2620 ho).imp fun _ => And.imp_right (·.trans n1), ?_⟩
  obtain ⟨val_fld_3528, s, s0, hs⟩ := ho
  generalize X + 2 * (X * W) = η at *
  obtain ⟨T₀, t1, t2⟩ := (IsIdealAbsExistsPred C).model.polynomial_rings_prop_of_mvpoly_poly_lem_412 x hτ
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  refine (hC x hτ (C.r 3 * ((Module.finrank ℚ k + 1) * η)) (by positivity) (le_trans ?_ ((Finset.prod_le_prod₀
    (f := fun _ => Real.exp (-((Module.finrank ℚ k + 1) * η))) (fun _ _ => by positivity) fun i b => ?_).trans
      (norm_prod_le_lem_20 t1 x s0)))).imp fun γ => And.imp_right fun b => b.trans (le_trans ?_ (polynomial_rings_not_lem_24.trans
        (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])))
  · rw [Finset.prod_const, ← Real.exp_nat_mul, mul_neg]
    gcongr
    exact card_finset_fin_le T₀
  · rw [add_one_mul, neg_add', Real.exp_sub]
    exact div_le_div₀ (norm_nonneg _) (f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i b)) val_fld_3528 (hs i).2.1
      (hs i).2.2) (norm_pos_iff.2 (smul_ne_zero s0 ((IsIdealAbsExistsPred C).model.ne x hτ)))
      ((pi_norm_le_iff_of_nonneg (Real.exp_pos η).le).2 fun i => (hs i).2.2 (.refl ℂ))
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self c) (by linarith [(C.r 3).cast_nonneg (α := ℝ)]) (by positivity) (abs_nonneg c)

end PureShimura.H.E
