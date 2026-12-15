import Proofs.ComplexAnalytic.ComplexAnalyticNs34MatrixLinear920
import Proofs.MatrixLinear.MatrixLinearNs1842IdealAbsExists
import Proofs.MatrixLinear.MatrixLinearNs206ArtinGaloisNs2220
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.MatrixLinearNs206
open Matrix Complex Filter Topology MatrixLinearNs2372 OptimalSubvarieties
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym mvpolyPolySuppDef_10)
open MvPolynomial (X aeval rename)
open CoreArithmeticNs1418 (ContainsSpecialLinear E)
open OptimalSubvarieties.MatrixLinearNs1842 (core_arithmetic_eq_lem_4058 matrix_linear_mem_lem_576 matrix_linear_mem_lem_1534)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796

theorem polynomial_rings_prop_lem_576 (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (ci : MatrixLinearNs1428.DerivInjStruct) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (coreArithmeticDef_2492 : ConvexMeasureNs1604)
    (good : IsWittSubspaceEqPred1046) (core_arithmetic_eq_lem_14142 : IsMvpolyPolyExistsPred112) : IsSubmoduleNeZeroPred := by
  rintro g M lv r R scheme_eq_lem_284 T₀ hT₀ c₀ coeff_ne_zero_of_val_lem v ⟨y, core_arithmetic_le_lem_1694, sumDef_200, y2, h_val_hyp_172⟩
  have h_le_hyp_10958 : ConvexMeasureSitesNs 6 g M := ⟨lv.1, (Nat.factorial_dvd_factorial (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) _)).trans lv.2⟩
  have tac_step_4 := (good g M h_le_hyp_10958).good
  have b := coreArithmeticDef_2492 g r M _ _ tac_step_4
  have U := ComplexAnalyticNs34.threeSiteGhzOrWittVar sqrtNormIntegralDef core_arithmetic_eq_lem_9840 prop_fld_68 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 mvpoly_poly_eq_lem_1986 b
  obtain ⟨𝓔, CoreArithmeticNs3744, E2⟩ := core_arithmetic_eq_lem_14142 g M h_le_hyp_10958 r R scheme_eq_lem_284 (none, c₀ none)
  have one : 1 ≤ E 10 R := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 10 ((CoreArithmeticNs1418.core_arithmetic_le_lem_5026 95 lv.1).trans scheme_eq_lem_284.1)
  have two : E 9 R ≤ E 10 R := CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) R
  generalize E 9 R = N' at CoreArithmeticNs3744 two
  generalize E 10 R = N at h_val_hyp_172 one two
  clear lv h_le_hyp_10958 scheme_eq_lem_284
  obtain ⟨S, s1, s2⟩ := tensor_liouville_eq_lem_182 (fun o => log (OptimalSubvarieties.co M T₀ (none, c₀ none) / OptimalSubvarieties.co M T₀ (o, c₀ o)) / (2 * Real.pi * I))
    (by rw [div_self (coeff_ne_zero_of_val_lem none), log_one, zero_div])
  obtain ⟨T, eT⟩ : ∃ T, T = T₀ + IsMatrixCoeffMatrixEqZeroPred g S := ⟨_, rfl⟩
  have hT : T ∈ absDef_574 g r := eT ▸ matrix_linear_mem_lem_1534 hT₀ s1
  have coreArithmeticDef_1746 : tau_2 T = tau_2 T₀ := eT ▸ matrix_linear_mem_lem_576 _ _
  have coreArithmeticDef_1264 : ∀ o, coeff_exists_lem_24 T o = coeff_exists_lem_24 T₀ o := fun o => congrArg (· *ᵥ polynomialRingsDef_562 o) (by rw [eT]; ext i j; simp [submoduleDef_176])
  have convexMeasureDef_830 : ∀ p : tensorLiouvilleDef_74 g r M, OptimalSubvarieties.co M T p = y 0 p * OptimalSubvarieties.co M T₀ (none, c₀ none) := fun ⟨o, c⟩ => by
    have a1 : OptimalSubvarieties.co M T (o, c) = OptimalSubvarieties.co M T₀ (o, c) * ex (primeDef S o) := by
      rw [eT, ← tensor_liouville_eq_lem_496, (diff_eq_lem_36 hT₀ isSymm_zero rfl s1 1).2, complex_analytic_eq_lem_226 hT₀.1, mul_assoc, ← CoreArithmeticNs4000.artin_galois_eq_lem_10166]
      simp [coeff_exists_lem_24, core_arithmetic_eq_lem_166, submoduleDef_176, primeDef]
    rw [a1, s2, ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (div_ne_zero (coeff_ne_zero_of_val_lem none) (coeff_ne_zero_of_val_lem o)), sumDef_200]
    ring
  have u0 : ∀ o, y 0 (o, c₀ o) = 1 := fun o => by rw [sumDef_200]; exact div_self (coeff_ne_zero_of_val_lem o)
  have n1 : ∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0 := fun o => by rw [convexMeasureDef_830, u0, one_mul]; exact coeff_ne_zero_of_val_lem none
  have n0 := n1 none
  have ye : ∀ k, y 0 k = OptimalSubvarieties.co M T k / OptimalSubvarieties.co M T (none, c₀ none) := fun k => by
    rw [convexMeasureDef_830, convexMeasureDef_830, u0, one_mul, mul_div_cancel_right₀ _ (coeff_ne_zero_of_val_lem none)]
  have IsAbelianHeightsLePred24 : ∀ p c, y 0 p = artin_galois_eq_lem_56 M (c₀ none) (tau_2 T₀) c → v p = 0 := fun p c e =>
    (hasDerivAt_pi.1 y2 p).unique ((hasDerivAt_const _ (artin_galois_eq_lem_56 M (c₀ none) (tau_2 T₀) c)).congr_of_eventuallyEq
      ((h_val_hyp_172 (X (.inr p) - X (.inl (some c))) ((val_iff_lem_398 _ _).mono one) (by rw [← sumDef_200]; simpa [sub_eq_zero] using e)).mono
        fun s h => by simpa [sub_eq_zero] using h))
  have cn : ∀ c, y 0 (none, c) = artin_galois_eq_lem_56 M (c₀ none) (tau_2 T₀) c := fun c => by
    rw [sumDef_200, artin_galois_eq_lem_56, ← matrix_linear_eq_lem_7618 hT₀.1, ← matrix_linear_eq_lem_7618 hT₀.1]
  rw [← sumDef_200] at h_val_hyp_172
  have h_step_hyp_38604 : sym (mvpolyPolySuppDef_10 T) = T := CoreArithmeticNs3844.matrix_eq_lem_2478 hT.1
  have v0 : mvpolyPolySuppDef_10 T ∈ {v : complexAnalyticDef_90 (g + r) | sym v ∈ absDef_574 g r} := show sym _ ∈ absDef_574 g r by rwa [h_step_hyp_38604]
  have xa := analyticAt_pi_iff.1 core_arithmetic_le_lem_1694
  have on : ComplexAnalyticNs34.ArtinGaloisNs2186 {v : complexAnalyticDef_90 (g + r) | sym v ∈ absDef_574 g r} (fun v => OptimalSubvarieties.co M (sym v)) (none, c₀ none) (mvpolyPolySuppDef_10 T) (y 0) :=
    ⟨v0, by simpa only [h_step_hyp_38604] using n0, funext fun k => by simp only [F.linear_recurrence_le_lem, h_step_hyp_38604, ye]⟩
  obtain ⟨ψ, polynomial_rings_eq_lem_7434, norm_abs_exists_lem_14, polynomial_rings_eq_lem_4440⟩ := U.lift ci h_step_hyp_16924 on
  have polynomial_rings_eq_lem_1186 : ψ (y 0) = mvpolyPolySuppDef_10 T := on.2.2 ▸ norm_abs_exists_lem_14.self_of_nhds
  have ne : ∀ k, OptimalSubvarieties.co M T k ≠ 0 → ∀ᶠ s in 𝓝 0, y s k ≠ 0 := fun k hk =>
    (xa _).continuousAt.eventually_ne ((ye k).trans_ne (div_ne_zero hk n0))
  have off : ∀ᶠ s in 𝓝 0, MatrixLinearNs2764 (IsCoreArithmeticIffPred24 g M) (y s) := by
    obtain ⟨⟨V, hV, a1⟩, -⟩ := b.off _ hT
    filter_upwards [V.eventually_all.2 fun c hc => ne _ (Finset.prod_ne_zero_iff.1 a1 c hc),
      eventually_all.2 fun o => ne _ (n1 o)] with s s1 s2
    exact ⟨⟨V, hV, Finset.prod_ne_zero_iff.2 s1⟩, fun o => ⟨c₀ o, s2 o⟩⟩
  have combinatoricsGraphDef_88 : ∀ (x : tensorLiouvilleDef_74 g r M → ℂ) (f : MvPolynomial (Option (tensorLiouvilleDef_74 g r M)) ℤ), aeval (Sum.elim (fun o : Option (MatrixLinearNs1568 g M) =>
      o.elim (MatrixLinearNs1842.hasDerivDef_8 M) (artin_galois_eq_lem_56 M (c₀ none) (tau_2 T₀))) x) (rename (fun o => o.elim (.inl none) .inr) f) =
      aeval (fun o : Option (tensorLiouvilleDef_74 g r M) => o.elim (MatrixLinearNs1842.hasDerivDef_8 M) x) f := fun x f => by
    rw [MvPolynomial.aeval_rename]
    congr 2
    funext o; cases o <;> rfl
  have mvpoly_poly_exists_lem_76 : ∀ᶠ s in 𝓝 0, ∀ f ∈ 𝓔, aeval (fun o : Option (tensorLiouvilleDef_74 g r M) => o.elim (MatrixLinearNs1842.hasDerivDef_8 M) (y s)) f = 0 :=
    𝓔.eventually_all.2 fun f hf => (h_val_hyp_172 _ (CoreArithmeticNs3798.mono (artin_galois_prop_of_mvpoly_poly_lem_46 (CoreArithmeticNs3744 f hf).1 _) two)
      (by rw [combinatoricsGraphDef_88, funext ye]; exact (CoreArithmeticNs3744 f hf).2 T hT n0)).mono fun s h => (combinatoricsGraphDef_88 _ f).symm.trans h
  have mvpoly_poly_le_of_submodule_lem : ∀ᶠ s in 𝓝 0, ComplexAnalyticNs34.ArtinGaloisNs2186 {v : complexAnalyticDef_90 (g + r) | sym v ∈ absDef_574 g r} (fun v => OptimalSubvarieties.co M (sym v)) (none, c₀ none)
      (ψ (y s)) (y s) := by
    filter_upwards [off, mvpoly_poly_exists_lem_76, core_arithmetic_le_lem_1694.continuousAt.eventually polynomial_rings_eq_lem_4440] with s s1 s2 witt_subspace_eq_lem_3180
    obtain ⟨τ, t1, t2, matrix_linear_le_lem_2088⟩ := E2 (y s) s2 s1
    have := CoreArithmeticNs3844.matrix_eq_lem_2478 t1.1
    exact witt_subspace_eq_lem_3180 ⟨mvpolyPolySuppDef_10 τ, show sym _ ∈ absDef_574 g r by rwa [this], by simpa only [this] using t2,
      funext fun k => by simpa only [F.linear_recurrence_le_lem, this] using congrFun matrix_linear_le_lem_2088 k⟩
  obtain ⟨w, hw⟩ : ∃ w, HasDerivAt (fun s => ψ (y s)) w 0 := ⟨_, (polynomial_rings_eq_lem_7434.comp core_arithmetic_le_lem_1694).differentiableAt.hasDerivAt⟩
  have ln : HasDerivAt (fun s : ℂ => mvpolyPolySuppDef_10 T + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (mvpolyPolySuppDef_10 T)
  have sl : ∀ s : ℂ, sym (mvpolyPolySuppDef_10 T + s • w) = T + s • sym w := fun s =>
    ((CoreArithmeticNs3844.matrixLinearDef_920 _).map_add _ _).trans (congrArg₂ (· + ·) h_step_hyp_38604 ((CoreArithmeticNs3844.matrixLinearDef_920 _).map_smul _ _))
  have matrix_deriv_coeff_eq_lem := analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 _ v0)
  have main : ∀ p : tensorLiouvilleDef_74 g r M, HasDerivAt
      (fun s : ℂ => OptimalSubvarieties.co M (T + s • sym w) p / OptimalSubvarieties.co M (T + s • sym w) (none, c₀ none)) (v p) 0 := fun p => by
    have a1 := ((matrix_deriv_coeff_eq_lem p).fun_div (matrix_deriv_coeff_eq_lem (none, c₀ none)) (by simpa only [h_step_hyp_38604] using n0)).differentiableAt.hasFDerivAt
    have a2 := a1.comp_hasDerivAt_of_eq 0 hw polynomial_rings_eq_lem_1186.symm
    have a3 := a1.comp_hasDerivAt_of_eq 0 ln (by simp)
    rw [← (a2.congr_of_eventuallyEq (mvpoly_poly_le_of_submodule_lem.mono fun s s1 => (congrFun s1.2.2 p).symm)).unique (hasDerivAt_pi.1 y2 p)]
    simp only [Function.comp_def, sl] at a3
    exact a3
  have d0 := (matrix_deriv_coeff_eq_lem (none, c₀ none)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ln (by simp)
  simp only [Function.comp_def, sl] at d0
  generalize fderiv ℂ (fun v => OptimalSubvarieties.co M (sym v) (none, c₀ none)) (mvpolyPolySuppDef_10 T) w = D at d0
  have d1 := d0.continuousAt.eventually_ne (y := 0) (by simpa using n0)
  have t0 : tau_2 (sym w : ArtinGaloisNs1088 (g + r)) = 0 := by
    refine tac_step_4.base.core_arithmetic_eq_lem_19028 (tau_2 T) hT.2 _ (D / OptimalSubvarieties.co M T (none, c₀ none)) ((core_arithmetic_eq_lem_4058 w).submatrix _) fun i => ?_
    have a1 := (main (none, i)).fun_mul d0
    rw [IsAbelianHeightsLePred24 _ _ (cn i), zero_mul, zero_add, zero_smul, add_zero] at a1
    rw [← matrix_linear_eq_lem_7618 hT.1, div_mul_comm]
    refine HasDerivAt.deriv (a1.congr_of_eventuallyEq ?_)
    filter_upwards [d1] with s s2
    rw [div_mul_cancel₀ _ s2, matrix_linear_eq_lem_7618 (hT.1.add ((core_arithmetic_eq_lem_4058 w).smul s))]
    rfl
  refine ⟨sym w, core_arithmetic_eq_lem_4058 w, t0, fun ⟨o, c⟩ => ?_⟩
  have a1 := (main (o, c)).fun_div (main (o, c₀ o)) (by simpa using ⟨n1 o, n0⟩)
  rw [IsAbelianHeightsLePred24 (o, c₀ o) _ ((u0 o).trans ((u0 none).symm.trans (cn _))), zero_smul, add_zero, ← ye (o, c₀ o), u0, mul_zero,
    sub_zero, mul_one, one_pow, div_one] at a1
  have a2 := has_deriv_eq_lem_86 (τ := tau_2 T) hT.2 (coeff_exists_lem_24 T o) (coeff_exists_lem_24 (sym w) o) (s := 0) (c₁ := c₀ o) (by
    rw [zero_smul, add_zero]; exact left_ne_zero_of_mul (complex_analytic_eq_lem_226 (M := M) hT.1 o _ ▸ n1 o)) c
  rw [← coreArithmeticDef_1746, ← coreArithmeticDef_1264]
  refine (a1.unique (a2.congr_of_eventuallyEq ?_)).trans (by rw [zero_smul, add_zero])
  filter_upwards [d1] with s s2
  rw [div_div_div_cancel_right₀ s2, ← tensor_liouville_eq_lem_626, tensor_liouville_eq_lem_966 hT ⟨core_arithmetic_eq_lem_4058 w, t0⟩ isSymm_zero]

end ArtinGaloisNs298.MatrixLinearNs206
