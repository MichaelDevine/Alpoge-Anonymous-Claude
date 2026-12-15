import Proofs.CoreArithmetic.CoreArithmeticUnitPart28
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurves368
import Proofs.SchemesCurves.CoreArithmeticNs2522SumExists306

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T PolynomialRingsNs410 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix Filter Topology Arithmetic2.AbelianHeights AlgebraicGeometry

theorem schemes_curves_exists_lem_4 : IsMatrixLtPred26 := by
  intro M hM h_dvd_hyp_98 K _ A σ Ω U t u N s ⟨x, hN, ker⟩ L _ _ _ ι i y hi hy IsMatrixMatrixExistsPred12 c
  obtain ⟨e, he⟩ : ∃ e : AlgebraicNumbers →+* ℂ, ∀ z, e (ι z) = i z := by
    let _ := i.toAlgebra
    let _ := ι.toRingHom.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : IsScalarTower ℚ L AlgebraicNumbers := .of_algebraMap_eq' (Subsingleton.elim _ _)
    have : Algebra.IsAlgebraic L AlgebraicNumbers := .tower_top (K := ℚ) L
    exact ⟨_, (IsAlgClosed.lift : AlgebraicNumbers →ₐ[L] ℂ).commutes⟩
  obtain rfl : e.comp (algebraMap K AlgebraicNumbers) = σ :=
    hi ▸ RingHom.ext fun z => (congrArg e (ι.commutes z)).symm.trans (he _)
  let B : SchemesCurvesNs602 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  replace x : SchemesCurvesStruct78 (X := B) t u := ⟨x.1, x.2, x.3, x.4⟩
  replace s : MatrixLinearNs1282 Ω := s
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  let j : V (Fin A.dim) →+ CoreArithmeticNs2664 B e := (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (N *ᵥ convex_measure_exists_lem_240 Ω a) := by rw [← hP]; rfl
  have principal (l) : j (polynomial_rings_ne_zero_of_matrix_abs_lem l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, schemes_curves_eq_of_matrix_lem_46 Ω (Sum.elim l.1 l.2)⟩)
  have tr : SchemesCurvesNs116 B Ω j := ⟨rfl, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← schemes_curves_eq_of_matrix_lem_46, ← hP] at q
    exact abs_iff_lem_32.2 ⟨_, P.injective q⟩, 1, one_ne_zero, fun l q => (abs_iff_lem_32.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, N, x, hN, hj⟩
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let T := ((LinearEquiv.smulOfNeZero ℂ _ _ (inv_ne_zero M₀)).trans
    (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit))).toContinuousLinearEquiv
  have ne := convex_measure_ne_zero_lem_208 s (IsMatrixLinearLtPred38 hM)
  have diff := diff_eq_lem_16 (M := M) s
  obtain ⟨n, a, O, f, h_step_hyp_54108, h⟩ := schemes_curves_exists_of_diff_lem x i ((diff c).comp T.symm.differentiable)
    ((diff (IsMatrixLinearLtPred38 hM)).comp T.symm.differentiable)
    (fun q => ne (funext fun z => by simpa using congrFun q (T z))) fun τ z hτ q => by
      rcases eq_or_ne A.dim 0 with g₀ | g₀
      · obtain rfl : c = IsMatrixLinearLtPred38 hM := by ext k <;> exact absurd k.2 (by omega)
        rcases eq_or_ne (((matrixDef_362 M Ω · (IsMatrixLinearLtPred38 hM)) ∘ T.symm) z) 0 with o | o
        exacts [by rw [o, div_zero, map_zero], by rw [div_self o, map_one]]
      have hσ (z) (m : z ∈ K) : τ (e z) = e z := by
        rw [show z = ι (algebraMap K L ⟨z, m⟩) from (ι.commutes ⟨z, m⟩).symm, he, hτ]
      have fixed (Q) (o : (4 * M ^ 2) • Q = 0) : val_lt_lem_128 B hσ Q = Q := by
        obtain ⟨γ, hγ⟩ := artin_galois_eq_lem_5200 e hσ
        obtain ⟨Q, rfl⟩ := artin_galois_eq_lem_10586 (schemes_curves_eq_lem_2082 PolynomialRingsNs410.sumDef_10) rfl (by positivity) o
        exact ((SchemesCurvesNs450.schemes_curves_eq_lem_1958 rfl _ _ (artin_galois_eq_lem_5448 hσ) Q).trans (SchemesCurvesNs450.schemes_curves_eq_lem_1958 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
          (congrArg _ (show γ • Q = Q from IsMatrixMatrixExistsPred12 (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
            (fun z => e.injective ((hγ _).symm.trans (by rw [he, hτ]))) Q
            (inj_prop_lem_106 B e rfl (((ArtinGaloisNs1088.map B e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))
      obtain ⟨r, hr⟩ := core_arithmetic_exists_lem_230 g₀ s hM.ne' (.trans (by decide) h_dvd_hyp_98) hy
      obtain ⟨phase, k⟩ := schemes_curves_eq_lem_1516 tr principal hM.ne' h_dvd_hyp_98 (core_arithmetic_eq_lem_9290 g₀ tr principal hσ (hr ▸ hτ r) fun Q o =>
        fixed Q (h_dvd_hyp_98.elim fun k q => by rw [q, show 4 * (8 * k) ^ 2 = 256 * k ^ 2 by ring, mul_nsmul, o, nsmul_zero])) fixed
      obtain ⟨z, rfl⟩ := T.surjective z
      obtain ⟨b, hb⟩ := P.surjective ((M : ℂ)⁻¹ • z)
      rw [hP] at hb
      obtain ⟨d, hd⟩ := k b b (SchemesCurvesNs36.ArtinGaloisNs1088.ext (by rw [hj, hb]; exact q))
      obtain ⟨κ, inf_place_fld_8, hκ⟩ := convex_measure_eq_lem_4886 (M := M) s ((M : ℝ) • b)
      have v (c) : matrixDef_362 M Ω z c = κ * coreArithmeticDef_2526 c * suppCoeffDef M Ω b c := by
        rw [CoreArithmeticNs1168.K.suppCoeffDef, ← witt_subspace_ne_zero_lem_248 s, ← hκ, matrix_linear_eq_lem_5394, hb, Complex.ofReal_natCast, smul_inv_smul₀ M₀]
      have d₀ : d ≠ 0 := fun o => (core_arithmetic_eq_lem_1250 s (even_iff_two_dvd.2 (.trans (by decide) h_dvd_hyp_98)) hM.ne').2
        (convex_measure_exists_lem_240 Ω b) (funext fun c => by simpa [o] using congrFun hd c)
      simp only [Function.comp, T.symm_apply_apply, v, s.complex_analytic_eq_lem_190, Pi.smul_apply, smul_eq_mul, mul_assoc,
        mul_div_mul_left _ _ inf_place_fld_8, mul_left_comm (coreArithmeticDef_2526 _), mul_div_mul_left _ _ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _), map_div₀, map_mul,
        phase, congrFun hd, mul_div_mul_left _ _ d₀]
  refine ⟨n, a, fun k => (A.toOver.left.germToFunctionField O).hom (f k), fun V₀ o ⟨z₀, m⟩ =>
    ⟨fun k z => ev (ArtinGaloisNs1088.artinGaloisDef_16 (A := B) (u (T z))) O (f k),
      V₀ ∩ {z | matrixDef_362 M Ω z (IsMatrixLinearLtPred38 hM) ≠ 0} ∩
      T ⁻¹' {w | ⊤ ≤ ArtinGaloisNs1088.artinGaloisDef_16 (A := B) (u w) ⁻¹ᵁ O}, fun _ q => q.1.1, ?_, ?_,
      fun k => ⟨O, h_step_hyp_54108, f k, rfl, fun z q => ⟨q.2, rfl⟩⟩,
      fun z q => ?_⟩⟩
  · exact (o.inter (isOpen_ne_fun (diff _).continuous continuous_const)).inter ((x.artin_galois_prop_lem_1672 O 0).1.preimage T.continuous)
  · obtain ⟨z, q⟩ : ∃ z, z ∈ V₀ ∧ matrixDef_362 M Ω z (IsMatrixLinearLtPred38 hM) ≠ 0 := by
      by_contra! q
      exact ne ((ComplexAnalyticNs48.sum_eq_of_diff_lem isOpen_univ (diff _).differentiableOn).eq_of_eventuallyEq analyticOnNhd_const
        (eventually_of_mem (o.mem_nhds m) q))
    obtain ⟨w, p, q⟩ := ((schemes_curves_frequently_lem_6 x (h_step_hyp_54108.elim fun v => ⟨v.1, v.2⟩) (T z)).and_eventually
      (((o.inter (isOpen_ne_fun (diff (IsMatrixLinearLtPred38 hM)).continuous
        (continuous_const (y := 0)))).preimage T.symm.continuous).mem_nhds
        (by rw [Set.mem_preimage, T.symm_apply_apply]; exact q))).exists
    exact ⟨T.symm w, q, by rw [Set.mem_preimage, T.apply_symm_apply]; exact p⟩
  · have := h (T z) q.2
    simp only [Function.comp, T.symm_apply_apply] at this
    rw [matrixDef_540, this, mul_div_cancel_left₀ _ q.1.2]
    rfl

end CoreArithmeticNs2522
