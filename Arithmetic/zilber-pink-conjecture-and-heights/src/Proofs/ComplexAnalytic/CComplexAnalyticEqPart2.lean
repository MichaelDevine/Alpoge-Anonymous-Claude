import Proofs.PolynomialRings.CInjCardExists
import Proofs.PolynomialRings.CLinearRecurrenceNs142
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.CoreArithmetic.PolynomialRingsNs1194AbsPred12
import Proofs.TensorLiouville.TensorLiouvilleNs22CoreArithmeticEq
import Proofs.MatrixLinear.OptimalSubvarietiesSumLeCard

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.C
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 MvPolynomial Filter Topology PureShimuraBounds PureShimuraBounds.PolynomialRingsNs120
open MatrixLinearNs2372 (ArtinGaloisNs1088)
open MatrixLinearNs2372.MatrixLinearNs1428 (sym mvpolyPolySuppDef_10 complexAnalyticDef_106 matrix_eq_lem_2478 cont_lt_lem_4 matrix_linear_eq_lem_5826 matrix_linear_eq_lem_8988)
open CoreArithmeticNs1418.CoreArithmeticNs484 (core_arithmetic_mem_lem_1240 core_arithmetic_eq_lem_20576 core_arithmetic_eq_lem_24750 core_arithmetic_exists_lem_510)
open ArtinGaloisNs298.C.TensorLiouvilleNs22 (count_2 tensor_liouville_eq_lem_346 tensor_liouville_iff_lem_66 matrix_linear_mem_of_submodule_lem_110)
open PureShimura.N.PolynomialRingsNs328 (matrix_linear_prop_lem_2074 artin_galois_prop_lem_1672)
variable {g r M n Z b : ℕ} {B : CoreArithmeticNs3622 g} {κ : Type} {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ} {𝔉 : IsPolynomialRingsEqPred490 B.D.n ℝ → Prop}

theorem complex_analytic_eq_lem_42 : ConvexMeasureGenNs fun 𝔉 c => coreArithmeticDef_90 r M B θ 𝔉 n c where
  un ι _ 𝔉 c k h hk e ι' L β _ Y T v f Q e0 e1 c1 y hf hQ hT hc := by
    obtain ⟨i, T', u, w, x⟩ := OptimalSubvarieties.N.sum_le_of_card_lem_18 (fun _ : ι => (c : ℝ)) (fun i p => 𝔉 i p.2) (fun p m => (hT p m).2.1)
      ((mul_le_mul_of_nonneg_right (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact_mod_cast Nat.mul_le_mul_right c hk)
        (Real.rpow_nonneg (zero_le_one.trans y) _)).trans_lt hc)
    obtain ⟨p, m, p', m', k⟩ := h i e ι' L β Y T' v f Q e0 e1 c1 y hf hQ (fun p m => ⟨(hT p (u m)).1, w p m, (hT p (u m)).2.2⟩) x
    exact ⟨p, u m, p', u m', k⟩
  up _ _ _ _ h u l e ι' L β _ Y T v f Q e0 e1 c1 y hf hQ hT hc := h e ι' L β Y T v f Q e0 e1 c1 y hf hQ
    (fun p m => ⟨(hT p m).1, u _ (hT p m).2.1, (hT p m).2.2⟩)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (Real.rpow_nonneg (zero_le_one.trans y) _)).trans_lt hc)

theorem complex_analytic_prop_lem_60 [Fintype κ] (mvpolyPolyDef_574 : ArtinGaloisNs1714.IsCardLePred72) (coe : ArtinGaloisNs298.C.CoreArithmeticNs1244) (exp_norm_eq_lem_26 : ArtinGaloisNs298.C.CoreArithmeticNs780) (prop_fld_68 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs2978) (core_arithmetic_eq_lem_18838 : IsInjCardExistsPred) (tac_step_4 : CoreArithmeticNs1418.CoreArithmeticNs3170 (g + 1) M b)
    (h1 : b ≤ Z) (h2 : g + r ≤ Z) (h3 : n ≤ Z) (MatrixLinearNs1892 : ContainsSpecialLinear Z) (ce : LinearRecurrenceNs142 B.D θ Z 𝔉) : coreArithmeticDef_90 r M B θ 𝔉 n (A 22 Z) := by
  classical
  intro e ι MatrixLinearNs2718 β _ Y S v f Q he en h_step_hyp_19102 hY hf hQ hS hc
  have h_step_hyp_3546 := CoreArithmeticNs1418.ConvexMeasureNs2090.matrix_linear_eq_lem_9220
  obtain ⟨a, IsAbsEqZeroPred22, w, u, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := ce
  obtain ⟨I, _, _, L₀, τ, z, s, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164, matrix_linear_prop_lem_1382, matrix_linear_prop_lem_1058⟩ := core_arithmetic_eq_lem_18838 g r a M b (A 1 Z) tac_step_4 (ArtinGaloisNs2270.IsIdealAbsExistsPred h1) (ArtinGaloisNs2270.ad (j := 0) MatrixLinearNs1892 h2 IsAbsEqZeroPred22)
  rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at c1 c2 matrix_linear_eq_lem_12938 matrix_linear_prop_lem_1382 matrix_linear_prop_lem_1058
  obtain ⟨L, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090, core_arithmetic_le_lem_6338⟩ := complexAnalyticDef_128 I L₀ z _ _ (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) matrix_linear_eq_lem_12938 c2
  rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338
  have matrix_linear_eq_lem_4104 : A (9 + 1) Z ≤ A 16 Z := ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)
  have mvpoly_poly_eq_lem_1986 : 16 ≤ A 16 Z := ArtinGaloisNs2270.IsAbelianHeightsLePred24 MatrixLinearNs1892 (by decide)
  have polynomial_rings_eq_lem_4406 : 2 * (n * (A 16 Z + A 16 Z)) ≤ A 19 Z := ArtinGaloisNs2270.core_arithmetic_le_lem_90 MatrixLinearNs1892 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 MatrixLinearNs1892 (by decide)) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 MatrixLinearNs1892 (ArtinGaloisNs2270.IsIdealAbsExistsPred h3) (ArtinGaloisNs2270.ad MatrixLinearNs1892 le_rfl le_rfl))
  have polynomial_rings_eq_lem_3516 : n + A 16 Z ≤ A 19 Z := ArtinGaloisNs2270.ad MatrixLinearNs1892 (ArtinGaloisNs2270.IsIdealAbsExistsPred h3) (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide))
  have polynomial_rings_exists_lem_690 : MatrixLinearNs2726.absDef_436 (Fintype.card ι + (20 + 7) + 11) (A 19 Z) ≤ A 22 Z := by
    rw [← CoreArithmeticNs1418.inj_card_abs_le_lem, ArtinGaloisNs2270.core_arithmetic_eq_lem_4466 (j := 21)]
    exact (MixedShimuraBounds.abs_le_lem_1170 _ _).trans (ack_le_ack (by decide) (ArtinGaloisNs2270.ad MatrixLinearNs1892 (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide))
      (le_trans (by omega) (ArtinGaloisNs2270.ad MatrixLinearNs1892 (ArtinGaloisNs2270.IsIdealAbsExistsPred h3) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 MatrixLinearNs1892 (show 38 ≤ _ by decide))))))
  obtain ⟨K, hK⟩ := CoreArithmeticNs1418.ConvexMeasureNs2090.card_iff_lem_20 I L _ _ mvpoly_poly_eq_lem_1986 (by decide) sqrtNormIntegralDef core_arithmetic_le_lem_1308
  obtain ⟨F, f1, f2⟩ := CoreArithmeticNs1418.C.mvpoly_poly_eq_zero_lem_160 (Set.range f)
  obtain ⟨F', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := CoreArithmeticNs1418.C.mvpoly_poly_eq_zero_lem_160 (Set.range Q)
  have IsMatrixSumEqPred2 : ∀ t, sym (mvpolyPolySuppDef_10 (τ t)) = τ t := fun t => matrix_eq_lem_2478 (combinatoricsGraphDef_290 t).1.1
  choose k linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 using fun n' : F => show ∃ k ≤ n, n'.1.IsHomogeneous k by
    obtain ⟨j, hj⟩ := f1 n'.2
    exact hj ▸ (hf j).1
  have polynomial_rings_mem_lem_312 : ∀ x ∈ MatrixLinearNs2108 a, ∀ T (P : F), eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ ((T, w x) : B.P r)) P.1 = 0 ↔
      eval (fun i => OptimalSubvarieties.co M T i.1 * u x i.2) P.1 = 0 := fun x m T P => by
    obtain ⟨c, c0, q⟩ := (complexAnalyticDef_38 x m).2.2.2.1
    rw [show artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ ((T, w x) : B.P r) = fun i => c * (OptimalSubvarieties.co M T i.1 * u x i.2) from funext fun i => by
      rw [artin_galois_exists_lem_240, q]; exact mul_left_comm _ _ _, CoreArithmeticNs1418.C.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (linear_recurrence_eq_lem_844 P), mul_eq_zero_iff_left (pow_ne_zero _ c0)]
  choose! tt ht using fun p hp => show ∃ t, ((τ t, w (z t)) : B.P r) = p from
    let ⟨x, m, q⟩ := abelianHeightsDef_260 _ (hS p hp).2.1
    let ⟨t, t1, t2⟩ := polynomial_rings_prop_lem_1164 _ (hS p hp).1 x m
    ⟨t, Prod.ext t1 ((congrArg w t2).trans q)⟩
  have a1 : ∀ ξ, AnalyticAt ℂ (fun ξ : complexAnalyticDef_106 (g + r) ⊕ Fin a → ℂ => ξ ∘ Sum.inl) ξ := fun ξ =>
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 analyticAt_id _
  have a2 : ∀ ξ, AnalyticAt ℂ (fun ξ : complexAnalyticDef_106 (g + r) ⊕ Fin a → ℂ => ξ ∘ Sum.inr) ξ := fun ξ =>
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 analyticAt_id _
  have a3 : ∀ ξ : complexAnalyticDef_106 (g + r) ⊕ Fin a → ℂ, ξ ∘ Sum.inr ∈ MatrixLinearNs2108 a → AnalyticAt ℂ
      (fun ξ : complexAnalyticDef_106 (g + r) ⊕ Fin a → ℂ => diff_deriv_eq_lem ((sym (ξ ∘ .inl), w (ξ ∘ .inr)) : B.P r)) ξ := fun ξ m => analyticAt_pi_iff.2 (by
    rintro (i | i)
    exacts [cont_lt_lem_4 (a1 ξ) _ _, ((complexAnalyticDef_38 _ m).2.1 i).comp_of_eq (a2 ξ) rfl])
  obtain ⟨_, m1, _, log_sum_prod_exists_lem, d, ζ, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, matrix_linear_eq_lem_266⟩ := count_2 (N := F ⊕ F') (B := complexAnalyticDef_106 (g + r) ⊕ Fin a)
    (ψ := Sum.elim (fun P p => eval (fun i => OptimalSubvarieties.co M (sym (p.2 ∘ .inl)) i.1 * u (p.2 ∘ .inr) i.2) P.1)
      fun P p => eval (Sum.elim p.1 (diff_deriv_eq_lem ((sym (p.2 ∘ .inl), w (p.2 ∘ .inr)) : B.P r))) P.1)
    CoreArithmeticNs1418.C.core_arithmetic_eq_lem_23974 MatrixLinearNs2726.A.matrix_linear_eq_lem_5176 h_step_hyp_3546 mvpolyPolyDef_574 K (L := L) (y := fun t => Sum.elim (mvpolyPolySuppDef_10 (τ t)) (z t)) (continuous_pi (by
      rintro (i | i)
      exacts [((core_arithmetic_exists_lem_510 h_step_hyp_3546 (matrix_linear_prop_lem_1382 _ _) matrix_linear_eq_lem_12938.core_arithmetic_eq_lem_22208).1 0).continuous, (continuous_apply i).comp matrix_linear_eq_lem_12938.matrix_linear_eq_lem_6810.continuous]))
    (fun t t' h => combinatoricsGraphDef_634 (Prod.ext ((IsMatrixSumEqPred2 t).symm.trans ((congrArg sym (funext fun i => congrFun h (.inl i))).trans (IsMatrixSumEqPred2 t')))
      (funext fun i => congrFun h (.inr i)))) (by
      rintro (P | P) d t
      · exact (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
          ((tensor_liouville_eq_lem_346 coe exp_norm_eq_lem_26 M ((IsMatrixSumEqPred2 t).symm ▸ (combinatoricsGraphDef_290 t).1) i.1).comp_of_eq ((a1 _).comp analyticAt_snd) rfl).mul
            (((complexAnalyticDef_38 _ (matrix_linear_eq_lem_12938.artin_galois_eq_lem_2998 t)).2.2.1 i.2).comp_of_eq ((a2 _).comp analyticAt_snd) rfl))
      · refine (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 ?_)
        rintro (i | i)
        exacts [analyticAt_pi_iff.1 analyticAt_fst i, analyticAt_pi_iff.1
          ((a3 (Sum.elim (mvpolyPolySuppDef_10 (τ t)) (z t)) (matrix_linear_eq_lem_12938.artin_galois_eq_lem_2998 t)).comp_of_eq analyticAt_snd rfl) i])
    (Sum.elim (fun i t => s t * OptimalSubvarieties.co M (τ t) i.1 * u (z t) i.2) fun i t => diff_deriv_eq_lem ((τ t, w (z t)) : B.P r) i)
    (Sum.elim (fun P => rename (.inr ∘ .inl) P.1) fun P => rename (Sum.map id .inr) P.1) (D := A 16 Z + A 16 Z) (by
      rintro (i | i | i)
      exacts [core_arithmetic_eq_lem_24750 (core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_20576 l1 (matrix_linear_prop_lem_1058 i.1)) matrix_linear_eq_lem_4104) (core_arithmetic_le_lem_2090 i.2), core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_20576 l1 (matrix_linear_prop_lem_1382 i.1 i.2)) (by omega), core_arithmetic_mem_lem_1240 (core_arithmetic_le_lem_6338 i) le_self_add]) (by
      rintro (P | P) <;> refine (totalDegree_rename_le _ _).trans ?_
      · exact (linear_recurrence_eq_lem_844 P).totalDegree_le.trans (linear_recurrence_eq_lem_320 P)
      · obtain ⟨j, hj⟩ := witt_subspace_eq_lem_336 P.2
        exact hj ▸ hQ j) (by
      rintro (P | P) d t <;> simp only [Sum.elim_inl, Sum.elim_inr, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, IsMatrixSumEqPred2]
      · exact (congrArg (eval · P.1 = 0) (funext fun i => mul_assoc _ _ _)).to_iff.trans
          ((congrArg (· = 0) (CoreArithmeticNs1418.C.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (linear_recurrence_eq_lem_844 P) _ _)).to_iff.trans (mul_eq_zero_iff_left (pow_ne_zero _ (combinatoricsGraphDef_290 t).2)))
      · exact (congrArg (eval · P.1 = 0) (funext fun o => by cases o <;> rfl)).to_iff)
    (by omega) polynomial_rings_eq_lem_4406 (hK _ .inr _ (le_of_add_le_right polynomial_rings_eq_lem_3516) (by rw [Fintype.card_sum]; omega)) hY (S.image tt)
    (fun t => v (τ t, w (z t))) (Finset.forall_mem_image.2 fun p hp => ⟨by
      rintro (P | P) <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, IsMatrixSumEqPred2]
      · obtain ⟨j, hj⟩ := f1 P.2
        rw [← polynomial_rings_mem_lem_312 _ (matrix_linear_eq_lem_12938.artin_galois_eq_lem_2998 _), ht p hp]
        exact hj ▸ (hS p hp).2.2.1 j
      · obtain ⟨j, hj⟩ := witt_subspace_eq_lem_336 P.2
        rw [ht p hp]
        exact hj ▸ (hS p hp).2.2.2.1 j, (ht p hp).symm ▸ (hS p hp).2.2.2.2⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans
        ((congrArg (fun t => ((τ t, w (z t)) : B.P r)) h).trans (ht q hq))]
      exact (mul_le_mul (Nat.cast_le.2 polynomial_rings_exists_lem_690) (Real.rpow_le_rpow_of_exponent_le hY (one_div_le_one_div_of_le (Nat.cast_pos.2 he)
        (Nat.cast_le.2 (by omega)))) (Real.rpow_nonneg (zero_le_one.trans hY) _) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 m1) (Finset.mem_image.1 log_sum_prod_exists_lem)
  choose H H0 hH using matrix_linear_eq_lem_266
  have z0 : ζ 0 ∘ .inr ∈ MatrixLinearNs2108 a := coreArithmeticDef_2204 ▸ matrix_linear_eq_lem_12938.artin_galois_eq_lem_2998 _
  have s0 : sym (ζ 0 ∘ .inl) = τ (tt p) := coreArithmeticDef_2204 ▸ IsMatrixSumEqPred2 _
  have op : IsOpen (MatrixLinearNs2108 a) := by
    rw [MatrixLinearNs2108, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨ρ, r1, r2⟩ := matrix_linear_prop_lem_2074 ((((a3 _ z0).comp g2).eventually_analyticAt.and g1.eventually_analyticAt).and
    (((((a2 _).comp g2).continuousAt.eventually ((op.eventually_mem z0).and (eventually_nhdsWithin_iff.1 (complexAnalyticDef_38 _ z0).2.2.2.2))).and
      (((tensor_liouville_iff_lem_66 _).comp ((a1 _).comp g2)).continuousAt.eventually_mem ((prop_fld_68 g).1.mem_nhds ((matrix_linear_mem_of_submodule_lem_110 (matrix_linear_eq_lem_8988 _)).2
        (Set.mem_of_eq_of_mem s0 (combinatoricsGraphDef_290 _).1))))).and (artin_galois_eq_lem_4184.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))
  have o := artin_galois_prop_lem_1672 fun t ht => (r1 t ht).1.1
  rw [← coreArithmeticDef_2204] at artin_galois_eq_lem_1364
  refine ⟨p, hp, p', hp', fun t => (sym (ζ (ρ * t) ∘ .inl), w (ζ (ρ * t) ∘ .inr)), fun t => d (ρ * t),
    ⟨⟨fun i => o (.inl i), fun t ht => (matrix_linear_mem_of_submodule_lem_110 (matrix_linear_eq_lem_8988 _)).1 (r1 t ht).2.1.2⟩, fun i => o (.inr i),
      fun t ht => (complexAnalyticDef_38 _ (r1 t ht).2.1.1.1).1, by_contra fun q => artin_galois_eq_lem_1364 (r2 (fun s => ζ s = ζ 0) fun t ht => ?_)⟩,
    artin_galois_prop_lem_1672 (f := d) fun t ht => (r1 t ht).1.2, ?_, ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht =>
      ⟨fun k => f2 _ (fun P => (polynomial_rings_mem_lem_312 _ (r1 t ht).2.1.1.1 _ P).2 ((r1 t ht).2.2.1 (.inl P))) _ ⟨k, rfl⟩,
        fun l => core_arithmetic_exists_lem_182 _ (fun P => (r1 t ht).2.2.1 (.inr P)) _ ⟨l, rfl⟩⟩⟩
  · have := of_not_not fun m => q ⟨t, ht, m⟩
    simp only [mul_zero, Prod.mk.injEq] at this
    exact funext (Sum.rec (congrFun (matrix_linear_eq_lem_5826 this.1)) (congrFun (of_not_not fun m => (r1 t ht).2.1.1.2 m this.2)))
  · show ((sym (ζ (ρ * 0) ∘ .inl), w (ζ (ρ * 0) ∘ .inr)) : B.P r) = p
    rw [mul_zero, s0, coreArithmeticDef_2204]
    exact ht p hp
  · show d (ρ * 0) = _
    rw [mul_zero, artin_galois_eq_lem_10278, ht p' hp']
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem complex_analytic_prop_lem_42 (H : ComplexAnalyticNs172.PolynomialRingsNs2228) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (ce : IsComplexAnalyticLePred6) (convexMeasureDef_860 : IsMatrixExistsPred44) (li : IsComplexAnalyticLePred) (core_arithmetic_lt_lem_330 : MvpolyPolyTotDegStruct32) (mvpoly_poly_le_of_submodule_lem : IsCoreArithmeticExistsPred514) (un : MatrixStruct62) (no : MvpolyPolyPrimeStruct46) (IsNormAbsLtPred : PolynomialRingsNs120.IsAbsExistsPred366)
    (sg : IsLinearRecurrenceIffPred8) (ac : PolynomialRingsNs1194.IsPolynomialRingsLePred46) (mvpolyPolyDef_574 : ArtinGaloisNs1714.IsCardLePred72) (coe : ArtinGaloisNs298.C.CoreArithmeticNs1244) (exp_norm_eq_lem_26 : ArtinGaloisNs298.C.CoreArithmeticNs780) (prop_fld_68 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs2978)
    (tac_step_4 : ∀ g M, ArtinGaloisNs298.ConvexMeasureSitesNs 5 g M → CoreArithmeticNs1418.CoreArithmeticNs3170 g M (CoreArithmeticNs1418.E 20 M)) (F S) : IsPolynomialRingsEqPred1316 F S := fun core_arithmetic_eq_lem_18838 G ge sum_eq_lem_2258 g M lv r B R scheme_eq_lem_284 sd => by
  have l : ConvexMeasureSitesNs M R := ⟨lv.1, lv.core_arithmetic_le_lem_20 three_pos (le_trans (by omega) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 6 _)), (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 95 M).trans scheme_eq_lem_284.1⟩
  obtain ⟨K, ζ, z, b₀, matrix_linear_eq_lem_4104, i⟩ := sum_eq_lem_2258 B.D M R sd l
  have u := J.core_arithmetic_le_lem_8 G.toPolynomialRingsNs712
  have WittSubspaceNs1172 : ContainsSpecialLinear (F R) := sd.1.trans (u R)
  have fa : ∀ {j} x, j ≤ 9 → A j x ≤ F x := fun x h => (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 h).trans (G.le x)
  have matrix_linear_eq_zero_lem_944 : ∀ x, ack 7 x ≤ F x := fun x => le_trans (ack_le_ack (by decide) le_rfl) (G.linear_recurrence_eq_lem_96 x)
  obtain ⟨b, hb⟩ : ∃ b, b = A 3 (F R) := ⟨_, rfl⟩
  have mvpoly_poly_eq_lem_1986 : F R ≤ b := hb ▸ ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl
  have polynomial_rings_eq_lem_4406 : b ≤ F (F R) := hb ▸ fa _ (by decide)
  have CoreArithmeticNs1006 : R ≤ F^[5] R := MixedShimuraBounds.core_arithmetic_le_lem_5572 G.toPolynomialRingsNs712 (m := 0) (by decide) R
  have IsMatrixAbsMatrixLePred : ContainsSpecialLinear (F^[5] R) := sd.1.trans CoreArithmeticNs1006
  have := SchemesCurvesNs32 H ho convexMeasureDef_860 mvpoly_poly_le_of_submodule_lem un no IsNormAbsLtPred core_arithmetic_lt_lem_330 l.1 l.2.1 ((S.C B.D).base M l.1 l.2.1).1
    (li 1 ![ζ] _ WittSubspaceNs1172 (le_trans (by decide) WittSubspaceNs1172) fun i => by rwa [Subsingleton.elim i 0]) (ge B.D R b sd mvpoly_poly_eq_lem_1986).1 ce sg
    (ac B.D _ K M 1 _ _ b i (hb ▸ PolynomialRingsNs1194.mono_le_lem_88 3 matrix_linear_eq_lem_4104)) (complex_analytic_eq_lem_42 (r := r) (M := M) (n := R)) (Z := F^[5] R)
    ((PolynomialRingsNs1194.core_arithmetic_le_lem_4290 (WittSubspaceNs1172.trans mvpoly_poly_eq_lem_1986) mvpoly_poly_eq_lem_1986).trans ((matrix_linear_eq_zero_lem_944 _).trans (G.mono ((matrix_linear_eq_zero_lem_944 _).trans (G.mono ((fa _ (by decide)).trans (G.mono polynomial_rings_eq_lem_4406)))))))
    fun _ => complex_analytic_prop_lem_60 mvpolyPolyDef_574 coe exp_norm_eq_lem_26 prop_fld_68 core_arithmetic_eq_lem_18838 (tac_step_4 _ M lv.computable_eq_lem_30) (((CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) M).trans scheme_eq_lem_284.1).trans CoreArithmeticNs1006) (scheme_eq_lem_284.2.trans CoreArithmeticNs1006) CoreArithmeticNs1006 IsMatrixAbsMatrixLePred
  refine complex_analytic_eq_lem_42.up _ _ _ _ this (fun y ⟨P, p1, p2⟩ => ⟨P, PolynomialRingsNs1194.core_arithmetic_le_lem_308 p1 ((u R).trans mvpoly_poly_eq_lem_1986), PolynomialRingsNs1194.polynomial_rings_le_lem_556 p2 (one_div_le_one_div_of_le
    (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) sd.1)) (Nat.cast_le.2 ((u R).trans mvpoly_poly_eq_lem_1986)))⟩) ?_
  exact (ArtinGaloisNs2270.core_arithmetic_le_lem_90 IsMatrixAbsMatrixLePred (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 IsMatrixAbsMatrixLePred (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 IsMatrixAbsMatrixLePred (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) le_rfl))).trans ((ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (k := 9 * 3) (by decide)).trans
    ((MixedShimuraBounds.artin_galois_le_lem_1066 G.toPolynomialRingsNs712 3 _).trans ((Function.iterate_add_apply F 3 5 R).ge.trans (MixedShimuraBounds.core_arithmetic_le_lem_5572 G.toPolynomialRingsNs712 (by decide) R))))
end MixedShimuraBounds.C
