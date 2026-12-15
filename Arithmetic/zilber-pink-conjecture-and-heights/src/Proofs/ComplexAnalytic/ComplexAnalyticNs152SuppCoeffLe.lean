import Proofs.PolynomialRings.PolynomialRingsNs1402CoreArithmeticNs1934
import Proofs.MatrixLinear.FinitelyGeneratedOfDegreMatrixLinearNs1992

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.ComplexAnalyticNs152
open PureShimura PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree Matrix Complex Filter Topology Metric
open MvPolynomial (eval)
open MatrixLinearNs2372 (ConvexMeasureNs1122 ex)

theorem supp_coeff_le_of_mvpoly_poly_lem_80 {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) (x : κ → ℂ) :
    ‖eval x P‖ ≤ (∑ m ∈ P.support, ‖P.coeff m‖) * ‖x‖ ^ j := by
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m e => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [h.degree_eq_sum_deg_support e, ← Finsupp.degree_apply, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _)
theorem diff_deriv_eq_lem_12 {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} {j : ℕ} {f : ℂ → κ → ℂ} {t : ℂ}
    (h : ∀ s : ℂ, eval (s • f 0) P = eval (f 0) P * s ^ j) (d : HasDerivAt f (t • f 0) 0) :
    HasDerivAt (fun s => eval (f s) P) (j * t * eval (f 0) P) 0 := by
  have a := (AnalyticOnNhd.eval_mvPolynomial P (f 0) trivial).differentiableAt.hasFDerivAt
  have b := a.comp_hasDerivAt_of_eq 1 ((hasDerivAt_id (1 : ℂ)).smul_const (f 0)) (one_smul _ _).symm
  have c := b.unique (((hasDerivAt_pow j 1).const_mul _).congr_of_eventuallyEq (.of_forall h))
  refine (a.comp_hasDerivAt 0 d).congr_deriv ?_
  rw [one_smul] at c
  rw [map_smul, c, one_pow, smul_eq_mul]; ring

theorem complex_analytic_prop_lem_56 (ch : PureShimura.N.PolynomialRingsMapsNs) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (mvpolyPolyDef_182 : ComplexAnalyticNs6.ArtinGaloisStruct8) (s : IsTensorLiouvilleIffPred8) (mvpolyPolyIdealDef_138 : IsTendstoNormEventuallyPred) (coreArithmeticDef_1672 : IsAnalyticCompactExpExistsPred) (IsMvpolyPolyCardExistsPred10 : IsArtinGaloisEqPred1510) (IsNormLePred22 : IsCoreArithmeticExistsPred302) (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2)
    (pr : CoreArithmeticNs3740.IsCompactEventuallyPred) (val_iff_lem_392 : IsCompactMatrixNormExistsPred2) : IsArtinGaloisExistsPred474 := fun D M w r η T₀ M0 LinearRecurrenceNs110 ⟨_, polynomial_rings_lt_lem_158, matrixLinearDef_580⟩ hb hc => by
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨u, rfl⟩ : ∃ u : Fin r → IsPolynomialRingsEqPred490 D.n ℝ → ℂ, η = fun y i => u i y := ⟨fun i y => η y i, rfl⟩
  have u1 : ∀ i, D.ArtinGaloisNs1316 M w (u i) := fun i => (congrArg (D.ArtinGaloisNs1316 M · (u i)) (mul_one w)).mp ((matrixLinearDef_580 1 _).2
    ⟨_, MvPolynomial.isHomogeneous_X ℂ i, fun y _ => (MvPolynomial.eval_X (f := fun i => u i y) i).symm⟩)
  have ne : ∀ y ∈ D.X, (fun i => u i y) ≠ 0 := fun y m z => (hc y m).elim fun i a => a.2 (congrFun z i)
  beta_reduce at matrixLinearDef_580
  have par : ∀ {v : Fin r → ℂ} {t}, ∀ y ∈ D.X, (∀ i, v i * t = u i y) → t ≠ 0 ∧ (fun i => u i y) = t • v := fun y m h =>
    ⟨fun z => ne y m (funext fun i => (h i).symm.trans (mul_eq_zero_of_right _ z)),
      funext fun i => (h i).symm.trans (mul_comm _ _)⟩
  have hs : ∀ {P : MvPolynomial (Fin r) ℂ} {j} (t : ℂ) v, P.IsHomogeneous j → eval (t • v) P = eval v P * t ^ j :=
    fun {P _} t v h => (congrArg (eval · P) (funext fun i => mul_comm _ _)).trans (artin_galois_eq_of_mvpoly_poly_lem v t h)
  have coreArithmeticDef_1180 : ∀ a : D.MatrixLinearNs1498, ∃ Θ, a.Ext M (fun y i => u i y) (T₀.image ({·})) Θ ∧ ∀ x ∈ a.K, ∀ z, (∀ j, 0 ≤ (z j).im) → ∃ y,
      D.SchemesCurvesNs116 (a.sumDef_266 z) x y ∧ ∀ i, Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x) i * D.detDef_26 (D.e2 (a.sumDef_266 z)) x ^ w = u i y :=
    fun a => by
      obtain ⟨η, val_fld_3528, O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, T⟩ := coreArithmeticDef_1672 D M a _ M0 a.matrix_linear_exists_lem_198.1 a.matrix_linear_exists_lem_198.2
      choose Θ t1 t2 matrix_linear_le_lem_2088 using fun i => T _ _ (u1 i)
      have artin_galois_le_lem_2234 := Set.prod_mono (core_arithmetic_prop_lem_12 (m := a.m) M0 val_fld_3528) polynomial_rings_le_lem_1078
      refine ⟨fun p i => Θ i p, ⟨fun p m => analyticAt_pi_iff.2 fun i => t1 i p (artin_galois_le_lem_2234 m), fun p m T t z => ?_, η, val_fld_3528,
        fun x m => ((((ch D).1 _ matrix_linear_prop_lem_2132.1).1 x (a.matrix_linear_exists_lem_198.2 m)).eventually (matrix_linear_le_lem_2040.mem_nhds (polynomial_rings_le_lem_1078 ⟨x, m, rfl⟩)) |>.and
          self_mem_nhdsWithin).mono fun x b z y p q => ⟨_, par y q.1 fun i => t2 i x b.2 b.1 z y p q⟩⟩, fun x m z p =>
        have p := fun j => (neg_lt_zero.2 val_fld_3528).trans_le (p j)
        (core_arithmetic_le_lem_1400 x (a.matrix_linear_exists_lem_198.2 m) (polynomial_rings_le_lem_1078 ⟨x, m, rfl⟩) z p).imp fun y q => ⟨q, fun i => t2 i x (a.matrix_linear_exists_lem_198.2 m) (polynomial_rings_le_lem_1078 ⟨x, m, rfl⟩) z y p q⟩⟩
      obtain ⟨i, b, rfl⟩ := Finset.mem_image.1 t
      exact (Finset.prod_singleton _ _).trans (matrix_linear_le_lem_2088 i (IsMvpolyPolyCardExistsPred10 D _ _ polynomial_rings_lt_lem_158 (hb i b)) p (artin_galois_le_lem_2234 m) z)
  refine ⟨fun i => (u1 i).1, ⟨_, polynomial_rings_lt_lem_158, matrixLinearDef_580⟩, ⟨ne, fun y m => (hc y m).elim fun i a => ⟨_, Finset.mem_image_of_mem _ a.1,
    (Finset.prod_singleton _ _).trans_ne a.2⟩, fun z _ ⟨_, a, b⟩ h => ?_⟩, fun y m y' m' => ⟨fun ⟨t, t0, p⟩ => by_contra fun n => ?_, ?_⟩, fun y ⟨a, b, _⟩ t h i => ?_,
    fun a => (coreArithmeticDef_1180 a).imp fun _ h => h.1, (IsNormLePred22 D M M0 LinearRecurrenceNs110).imp fun 𝒞 h => ⟨h.1, h.2.1, fun a m => (coreArithmeticDef_1180 a).imp fun Θ b =>
      ⟨b.1, ?_⟩⟩⟩
  · obtain ⟨i, core_arithmetic_le_lem_4728, rfl⟩ := Finset.mem_image.1 a
    rw [Finset.prod_singleton, ← norm_pos_iff] at b
    obtain ⟨C, hC⟩ := hb i core_arithmetic_le_lem_4728
    have dl : ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖fun i => u i y‖ ^ k := fun k f a =>
      let ⟨_, p, q⟩ := (matrixLinearDef_580 k f).1 a; ⟨_, fun y m => q y m ▸ supp_coeff_le_of_mvpoly_poly_lem_80 p _⟩
    have z0 := b.trans_le (norm_le_pi_norm z i)
    have ε0 : 0 < ‖z i‖ / 2 / ‖z‖ := by positivity
    obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := (pr D M w r _ _ (fun _ => i) M0 LinearRecurrenceNs110 u1 (matrix_linear_le_of_matrix_lem_2 D).1.choose_spec).2.2
      ((√C + 1) / (‖z i‖ / 2 / ‖z‖)) polynomial_rings_lt_lem_158 dl
    refine ((val_iff_lem_392 D M w _ _ M0 LinearRecurrenceNs110 polynomial_rings_lt_lem_158 ⟨u1, dl⟩).2.2 (Pi.single i 1) z _ K linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 (fun x m => ?_) h (by
      rw [div_mul_cancel₀ _ z0.ne', single_one_dotProduct]; exact half_lt_self b)).imp fun x a => ⟨linear_recurrence_eq_lem_486 a.1, a.2⟩
    have l := (div_le_iff₀' ε0).1 (linear_recurrence_eq_lem_320 x m)
    have l' := Real.sqrt_le_sqrt (hC x m.1)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at l'
    rw [single_one_dotProduct]
    exact (lt_of_mul_lt_mul_right ((l'.trans_lt (lt_add_one _)).trans_le (l.trans_eq (mul_assoc _ _ _).symm)) (Real.sqrt_nonneg _)).le
  · obtain ⟨𝓜, o⟩ := (s D).1
    have key : ∀ y ∈ D.X, ∀ y' ∈ D.X, (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, arithmeticAction γ y' ≠ y) → ∃ E : ℕ → IsPolynomialRingsEqPred490 D.n ℝ → ℂ,
        (∀ᶠ k in atTop, D.ArtinGaloisNs1316 M k (E k)) ∧ Tendsto (fun k => ‖E k y‖ * matrixMatrixDef_4 D y ^ k) atTop (𝓝 1) ∧
          Tendsto (fun k => ‖E k y'‖ ^ 2 * (matrixMatrixDef_4 D y' * matrixMatrixDef_4 D y) ^ k) atTop (𝓝 0) := fun y m y' m' n => by
      obtain ⟨g, O, a, b, T⟩ := mvpolyPolyIdealDef_138 D M M0 LinearRecurrenceNs110 y m
      obtain ⟨E, e1, e2, matrix_linear_eq_lem_9940⟩ := T 1 ((o 1).1 (one_mem _))
      exact ⟨E, e1.mono fun _ h => h.1, by simpa [b] using (e2.tendsto_at (mem_of_mem_nhdsWithin m a)).norm, matrix_linear_eq_lem_9940 y' m' n⟩
    obtain ⟨E, e1, e2, matrix_linear_eq_lem_9940⟩ := key y m y' m' fun γ a b => n ⟨γ⁻¹, inv_mem a, by rw [← b, ← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248]⟩
    obtain ⟨E', d1, d2, d3⟩ := key y' m' y m fun γ a b => n ⟨γ, a, b.symm⟩
    obtain ⟨j, ⟨a, b⟩, l⟩ := (sumDef_10 ((e1.and d1).and ((matrix_linear_eq_lem_9940.mul d3).eventually_lt ((e2.mul d2).pow 2) (by simp))) polynomial_rings_lt_lem_158).exists
    obtain ⟨P, a1, a2⟩ := (matrixLinearDef_580 j _).1 a
    obtain ⟨Q, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (matrixLinearDef_580 j _).1 b
    rw [a2 y m, a2 y' m', polynomial_rings_eq_lem_4406 y m, polynomial_rings_eq_lem_4406 y' m', show (fun i => u i y') = _ from p, hs _ _ a1, hs _ _ mvpoly_poly_eq_lem_1986, norm_mul,
      norm_mul] at l
    exact l.ne (by ring)
  · rintro ⟨γ, a, rfl⟩
    exact ⟨_, par _ m' fun i => (mul_comm _ _).trans ((u1 i).2 γ a y m).symm⟩
  · obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
    have n : ∀ᶠ t in 𝓝 0, y t ∈ D.X := mem_of_superset (ball_mem_nhds 0 one_pos) b
    have m := n.self_of_nhds
    obtain ⟨v, d⟩ : ∃ v, HasDerivAt (fun t => c.cd (y t)) v 0 := ⟨_, ((l.toContinuousLinearMap.differentiableAt.comp 0
      (differentiableAt_pi.2 fun i => (a i).differentiableAt (ball_mem_nhds 0 one_pos))).congr_of_eventuallyEq (n.mono
        fun t m => (LinearMap.congr_fun hl _).symm.trans (congrArg l (c.bij.2 _ m).2.2))).hasDerivAt⟩
    have matrix_linear_eq_lem_6810 := fun i => (((mvpolyPolyDef_182 D c).choose_spec.2.2.2 _).1 (u1 i).1.1 _ (c.bij.2 _ m).1).differentiableAt
    have mvpoly_poly_det_exists_lem_2 : ∀ {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}, DifferentiableAt ℂ (fun v => f (c.pt v)) (c.cd (y 0)) →
        HasDerivAt (fun t => f (y t)) (fderiv ℂ (fun v => f (c.pt v)) (c.cd (y 0)) v) 0 := fun {f} a =>
      (HasFDerivAt.comp_hasDerivAt (f := fun t => c.cd (y t)) 0 a.hasFDerivAt d).congr_of_eventuallyEq
        (n.mono fun t m => congrArg f (c.bij.2 _ m).2.1.symm)
    obtain ⟨j, E, e1, e2⟩ := (sumDef_10 (IsAbsExistsPred204 mvpolyPolyDef_182 s mvpolyPolyIdealDef_138 c M0 LinearRecurrenceNs110 m) polynomial_rings_lt_lem_158).exists
    obtain rfl := (e2 (-(j * t)) v fun i => by
      obtain ⟨P, p1, p2⟩ := (matrixLinearDef_580 j _).1 (e1 i).1
      rw [(mvpoly_poly_det_exists_lem_2 (((mvpolyPolyDef_182 D c).choose_spec.2.2.2 _).1 (e1 i).1.1.1 _ (c.bij.2 _ m).1).differentiableAt).unique
        ((diff_deriv_eq_lem_12 (f := fun t i => u i (y t)) (fun s => hs s _ p1) (hasDerivAt_pi.2 fun i => (mvpoly_poly_det_exists_lem_2 (matrix_linear_eq_lem_6810 i)).congr_deriv
          ((mvpoly_poly_det_exists_lem_2 (matrix_linear_eq_lem_6810 i)).deriv.symm.trans (h i)))).congr_of_eventuallyEq (n.mono fun t m => p2 _ m)), neg_mul]
      exact neg_add_eq_zero.2 (congrArg (j * t * ·) ((congrArg (E i) (c.bij.2 _ m).2.1).trans (p2 _ m)))).2
    exact (hasDerivAt_pi.1 ((c.B.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d).congr_of_eventuallyEq
      (f₁ := fun t => D.co D.y₀ (y t)) (n.mono fun t m => (c.bij.2 _ m).2.2.symm)) i).deriv.trans (by simp)
  · rintro ⟨q, _⟩ ⟨witt_subspace_eq_lem_336, x, x1, rfl⟩ z
    obtain ⟨j, f, ideal_zmod_eventually_lem, f1, ε, ε0, lo⟩ := h.2.2 a m
    obtain ⟨P, p1, p2⟩ := (matrixLinearDef_580 j _).1 (mvpoly_poly_weighted_homog_eq_lem_16 s f1 _)
    have := ContinuousWithinAt.closure_le (s := Set.univ.pi fun _ => closedBall 0 1 ∩ {0}ᶜ) (x := q)
      (f := fun _ => ε ^ w) (g := fun q => ‖eval (Θ (q, D.co D.y₀ x)) P‖) (mem_closure_pi.2 fun i _ => by
        obtain o | o := eq_or_ne (q i) 0
        · exact closure_mono (Set.inter_subset_inter_left _ ball_subset_closedBall) (isOpen_ball.inter_closure
            ⟨o ▸ mem_ball_self one_pos, dense_compl_singleton 0 _⟩)
        · exact subset_closure ⟨mem_closedBall_zero_iff.2 ((norm_le_pi_norm q i).trans (mem_closedBall_zero_iff.1 witt_subspace_eq_lem_336)), o⟩)
      continuousWithinAt_const ((MvPolynomial.continuous_eval P).continuousAt.comp (f := fun q => Θ (q, _)) ((b.1.1 _ ⟨witt_subspace_eq_lem_336, x, x1,
        rfl⟩).continuousAt.comp (f := fun q => (q, D.co D.y₀ x)) (by fun_prop))).norm.continuousWithinAt fun q o => by
      have z : ∀ i, 0 ≤ (-I * (M / Real.pi : ℝ) * log (q i)).im := fun i => by
        simp only [neg_mul, mul_assoc, neg_im, I_mul_im, re_ofReal_mul, log_re, neg_nonneg]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos (norm_nonneg _)
          (mem_closedBall_zero_iff.1 (o i trivial).1))
      obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := b.2 x x1 _ z
      rw [show (fun i => ex (-I * (M / Real.pi : ℝ) * log (q i) / (2 * M))) = q from funext fun i => by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
        have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
        refine (congrArg exp ?_).trans (exp_log (o i trivial).2)
        push_cast
        field_simp
        rw [I_sq]
        ring] at y2
      obtain ⟨t0, t1⟩ := par y core_arithmetic_le_lem_1694.1 y2
      have := pow_le_pow_left₀ (by positivity) (lo x x1 _ y z core_arithmetic_le_lem_1694) w
      rw [← norm_pow (f y), show f y ^ _ = _ from p2 y core_arithmetic_le_lem_1694.1, t1, hs _ _ p1, mul_pow, pow_right_comm, norm_mul, norm_pow,
        ← norm_pow _ w] at this
      exact le_of_mul_le_mul_right this (pow_pos (norm_pos_iff.2 t0) j)
    rw [z, ← zero_smul ℂ (0 : Fin r → ℂ), hs _ _ p1, zero_pow ideal_zmod_eventually_lem.ne', mul_zero, norm_zero] at this
    exact this.not_gt (pow_pos ε0 _)

end PureShimuraBounds.PolynomialRingsNs1402.ComplexAnalyticNs152
