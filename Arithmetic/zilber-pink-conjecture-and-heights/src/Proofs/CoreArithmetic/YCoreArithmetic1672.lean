import Proofs.CombinatoricsGraph.YMvpolyPolySupp

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.Y
open Matrix Complex Filter Topology Metric
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2 IsArtinGaloisExistsPred448 PolynomialRingsMapsNs)
open PureShimura.N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 coreArithmeticDef_1116 matrix_linear_eq_lem_2506 matrix_linear_eq_lem_110 core_arithmetic_iff_lem_476)
open PureShimura.CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 core_arithmetic_mem_lem_812)

theorem coreArithmeticDef_1672 (ch : PolynomialRingsMapsNs) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (IsNormAbsLtPred : N.IsAbsExistsPred366) (cn : IsDiffAbsExistsPred) : IsAnalyticCompactExpExistsPred := by
  intro D M a K M0 hK submoduleMatrixSubmoduleDef
  obtain ⟨c1, c2⟩ := (ch D).1 _ mvpoly_poly_coeff_le_lem_62
  have pp : ∀ ξ, D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ ξ = D.pm D.y₀ *ᵥ ξ := fun ξ => by
    rw [mulVec_mulVec]; exact congrArg (· *ᵥ ξ) (N.CoreArithmeticNs322.core_arithmetic_eq_zero_lem_696 (N.CoreArithmeticNs322.convexMeasureDef_696 mvpoly_poly_coeff_le_lem_62))
  have a0 : ∀ ξ, MatrixLinearNs34 D (D.e2 (D.pm D.y₀ *ᵥ ξ)) := fun ξ => (artinGaloisDef_260 D).1 _ (((artinGaloisDef_260 D).2.2 _ mvpoly_poly_coeff_le_lem_62).2.1 _ (pp ξ))
  obtain ⟨G, hG⟩ : ∃ G : (Fin a.m → ℂ) × IsPolynomialRingsEqPred490 D.n ℂ → CoreArithmeticNs1920 D.n ℂ, G = fun p => D.e2 (a.sumDef_266 p.1) * D.e2 (D.pm D.y₀ *ᵥ p.2) :=
    ⟨_, rfl⟩
  have ga : ∀ p, MatrixLinearNs34 D (G p) := fun p => hG ▸ matrix_linear_eq_lem_2506 (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _) (a0 _)
  have matrix_linear_eq_lem_6810 : ∀ p, PolynomialRingsRingNs (coreArithmeticDef_1116 p) G := fun p => hG ▸ (MatrixLinearNs2564.e2 (D := D) (MatrixLinearNs2564.artin_galois_eq_lem_88 (core_arithmetic_iff_lem_476.2 analyticAt_fst) _)).mul
    (MatrixLinearNs2564.e2 ((PolynomialRingsRingNs.const _).matrix_linear_eq_lem_120 (core_arithmetic_iff_lem_476.2 analyticAt_snd)))
  have ad : ∀ z z' ξ, G (z + z', ξ) = D.e2 (a.sumDef_266 z) * G (z', ξ) := fun z z' ξ => by
    simp only [hG, (artinGaloisDef_260 D).2.1, mul_assoc]
  have abs_exists_lem_148 : ∀ x ∈ D.X, ∀ ξ, D.co D.y₀ x = D.pm D.y₀ *ᵥ ξ → ∀ z y, D.SchemesCurvesNs116 (a.sumDef_266 z) x y ↔ IsTensorLiouvilleMemPred2 D (G (z, ξ)) D.y₀ y :=
    fun x hx ξ e z y => hG ▸ core_arithmetic_eq_lem_9512 artinGaloisDef_260 mvpoly_poly_coeff_le_lem_62 (a0 ξ) (e ▸ (c2 x hx).2.1) (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a z)
  have sp : ∀ z' ξ, (∃ y, IsTensorLiouvilleMemPred2 D (G (z', ξ)) D.y₀ y) → ∀ z y,
      D.SchemesCurvesNs116 (a.sumDef_266 z) (IsCombinatoricsGraphExistsPred D.y₀ (G (z', ξ))) y ↔ IsTensorLiouvilleMemPred2 D (G (z + z', ξ)) D.y₀ y := fun z' ξ h z y =>
    ad z z' ξ ▸ core_arithmetic_eq_lem_9512 artinGaloisDef_260 mvpoly_poly_coeff_le_lem_62 (ga _) (combinatorics_graph_eq_lem_30 h) (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a z)
  have matrix_linear_le_lem_84 : IsOpen {p | ∃ y, IsTensorLiouvilleMemPred2 D (G p) D.y₀ y} := isOpen_iff_mem_nhds.2 fun p ⟨y, t⟩ =>
    (polynomial_rings_eq_lem_5700 artinGaloisDef_260 IsNormAbsLtPred mvpoly_poly_coeff_le_lem_62 (matrix_linear_eq_lem_6810 p) ga t).1.mono fun q h => ⟨_, h⟩
  obtain ⟨η, h1, val_fld_3528⟩ := ((((Continuous.tendsto' (f := fun (η : ℝ) (_ : Fin a.m) => -(I * η)) (by fun_prop) 0 0
    (by ext; simp)).eventually ((hK.image_of_continuousOn (c1.mono submoduleMatrixSubmoduleDef)).eventually_forall_of_forall_eventually
      (P := fun z ξ => ∃ y, IsTensorLiouvilleMemPred2 D (G (z, ξ)) D.y₀ y) (by
        rintro _ ⟨x, hx, rfl⟩
        exact matrix_linear_le_lem_84.mem_nhds ((a.pos 0 (fun _ => le_rfl) x (submoduleMatrixSubmoduleDef hx)).imp fun y =>
          (abs_exists_lem_148 x (submoduleMatrixSubmoduleDef hx) _ (c2 x (submoduleMatrixSubmoduleDef hx)).1.symm 0 y).1)))).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨c, hc⟩ : ∃ c : Fin a.m → ℂ, c = fun _ => -(I * η) := ⟨_, rfl⟩
  rw [← hc] at h1
  have ci : ∀ z : Fin a.m → ℂ, (∀ j, -η < (z j).im) → ∀ j, 0 ≤ ((z - c) j).im := fun z h j => by
    simp only [hc, Pi.sub_apply, sub_neg_eq_add, add_im, I_mul_im, ofReal_re]; linarith [h j]
  have h_step_hyp_61580 : IsOpen {ξ | ∃ y, IsTensorLiouvilleMemPred2 D (G (c, ξ)) D.y₀ y} := matrix_linear_le_lem_84.preimage (f := fun ξ => (c, ξ)) (by fun_prop)
  have ex : ∀ z : Fin a.m → ℂ, (∀ j, -η < (z j).im) → ∀ ξ, (∃ y, IsTensorLiouvilleMemPred2 D (G (c, ξ)) D.y₀ y) →
      ∃ y, IsTensorLiouvilleMemPred2 D (G (z, ξ)) D.y₀ y := fun z h ξ m => (a.pos _ (ci z h) _ (combinatorics_graph_eq_lem_30 m).1).imp fun y t => by
    simpa only [sub_add_cancel] using (sp c ξ m _ y).1 t
  have ideal_norm_ideal_iff_lem := fun p (h : ∃ y, IsTensorLiouvilleMemPred2 D (G p) D.y₀ y) => (cn D).1 _ (ga p) _ mvpoly_poly_coeff_le_lem_62 _ (combinatorics_graph_eq_lem_30 h)
  refine ⟨η, val_fld_3528, _, h_step_hyp_61580, h1, fun x hx m z hz => (ex z hz _ m).imp fun y => (abs_exists_lem_148 x hx _ (c2 x hx).1.symm z y).2,
    fun k f hf => ?_⟩
  obtain ⟨Θ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := ext M0 val_fld_3528 h_step_hyp_61580 (F := fun p => f (IsCombinatoricsGraphExistsPred D.y₀ (G p)) / D.detDef_26 (G p) D.y₀ ^ k) (fun z hz ξ m => by
      obtain ⟨m1, -, log_sum_prod_exists_lem⟩ := polynomial_rings_eq_lem_5700 artinGaloisDef_260 IsNormAbsLtPred mvpoly_poly_coeff_le_lem_62 (matrix_linear_eq_lem_6810 (z, ξ)) ga (combinatorics_graph_eq_lem_30 (ex z hz ξ m))
      exact (combinatorics_graph_eq_lem_4870 hf.1.1 (m1.mono fun q h => h.1) log_sum_prod_exists_lem).div (AnalyticAt.pow (combinatorics_graph_mem_lem_288 (matrix_linear_eq_lem_6810 (z, ξ)) D.y₀) k)
        (pow_ne_zero _ (ideal_norm_ideal_iff_lem _ (ex z hz ξ m)).1)) (fun z hz ξ m n => by
      obtain ⟨γ, g1, g2, coreArithmeticDef_2204⟩ := artinGaloisDef_1432 artinGaloisDef_260 a M n
      have t := combinatorics_graph_eq_lem_30 (ex z hz ξ m)
      have t' := (core_arithmetic_mem_lem_812 g2).2.2 _ t.1
      have n0 := ((cn D).1 _ (core_arithmetic_mem_lem_812 g2).1 _ t.1 _ t').1
      beta_reduce
      rw [ad, ← coreArithmeticDef_2204, card_exists_lem_116 artinGaloisDef_260 mvpoly_poly_coeff_le_lem_62 (matrix_linear_eq_lem_2506 (core_arithmetic_mem_lem_812 g2).1 (ga _)) ((core_arithmetic_eq_lem_9512 artinGaloisDef_260 mvpoly_poly_coeff_le_lem_62 (ga _) t (core_arithmetic_mem_lem_812 g2).1).1 t'),
        hf.2 γ g1 _ t.1, (ideal_norm_ideal_iff_lem _ (ex z hz ξ m)).2.1, mul_pow]
      exact mul_div_mul_left _ _ (pow_ne_zero _ n0)) fun ξ m => by
    have t1 : Tendsto (fun w => (c, w)) (𝓝 ξ) (𝓝 (c, ξ)) := Continuous.tendsto (by fun_prop) _
    obtain ⟨C, e, C0, hC⟩ := submodule_mem_lem_284 artinGaloisDef_260 a cn hf.1 k (‖IsCombinatoricsGraphExistsPred D.y₀ (G (c, ξ))‖ + 1)
    have ideal_zmod_eventually_lem := norm_pos_iff.2 (ideal_norm_ideal_iff_lem _ m).1
    refine ⟨C * (1 + ‖c‖) ^ e / (‖D.detDef_26 (G (c, ξ)) D.y₀‖ / 2) ^ k, e, ?_⟩
    filter_upwards [h_step_hyp_61580.mem_nhds m, (((polynomial_rings_eq_lem_5700 artinGaloisDef_260 IsNormAbsLtPred mvpoly_poly_coeff_le_lem_62 (matrix_linear_eq_lem_6810 (c, ξ)) ga (combinatorics_graph_eq_lem_30 m)).2.1.mono_right nhdsWithin_le_nhds).comp
      t1).norm.eventually_le_const (lt_add_one _), ((AnalyticAt.continuousAt (combinatorics_graph_mem_lem_288 (matrix_linear_eq_lem_6810 (c, ξ)) D.y₀)).tendsto.comp
        t1).norm.eventually_const_le (half_lt_self ideal_zmod_eventually_lem)] with w m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 z hz
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + c := ⟨_, (sub_add_cancel z c).symm⟩
    have := hC _ (combinatorics_graph_eq_lem_30 m1).1 log_sum_prod_exists_lem z' _ (by simpa only [add_sub_cancel_right] using ci _ hz)
      ((sp c w m1 z' _).2 (combinatorics_graph_eq_lem_30 (ex _ hz w m1)))
    have n1 : 1 + ‖z'‖ ≤ (1 + ‖c‖) * (1 + ‖z' + c‖) := by
      nlinarith [norm_le_add_norm_add z' c, mul_nonneg (norm_nonneg c) (norm_nonneg (z' + c))]
    rw [show D.detDef_26 (G (z' + c, w)) D.y₀ = _ by rw [ad, (ideal_norm_ideal_iff_lem _ m1).2.1], mul_pow, ← div_div, norm_div, norm_pow,
      div_mul_eq_mul_div, mul_assoc, ← mul_pow]
    exact div_le_div₀ (by positivity) (this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) n1 e) C0))
      (by positivity) (pow_le_pow_left₀ (by positivity) abelian_heights_eq_lem_2914 k)
  refine ⟨Θ, mvpoly_poly_eq_lem_1986, fun x hx m z y hz t => ?_, fun matrix_linear_eq_lem_2250 => polynomial_rings_eq_lem_3516 fun z hz ξ m j => ?_⟩
  · have t' := (abs_exists_lem_148 x hx _ (c2 x hx).1.symm z y).1 t
    rw [polynomial_rings_eq_lem_4406 z hz _ m, card_exists_lem_116 artinGaloisDef_260 mvpoly_poly_coeff_le_lem_62 (ga _) t', det_norm_eq_lem_22 _ x, show D.e2 (a.sumDef_266 z) * D.e2 (D.co D.y₀ x) =
      G (z, D.co D.y₀ x) by simp only [hG, (c2 x hx).1], div_mul_cancel₀ _ (pow_ne_zero _ (ideal_norm_ideal_iff_lem _ ⟨y, t'⟩).1)]
  · have m1 := ex z hz ξ m
    have := (matrix_linear_eq_lem_2250 a _ (combinatorics_graph_eq_lem_30 m1).1 j (fun t => IsCombinatoricsGraphExistsPred D.y₀ (G ((Pi.single j (I * t) : Fin a.m → ℂ) + z, ξ))) fun t ht => by
      obtain ⟨y, t'⟩ := a.pos (Pi.single j (I * t)) (fun i => by by_cases e : i = j <;> simp [e, ht]) _ (combinatorics_graph_eq_lem_30 m1).1
      exact (sp z ξ m1 (Pi.single j (I * t)) _).2 (combinatorics_graph_eq_lem_30 ⟨y, (sp z ξ m1 (Pi.single j (I * t)) y).1 t'⟩)).div_const
          (D.detDef_26 (G (z, ξ)) D.y₀ ^ k)
    rw [zero_div] at this
    exact this.congr fun t => by rw [div_div, ← mul_pow, ← (ideal_norm_ideal_iff_lem _ m1).2.1, ← ad]

theorem polynomial_rings_eq_lem_2496 (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (cn : IsDiffAbsExistsPred) : IsArtinGaloisEqPred1510 := by
  intro D k f linear_recurrence_eq_lem_476 ⟨C, hC⟩ a x hx j y hy
  obtain ⟨c1, -, -, c2, B, b, matrix_linear_eq_lem_12938, -⟩ := cn D
  obtain ⟨p, hp⟩ := witt_subspace_eq_of_mvpoly_poly_lem a (tensorKronecker D x) (Pi.single j 1) x
  have z0 : a.sumDef_266 0 = 0 := by simp [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266]
  have d : 0 < p.degree := not_le.1 fun h => by
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : IsPolynomialRingsEqPred490 D.n ℝ, v = fun i => (a.N j i : ℝ) := ⟨_, rfl⟩
    have fix : ∀ s : ℝ, x = (1 + s • ad D.L ℝ v + (2⁻¹ * s ^ 2) • ad D.L ℝ v ^ 2) *ᵥ x := fun s => by
      obtain ⟨y, t⟩ := a.pos ((s : ℂ) • Pi.single j 1) (fun i => by by_cases e : i = j <;> simp [e]) x hx
      have e1 := norm_eq_lem_106 artinGaloisDef_260 a cn hx t
      have e2 : ‖p.eval (s : ℂ)‖ = ‖p.eval 0‖ := by rw [Polynomial.eq_C_of_degree_le_zero h]; simp
      rw [show -star ((s : ℂ) • Pi.single j 1 : Fin a.m → ℂ) + (s : ℂ) • Pi.single j 1 = 0 by
        ext i; by_cases e : i = j <;> simp [e], z0, core_arithmetic_eq_lem_1408, mul_one, ← matrixMatrixDef_4] at e1
      rw [hp, hp, zero_smul, z0, core_arithmetic_eq_lem_1408, mul_one, ← matrixMatrixDef_4, (c1 _ (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _) x hx y t).2.1, norm_mul] at e2
      obtain rfl : x = y := by_contra fun c => (c2 x hx y t.1 c).ne (mul_left_cancel₀ (matrix_linear_eq_lem_12938 x hx).1.ne' (by
        linear_combination (‖D.detDef_26 (tensorKronecker D x) y‖ ^ 2) * e1 - matrixMatrixDef_4 D y * (matrixMatrixDef_4 D x + ‖D.detDef_26 (tensorKronecker D x) y‖ *
          ‖D.detDef_26 (D.e2 (a.sumDef_266 ((s : ℂ) • Pi.single j 1))) x‖) * e2))
      refine combinatorics_graph_eq_lem_2154 (show IsTensorLiouvilleMemPred2 D (ofRealHom.mapMatrix _) x x from ?_)
      convert (show IsTensorLiouvilleMemPred2 D (D.e2 (a.sumDef_266 ((s : ℂ) • Pi.single j 1))) x x from t) using 1
      rw [show a.sumDef_266 ((s : ℂ) • Pi.single j 1) = (s : ℂ) • mvpoly_poly_eq_lem_10 v by
        rw [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), core_arithmetic_eq_lem_15176]; ext i; simp [mvpoly_poly_eq_lem_10], PolynomialRingsNs280.e2, L.matrix_linear_eq_zero_lem_1314, smul_pow,
        show ad D.L ℂ (mvpoly_poly_eq_lem_10 v) = ofRealHom.mapMatrix (ad D.L ℝ v) from N.CoreArithmeticNs322.matrix_eq_lem_994 v, ← map_pow, map_add, map_add, map_one]
      congr 1
      · congr 1; ext; simp
      · ext; simp [mul_assoc]
    have h1 := fix 1
    have h2 := fix (-1)
    simp only [add_mulVec, smul_mulVec, one_mulVec] at h1 h2
    have h3 : ad D.L ℝ x *ᵥ v = 0 := by
      rw [L.matrix_eq_lem_1910, neg_eq_zero]; linear_combination (norm := module) (2⁻¹ : ℝ) • h2 - (2⁻¹ : ℝ) • h1
    have h4 := (P.IsConvexMeasureExistsPred2 hx).2.dotProduct_mulVec_pos (x := v) fun e => a.ind.ne_zero j (funext fun i =>
      Int.cast_eq_zero.1 (congrFun (core_arithmetic_eq_lem_15176.symm.trans e) i))
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h3,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, L.matrix_linear_eq_lem_12614, (isNilpotent_trace_of_isNilpotent ⟨2, by
        rw [sq, ← mul_assoc, core_arithmetic_eq_lem_15176, matrix_eq_lem_2770, ← map_mul, ← map_mul, (a.polynomialRingsDef_124 j j j).2, map_zero, zero_mul]⟩).eq_zero,
      neg_zero] at h4
    exact lt_irrefl _ h4
  have t1 : Tendsto (fun t : ℝ => ‖p.eval (2 * I * t)‖ ^ k) atTop atTop := (tendsto_pow_atTop linear_recurrence_eq_lem_476.ne').comp
    (p.tendsto_norm_atTop d (by
      simp only [norm_mul, norm_I, norm_real, mul_one]
      exact tendsto_norm_atTop_atTop.const_mul_atTop (by simp)))
  refine squeeze_zero_norm' (a := fun t : ℝ => √(C / ‖p.eval (2 * I * t)‖ ^ k)) ?_ (by
    simpa only [Real.sqrt_zero] using ((tendsto_const_nhds (x := C)).div_atTop t1).sqrt)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have e := norm_eq_lem_106 artinGaloisDef_260 a cn hx (hy t ht)
  have matrixLinearDef_936 := (matrix_linear_eq_lem_12938 _ (hy t ht).1).1
  rw [show -star (Pi.single j (I * t) : Fin a.m → ℂ) + Pi.single j (I * t) = (2 * I * t) • Pi.single j 1 by
    ext i; by_cases e : i = j <;> simp [e]; ring, ← hp] at e
  refine Real.le_sqrt_of_sq_le ?_
  rw [← e, norm_div, norm_pow, div_pow, mul_pow, pow_right_comm, ← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (pow_pos matrixLinearDef_936 k)).2 (hC _ (hy t ht).1)) (pow_nonneg (sq_nonneg _) _)

end PureShimura.CombinatoricsGraphNs1064.Y
