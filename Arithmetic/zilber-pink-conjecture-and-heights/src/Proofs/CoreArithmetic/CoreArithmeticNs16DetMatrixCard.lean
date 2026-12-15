import Proofs.MatrixLinear.CoreArithmeticNs16TensorLiouville228

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.CoreArithmeticNs16
open PureShimura PureShimura.PolynomialRingsNs280 PureShimura.MatrixLinearNs826 PureShimura.MatrixLinearNs826.CoreArithmeticNs1408 Matrix Complex Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 CoreArithmeticNs1730)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)

section
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} (H : PolynomialRingsNs2228) {k w r M : ℕ} {θ θ' θ₂ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {ψ ψ₂ : IsPolynomialRingsEqPred490 D.n ℝ → IsPolynomialRingsEqPred490 D.n ℝ} {J J₂ f f' : IsMatrixDetPrimeExistsPred2 D}
  {x y : IsPolynomialRingsEqPred490 D.n ℝ} {z z' : ℂ × IsPolynomialRingsEqPred490 D.n ℂ} {ξ : IsPolynomialRingsEqPred490 D.n ℂ} {d d₂ : CoreArithmeticNs3204 D} {g e : CoreArithmeticNs1920 D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : matrixLinearDef_768 D.n}
include H
variable (B : ComplexAnalyticNs18 3 k θ)
include B
theorem det_prop_of_matrix_card_lem_6 (matrix_linear_eq_lem_2184 : IsSubmoduleEqZeroPred6 D e) (S : IsArtinGaloisExistsPred446 d.σ θ) (hx : x ∈ D.X) (h : ∀ v, CoreArithmeticNs170 K k θ x (D.pm x *ᵥ v) d.σ) (j : K.CombinatoricsGraphNs80 d k θ θ') (l : PolynomialRingsNs2010 K k θ θ' ψ J d.y') :
    ∃ a, ArtinGaloisNs1958 K k θ θ d.σ (ψ d.y') a ∧ ∀ w f f', IsMatrixLinearEventuallyPred26 D f' (ψ d.y') → K.J d w f (matrix_det_eq_lem w ψ J f') → K.J a w f f' := by
  obtain ⟨c, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := matrix_linear_eq_lem_8182 H d matrix_linear_eq_lem_2184 B l ((core_arithmetic_ne_zero_lem_536 H three_pos dvd_rfl B d.ok.1).val_lt_lem_128 H j) (all H B S matrix_linear_eq_lem_2184 hx hx h j l)
  obtain ⟨a, a1, -, a3, -, -, -, polynomial_rings_le_lem_1128⟩ := (H.det_deriv_eq_lem_6 D K d).2.2.2.2.2.2.2.1 c c2
  have := fun w f f' o j => polynomial_rings_le_lem_1128 w f _ f' j (combinatoricsGraphDef_634 w f' o)
  exact ⟨a, ⟨by rw [a1, c1]; rfl, a3.trans matrix_linear_eq_lem_12938, fun i => this _ _ _ (matrix_linear_exists_lem_6 H B l.convex_measure_mem_lem_12 i) (((artinGaloisDef_1574 H (j i)).2.2 _).2 (l.mvpolyPolyDef_720 i))⟩, this⟩
theorem norm_sum_ne_zero_lem {α β} {a : ℕ} {t : ℂ} (a0 : 0 < a) (q : CoreArithmeticNs1730 D (submoduleMatrixMatrixDef_2 α)) (p : CoreArithmeticNs1730 D g) (b : CoreArithmeticNs1730 D β) (mvpoly_poly_eq_lem_1986 : β *ᵥ D.y₀ = D.y₀) (s : submoduleMatrixMatrixDef_2 α * g = g * β)
    (l1 : ∀ u a, IsMatrixLinearEventuallyPred26 D u D.y₀ → u D.y₀ ≠ 0 → (∀ᶠ y in 𝓝[D.X] D.y₀, u (β *ᵥ y) = a * u y) → ∀ᶠ y in 𝓝[D.X] D.y₀, u y = u D.y₀)
    (sqrtNormIntegralDef : ∀ φ : _ → IsPolynomialRingsEqPred490 D.n ℝ, (∀ i, IsMatrixLinearEventuallyPred26 D (fun y => K.cd (φ y) i) D.y₀) → (∀ᶠ y in 𝓝[D.X] D.y₀, φ y ∈ D.X ∧ φ (β *ᵥ y) = β *ᵥ φ y) →
      ∃ L : IsPolynomialRingsEqPred490 K.N ℂ →L[ℂ] IsPolynomialRingsEqPred490 K.N ℂ, ∀ᶠ y in 𝓝[D.X] D.y₀, K.cd (φ y) = L (K.cd y)) (d : CoreArithmeticNs3204 D) (l : PolynomialRingsNs2010 K k θ θ' ψ J D.y₀) (i : PolynomialRingsNs468 K k θ' D.y₀ 1)
    (e : ψ D.y₀ = g *ᵥ D.y₀) (h : ∀ᶠ y in 𝓝[D.X] D.y₀, ∀ I : Fin a → Fin r, ∏ m, idealIdealDef D β k (θ' · (I m)) y =
      t * ∏ m, matrix_det_eq_lem k ψ J (idealIdealDef D (submoduleMatrixMatrixDef_2 α) k (θ · (I m))) y) (v) : ∃ z, PolynomialRingsNs782 K k θ θ' ψ J D.y₀ z (D.pm (g *ᵥ D.y₀) *ᵥ v) := by
  obtain ⟨_, o, -⟩ := B.1
  obtain ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := (H.mvpolyPolyIdealDef_138 D K 3 k r θ three_pos dvd_rfl B _ l.convex_measure_mem_lem_12).2.1
  obtain ⟨J', l', e'⟩ := l.matrix_linear_eq_lem_120 H d p
  have T := mvpoly_poly_eq_lem_1986 ▸ tendsto_eq_lem_388 b mvpoly_poly_coeff_le_lem_62
  have j := fun {g} (a : CoreArithmeticNs1730 D g) {y} (m : y ∈ D.X) => pow_ne_zero k (MatrixLinearNs826.K.IsAbsPropPred42 H.cn a m).1
  have f : submoduleMatrixMatrixDef_2 α *ᵥ ψ D.y₀ = ψ D.y₀ := by rw [e, mulVec_mulVec, s, ← mulVec_mulVec, mvpoly_poly_eq_lem_1986]
  have c : ∀ᶠ y in 𝓝[D.X] D.y₀, g⁻¹ *ᵥ ψ (β *ᵥ y) = β *ᵥ g⁻¹ *ᵥ ψ y := by
    filter_upwards [h, l.sum_ne_zero_of_abs_lem H, T.eventually (l.sum_ne_zero_of_abs_lem H), T (l.convexMeasureDef_2 H matrix_linear_le_lem_2040), l.convexMeasureDef_2 H (tendsto_eq_lem_388 q l.convex_measure_mem_lem_12 (f.symm ▸ matrix_linear_le_lem_2040 :))] with y core_arithmetic_le_lem_1694 y2 h_val_hyp_172 IsWittSubspaceLtPred50 h_eventually_hyp_96
    have u : ConvexMeasureNs1122 (θ (ψ (β *ᵥ y))) fun i => idealIdealDef D β k (θ' · i) y := core_arithmetic_exists_lem_256 h_val_hyp_172.matrix_linear_eq_of_matrix_lem_4 ⟨_, inv_ne_zero (j b y2.m), funext fun i => div_eq_inv_mul _ _⟩
    rw [polynomial_rings_le_lem_1078 _ IsWittSubspaceLtPred50 _ h_eventually_hyp_96 (core_arithmetic_exists_lem_256 u (core_arithmetic_eq_lem_320 (core_arithmetic_exists_lem_256 ⟨_, div_ne_zero (pow_ne_zero k y2.n) (j q y2.convex_measure_mem_lem_12), funext fun i => by
      simp only [matrix_det_eq_lem, idealIdealDef, Pi.smul_apply, smul_eq_mul]; ring⟩ (polynomial_rings_eq_of_prod_lem (a := fun i => matrix_det_eq_lem k ψ J (idealIdealDef D (submoduleMatrixMatrixDef_2 α) k (θ · i)) y) a0
        (u.elim fun s w => w.2 ▸ smul_ne_zero w.1 (o.model.ne _ h_val_hyp_172.convex_measure_mem_lem_12)) core_arithmetic_le_lem_1694)))), mulVec_mulVec, mulVec_mulVec,
      ← mul_nonsing_inv_cancel_right g (submoduleMatrixMatrixDef_2 α) p.1.1, s, mul_assoc g, nonsing_inv_mul_cancel_left _ _ p.1.1]
  obtain ⟨L, hL⟩ := sqrtNormIntegralDef _ l'.p ((l'.e.and c).mono fun _ m => ⟨m.1.1, m.2⟩)
  have linearRecurrenceDef_38 := ((H.it D _).2.1 _ mvpoly_poly_coeff_le_lem_62 l'.j).1
  have c' : ∀ᶠ y in 𝓝[D.X] D.y₀, J' y = J' D.y₀ := matrix_linear_exists_of_poly_lem (mul_pos B.2.1 a0) linearRecurrenceDef_38 (l1 (J' ^ (k * a)) t ((core_arithmetic_iff_lem_150 K mvpoly_poly_coeff_le_lem_62).2
    (((core_arithmetic_iff_lem_150 K mvpoly_poly_coeff_le_lem_62).1 l'.j).pow _)) (pow_ne_zero _ l'.n) (by
      filter_upwards [h, e', l'.sum_ne_zero_of_abs_lem H, T.eventually l'.e, c] with y core_arithmetic_le_lem_1694 y2 h_val_hyp_172 IsWittSubspaceLtPred50 h_eventually_hyp_96
      obtain ⟨i, n⟩ := Function.ne_iff.1 (o.model.ne _ (p.2 _ (b.2 _ h_val_hyp_172.convex_measure_mem_lem_12)))
      have g1 := fun y => SchemesCurvesNs.MatrixLinearNs1944.det_eq_lem_288 (y := y) H.ch (core_arithmetic_mem_lem_1164 b.1).2 ((PureShimura.L.matrix_linear_eq_of_matrix_lem_1158 β _).symm.trans (congrArg mvpoly_poly_eq_lem_10 mvpoly_poly_eq_lem_1986))
      have := core_arithmetic_le_lem_1694 fun _ => i
      rw [Fin.prod_const, Fin.prod_const, y2, matrix_det_eq_lem, MatrixLinearNs826.K.matrix_eq_lem_2272 H.cn _ p h_val_hyp_172.convex_measure_mem_lem_12, s, ← MatrixLinearNs826.K.matrix_eq_lem_2272 H.cn _ b h_val_hyp_172.convex_measure_mem_lem_12, idealIdealDef, IsWittSubspaceLtPred50.2, h_eventually_hyp_96, idealIdealDef,
        (g1 _ h_val_hyp_172.convex_measure_mem_lem_12).trans (g1 _ h_val_hyp_172.m).symm, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_pow, mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul] at this
      exact mul_right_cancel₀ (pow_ne_zero _ (div_ne_zero (div_ne_zero n (j p (b.2 _ h_val_hyp_172.convex_measure_mem_lem_12))) (j b h_val_hyp_172.m))) this))
  have E : ∀ w i, ∀ᶠ y in 𝓝[D.X] D.y₀, idealDerivDef_2 K k (θ' · i) (0, K.B *ᵥ w) y = J' y ^ k * idealDerivDef_2 K k (idealIdealDef D g k (θ · i)) (0, K.B *ᵥ L w) (g⁻¹ *ᵥ ψ y) :=
    fun w i => by
      filter_upwards [eventually_eventually_nhdsWithin.2 (hL.and (c'.and l'.e)), l'.sum_ne_zero_of_abs_lem H, c', hL] with y core_arithmetic_le_lem_1694 y2 h_val_hyp_172 IsWittSubspaceLtPred50
      have a := polynomial_rings_eq_lem_1150 K (k := k) y2.convex_measure_mem_lem_12 (complex_analytic_eq_lem_1024 (k := k) H d K p y2.convex_measure_mem_lem_12 (matrix_linear_exists_lem_6 H B (p.2 _ y2.convex_measure_mem_lem_12) i)) 1
      have : K.hat k (θ' · i) =ᶠ[𝓝 (1, K.cd y)] J' D.y₀ ^ k • K.hat k (idealIdealDef D g k (θ · i)) ∘ (ContinuousLinearMap.id ℂ ℂ).prodMap L := by
        filter_upwards [(artin_galois_prop_lem_2418 y2.m 1).eventually core_arithmetic_le_lem_1694, (continuous_snd.tendsto (1, K.cd y)).eventually (K.op.1.mem_nhds (K.bij.2 y y2.m).1)]
          with u m m'
        have := polynomial_rings_eq_lem_2194 (K := K) (k := k) (s := u.1) (f := idealIdealDef D g k (θ · i)) m.2.2.1
        rw [m.1, (K.bij.1 _ m').2] at this
        exact .trans (by rw [CoreArithmeticNs812.hat, m.2.2.2, m.2.1]; exact mul_left_comm _ _ _) (congrArg (_ * ·) this).symm
      rw [IsWittSubspaceLtPred50] at a
      simp only [idealDerivDef_2, val_iff_lem_160, diff_deriv_eq_zero_lem_2, mul_zero, h_val_hyp_172, IsWittSubspaceLtPred50, this.fderiv_eq]
      rw [((a.differentiableAt.hasFDerivAt.comp (1, K.cd y) ((ContinuousLinearMap.id ℂ ℂ).prodMap L).hasFDerivAt).const_smul _).fderiv]
      rfl
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero L.toLinearMap).2 fun w (z : L w = 0) =>
    congrArg Prod.snd (i (0, w) fun m => by
      simpa only [idealDerivDef_2, val_iff_lem_160, diff_deriv_eq_zero_lem_2, mul_zero, z, Prod.mk_zero_zero, map_zero] using (E w m).self_of_nhdsWithin mvpoly_poly_coeff_le_lem_62)) (polynomial_rings_exists_lem_10 K (g⁻¹.map ofReal *ᵥ v))
  refine ⟨_, fun m => ((E w m).and (e'.and l'.e)).mono fun y u => u.1.trans ?_⟩
  rw [u.2.1, polynomial_rings_eq_lem_4318 H p u.2.2.1 (matrix_linear_exists_lem_6 H B (p.2 _ u.2.2.1) m), show L w = _ from hw, core_arithmetic_eq_lem_22218, mulVec_mulVec _ (g.map ofReal),
    (SchemesCurvesNs.MatrixLinearNs1944.matrix_linear_eq_lem_6248 (core_arithmetic_mem_lem_1164 p.1).2 (PureShimura.L.matrix_linear_eq_of_matrix_lem_1158 g _).symm).1, mulVec_mulVec v, mul_assoc, torusFourierDef p, mul_one, matrix_det_eq_lem]
omit B in
theorem core_arithmetic_eq_lem_18438 : IsExpExistsPred2 := fun D K k r θ B σ e α N a r' η c hc n matrix_linear_eq_lem_2184 MatrixLinearNs996 MatrixLinearNs1366 B' h_step_hyp_15034 sc p S p1 p2 => by
  have a0 := Nat.pos_of_mul_pos_left B'.2.1
  obtain ⟨_, o, -⟩ := B.1
  obtain ⟨_, o', -⟩ := B'.1
  have q := MatrixLinearNs826.K.matrix_linear_mem_lem_54 n.1.1
  have f : submoduleMatrixMatrixDef_2 α *ᵥ c = c := n.2.2.1
  obtain ⟨g, β, polynomial_rings_eq_lem_3886, b, rfl, mvpoly_poly_eq_lem_1986, s, l1, sqrtNormIntegralDef⟩ := convexMeasureDef_36 H K hc n
  have h_le_hyp_4760 := ((H.cn D).2.1 g polynomial_rings_eq_lem_3886).1
  have i : g⁻¹ *ᵥ g *ᵥ D.y₀ = D.y₀ := by rw [mulVec_mulVec, nonsing_inv_mul g polynomial_rings_eq_lem_3886.1.1, one_mulVec]
  let d : CoreArithmeticNs3204 D := ⟨σ, _, _, _, 1, hc, mvpoly_poly_coeff_le_lem_62, core_arithmetic_mem_lem_1164 h_le_hyp_4760.1, one_ne_zero, by
    have : ∀ i j, σ (D.artinGaloisDef_152 (g *ᵥ D.y₀) i j) = D.artinGaloisDef_152 (g *ᵥ D.y₀) i j := fun i j => by simp [PolynomialRingsNs280.artinGaloisDef_152, ad, Matrix.sum_apply, mvpoly_poly_eq_lem_10, sc]
    rw [show (D.mvpoly_poly_coeff_ne_zero_lem _).map σ = D.mvpoly_poly_coeff_ne_zero_lem (g *ᵥ D.y₀) from Matrix.ext fun i j => by simp [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, sq, mul_apply, this, h_step_hyp_15034, map_ofNat],
      ← (SchemesCurvesNs.MatrixLinearNs1944.matrix_linear_eq_lem_6248 (core_arithmetic_mem_lem_1164 h_le_hyp_4760.1).2 ((PureShimura.L.matrix_linear_eq_of_matrix_lem_1158 _ _).symm.trans (congrArg mvpoly_poly_eq_lem_10 i))).2, mul_assoc, ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_eq_zero_lem_112 (CombinatoricsGraphNs1064.P.IsConvexMeasureExistsPred2 hc)]⟩
  have pp := fun x m y m' => matrix_linear_prop_lem_1574 (x := x) (y := y) a0 p1 m m' (o.model.ne x m)
  have S' : IsArtinGaloisExistsPred446 d.σ θ := fun y m => (S y m).imp (.imp fun x u => ⟨u.1, pp x u.1 y m u.2⟩) (.imp fun x u => ⟨u.1, pp y m x u.1 u.2⟩)
  obtain ⟨θ', ψ, J, j, l, e1⟩ := IsSumPrimeExistsPred2 (K := K) H B (mul_one k).symm three_pos dvd_rfl B S' hc (pp _ hc _ hc p)
  obtain ⟨η', ψ', J', j', l', e2⟩ := IsSumPrimeExistsPred2 (K := K) (d := d) H B rfl MatrixLinearNs996 MatrixLinearNs1366 B' S hc p
  obtain ⟨t, t0, u⟩ := core_arithmetic_eq_lem_14846 H j' l'.e p1
  rw [mul_one] at u
  obtain ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := (H.mvpolyPolyIdealDef_138 D K 3 k r θ three_pos dvd_rfl B _ hc).2.1
  have c1 : ∀ᶠ y in 𝓝[D.X] d.y', ψ y ∈ D.X ∧ η' y = (J y ^ (k * a) * t⁻¹) • η (ψ y) := by
    filter_upwards [l.sum_ne_zero_of_abs_lem H, l'.e, eventually_all.2 fun I => ((artinGaloisDef_1574 H (mvpoly_poly_eventually_lem_24 j I)).2.2 _).1 (u I), l.convexMeasureDef_2 H (e1.symm ▸ matrix_linear_le_lem_2040 :),
      l'.convexMeasureDef_2 H (e2.symm ▸ matrix_linear_le_lem_2040 :)] with y core_arithmetic_le_lem_1694 y2 h_val_hyp_172 IsWittSubspaceLtPred50 h_eventually_hyp_96
    have n := o.model.ne _ core_arithmetic_le_lem_1694.convex_measure_mem_lem_12
    have h := (core_arithmetic_le_lem_1694.e.self_of_nhdsWithin core_arithmetic_le_lem_1694.m).2
    have r := polynomial_rings_le_lem_1078 _ h_eventually_hyp_96 _ IsWittSubspaceLtPred50 (core_arithmetic_exists_lem_256 (polynomial_rings_eq_of_prod_lem a0 (h ▸ smul_ne_zero (pow_ne_zero k core_arithmetic_le_lem_1694.n) n) h_val_hyp_172) (core_arithmetic_eq_lem_320 core_arithmetic_le_lem_1694.matrix_linear_eq_of_matrix_lem_4))
    obtain ⟨i, n⟩ := Function.ne_iff.1 n
    have := h_val_hyp_172 fun _ => i
    simp only [prodDef_104, Fin.prod_const, h, r, Pi.smul_apply, smul_eq_mul, mul_pow, ← pow_mul, mul_one] at this
    exact ⟨core_arithmetic_le_lem_1694.convex_measure_mem_lem_12, by rw [mul_right_cancel₀ (pow_ne_zero a n) this, mul_comm t, mul_inv_cancel_right₀ t0, y2.2, r]⟩
  obtain ⟨t', -, u'⟩ := core_arithmetic_eq_lem_14846 H j' c1 p2
  rw [mul_one] at u'
  obtain ⟨m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106⟩ := core_arithmetic_eq_of_matrix_lem_504 (K := K) H d q hc
  obtain ⟨n, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := core_arithmetic_eq_of_matrix_lem_504 (K := K) H d b mvpoly_poly_coeff_le_lem_62
  obtain ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, -, core_arithmetic_le_lem_2382⟩ := (H.det_deriv_eq_lem_6 D K n).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, matrix_linear_le_lem_1238, -, -, primeSpectrumIdealPrimeDef_4⟩ := (H.det_deriv_eq_lem_6 D K m).2.2.2.2.2.2.2.1 d (abelian_heights_eq_lem_2914.trans f).symm
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, -, -, h_le_hyp_11112⟩ := (H.det_deriv_eq_lem_6 D K v).2.2.2.2.2.2.2.1 x (core_arithmetic_le_lem_5742.trans ((convexMeasureDef_106.trans mvpoly_poly_eq_lem_1986).trans v3.symm))
  have core_arithmetic_eq_lem_9840 : K.CombinatoricsGraphNs80 d k (polynomialRingsDef_184 D α k θ) fun y i => (w.s / d.s) ^ k * idealIdealDef D β k (θ' · i) y := fun i => statement_type_bridge H (by rw [abelianHeightsDef_260, v1, x1, m1, n1]; rfl)
    (complexAnalyticDef_38.trans (v2.trans log_sum_prod_exists_lem)) (complexAnalyticDef_128.trans (core_arithmetic_le_lem_5916.trans polynomial_rings_not_lem_24)) (by
      rw [complexAnalyticDef_66, core_arithmetic_le_lem_306, matrix_linear_le_lem_1238, x1, n1, polynomial_rings_le_lem_1608, val_fld_1812, show ((submoduleMatrixMatrixDef_2 α).map ofReal).map d.σ = (submoduleMatrixMatrixDef_2 α).map ofReal from Matrix.ext fun i j => by simp [submoduleMatrixMatrixDef_2]]
      refine (congrArg ((β.map ofReal)⁻¹ * ·) ?_).trans (nonsing_inv_mul_cancel_left _ _ (core_arithmetic_mem_lem_1164 b.1).1)
      change g⁻¹.map ofReal * (submoduleMatrixMatrixDef_2 α).map ofReal = _ * g⁻¹.map ofReal
      rw [← sum_iff_lem, ← sum_iff_lem, ← mul_nonsing_inv_cancel_right g (submoduleMatrixMatrixDef_2 α) polynomial_rings_eq_lem_3886.1.1, s, mul_assoc g, nonsing_inv_mul_cancel_left _ _ polynomial_rings_eq_lem_3886.1.1])
    (h_le_hyp_11112 _ _ _ _ (primeSpectrumIdealPrimeDef_4 _ _ _ _ (val_fld_5106 k _ (matrix_linear_exists_lem_6 H B (q.2 _ hc) i)) (j i)) ((core_arithmetic_le_lem_2382 _ _ _).1 (polynomial_rings_le_lem_1756 k _ ((congrArg _ mvpoly_poly_eq_lem_1986).mpr (artinGaloisDef_1574 H (j i)).2.1))))
  have s0 := div_ne_zero w.ok.2.2.2.1 d.ok.2.2.2.1
  have P : ∀ v, CoreArithmeticNs170 K k θ _ (D.pm _ *ᵥ v) σ := fun v => (norm_sum_ne_zero_lem H B (t := t' * t⁻¹ / ((w.s / d.s) ^ k) ^ a) a0 q polynomial_rings_eq_lem_3886 b mvpoly_poly_eq_lem_1986 s l1 sqrtNormIntegralDef d l
    ((core_arithmetic_ne_zero_lem_536 H three_pos dvd_rfl B hc).val_lt_lem_128 H j) e1 ((eventually_all.2 fun I => ((artinGaloisDef_1574 H (mvpoly_poly_eventually_lem_24 core_arithmetic_eq_lem_9840 I)).2.2 _).1 (u' I)).mono fun y h I => by
      have := h I
      simp only [prodDef_104, polynomialRingsDef_184, matrix_det_eq_lem, Finset.prod_mul_distrib, Fin.prod_const] at this ⊢
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ s0)), mul_comm, this]
      ring) v).elim fun z h => ⟨d, _, _, _, z, rfl, j, l, e1, h⟩
  obtain ⟨x₀, ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩, IsWittSubspaceLtPred50⟩ := det_prop_of_matrix_card_lem_6 H B matrix_linear_eq_lem_2184 S' hc P j l
  have hη := fun x m i => matrix_linear_prop_lem_1250 (artin_galois_prop_lem_1672 H (x := x) (B'.2.2.1 i).1 m) t⁻¹
  obtain ⟨f', f1, f2⟩ := H.mvpoly_poly_le_of_submodule_lem D K _ _ _ B x₀ θ _ _ (fun _ => a) (fun i => (η · i)) MatrixLinearNs1220.polynomial_rings_ne_zero_lem_456 (H.poly_prop_of_coeff_lem_4 D _ mvpoly_poly_coeff_le_lem_62).2.1 (fun x m => by
    obtain ⟨c, _, _, _, s, j, l, rfl⟩ := tot_deg_le_lem_164 (K := K) H B S' m
    exact core_arithmetic_le_lem_1694.trans s.symm ▸ (det_prop_of_matrix_card_lem_6 H B matrix_linear_eq_lem_2184 (s ▸ S') hc (s ▸ P) j l).imp fun _ => And.left) x₀.ok.2.1 h_val_hyp_172
    fun i => (MatrixLinearNs1220.artinGaloisDef_56 H.cn H.polynomialRingsDef_692 H.primeDef_258 MatrixLinearNs996 (B'.2.2.1 i) (one_mem _)).2
  have R : ∀ x ∈ D.X, ∃ c : CoreArithmeticNs3204 D, c.σ = σ ∧ c.y' = x ∧ K.CombinatoricsGraphNs80 c k θ θ ∧ K.CombinatoricsGraphNs80 c (k * a) η (t⁻¹ • η) := fun x m => (f2 x m).imp fun c z =>
    ⟨z.1.1.trans core_arithmetic_le_lem_1694, z.1.2.1, z.1.2.2, fun i => MatrixLinearNs1220.matrix_linear_eq_lem_4650 H.det_deriv_eq_lem_6 (z.2 i) (fun _ _ => rfl) ((H.it D _).2.2 _ _ MatrixLinearNs1220.polynomial_rings_ne_zero_lem_456
      isPreconnected_connectedComponentIn (fun y m => ⟨(f2 y m).elim fun d z => z.1.2.1 ▸ (artinGaloisDef_1574 H (z.2 i)).2.1, hη y m i⟩) _ x₀.ok.2.1
        (((artinGaloisDef_1574 H (f1 i)).2.2 _).1 (IsWittSubspaceLtPred50 _ _ _ (hη _ l.convex_measure_mem_lem_12 i) (((artinGaloisDef_1574 H (j' i)).2.2 _).2 (c1.mono fun y m => (congrFun m.2 i).trans (mul_assoc _ _ _))))))⟩
  have t1 := inv_ne_zero t0
  refine fun y hy => ⟨?_, (R y hy).imp fun c z => ⟨z.1, z.2.1, z.2.2.1, _, t1, z.2.2.2⟩⟩
  obtain ⟨x, hx, z⟩ := (S y hy).1
  obtain ⟨c, rfl, rfl, c2, matrix_linear_eq_lem_12938⟩ := R x hx
  obtain ⟨δ, m, z⟩ := (o'.sep _ hy _ c.ok.1).1 (prod_ne_zero_lem_52 _ (core_arithmetic_exists_lem_256 z (core_arithmetic_exists_lem_256 ⟨_, t1, rfl⟩ (MatrixLinearNs1220.mvpoly_poly_eq_zero_lem_236 H.det_deriv_eq_lem_6 matrix_linear_eq_lem_12938))))
  obtain ⟨n, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := MatrixLinearNs1220.polynomial_rings_eq_lem_5700 (K := K) H.artinGaloisDef_132 H.det_deriv_eq_lem_6 c (MatrixLinearNs1220.core_arithmetic_le_lem_6248 MatrixLinearNs1366 m) hy
  obtain ⟨v, v1, v2, -, -, -, -, primeSpectrumIdealPrimeDef_4⟩ := (H.det_deriv_eq_lem_6 D K n).2.2.2.2.2.2.2.1 c (z.trans convexMeasureDef_106.symm)
  have := fun M k f f' (u : D.ArtinGaloisNs1316 M k f) (o : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) => primeSpectrumIdealPrimeDef_4 k f f f' (MatrixLinearNs1220.matrix_linear_eq_lem_4650 H.det_deriv_eq_lem_6 (polynomial_rings_le_lem_1608 k f (artin_galois_prop_lem_1672 H u.1 (z ▸ c.ok.1)))
    (fun _ => MatrixLinearNs1220.core_arithmetic_exists_lem_526 H.cn u o) fun _ _ => rfl)
  exact ⟨v, by rw [v1, n1]; rfl, v2.trans polynomial_rings_not_lem_24, fun i => this _ _ _ _ (B.2.2.1 i) (MatrixLinearNs1220.core_arithmetic_le_lem_6248 MatrixLinearNs1366 m) (c2 i), _, t1,
    fun i => this _ _ _ _ (B'.2.2.1 i) m (matrix_linear_eq_lem_12938 i)⟩
end

end PureShimuraBounds.PolynomialRingsNs1402.CoreArithmeticNs16
