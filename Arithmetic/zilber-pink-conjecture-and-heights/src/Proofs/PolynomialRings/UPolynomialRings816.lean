import Proofs.PolynomialRings.UDerivDerivEq
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740DetAbsLe
import Proofs.PolynomialRings.UPolynomialRingsNs986
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.U
open Matrix Filter Topology W.PolynomialRingsNs1122 PolynomialRingsNs1568.A
open MvPolynomial (eval X aeval)
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 absDef_314 matrixDef_106 IsPolynomialRingsExistsPred102 abelian_heights_eq_lem_1568 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 ConvexMeasureNs1122 MatrixLinearNs1568)
open W (artin_galois_iff_lem_86 SchemesCurvesNs450 IsPolynomialRingsNeZeroPred Int deriv_eq_zero_lem IsMatrixPrimeNormExistsPred4)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 IsAbsPropPred2)
open PolynomialRingsNs1568 (IsConvexMeasureExistsPred2 towerBound)
open PolynomialRingsNs1568.K (MatrixLinearNs1998)
open H (combinatorics_graph_le_lem_2564)
open MatrixLinearNs1676.MatrixLinearNs2118 (core_arithmetic_iff_lem_556 polynomial_rings_eq_lem_90)
theorem polynomial_rings_prop_lem_816 (poly_prop_of_coeff_lem_4 : PureShimuraBounds.CoreArithmeticNs3752.IsConvexMeasureEqPred2) (matrix_linear_exists_lem_470 : PureShimuraBounds.CoreArithmeticNs3752.IsArtinGaloisExistsPred504) (lw : PureShimuraBounds.CoreArithmeticNs3752.IsMatrixLinearExistsPred50) (fl : MatrixLinearNs2372.MvpolyPolyIdealStruct116) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) (mu : MatrixLinearNs656) (cont_eq_zero_lem : MatrixLinearNs2050) (norm_iff_lem_82 : MatrixLinearNs2556) (fg : MatrixLinearNs1676.IsNormExistsPred60)
    (matrixDetMatrixDef_20 : MatrixLinearNs2684) (bp : MatrixLinearNs288) (pr : IsCompactEventuallyPred) : PolynomialRingsNs986 := fun g => by
  obtain ⟨M₀, m0, lv⟩ := lw g
  obtain ⟨M₁, m1, mu⟩ := mu g
  obtain ⟨M₂, log_sum_prod_exists_lem, norm_iff_lem_82⟩ := norm_iff_lem_82 g
  refine ⟨M₀ * M₁ * M₂, by positivity, fun M M0 val_iff_lem_160 D r τ B q p b 𝒥 Γ Y d matrix_linear_eq_lem_4104 p0 s h mvpolyPolyDef_720 coreArithmeticDef_2492 L sp => ?_⟩
  have n0 : 0 < 3 * d := mul_pos three_pos sp.1
  have d0 := dvd_of_mul_right_dvd val_iff_lem_160
  replace norm_iff_lem_82 := norm_iff_lem_82 M M0 (dvd_of_mul_left_dvd val_iff_lem_160) D r τ B q
  obtain ⟨h_step_hyp_48706, L₀⟩ := lv M M0 (dvd_of_mul_right_dvd d0)
  obtain ⟨𝒯, L'⟩ := lv _ (mul_pos M0 n0) ((dvd_of_mul_right_dvd d0).mul_right _)
  obtain ⟨-, -, _, _, _, -, -, -, -, -, mvpoly_poly_eq_lem_1986⟩ := id L₀
  obtain ⟨-, -, _, _, _, -, -, -, -, -, polynomial_rings_eq_lem_4406⟩ := id L'
  obtain ⟨β, hβ⟩ := (matrix_linear_le_of_matrix_lem_2 D).1
  obtain ⟨cd, c⟩ := PolynomialRingsNs1568.K.ex matrix_linear_le_of_matrix_lem_2 hβ
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := core_arithmetic_mem_lem_1116 cont_eq_zero_lem s h (N := 3 * (2 * (M * (3 * d)) ^ 2)) (by positivity)
  have L₂ := core_arithmetic_eq_lem_19992 L L₁
  have mv : ∀ γ ∈ Γ ⊓ Γ₁, CombinatoricsGraphNs820 D p b τ 𝒥 (M * (3 * d)) γ := fun γ a => (u γ a.2).elim fun δ e => matrix_linear_prop_lem_2160 h mvpolyPolyDef_720 L' n0 coreArithmeticDef_2492 (L.1 a.1)
    (((MatrixLinearNs2372.core_arithmetic_le_lem_1154 g _ 𝒯 L').1 δ).1 ((mu _ (mul_pos M0 n0) ((dvd_of_mul_left_dvd d0).mul_right _)).2 δ fun i j =>
      (Int.natCast_dvd_natCast.2 (Dvd.intro_left 3 rfl)).trans (e.1 i j)))
    (fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro _ rfl)).trans (e.1 i j)) fun y m => e.2 y m.1
  have sz := fun x y => separable_eq_of_matrix_prod_lem h mvpolyPolyDef_720 L' n0 coreArithmeticDef_2492 (x := x) (y := y) L.1 (mul_comm d 3).dvd sp
  have polynomial_rings_eq_lem_3516 := fun k f (a : D.ArtinGaloisNs1316 3 (p * k) f) => (norm_iff_lem_82 p b 𝒥 s h mvpolyPolyDef_720).2 _ 1 k f ⟨le_rfl, by simp⟩ (core_arithmetic_iff_lem_556.2 a)
  have tendstoDef_18 := fun y => tendstoDef_18 h mvpolyPolyDef_720 (y := y)
  have fn := fun k f γ y (v : CombinatoricsGraphNs820 D p b τ 𝒥 (M * (3 * d)) γ) => v.polynomial_rings_eq_lem_74 h mvpolyPolyDef_720 (k := k) (f := f) (y := y) L.1
  have cardDef_58 : ∀ T ∈ 𝒯, ∀ ε > 0, ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * (3 * d)) (τ y)‖ ^ 4 ^ g ≤
      ‖eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * (3 * d)) (τ y)) (∏ i ∈ T, X i)‖ → ∃ y' ∈ K, ∃ γ ∈ Γ ⊓ Γ₁, y = arithmeticAction γ y' := fun T t ε e0 => by
    obtain ⟨K₀, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := MatrixLinearNs2372.core_arithmetic_eq_lem_2144 g _ 𝒯 L' ε e0
    obtain ⟨ρ, linear_recurrence_eq_lem_844⟩ := linear_recurrence_eq_lem_500.exists_bound_of_continuousOn (f := nu_2 M) (((((continuousOn_pi.2 fun i => (mvpoly_poly_eq_lem_1986.artin_galois_prop_lem_1672 i).continuousOn :
      ContinuousOn (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) (absDef_314 g)).norm.pow 2).pow 2).mul (continuous_id.matrix_map Complex.continuous_im).matrix_det.continuousOn).mono linear_recurrence_eq_lem_486)
    refine (compact_exists_of_norm_lem h mvpolyPolyDef_720 bp pr s c p0 L₂ polynomial_rings_eq_lem_3516 ρ).imp fun K => And.imp_right (And.imp_right fun a y m l => a y m ?_)
    obtain ⟨δ, -, σ, o, e⟩ := linear_recurrence_eq_lem_320 T t _ (core_arithmetic_eq_lem_3370 h m) (by simpa only [map_prod, MvPolynomial.eval_X, MatrixLinearNs2372.polynomial_rings_prop_of_mvpoly_poly_lem_412] using l)
    rw [e, norm_eq_lem_282 L₀ δ (linear_recurrence_eq_lem_486 o)]
    exact (le_abs_self _).trans (linear_recurrence_eq_lem_844 σ o)
  have hz : ∀ i, D.ComplexAnalyticNs154 fun y => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * (3 * d)) (τ y) i := fun i => core_arithmetic_mem_lem_718 h mvpolyPolyDef_720 (u := (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 _ · i)) (polynomial_rings_eq_lem_4406.artin_galois_prop_lem_1672 i)
  have nz : ∀ y ∈ D.X, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * (3 * d)) (τ y) ≠ 0 := fun y m => (MatrixLinearNs2372.core_arithmetic_le_lem_1154 g _ 𝒯 L').2.2.2.1 _ (core_arithmetic_eq_lem_3370 h m)
  have IsMvpolyPolyMvpolyLePred2 : ∀ y ∈ D.X, ∃ T ∈ 𝒯, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * (3 * d)) (τ y)) (∏ i ∈ T, X i) ≠ 0 := fun y m => by
    simpa only [map_prod, MvPolynomial.eval_X] using polynomial_rings_eq_lem_4406.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ (core_arithmetic_eq_lem_3370 h m)
  have hh : ∀ T ∈ 𝒯, (∏ i ∈ T, X i : MvPolynomial _ ℂ).IsHomogeneous (4 ^ g) := fun T t => by
    simpa [polynomial_rings_eq_lem_4406.card T t] using MvPolynomial.IsHomogeneous.prod T X (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X ℂ i
  have im := fun y m => (MatrixLinearNs2372.matrix_linear_eq_lem_8398 g _ 𝒯 L' _ _ _ _ _ (by rintro _ ⟨v, a, rfl⟩; exact core_arithmetic_eq_lem_3370 h (c.mem _ a).1)
    (schemes_curves_eventually_of_mvpoly_poly_lem h c (fun i j => core_arithmetic_mem_lem_718 h mvpolyPolyDef_720 (u := (· i j)) (by unfold MatrixLinearNs2372.IsDiffOnDiffMatrixMemPred; simp only [of_apply]; fun_prop)) (y := y) m)).2
  have polynomial_rings_eq_lem_2330 : ∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous (2 * b * j) → CoreArithmeticStepNs2 D (Γ ⊓ Γ₁) 1 (p * j) fun y =>
      𝒥 y ^ j * eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * (3 * d)) (τ y)) P := fun j P a => core_arithmetic_iff_lem_556.2 ⟨(norm_iff_lem_82 _ _ _ s h (matrix_linear_exists_lem_366 mvpolyPolyDef_720 j)).1 _ n0 P (mul_assoc 2 b j ▸ a),
    fun γ o y m => by
      obtain ⟨t, -, t1, t2⟩ := mv γ o y m
      beta_reduce
      rw [t1, PolynomialRingsNs1004.polynomial_rings_eq_of_mvpoly_poly_lem_856 a, pow_mul, pow_mul _ p, ← mul_assoc, ← mul_pow, t2, mul_pow, mul_assoc]⟩
  have it : ∀ k f, CoreArithmeticStepNs2 D Γ 1 (p * k) f → Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) fun y => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * (3 * d)) (τ y) :=
    fun k f a => artin_galois_eq_lem_492 (up n0) tendstoDef_18 (by
      simp only [matrix_linear_ne_zero_lem_802]
      exact (fg D _ _ p _ (absMeasurableDef D τ M b 𝒥) s L₂ p0 (fun i => by
        simpa only [mul_one, pow_one, map_pow, MvPolynomial.eval_X, matrix_linear_ne_zero_lem_802, absMeasurableDef] using polynomial_rings_eq_lem_2330 1 (X (up n0 i) ^ (2 * b * 1))
          (MvPolynomial.isHomogeneous_X_pow _ _)) polynomial_rings_eq_lem_3516).2 Γ Y k f L a)
  have ir := MatrixLinearNs1676.MatrixLinearNs2118.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_le_lem_6338 D
  obtain ⟨Δ, hd⟩ := matrix_linear_exists_of_mvpoly_poly_lem_44 matrixDetMatrixDef_20 s ir L₂ (mul_pos two_pos matrix_linear_eq_lem_4104) p0 hz (nz _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62) tendstoDef_18 polynomial_rings_eq_lem_2330
  intro z
  have mvpolyPolySuppDef_90 : ∀ {σ : Type} [Fintype σ] (w : σ → ℕ) (u : IsPolynomialRingsEqPred490 D.n ℝ → σ → ℂ) (ι : _ → σ), (∀ y, u y ∘ ι = z y) → (∀ o, D.ComplexAnalyticNs154 (u · o)) →
      IsDomain (PolynomialRingsNs1660 D.X w u) ∧ ContinuousOn u D.X ∧ ∀ y ∈ D.X, CoreArithmeticNs812 D.X u ι y fun v => IsConvexMeasureExistsPred2 D β (cd y + v) := fun w u ι e a =>
    ⟨mvpoly_poly_iff_lem_90 (fun _ _ P P' _ _ o => ir _ _ (PolynomialRingsNs1568.K.mvpoly_poly_tot_deg_exists_lem_30 (RingHom.id ℂ) a P) (PolynomialRingsNs1568.K.mvpoly_poly_tot_deg_exists_lem_30 (RingHom.id ℂ) a P') fun y m =>
      (map_mul (eval (u y)) P P').symm.trans (o y m)) ⟨_, CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62⟩, continuousOn_pi.2 fun o => c.cont_eq_lem (a o), fun y m =>
      have o : cd y + 0 ∈ towerBound D β := by simpa using (c.inv y m).1
      ⟨by simpa using (c.inv y m).2, ((continuous_const_add _).continuousAt.eventually_mem (c.op.mem_nhds o)).mono fun v q => (c.mem _ q).1,
        fun i => AnalyticAt.comp (f := (cd y + ·)) (c.matrix_linear_eq_lem_6810 (a i) _ o) (analyticAt_const.add analyticAt_id), by
          simp only [e]; exact im y m⟩⟩
  refine ⟨fun y m => ?_, fun k f a => ⟨it k f a, ?_⟩⟩
  · obtain ⟨T, t, h0⟩ := IsMvpolyPolyMvpolyLePred2 y m
    obtain ⟨_, matrix_linear_eq_lem_2250, ch⟩ := mvpolyPolySuppDef_90 1 z id (fun _ => rfl) hz
    have core_arithmetic_eq_zero_lem_70 : CoreArithmeticInjNs2 D.X 1 z id (4 ^ g) (∏ i ∈ T, X i) := fun ε e0 => (cardDef_58 T t ε e0).imp fun K k => ⟨k.1, k.2.1, fun y m l =>
      let ⟨y', o, γ, g1, g2⟩ := k.2.2 y m l
      let ⟨σ, _, coreArithmeticDef_2204, _⟩ := mv γ g1 y' (k.1 o)
      ⟨y', o, σ, g2 ▸ coreArithmeticDef_2204.trans (compact_eventually_lem_2 (w := 1) (u := z) (ι := id) (fun _ => rfl) σ y').symm⟩⟩
    rw [← PolynomialRingsNs1004.mvpoly_poly_abs_iff_lem]
    refine deriv_inj_ne_zero_of_cont_tendsto_lem matrix_linear_eq_lem_2250 nz (hh T t) core_arithmetic_eq_zero_lem_70 (artinGaloisDef_14 (ι := id) (fun _ => rfl) matrix_linear_eq_lem_2250 nz (hh T t) core_arithmetic_eq_zero_lem_70 fl (by positivity) hd (fun T _ => PolynomialRingsNs1568.A.gen T)
      fun y m => ⟨_, ch y m⟩) m h0 (ch y m) fun x o e => ?_
    obtain ⟨γ, g1, rfl, g2⟩ := sz x y o m e
    have coreArithmeticDef_2204 := fun y => CombinatoricsGraphNs1064.P.polynomial_rings_mem_lem_578 (y := y) (polynomial_rings_eq_lem_90 (L.1 g1))
    refine ⟨fun v => cd (arithmeticAction γ v) - cd (arithmeticAction γ x), tendsto_sub_nhds_zero_iff.2 (c.cc.comp
      (continuous_const.matrix_mulVec continuous_id).continuousOn coreArithmeticDef_2204 x o), fun v a => ?_⟩
    rw [add_sub_cancel, (c.inv _ (coreArithmeticDef_2204 v a)).2]
    exact (g2 v a).imp fun _ b => ⟨b.1, b.2.1⟩
  obtain ⟨T, t, h0⟩ := IsMvpolyPolyMvpolyLePred2 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62
  obtain ⟨u, e1, e2⟩ : ∃ u : IsPolynomialRingsEqPred490 D.n ℝ → Option _ → ℂ, (fun y => f y / 𝒥 y ^ k) = (u · none) ∧ z = (u · ∘ some) :=
    ⟨fun y o => o.elim (f y / 𝒥 y ^ k) (z y), rfl, rfl⟩
  have matrix_linear_eq_lem_9940 := fun y => (congrFun e2 y).symm
  obtain ⟨_, matrix_linear_eq_lem_2250, ch⟩ := mvpolyPolySuppDef_90 (core_arithmetic_eq_lem_20546 (2 * b * k)) u some matrix_linear_eq_lem_9940 fun o => o.rec (e1 ▸ CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_2016 (core_arithmetic_iff_lem_556.1 a).1.1 mvpolyPolyDef_720.artin_galois_prop_lem_1672.1 tendstoDef_18 k) fun i =>
    (funext fun y => congrFun (matrix_linear_eq_lem_9940 y) i : (u · (some i)) = _) ▸ hz i
  have pi := compact_eventually_lem_2 (w := core_arithmetic_eq_lem_20546 (2 * b * k)) (u := u) (ι := some) fun _ => rfl
  have mu : ∀ γ ∈ Γ, CombinatoricsGraphNs820 D p b τ 𝒥 (M * (3 * d)) γ → ∀ y ∈ D.X, ∃ σ, u (arithmeticAction γ y) = PolynomialRingsNs8 (core_arithmetic_eq_lem_20546 (2 * b * k)) u (σ, y) := fun γ o v y m =>
    (fn k f γ y v o a m).imp fun σ e => funext fun i => i.rec ((congrFun e1 _).symm.trans (e.2.2.trans (congrArg _ (congrFun e1 y))))
      (congrFun ((matrix_linear_eq_lem_9940 _).trans (e.2.1.trans ((pi σ y).trans (congrArg _ (matrix_linear_eq_lem_9940 y))).symm)))
  have all : ∀ T, W.PolynomialRingsNs1122.ConvexMeasureGenNs T → (∀ i, ConvexMeasureNs736 D.X (core_arithmetic_eq_lem_20546 (2 * b * k)) u (X (some i)) ∈ T) → ∀ x, x ∈ T := fun T t o => PolynomialRingsNs1568.A.gen T fun i =>
    i.rec (matrix_linear_mem_of_mvpoly_poly_lem_196 (a := 1) (k := 2 * b * k) (fun i => MvPolynomial.isWeightedHomogeneous_X ℂ _ (some i))
      ((one_mul (2 * b * k)).symm ▸ MvPolynomial.isWeightedHomogeneous_X ℂ _ none) (by
        have : Int D.X Set.univ _ _ z := it k f a
        rw [e1, e2] at this
        simp only [MvPolynomial.eval_X]
        exact this) t o) o
  have nu : ∀ y ∈ D.X, u y ∘ some ≠ 0 := fun y m => (matrix_linear_eq_lem_9940 y).trans_ne (nz y m)
  have artin_galois_mem_lem_526 := artinGaloisDef_14 (w := core_arithmetic_eq_lem_20546 (2 * b * k)) (ι := some) (fun _ => rfl) matrix_linear_eq_lem_2250 nu (hh T t) (fun ε e0 => (cardDef_58 T t ε e0).imp fun K k =>
    ⟨k.1, k.2.1, fun y m l =>
      let ⟨y', o, γ, g1, g2⟩ := k.2.2 y m (by rwa [matrix_linear_eq_lem_9940] at l)
      ⟨y', o, g2 ▸ mu γ g1.1 (mv γ g1) y' (k.1 o)⟩⟩) fl (by positivity) (e2.subst (motive := fun z => PolynomialRingsLemmasNs D.X 1 z (deriv_eq_zero_lem D) Δ) hd) all
      fun y m => ⟨_, ch y m⟩
  simp only [congrFun e1, ← matrix_linear_eq_lem_9940]
  refine mvpoly_poly_ne_zero_lem_320 all CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 (by rwa [matrix_linear_eq_lem_9940]) ?_
  rintro _ ⟨y, m, s, rfl⟩ x' o v e
  obtain ⟨y', m', s', rfl⟩ := artin_galois_mem_lem_526 x' o (e ▸ v)
  replace e := (pi s' y').symm.trans (e.trans (pi s y))
  have s0 : s ≠ 0 := fun o => v ((congrArg (eval · _) (pi s y)).trans (by
    rw [PolynomialRingsNs1004.polynomial_rings_eq_of_mvpoly_poly_lem_856 (hh T t), o, zero_pow (by positivity), zero_mul]))
  have s1 : s' ≠ 0 := left_ne_zero_of_smul (e.trans_ne (smul_ne_zero s0 (nu y m)))
  obtain ⟨γ, g1, rfl, g2⟩ := sz y y' m m' ⟨s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, show z y' = _ • z y by
    rw [← matrix_linear_eq_lem_9940, ← matrix_linear_eq_lem_9940, mul_smul, ← e, inv_smul_smul₀ s1]⟩
  obtain ⟨σ, coreArithmeticDef_2204⟩ := mu γ g1 g2 y m
  rw [coreArithmeticDef_2204, pi, smul_smul] at e
  funext o
  rw [coreArithmeticDef_2204, PolynomialRingsNs8, ← mul_assoc, ← mul_pow, smul_left_injective ℂ (nu y m) e]
end PureShimura.CoreArithmeticNs3740.U
