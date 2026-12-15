import Proofs.WittSubspace.KAbs16
import Proofs.CoreArithmetic.CoreArithmeticNs1726CoreArithmeticEq
import Proofs.MatrixLinear.AMvpolyPolyTot
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.MatrixLinearNs264
open Matrix Complex Filter Topology PureShimura.L W CoreArithmeticNs3740.A
open ComplexAnalyticNs6 (ComplexAnalyticNs30 IsDiffExistsPred10)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker IsDiffAbsExistsPred)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 polynomial_rings_iff_lem_422 CoreArithmeticNs3660 core_arithmetic_mem_lem_1202)
open CoreArithmeticNs3740 (IsCardProdExistsPred12)
open Z.PolynomialRingsNs1000 (det_eq_lem_310)

section
variable {D : PolynomialRingsNs280} (c : ComplexAnalyticNs30 D) {e : ℕ}
theorem matrix_linear_exists_lem (h : e = deriv_eq_zero_lem D) {b : Fin e → IsPolynomialRingsEqPred490 D.n ℂ} (i : LinearIndependent ℂ b) (p : ∀ k, D.pm D.y₀ *ᵥ b k = b k) :
    ∃ T : (Fin e → ℂ) ≃L[ℂ] Fin c.N → ℂ, ∀ v, c.B *ᵥ T v = ∑ k, v k • b k := by
  choose w hw using fun k => ComplexAnalyticNs6.ComplexAnalyticNs104.submodule_abs_le_of_matrix_lem c matrix_linear_eq_lem_10916 submodule_eq_lem_448 (b k)
  have h_mem_hyp_196 : ∀ v, c.B *ᵥ Fintype.linearCombination ℂ w v = ∑ k, v k • b k := fun v => by
    simp only [Fintype.linearCombination_apply, mulVec_sum, mulVec_smul, hw, p]
  exact ⟨(LinearMap.linearEquivOfInjective (Fintype.linearCombination ℂ w) (fun v v' q =>
    i.fintypeLinearCombination_injective (((h_mem_hyp_196 v).symm.trans (congrArg _ q)).trans (h_mem_hyp_196 v'))) (by
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun, h, CoreArithmeticNs1726.core_arithmetic_eq_lem_24248 matrix_linear_eq_lem_10916 submodule_eq_lem_448 c])).toContinuousLinearEquiv, h_mem_hyp_196⟩
theorem polynomial_rings_eventually_lem_80 {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} (m : y ∈ D.X) {F : (Fin c.N → ℂ) →L[ℂ] ℂ}
    (d : HasFDerivAt (fun v => f (c.pt v)) F (c.cd y)) (w : Fin c.N → ℂ) : matrix_eq_lem_36 D (c.B *ᵥ w) f y = F w := by
  have inj : Set.InjOn (D.co D.y₀) D.X := fun x hx y hy e => by
    rw [← (c.bij.2 x hx).2.1, ← (c.bij.2 y hy).2.1,
      c.op.2.2.2.1 ((c.bij.2 x hx).2.2.trans (e.trans (c.bij.2 y hy).2.2.symm))]
  have l : HasDerivAt (fun s : ℂ => c.cd y + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (c.cd y)
  refine ((d.comp_hasDerivAt_of_eq 0 l (by simp)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [l.continuousAt.eventually (c.op.1.eventually_mem (by simpa using (c.bij.2 y m).1))] with s hs
  refine congrArg f ?_
  rw [← (c.bij.2 y m).2.2, ← mulVec_smul, ← mulVec_add, ← ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_13114 c hs]
  exact inj.leftInvOn_invFunOn (c.bij.1 _ hs).1
theorem sum_eq_lem_20 {O : Set (Fin e → ℂ)} (o : IsOpen O) (S T : (Fin e → ℂ) ≃L[ℂ] Fin c.N → ℂ) {p : (Fin e → ℂ) → IsPolynomialRingsEqPred490 D.n ℝ}
    (h : ∀ v ∈ O, p v ∈ D.X ∧ c.cd (p v) = T v) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ t, CoreArithmeticNs1730 D t → ∀ v ∈ O, ∃ A : (Fin e → ℂ) →L[ℂ] Fin e → ℂ,
      HasFDerivAt (fun v => S.symm (c.cd (t *ᵥ p v))) A v ∧ IsCardProdExistsPred12 D t (p v) * A.det = κ := by
  have q : ∀ v ∈ O, T v ∈ c.Ω ∧ c.pt (T v) = p v := fun v m =>
    (h v m).2 ▸ ⟨(c.bij.2 _ (h v m).1).1, (c.bij.2 _ (h v m).1).2.1⟩
  refine ⟨_, (T.trans S.symm).toLinearEquiv.isUnit_det'.ne_zero, fun t g v m => ?_⟩
  have j := Z.PolynomialRingsNs1000.matrix_det_deriv_eq_lem_2 c g (q v m).1
  have d := (Z.PolynomialRingsNs1000.matrix_linear_eq_lem_1184 c g (q v m).1).differentiableAt.hasFDerivAt
  generalize fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) (T v) = F at j d
  refine ⟨_, (S.symm.hasFDerivAt.comp v (d.comp v T.hasFDerivAt)).congr_of_eventuallyEq
    ((o.eventually_mem m).mono fun x hx => by simp only [Function.comp, (q x hx).2]), ?_⟩
  rw [LinearMap.det_toMatrix', (q v m).2, ← LinearMap.det_conj _ T.symm.toLinearEquiv] at j
  rw [← mul_one (LinearMap.det _), ← j, mul_left_comm, ← LinearMap.det_comp]
  exact congrArg (_ * LinearMap.det ·) (LinearMap.ext fun x => by simp)
theorem artin_galois_eq_lem_3544 {γ : matrixLinearDef_768 D.n} (r : CoreArithmeticNs1730 D (artinGaloisDef_1108 ℝ γ)) (r' : CoreArithmeticNs1730 D (artinGaloisDef_1108 ℝ γ⁻¹)) : IsMatrixLinearEqPred634 D.L D.y₀ γ := by
  have mp : ∀ y : IsPolynomialRingsEqPred490 D.n ℤ, (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ y) = ad D.L ℝ fun i => y i := fun y => by
    ext p q
    simp only [RingHom.mapMatrix_apply, eq_intCast, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum,
      Int.cast_mul, Int.cast_id]
  refine ⟨fun x => Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective ?_,
    Set.Subset.antisymm (Set.image_subset_iff.2 r.2) fun y m => ⟨_, r'.2 y m, ?_⟩⟩
  · change (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix _
    rw [map_mul, map_mul, mp, mp]
    exact (r.1.2 _).trans (congrArg (ad D.L ℝ · * _) (funext fun i => ((Int.castRingHom ℝ).map_mulVec γ.1 x i).symm))
  · rw [arithmeticAction, mulVec_mulVec, (matrix_linear_eq_lem_8980 γ).1, one_mulVec]
end

theorem matrix_linear_eq_lem_7044 (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : IsDiffExistsPred10) : IsDiffOnDiffDetExistsPred := fun D β hβ => by
  obtain ⟨cd, k⟩ := K.ex (CoreArithmeticNs1726.polynomial_rings_prop_lem_342 matrix_linear_eq_lem_10916 submodule_eq_lem_448 matrix_linear_le_lem_368) hβ
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨T, hT⟩ := matrix_linear_exists_lem c rfl hβ.1 hβ.2
  obtain ⟨κ, h_ne_zero_hyp_520, hk⟩ := sum_eq_lem_20 c k.op T T (p := IsConvexMeasureExistsPred2 D β) fun v m => ⟨(k.mem v m).1, c.op.2.2.2.1 (by
    rw [hT, (c.bij.2 _ (k.mem v m).1).2.2, ← k.co _ (k.mem v m).1, (k.mem v m).2])⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 (T.symm.toContinuousLinearMap.lipschitz.isBounded_image c.op.2.2.1)
  have := FiniteDimensional.proper ℂ ((Fin (deriv_eq_zero_lem D) → ℂ) →L[ℂ] Fin (deriv_eq_zero_lem D) → ℂ)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin (deriv_eq_zero_lem D) → ℂ) →L[ℂ] Fin (deriv_eq_zero_lem D) → ℂ) (R / 1)).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  refine ⟨(C / ‖κ‖) ^ 2, fun φ d m => ?_⟩
  have z : (0 : Fin (deriv_eq_zero_lem D) → ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  obtain ⟨g, g', -, r, e, y⟩ := Z.PolynomialRingsNs1000.combinatorics_graph_exists_lem_284 (k.mem _ (m z)).1
  have w := fun u hu => Set.mem_image_of_mem T.symm (c.bij.2 _ (r.2 _ (k.mem _ (@m u hu)).1)).1
  have s := Complex.norm_fderiv_le_div_of_mapsTo_ball (f := (fun v => T.symm (c.cd (g' *ᵥ IsConvexMeasureExistsPred2 D β v))) ∘ φ) (R₂ := R)
    (fun u hu => let ⟨_, a, _⟩ := hk g' r _ (m hu); a.differentiableAt.comp_differentiableWithinAt u (d u hu))
    (fun u hu => hR (w u hu) (w 0 z)) one_pos
  obtain ⟨A, a, j⟩ := hk g' r _ (m z)
  rw [(a.comp 0 (d.differentiableAt (Metric.ball_mem_nhds 0 one_pos)).hasFDerivAt).fderiv] at s
  have q := matrix_norm_eq_lem_10 r (k.mem _ (m z)).1
  rw [show g' *ᵥ IsConvexMeasureExistsPred2 D β (φ 0) = D.y₀ by rw [← y, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec], CombinatoricsGraphNs1064.matrixMatrixDef_4, norm_mem_lem_10 cn mvpoly_poly_coeff_le_lem_62, norm_one,
    mul_one] at q
  rw [← q, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 h_ne_zero_hyp_520), ← j, norm_mul, mul_left_comm, mul_comm, ← norm_mul, mul_comm _ A.det]
  exact mul_le_mul_of_nonneg_right ((congrArg norm (LinearMap.det_comp _ _).symm).trans_le (hC _ (mem_closedBall_zero_iff.2 s)))
    (norm_nonneg _)

theorem val_lt_lem_128 {n N M : ℕ} {L L' : MatrixMatrixSumStruct n} {g g' : CoreArithmeticNs1920 n ℝ} (i : Is L' L g g') {A γ : CoreArithmeticNs1920 n ℤ} (a : A.map (↑) = (N : ℤ) • g)
    (h : MatrixLinearNs774 (M * N ^ 2 * (matrix_linear_mem_lem_2370 L' ℤ).det.natAbs) γ 1) : ∃ Z : CoreArithmeticNs1920 n ℤ, MatrixLinearNs774 M Z 1 ∧ Z.map (↑) * g = g * γ.map (↑) := by
  choose E hE using fun p q => show (M * N ^ 2 * (matrix_linear_mem_lem_2370 L' ℤ).det : ℤ) ∣ (γ - 1) p q from
    Dvd.dvd.trans (by push_cast; exact mul_dvd_mul_left _ (self_dvd_abs _)) (h p q)
  let φ : CoreArithmeticNs1920 n ℤ →+* CoreArithmeticNs1920 n ℝ := (Int.castRingHom ℝ).mapMatrix
  have k : ∀ L : MatrixMatrixSumStruct n, φ (matrix_linear_mem_lem_2370 L ℤ) = matrix_linear_mem_lem_2370 L ℝ := fun _ => rfl
  have a1 : φ A = (N : ℤ) • g := a
  have a2 : φ Aᵀ = (N : ℤ) • gᵀ := congrArg transpose a
  have t : φ (adjugate (matrix_linear_mem_lem_2370 L' ℤ) * (Aᵀ * matrix_linear_mem_lem_2370 L ℤ)) * g = ((N : ℤ) * (matrix_linear_mem_lem_2370 L' ℤ).det) • 1 := by
    rw [map_mul, map_mul, a2, k, mul_assoc, smul_mul_assoc, smul_mul_assoc, i.matrix_linear_mem_lem_2370, ← k, mul_smul_comm, ← map_mul, adjugate_mul,
      map_zsmul, map_one, smul_smul]
  refine ⟨1 + (M : ℤ) • (A * of E * (adjugate (matrix_linear_mem_lem_2370 L' ℤ) * (Aᵀ * matrix_linear_mem_lem_2370 L ℤ))), fun p q => ⟨_, by rw [add_sub_cancel_left]; rfl⟩, ?_⟩
  change φ _ * g = g * φ γ
  rw [eq_add_of_sub_eq' (Matrix.ext hE : γ - 1 = (_ : ℤ) • of E), map_add, map_add, map_zsmul, map_zsmul, map_mul, map_mul, map_one, add_mul,
    mul_add, smul_mul_assoc, mul_assoc, t, a1]
  simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul]
  congr 2
  ring

theorem mvpoly_poly_exists_of_ideal_prime_lem {u j s j' s' d κ : ℂ} (a : u * j * s = 1) (b : u * j' * s' = 1) (c : j' * d = κ) : d * j * s = κ * s' := by
  linear_combination d * j' * s' * a - d * j * s * b + s' * c

theorem matrix_linear_eq_lem_128 (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : IsDiffExistsPred10) : MvpolyPolyMatrixStruct36 := by
  intro D D' α N β β' hα den _ hβ hβ'
  have h2 := submodule_abs_mem_lem_16 hα.2.2
  have u := (bij_subset_lem hα).1.2
  have b : ∀ y ∈ D'.X, submoduleMatrixMatrixDef_2 α *ᵥ y ∈ D.X := hα.2.2.2
  obtain ⟨A₀, a0⟩ : ∃ A : Matrix _ _ ℤ, A.map Int.cast = (N : ℤ) • submoduleMatrixMatrixDef_2 α := by
    choose q hq using den
    refine ⟨of fun i k => q i k * (α i k).num, Matrix.ext fun i k => ?_⟩
    change (((q i k : ℤ) * (α i k).num : ℤ) : ℝ) = (N : ℤ) • (α i k : ℝ)
    rw [hq i k, zsmul_eq_mul]
    exact_mod_cast (by rw [← Rat.mul_den_eq_num]; ring : (q i k * (α i k).num : ℚ) = (α i k).den * q i k * α i k)
  rw [show coreArithmeticDef_224 α = fun x => submoduleMatrixMatrixDef_2 α *ᵥ x from rfl]
  generalize submoduleMatrixMatrixDef_2 α = g at h2 u b a0
  obtain ⟨cd, k⟩ := K.ex (CoreArithmeticNs1726.polynomial_rings_prop_lem_342 matrix_linear_eq_lem_10916 submodule_eq_lem_448 matrix_linear_le_lem_368) hβ'
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  have T := mvpoly_poly_eq_lem_4 cn matrix_linear_le_lem_368 D' D g
  have m0 : D'.y₀ ∈ D'.X := mvpoly_poly_coeff_le_lem_62
  obtain ⟨⟨n, L, a, m⟩, n', L', a', m'⟩ := D, D'
  obtain ⟨-, rfl : n' = n, -⟩ := hα
  replace u := mulVec_surjective_iff_isUnit.1 u
  have i : Is L' L g g⁻¹ := ⟨mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 u), h2⟩
  obtain ⟨norm_exists_lem_166, -, -, hl, j, -, matrix_linear_ne_zero_lem_760, det_deriv_eq_lem_6, IsDerivExistsPred14⟩ := T ⟨(rank_of_isUnit g u).trans (Fintype.card_fin _), rfl, h2, b _ m0⟩
  obtain ⟨h₀, G, G', r, s, e, eg⟩ := i.prod_mem_of_submodule_lem_12 (m' := m) (b _ m0)
  have h : deriv_eq_zero_lem ⟨n', L', a', m'⟩ = deriv_eq_zero_lem ⟨n', L, a, m⟩ := show (ad L' ℝ a').rank / 2 = (ad L ℝ a).rank / 2 by
    rw [e, s.ad, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse s.e),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse s.e)]
  have mG : ∀ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L' a', G *ᵥ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L a := fun x => s.matrix_linear_prop_of_mvpoly_poly_lem_2 (by rw [← e]; exact mem_connectedComponentIn m) m'
  have convexMeasureDef_464 : ∀ x, g *ᵥ x = h₀ *ᵥ G *ᵥ x := fun x => by rw [mulVec_mulVec, ← eg]
  obtain ⟨S, hS⟩ := matrix_linear_exists_lem c h (hβ.1.comp _ (Fin.cast_injective h)) fun _ => hβ.2 _
  obtain ⟨T, hT⟩ := matrix_linear_exists_lem c h (b := fun k => G.map ofReal *ᵥ β' k) (hβ'.1.map' (G.map ofReal).mulVecLin (LinearMap.ker_eq_bot.2
    (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse s.mvpoly_poly_eq_lem_1066))))) fun k =>
      (congrArg (PolynomialRingsNs280.pm ⟨n', L, a, m⟩ · *ᵥ _) e).trans (by rw [s.pm (m := m'), s.det_eq_lem_300, hβ'.2])
  obtain ⟨κ, h_ne_zero_hyp_520, hk⟩ := sum_eq_lem_20 c k.op S T (p := fun v => G *ᵥ IsConvexMeasureExistsPred2 _ β' v) fun v o => ⟨mG _ (k.mem v o).1, c.op.2.2.2.1 (by
    rw [hT, (c.bij.2 _ (mG _ (k.mem v o).1)).2.2]
    have := s.co (m := m') (m' := m) a' (IsConvexMeasureExistsPred2 _ β' v)
    rw [← e] at this
    refine this.trans ?_
    rw [← k.co _ (k.mem v o).1, (k.mem v o).2, mulVec_sum]
    simp only [mulVec_smul])⟩
  choose! A hA mvpolyPolyDef_1070 using hk h₀ r
  obtain ⟨κ', h_mem_hyp_2270, artinGaloisDef_1498⟩ : ∃ κ' : ℂ, κ' ≠ 0 ∧ ∀ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L' a', (LinearMap.toMatrix' (A (cd y)).toLinearMap)ᵀ.det * j y = κ' := by
    have p1 := fun y hy => ((det_deriv_eq_lem_6 y hy).2 _ m0).trans (norm_mem_lem_10 cn hy)
    have p2 := fun y hy => (core_arithmetic_eq_lem_17360 r (mG y hy) mvpoly_poly_coeff_le_lem_62).trans (norm_mem_lem_10 cn (mG y hy))
    have s1 := right_ne_zero_of_mul_eq_one (p1 _ m0)
    refine ⟨_, div_ne_zero (mul_ne_zero h_ne_zero_hyp_520 (right_ne_zero_of_mul_eq_one (p2 _ m0))) s1, fun y hy => eq_div_of_mul_eq s1 ?_⟩
    have witt_subspace_eq_lem_336 := p1 y hy
    have core_arithmetic_exists_lem_182 := p2 y hy
    have matrix_linear_ne_zero_lem_334 := mvpolyPolyDef_1070 _ (k.inv y hy).1
    rw [convexMeasureDef_464, convexMeasureDef_464 y, ← e] at witt_subspace_eq_lem_336
    rw [(k.inv y hy).2, ContinuousLinearMap.det] at matrix_linear_ne_zero_lem_334
    rw [det_transpose, LinearMap.det_toMatrix']
    exact mvpoly_poly_exists_of_ideal_prime_lem witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334
  have ideal_zmod_eventually_lem := fun y hy => right_ne_zero_of_mul (artinGaloisDef_1498 y hy ▸ h_mem_hyp_2270 :)
  have finrankDef_12 := core_arithmetic_mem_lem_1202 ((CoreArithmeticNs3660 _).smul_mem matrix_linear_ne_zero_lem_760 κ') fun y hy => (eq_mul_inv_iff_mul_eq₀ (ideal_zmod_eventually_lem y hy)).2 (artinGaloisDef_1498 y hy)
  refine ⟨norm_exists_lem_166.surjOn, h, fun y => (LinearMap.toMatrix' (A (cd y)).toLinearMap)ᵀ, fun y hy => left_ne_zero_of_mul (artinGaloisDef_1498 y hy ▸ h_mem_hyp_2270 :),
    finrankDef_12.1, fun f hf => ⟨(hl f).1 hf, fun y hy p => ?_⟩, fun M w f hf => ⟨(CoreArithmeticNs3660 _).mul_mem ((CoreArithmeticNs3660 _).pow_mem finrankDef_12 w) ?_, fun γ hγ y hy => ?_⟩⟩
  · have d := (((polynomial_rings_iff_lem_422 c).1 hf).differentiableAt (c.op.1.mem_nhds (c.bij.2 _ (b y hy)).1)).hasFDerivAt
    generalize fderiv ℂ (fun v => f (c.pt v)) (c.cd (g *ᵥ y)) = F at d
    have q := (HasFDerivAt.comp (cd y) (g := fun v => f (c.pt v)) (by
      rw [Function.comp, S.apply_symm_apply, (k.inv y hy).2, ← convexMeasureDef_464]; exact d)
        (S.hasFDerivAt.comp _ (hA _ (k.inv y hy).1))).congr_of_eventuallyEq (f₁ := fun v => f (g *ᵥ IsConvexMeasureExistsPred2 _ β' v))
          ((k.op.eventually_mem (k.inv y hy).1).mono fun v o => by
            simp only [Function.comp, S.apply_symm_apply, ← convexMeasureDef_464, (c.bij.2 _ (b _ (k.mem v o).1)).2.1])
    rw [k.deriv_eq_lem_6 ((hl f).1 hf) hy, q.fderiv]
    change F (S (A (cd y) (Pi.single p 1))) = _
    rw [pi_eq_sum_univ' (A (cd y) _), map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, ← polynomial_rings_eventually_lem_80 c (b y hy) d, hS]
    simp [Pi.single_apply, ite_smul]
  · obtain ⟨o, C, l, t⟩ := hf.1
    obtain ⟨B, p, v⟩ := g.mulVecLin.toContinuousLinearMap.bound
    refine ⟨(hl f).1 o, |C| * (1 + B) ^ l, l, fun y hy => (t _ (b y hy)).trans ?_⟩
    have : ‖g *ᵥ y‖ ≤ B * ‖y‖ := v y
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) l) (by positivity) (abs_nonneg C)
  obtain ⟨a1, c1⟩ := ((card_abs_eq_lem_4 _ _).1 γ).1 hγ
  obtain ⟨a2, c2⟩ := ((card_abs_eq_lem_4 _ _).1 _).1 (inv_mem hγ)
  obtain ⟨Z, z0, matrix_linear_mem_lem_1776⟩ := val_lt_lem_128 i a0 c1
  obtain ⟨Z', -, matrix_linear_ne_zero_lem_38⟩ := val_lt_lem_128 i a0 c2
  have submoduleDef_176 : Z * Z' = 1 := Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective (u.mul_right_cancel (by
    change (Int.castRingHom ℝ).mapMatrix _ * g = (Int.castRingHom ℝ).mapMatrix _ * g
    rw [map_mul, map_one, mul_assoc]
    exact (congrArg _ matrix_linear_ne_zero_lem_38).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) matrix_linear_mem_lem_1776).trans (by
      rw [mul_assoc, (matrix_linear_eq_lem_8980 γ).1, mul_one, one_mul])))))
  have r1 := (IsDerivExistsPred14 _ _ matrix_linear_mem_lem_1776).1.2 (det_eq_lem_310 a1)
  have t := hf.2 ⟨Z, Z', submoduleDef_176, mul_eq_one_comm.1 submoduleDef_176⟩ (((card_abs_eq_lem_4 _ _).1 _).2 ⟨artin_galois_eq_lem_3544 r1 ((IsDerivExistsPred14 _ _ matrix_linear_ne_zero_lem_38).1.2 (det_eq_lem_310 a2)), z0⟩) _ (b y hy)
  have v := (IsDerivExistsPred14 _ _ matrix_linear_mem_lem_1776).2.2 r1 y hy
  have o : ∀ Y : CoreArithmeticNs1920 n' ℤ, (Y.map ((↑) : ℤ → ℝ)).map ofReal = Y.map (↑) := fun Y => Matrix.ext fun _ _ => ofReal_intCast _
  rw [IsCardProdExistsPred12, IsCardProdExistsPred12, o, o] at v
  rw [arithmeticAction, mulVec_mulVec, matrix_linear_mem_lem_1776, ← mulVec_mulVec] at t
  have d1 := artinGaloisDef_1498 _ (CombinatoricsGraphNs1064.P.polynomial_rings_mem_lem_578 a1 hy)
  refine (congrArg _ t).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
  refine congrArg (· ^ w * _) (mul_right_cancel₀ (ideal_zmod_eventually_lem y hy) ?_)
  rw [mul_assoc, v, mul_assoc, artinGaloisDef_1498 y hy, ← mul_assoc, mul_comm]
  exact congrArg _ d1

end PureShimura.PolynomialRingsNs1568.MatrixLinearNs264
