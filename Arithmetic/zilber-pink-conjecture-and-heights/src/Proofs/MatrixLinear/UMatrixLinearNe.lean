import Proofs.MatrixLinear.AMatrixLinearEq
import Proofs.CoreArithmetic.UCoreArithmeticMem
import Proofs.MatrixLinear.RMatrixEq2382
import Proofs.WittSubspace.KAbs16
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearIff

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
variable {D : PolynomialRingsNs280} {g B M N p b k Y d : ℕ} {q : ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {𝒥 f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
  {Γ : Subgroup (matrixLinearDef_768 D.n)} {γ : matrixLinearDef_768 D.n} {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} {cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D) → ℂ}

def up (n : 0 < N) (c : MatrixLinearNs1568 g M) : MatrixLinearNs1568 g (M * N) := fun i => ⟨c i * N, Nat.mul_lt_mul_of_pos_right (c i).2 n⟩
theorem matrix_linear_ne_zero_lem_802 (n : 0 < N) (σ : ArtinGaloisNs1088 g) (c : MatrixLinearNs1568 g M) : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N) σ (up n c) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ c := congrArg (MatrixLinearNs2372.mvpolyPolyDef_720 σ) (funext fun i => by
  simp only [up, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 n.ne'))
theorem artin_galois_eq_lem_492 {A κ κ' : Type} {S : Set A} {z : A → κ → ℂ} {j f : A → ℂ} (ε : κ' → κ) (n : ∀ y ∈ S, j y ≠ 0)
    (h : Int S Set.univ k f fun y i => j y * z y (ε i) ^ b) : Int S Set.univ (b * k) (fun y => f y / j y ^ k) z := by
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h
  refine ⟨P.map (aeval fun i => X (ε i) ^ b : _ →ₐ[ℂ] MvPolynomial κ ℂ).toRingHom, p1.map _, fun m => ⟨?_, fun _ => trivial⟩, fun y a => ?_⟩
  · rw [p1.natDegree_map, Polynomial.coeff_map, mul_left_comm]
    exact (p2 m).1.aeval _ fun i => MvPolynomial.isHomogeneous_X_pow _ _
  refine mul_left_cancel₀ (pow_ne_zero (P.natDegree * k) (n y a)) (.trans ?_ ((core_arithmetic_ne_zero_lem_70 y a).trans (mul_zero _).symm))
  rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m l => ?_
  obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.1 (Finset.mem_range.1 l))
  have := n y a
  rw [show eval (fun i => j y * z y (ε i) ^ b) _ = _ * eval _ _ from W.ArtinGaloisNs3004.artin_galois_le_lem_3452 (RingHom.id ℂ) (p2 m).1 _ _, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, sum_exists_of_mvpoly_poly_lem_4, e, Nat.add_sub_cancel, div_pow, mul_div_assoc', mul_div_assoc',
    div_eq_iff (pow_ne_zero _ (pow_ne_zero _ this))]
  simp only [map_pow, MvPolynomial.eval_X]
  ring
theorem matrix_linear_exists_lem_366 (mvpolyPolyDef_720 : CoreArithmeticNs1748 D 1 τ p b 𝒥) (j : ℕ) : CoreArithmeticNs1748 D 1 τ (p * j) (b * j) (𝒥 ^ j) :=
  ⟨⟨(PolynomialRingsNs1568.K.submoduleMatrixDef D).pow_mem mvpolyPolyDef_720.artin_galois_prop_lem_1672.1 j, mvpolyPolyDef_720.artin_galois_prop_lem_1672.2⟩, mvpolyPolyDef_720.norm_integral_eq_of_measurable_lem.elim fun C a => ⟨C ^ j, pow_pos a.1 j, fun y m => by
    rw [Pi.pow_apply, norm_pow, pow_right_comm, pow_mul, pow_mul, ← mul_pow, ← mul_pow, a.2 y m]⟩, fun γ a δ c e h y m => by
    rw [Pi.pow_apply, Pi.pow_apply, pow_mul, pow_mul, ← mul_pow, ← mul_pow, mvpolyPolyDef_720.eqv γ a δ c e h y m]⟩
variable (D τ p b 𝒥) in
def CombinatoricsGraphNs820 (M : ℕ) (γ : matrixLinearDef_768 D.n) : Prop := ∀ y ∈ D.X, ∃ s : ℂ, s ≠ 0 ∧ matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ (arithmeticAction γ y)) = s • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y) ∧
  𝒥 (arithmeticAction γ y) * s ^ (2 * b) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ p * 𝒥 y

variable (h : ConvexMeasureNs1758 D 1 r τ B q)
include h
theorem schemes_curves_eventually_of_mvpoly_poly_lem (c : MatrixLinearNs1998 D β cd) (ho : ∀ i j, D.ComplexAnalyticNs154 (τ · i j)) (m : y ∈ D.X) : MatrixLinearNs2372.ComplexAnalyticNs64 ((fun v => τ (IsConvexMeasureExistsPred2 D β (cd y + v))) ''
    ((cd y + ·) ⁻¹' towerBound D β)) (τ y) (deriv_eq_zero_lem D) ((cd y + ·) ⁻¹' towerBound D β) fun v => τ (IsConvexMeasureExistsPred2 D β (cd y + v)) := by
  have m0 := val_lt_lem_18 (CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 (D := D))
  obtain ⟨L, hL⟩ : ∃ L : (Fin (deriv_eq_zero_lem D) → ℂ) →ₗ[ℂ] ArtinGaloisNs1088 g, ∀ x ∈ D.X, (τ x - IsPolynomialRingsExistsPred102 (τ D.y₀)) * (1 + L (cd x)) = τ D.y₀ - IsPolynomialRingsExistsPred102 (τ D.y₀) :=
    ⟨Fintype.linearCombination ℂ fun i => (R.IsMatrixDetNeZeroPred8 r (β i) * matrixDef_106 (τ D.y₀)).toRows₂, fun x a => by
      obtain ⟨V, v1, v2⟩ := R.polynomial_rings_eq_lem_5700 h (val_lt_lem_18 a) m0
      replace v1 := congrArg toRows₂ v1
      rw [show (matrixDef_106 (τ x) * V).toRows₂ = V by rw [matrixDef_106, fromRows_mul, toRows₂_fromRows, Matrix.one_mul], ← c.co x a] at v1
      rw [← v2, ← v1]
      congr 1
      ext i j
      simp only [Fintype.linearCombination_apply, map_sum, map_smul, Matrix.add_mul, Matrix.one_mul, Matrix.sum_mul, Matrix.smul_mul,
        toRows₂_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
      rfl⟩
  have op := c.op.preimage (continuous_const_add (cd y))
  have z0 : 0 ∈ (cd y + ·) ⁻¹' towerBound D β := by simpa using (c.inv y m).1
  have e0 : IsConvexMeasureExistsPred2 D β (cd y + 0) = y := by rw [add_zero, (c.inv y m).2]
  have ln : ∀ v, ∀ᶠ t : ℂ in 𝓝 0, cd y + t • v ∈ towerBound D β := fun v =>
    (show Continuous fun t : ℂ => cd y + t • v by fun_prop).continuousAt.eventually_mem (c.op.mem_nhds (by simpa using (c.inv y m).1))
  have u := fun x a => (R.det_ne_zero_lem_126 h (val_lt_lem_18 (y := x) a) m0).isUnit
  obtain ⟨L', l1⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun v e => by
    obtain ⟨t, a, t0⟩ := (((ln v).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    have k := hL _ (c.mem _ a).1
    rw [(c.mem _ a).2, map_add, map_smul, e, smul_zero, add_zero, ← hL y m] at k
    have := congrArg cd (R.inj h (val_lt_lem_18 (c.mem _ a).1) (val_lt_lem_18 m) (sub_left_injective (((isUnit_iff_isUnit_det _).2 (right_ne_zero_of_mul
      (by rw [← det_mul, hL y m]; exact (u _ m0.1).ne_zero)).isUnit).mul_right_cancel k)))
    rw [(c.mem _ a).2, add_eq_left] at this
    exact (smul_eq_zero.1 this).resolve_left t0)
  have hd : DifferentiableOn ℂ (fun v i j => τ (IsConvexMeasureExistsPred2 D β (cd y + v)) i j) ((cd y + ·) ⁻¹' towerBound D β) := differentiableOn_pi.2 fun i =>
    differentiableOn_pi.2 fun j => (c.artin_galois_prop_lem_1672.1 (ho i j)).comp (differentiableOn_id.const_add _) fun _ a => a
  refine ⟨op, c.IsNormLePred22.translate_preimage_right _, z0, congrArg τ e0, hd, rfl, ⟨fun σ => L' (MatrixLinearNs2372.co (τ D.y₀) σ * (τ D.y₀ - IsPolynomialRingsExistsPred102 (τ D.y₀))) - cd y,
    ((L'.continuous_of_finiteDimensional.comp (continuous_id.matrix_mul continuous_const)).comp_continuousOn
      (MatrixLinearNs2372.matrix_linear_eq_lem_1422 g _ (core_arithmetic_eq_lem_3370 h m0.1)).2.2.2.2.2.1).sub continuousOn_const, fun v a => ?_⟩, (injective_iff_map_eq_zero _).2 fun v e => ?_⟩
  · have k := hL _ (c.mem _ a).1
    beta_reduce
    rw [MatrixLinearNs2372.co, sub_mul, nonsing_inv_mul _ (u _ m0.1), ← k, nonsing_inv_mul_cancel_left _ _ (u _ (c.mem _ a).1), add_sub_cancel_left,
      (c.mem _ a).2, show L' (L _) = _ from LinearMap.congr_fun l1 _, LinearMap.id_apply, add_sub_cancel_left]
  have d1 := (hd.differentiableAt (op.mem_nhds z0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const v) (by simp)
  rw [one_smul, e] at d1
  have : (τ y - IsPolynomialRingsExistsPred102 (τ D.y₀)) * L v = 0 := Matrix.ext fun i j => by
    have d2 := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) l).sub_const
      (IsPolynomialRingsExistsPred102 (τ D.y₀) i l)).fun_mul (((hasDerivAt_id (0 : ℂ)).mul_const (L v l j)).const_add ((1 + L (cd y)) l j))
    have := d2.unique ((hasDerivAt_const (0 : ℂ) ((τ D.y₀ - IsPolynomialRingsExistsPred102 (τ D.y₀)) i j)).congr_of_eventuallyEq ((ln v).mono fun t a => by
      rw [← hL _ (c.mem _ a).1, (c.mem _ a).2, map_add, map_smul, ← add_assoc]
      rfl))
    simpa [mul_apply, (c.inv y m).2] using this
  exact (LinearMap.congr_fun l1 v).symm.trans ((congrArg L' (((isUnit_iff_isUnit_det _).2 (u y m)).mul_right_eq_zero.1 this)).trans
    (map_zero _))

variable (mvpolyPolyDef_720 : CoreArithmeticNs1748 D 1 τ p b 𝒥)
include mvpolyPolyDef_720
theorem tendstoDef_18 (m : y ∈ D.X) : 𝒥 y ≠ 0 := mvpolyPolyDef_720.norm_integral_eq_of_measurable_lem.elim fun _ a => R.mvpoly_poly_matrix_exists_lem_12 h a.1 a.2 (val_lt_lem_18 m)
theorem CombinatoricsGraphNs820.polynomial_rings_eq_lem_74 (v : CombinatoricsGraphNs820 D p b τ 𝒥 M γ) (L : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) (a : γ ∈ Γ) (hf : CoreArithmeticStepNs2 D Γ 1 (p * k) f) (m : y ∈ D.X) : ∃ s : ℂ, s ≠ 0 ∧
    matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ (arithmeticAction γ y)) = s • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y) ∧ f (arithmeticAction γ y) / 𝒥 (arithmeticAction γ y) ^ k = s ^ (2 * b * k) * (f y / 𝒥 y ^ k) :=
  (v y m).imp fun s c => ⟨c.1, c.2.1, by
    rw [mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (tendstoDef_18 h mvpolyPolyDef_720 (CombinatoricsGraphNs1064.P.polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (L a)) m))) (pow_ne_zero _ (tendstoDef_18 h mvpolyPolyDef_720 m)),
      (core_arithmetic_iff_lem_556.1 hf).2 γ a y m, mul_right_comm, pow_mul, ← mul_pow, ← c.2.2]
    ring⟩

theorem compact_exists_of_norm_lem (bp : IsTensorLiouvilleExistsPred30) (pr : IsCompactEventuallyPred) (s : IsPolynomialRingsNeZeroPred D) (c : MatrixLinearNs1998 D β cd) (p0 : 0 < p) (L : ConvexMeasureCellNs8 D Γ Y)
    (norm_iff_lem_82 : ∀ k f, D.ArtinGaloisNs1316 3 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖absMeasurableDef D τ M b 𝒥 y‖ ^ k) (ρ : ℝ) :
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, nu_2 M (τ y) ≤ ρ → ∃ y' ∈ K, ∃ γ ∈ Γ, y = arithmeticAction γ y' := by
  obtain ⟨_, bp⟩ := bp D.n
  obtain ⟨w, n, polynomial_rings_lt_lem_158, -, ζ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := bp D _ le_rfl s (Int.natCast_natAbs _).ge 3 three_pos dvd_rfl
  obtain ⟨ξ, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ : ∃ ξ : IsPolynomialRingsEqPred490 D.n ℝ → Fin (n + 1) → ℂ, (∀ i, D.ArtinGaloisNs1316 3 w (ξ · i)) ∧ ∀ y, ‖ζ y‖ ≤ ‖ξ y‖ := ⟨fun y => Fin.cons 0 (ζ y),
    Fin.forall_fin_succ.2 ⟨PolynomialRingsNs1568.K.sum_mem_lem_544 (ι := Unit) (F := 0) ∅ (by simp), mvpoly_poly_eq_lem_1986⟩, fun y => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      fun i => norm_le_pi_norm (Fin.cons 0 (ζ y) : Fin (n + 1) → ℂ) i.succ⟩
  choose C hC using fun i => norm_iff_lem_82 w _ (PolynomialRingsNs1568.K.mvpoly_poly_weighted_homog_eq_lem_16 (polynomial_rings_eq_lem_3516 i) p)
  obtain ⟨C₀, c0, e⟩ := mvpolyPolyDef_720.norm_integral_eq_of_measurable_lem
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := (pr D 3 w _ ξ β 0 three_pos dvd_rfl polynomial_rings_eq_lem_3516 c.bs).2.2 (‖C‖ ^ 2 * (C₀ * |ρ| ^ b) ^ w + 1) polynomial_rings_lt_lem_158 fun k f a =>
    (polynomial_rings_eq_lem_4406 k f a).elim fun A hA => ⟨|A|, fun y m => (hA y m).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (norm_nonneg _) (polynomial_rings_exists_lem_690 y) k)
      (by positivity) (abs_nonneg A))⟩
  obtain ⟨S, -, hS⟩ := card_exists_lem L
  refine ⟨⋃ δ ∈ (S : Set (matrixLinearDef_768 D.n)) ∩ (D.core_arithmetic_eq_of_matrix_lem_476 3 : Set (matrixLinearDef_768 D.n)), arithmeticAction δ '' K, Set.iUnion₂_subset fun δ a => Set.image_subset_iff.2 fun x m =>
    CombinatoricsGraphNs1064.P.polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 a.2) (linear_recurrence_eq_lem_486 m), (S.finite_toSet.inter_of_left _).isCompact_biUnion fun δ _ =>
      linear_recurrence_eq_lem_500.image (continuous_const.matrix_mulVec continuous_id), fun y m l => ?_⟩
  obtain ⟨γ, g1, x, g2, rfl⟩ : y ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) K := by_contra fun o => by
    have linear_recurrence_eq_lem_844 := linear_recurrence_eq_lem_320 y ⟨m, o⟩
    have core_arithmetic_eq_lem_15176 := fun i => hC i y m
    generalize ξ y = v at linear_recurrence_eq_lem_844 core_arithmetic_eq_lem_15176
    have core_arithmetic_le_of_matrix_zmod_lem := core_arithmetic_eq_lem_310 v 1 p
    simp only [norm_one, one_mul] at core_arithmetic_le_of_matrix_zmod_lem
    have matrixLinearDef_936 := combinatorics_graph_le_lem_2564 m
    have n0 := (core_arithmetic_eq_lem_3370 h m).2.det_pos
    have linear_recurrence_eq_lem_372 : ‖v‖ ^ p ≤ ‖C‖ * (‖𝒥 y‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y)‖ ^ (2 * b)) ^ w := (core_arithmetic_le_of_matrix_zmod_lem.trans
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ((core_arithmetic_eq_lem_15176 i).trans (mul_le_mul
        ((le_abs_self _).trans (norm_le_pi_norm C i)) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2
          fun j => by rw [absMeasurableDef, norm_mul, norm_pow]; gcongr; exact norm_le_pi_norm _ j) w) (by positivity) (norm_nonneg _)))))
    refine (lt_add_one _).not_ge (linear_recurrence_eq_lem_844.trans ((le_self_pow₀ (le_trans (le_add_of_nonneg_left (by positivity)) linear_recurrence_eq_lem_844)
      (mul_pos two_pos p0).ne').trans ?_))
    calc _ = (‖v‖ ^ p) ^ 2 * (matrixMatrixDef_4 D y ^ p) ^ w := by rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ (‖C‖ * (‖𝒥 y‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y)‖ ^ (2 * b)) ^ w) ^ 2 * (matrixMatrixDef_4 D y ^ p) ^ w := by gcongr
      _ = ‖C‖ ^ 2 * (‖𝒥 y‖ ^ 2 * matrixMatrixDef_4 D y ^ p * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y)‖ ^ (4 * b)) ^ w := by ring
      _ = ‖C‖ ^ 2 * (C₀ * nu_2 M (τ y) ^ b) ^ w := by rw [e y (val_lt_lem_18 m), nu_2]; ring
      _ ≤ _ := by
        have : 0 ≤ nu_2 M (τ y) := by rw [nu_2]; positivity
        have := l.trans (le_abs_self ρ)
        gcongr
  obtain ⟨δ, d1, d2, d3⟩ := hS _ (inv_mem g1)
  exact ⟨_, Set.mem_biUnion ⟨d1, d2⟩ ⟨x, g2, rfl⟩, _, inv_mem d3, by rw [← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩

variable {𝒯 : _} (L' : MatrixLinearNs2372.ConvexMeasureCellNs8 g (M * N) 𝒯) (n0 : 0 < N) (coreArithmeticDef_2492 : MatrixLinearNs2340 g M b)
include L' n0 coreArithmeticDef_2492
theorem matrix_linear_prop_lem_2160 (a : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) {δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g} (s : ∀ σ ∈ absDef_314 g, ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N) σ) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N) (MatrixLinearNs2372.arithmeticAction δ.1 σ))) (c : MatrixLinearNs2372.TensorLiouvilleNs68 3 δ.1 1)
    (e : ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 1), τ (arithmeticAction γ y) = MatrixLinearNs2372.arithmeticAction δ.1 (τ y)) : CombinatoricsGraphNs820 D p b τ 𝒥 (M * N) γ := fun y m => by
  have deriv_norm_integral_le_lem_2 : ∀ σ (t : ℂ), matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N) (MatrixLinearNs2372.arithmeticAction δ.1 σ) = t • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N) σ → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (MatrixLinearNs2372.arithmeticAction δ.1 σ) = (t : ℂ) • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ := fun σ t e =>
    funext fun i => by simpa only [Pi.smul_apply, matrix_linear_ne_zero_lem_802] using congrFun e (up n0 i)
  refine (s _ (core_arithmetic_eq_lem_3370 h m)).imp fun t v => ⟨v.1, e y (val_lt_lem_18 m) ▸ v.2, ?_⟩
  rw [coreArithmeticDef_2492 δ t _ (core_arithmetic_eq_lem_3370 h m) (Subgroup.subset_closure fun σ o => (s σ o).imp fun t => And.imp_right (deriv_norm_integral_le_lem_2 σ t)) (deriv_norm_integral_le_lem_2 _ t v.2)]
  exact mvpolyPolyDef_720.eqv γ a δ c (by simp) e y (val_lt_lem_18 m)

theorem separable_eq_of_matrix_prod_lem (L : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) (deriv_norm_integral_le_lem_2 : d * 3 ∣ N) (sp : CoreArithmeticNs82 D 1 τ (fun _ => Γ) D.X d) (m : x ∈ D.X) (m' : y ∈ D.X)
    (e : ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N) (τ x)) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N) (τ y))) : ∃ γ ∈ Γ, arithmeticAction γ x = y ∧ CombinatoricsGraphNs820 D p b τ 𝒥 (M * N) γ := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, poly_prop_of_coeff_lem_4⟩ := id L'
  obtain ⟨δ, d1, d2⟩ := poly_prop_of_coeff_lem_4.sep _ (core_arithmetic_eq_lem_3370 h m) _ (core_arithmetic_eq_lem_3370 h m') e
  obtain ⟨δ', c, a⟩ : ∃ δ' : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g, MatrixLinearNs2372.TensorLiouvilleNs68 (2 * (M * N)) δ'.1 1 ∧ ∀ σ ∈ absDef_314 g, MatrixLinearNs2372.arithmeticAction δ'.1 σ = MatrixLinearNs2372.arithmeticAction δ.1 σ := by
    refine (poly_prop_of_coeff_lem_4.polynomial_rings_prop_of_mvpoly_poly_lem_702 δ d1).elim (fun c => ⟨δ, c, fun _ _ => rfl⟩) fun c => ⟨⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩, fun i j => ?_, fun σ o => ?_⟩
    · rw [← dvd_neg]
      convert c i j using 1
      simp [add_comm]
    obtain ⟨l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := abelian_heights_eq_lem_1568 g
    rw [l1, l1, ← (core_arithmetic_le_lem_1308 (MatrixLinearNs2372.artinGaloisDef_1512 (MatrixLinearNs2372.combinatoricsGraphDef_32 δ.1) σ)).2, ← ((core_arithmetic_le_lem_2090 _ (sqrtNormIntegralDef δ).1).2 σ o).2.2 _ (SymplecticGroup.neg_mem (one_mem _)), neg_one_mul]
    exact congrArg (MatrixLinearNs2372.artinGaloisDef_1512 · σ) (Matrix.ext fun _ _ => Int.cast_neg _)
  have c' : MatrixLinearNs2372.TensorLiouvilleNs68 (d * 3) δ'.1 1 := fun i j => (Int.natCast_dvd_natCast.2 ((deriv_norm_integral_le_lem_2.mul_left M).mul_left 2)).trans (c i j)
  obtain ⟨γ, g1, -, -, g2, coreArithmeticDef_2204⟩ := sp.2 3 three_pos dvd_rfl x m y m' δ' c' (d2.trans (a _ (core_arithmetic_eq_lem_3370 h m)).symm)
  exact ⟨γ, g1, g2, matrix_linear_prop_lem_2160 h mvpolyPolyDef_720 L' n0 coreArithmeticDef_2492 (L g1) (fun σ o => a σ o ▸ ((MatrixLinearNs2372.core_arithmetic_le_lem_1154 g _ 𝒯 L').1 δ).1 d1 σ o)
    (fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro_left d rfl)).trans (c' i j)) coreArithmeticDef_2204⟩

omit h mvpolyPolyDef_720 L' n0 coreArithmeticDef_2492
theorem matrix_linear_exists_of_mvpoly_poly_lem_44 {κ : Type} {z : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (matrixDetMatrixDef_20 : IsCardExistsPred108) (s : IsPolynomialRingsNeZeroPred D) (ir : D.IsMvpolyPolyEqZeroPred22 D.X) (L : ConvexMeasureCellNs8 D Γ Y) (matrix_linear_eq_lem_4104 : 0 < b) (p0 : 0 < p)
    (hz : ∀ i, D.ComplexAnalyticNs154 (z · i)) (nz : z D.y₀ ≠ 0) (tendstoDef_18 : ∀ y ∈ D.X, 𝒥 y ≠ 0) (polynomial_rings_eq_lem_2330 : ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous (b * j) →
      CoreArithmeticStepNs2 D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P) : ∃ Δ, PolynomialRingsLemmasNs D.X 1 z (deriv_eq_zero_lem D) Δ := by
  obtain ⟨c, matrixDetMatrixDef_20⟩ := matrixDetMatrixDef_20 D s D.n
  obtain ⟨i, hi⟩ := Function.ne_iff.1 nz
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero matrix_linear_eq_lem_4104.ne'
  refine ⟨((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 2) ^ c * Y * p ^ deriv_eq_zero_lem D, fun j n P u li => (matrixDetMatrixDef_20 D 1 ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs) Γ Y _ n _ s le_rfl
    ⟨⟨1, one_pos, Int.natAbs_pos.2 ((Int.cast_ne_zero (α := ℝ)).1 (matrix_linear_ne_zero_lem_652 (D := D))), fun i j => by rw [one_apply]; split_ifs <;> simp⟩, by simp, by simp,
      fun y m => (core_arithmetic_mem_lem_652 y).symm ▸ m, (Int.natCast_natAbs _).ge, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ L
    (fun a => polynomial_rings_eq_lem_2330 j (X i ^ (b * j) * P a) (add_one_mul b j ▸ (MvPolynomial.isHomogeneous_X_pow i _).mul (u a)))
    (Fintype.linearIndependent_iff.2 fun t e => Fintype.linearIndependent_iff.1 li t (funext fun y => ?_))).trans ?_⟩
  · have := (ir _ _ ((PolynomialRingsNs1568.K.submoduleMatrixDef D).pow_mem (hz i) (b * j)) (PolynomialRingsNs1568.K.mvpoly_poly_tot_deg_exists_lem_30 (RingHom.id ℂ) hz (∑ a, t a • P a)) fun y m =>
      mul_left_cancel₀ (pow_ne_zero j (tendstoDef_18 y m)) (by
        simpa [Finset.mul_sum, mul_left_comm] using congrFun e ⟨y, m⟩)).resolve_left (fun o => pow_ne_zero _ hi (o _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)) y y.2
    simpa using this
  · rw [mul_assoc _ (p ^ _), ← mul_pow]
    gcongr
    rw [mul_add]
    omega

end PureShimura.CoreArithmeticNs3740.U
