import Proofs.MatrixLinear.PolynomialRingsNs1072
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs2236
open PureShimura PureShimura.L Matrix Complex Metric
open PolynomialRingsNs606.PolynomialRingsNs1072 (polynomial_rings_eq_lem_74 norm_le_of_matrix_lem_16)
variable {D : PolynomialRingsNs280} {b : ℕ}

theorem norm_abs_le_lem_58 (abs_lt_lem_418 : 4 ≤ b) (l : D.n ≤ b) (h : ∀ y ∈ D.X, let T := b * (1 + ‖y‖) ^ 2
    (∀ x, ‖x‖ ^ 2 ≤ T * (x ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ x)) ∧ ∀ i j, |D.exp_norm_exists_lem_6 y i j| ≤ T) (U y N v) (o : D.ArtinGaloisNs1668 U y) (p : D.MatrixLinearNs80 U N v) (i j) :
    |(v i j : ℝ)| ≤ N * (b * (1 + ‖y‖)) ^ b := by
  obtain ⟨h1, h2⟩ := h y o.1
  obtain ⟨m, z⟩ := p.2 (Pi.single j 1)
  have k := WittSubspaceNs26.submodule_mem_lem_98 (toLinearMap₂' ℝ (matrix_linear_mem_lem_2370 D.L ℝ) (matrix_linear_prop_of_prime_lem_26 ((N : ℚ) • submoduleDef_248 (Pi.single j 1) - submoduleDef_248 (v *ᵥ Pi.single j 1)))) ⊥ (fun a ha => by
    rw [toLinearMap₂'_apply', WittSubspaceNs26.matrix_linear_mem_lem_958, z a ha]; simp) (WittSubspaceNs26.submodule_mem_lem_222 o (WittSubspaceNs26.matrix_linear_iff_lem_1258 m))
  have e : |(v i j : ℝ)| ≤ ‖matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (v *ᵥ Pi.single j 1))‖ := le_of_eq_of_le (by simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248]) (norm_le_pi_norm _ i)
  rw [toLinearMap₂'_apply', Submodule.mem_bot, ← neg_eq_zero, ← WittSubspaceNs26.matrix_linear_mem_lem_2632, show matrix_linear_prop_of_prime_lem_26 ((N : ℚ) • submoduleDef_248 (Pi.single j 1) -
    submoduleDef_248 (v *ᵥ Pi.single j 1)) = Pi.single j (N : ℝ) - matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (v *ᵥ Pi.single j 1)) from funext fun a => by
      by_cases c : a = j <;> simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, c], sub_dotProduct, single_dotProduct, sub_eq_zero] at k
  generalize matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (v *ᵥ Pi.single j 1)) = w at k e
  have mvpoly_poly_eq_lem_1986 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (le_trans (by decide) abs_lt_lem_418)
  have n : (D.n : ℝ) ≤ b ^ 2 := (Nat.cast_le.2 l).trans (le_self_pow₀ mvpoly_poly_eq_lem_1986 two_ne_zero)
  have q : D.n * (b * (1 + ‖y‖) ^ 2) ^ 2 ≤ (b * (1 + ‖y‖)) ^ b := ((mul_le_mul_of_nonneg_right n (by positivity)).trans_eq (by ring)).trans
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le mvpoly_poly_eq_lem_1986 (le_add_of_nonneg_right (norm_nonneg y))) abs_lt_lem_418)
  have MatrixLinearNs2180 : 0 ≤ b * (1 + ‖y‖) ^ 2 := by positivity
  replace h1 := h1 w
  generalize b * (1 + ‖y‖) ^ 2 = T at h1 h2 q MatrixLinearNs2180
  have s : (D.exp_norm_exists_lem_6 y *ᵥ w) j ≤ D.n * (T * ‖w‖) := (Finset.sum_le_card_nsmul Finset.univ (fun a => D.exp_norm_exists_lem_6 y j a * w a) _ fun a _ =>
    (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul (h2 j a) (norm_le_pi_norm w a) (abs_nonneg _) MatrixLinearNs2180))).trans_eq (by simp)
  have t := h1.trans (mul_le_mul_of_nonneg_left (k.symm.trans_le (mul_le_mul_of_nonneg_left s N.cast_nonneg)) MatrixLinearNs2180)
  refine e.trans (le_trans (le_of_not_gt fun c => ?_) (mul_le_mul_of_nonneg_left q N.cast_nonneg))
  linarith [mul_pos (lt_of_le_of_lt (by positivity) c) (sub_pos.2 c)]

theorem matrixLinearDef_184 {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (a : E →L[ℂ] V →L[ℂ] V) (F : V →L[ℂ] W) {e : E} {y : V} {x b : ℝ} (x1 : 1 ≤ x)
    (ha : ‖a‖ ≤ x) (he : ‖e‖ ≤ 1) (hF : ‖F‖ ≤ x) (hy : ‖y‖ ≤ x) (hb : 200 * x ^ 4 ≤ b) (z : a e y = 0) {q M : E → V →L[ℂ] V}
    (hq : ∀ g, q g = (2 : ℂ)⁻¹ • (I • 1 - a g)) (hM : ∀ g, M g = q g * a g * (q e * a e) + (1 - q g * a g) * (1 - q e * a e))
    (m1 : M e = 1) {Φ : E → W} (hΦ : ∀ g, Φ g = F (I • Ring.inverse (M g) (q g (a g y)))) : DifferentiableOn ℂ Φ (ball e b⁻¹) ∧
      (∀ g ∈ ball e b⁻¹, IsUnit (M g) ∧ ‖Φ g‖ ≤ b * ‖g - e‖) ∧ ∀ d, fderiv ℂ Φ e d = F (I • q e (a d y)) := by
  have core_arithmetic_le_lem_306 : 1 ≤ x ^ 4 := one_le_pow₀ x1
  have core_arithmetic_le_lem_5742 : 1 ≤ x ^ 2 := one_le_pow₀ x1
  have matrix_linear_eq_lem_4104 : 0 < b := by linarith
  have n1 : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have artin_galois_eq_lem_276 := a.differentiable
  have dq : Differentiable ℂ q := by rw [funext hq]; fun_prop
  have convexMeasureDef_96 : Differentiable ℂ M := by rw [funext hM]; fun_prop
  have mvpoly_poly_eq_lem_1986 : ∀ g ∈ ball e 1, ‖q g‖ ≤ 2 * x ∧ ‖q g * a g‖ ≤ 4 * x ^ 2 ∧ ‖1 - q g * a g‖ ≤ 5 * x ^ 2 := fun g m => by
    have u : ‖a g‖ ≤ x * 2 := a.le_of_opNorm_le_of_le ha (by linarith [norm_sub_norm_le g e, mem_ball_iff_norm.1 m])
    have v : ‖q g‖ ≤ 2 * x := by
      have := norm_sub_le (I • (1 : V →L[ℂ] V)) (a g)
      rw [norm_smul, norm_I] at this
      rw [hq, norm_smul, norm_inv, Complex.norm_two]
      linarith
    have w : ‖q g * a g‖ ≤ 4 * x ^ 2 := (norm_mul_le_of_le v u).trans_eq (by ring)
    exact ⟨v, w, (norm_sub_le _ _).trans (by linarith)⟩
  have polynomial_rings_eq_lem_4406 : ∀ g ∈ ball e b⁻¹, g ∈ ball e 1 ∧ ‖1 - M g‖ ≤ 2⁻¹ := fun g m => by
    have u := ball_subset_ball (inv_le_one_of_one_le₀ (by linarith)) m
    have o := mvpoly_poly_eq_lem_1986 e (mem_ball_self one_pos)
    have v := PolynomialRingsNs606.PolynomialRingsNs1072.deriv_norm_le_lem_10 (B := 41 * x ^ 4) one_pos convexMeasureDef_96.differentiableOn (fun g m => (congrArg _ (hM g)).trans_le ((norm_add_le_of_le
      (norm_mul_le_of_le (mvpoly_poly_eq_lem_1986 g m).2.1 o.2.1) (norm_mul_le_of_le (mvpoly_poly_eq_lem_1986 g m).2.2 o.2.2)).trans_eq (by ring))) u
    have w := mem_ball_iff_norm.1 m
    rw [← mul_one b⁻¹, lt_inv_mul_iff₀ matrix_linear_eq_lem_4104] at w
    rw [m1, norm_sub_rev (M g)] at v
    exact ⟨u, by linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (g - e))]⟩
  have polynomial_rings_eq_lem_3516 : ∀ g ∈ ball e b⁻¹, IsUnit (M g) := fun g m =>
    sub_sub_cancel 1 (M g) ▸ isUnit_one_sub_of_norm_lt_one ((polynomial_rings_eq_lem_4406 g m).2.trans_lt (by norm_num))
  have discrDef_14 : ∀ g ∈ ball e b⁻¹, DifferentiableAt ℂ (fun g => F ∘L (I • (Ring.inverse (M g) * q g))) g := fun g m =>
    (differentiableAt_const F).clm_comp ((((convexMeasureDef_96 g).inverse (polynomial_rings_eq_lem_3516 g m)).mul (dq g)).const_smul I)
  have val_fld_2292 : Φ = fun g => (F ∘L (I • (Ring.inverse (M g) * q g))) (a.flip y g) := funext hΦ
  refine ⟨fun g m => val_fld_2292 ▸ ((discrDef_14 g m).clm_apply (a.flip y).differentiableAt).differentiableWithinAt, fun g m => ⟨polynomial_rings_eq_lem_3516 g m, ?_⟩, fun d => ?_⟩
  · have u : ‖Ring.inverse (M g)‖ ≤ 2 := by
      have := norm_add_le_of_le n1 (norm_mul_le_of_le (polynomial_rings_eq_lem_4406 g m).2 (le_refl ‖Ring.inverse (M g)‖))
      rw [sub_mul, one_mul, Ring.mul_inverse_cancel _ (polynomial_rings_eq_lem_3516 g m), add_sub_cancel] at this
      linarith
    have v := (a (g - e)).le_of_opNorm_le_of_le (a.le_of_opNorm_le ha (g - e)) hy
    rw [map_sub, _root_.sub_apply, z, sub_zero] at v
    have w := ContinuousLinearMap.le_of_opNorm_le_of_le _ u ((q g).le_of_opNorm_le_of_le (mvpoly_poly_eq_lem_1986 g (polynomial_rings_eq_lem_4406 g m).1).1 v)
    rw [hΦ]
    refine (F.le_of_opNorm_le_of_le hF (le_of_eq_of_le (by rw [norm_smul, norm_I, one_mul]) w)).trans ?_
    linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (g - e)), mul_nonneg (zero_le_one.trans core_arithmetic_le_lem_306) (norm_nonneg (g - e))]
  · rw [val_fld_2292, ((discrDef_14 e (mem_ball_self (inv_pos.2 matrix_linear_eq_lem_4104))).hasFDerivAt.clm_apply (a.flip y).hasFDerivAt).fderiv]
    simp [z, m1]

theorem diff_on_diff_exists_of_matrix_lem (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) {G : Matrix (Fin c.N) (Fin D.n) ℂ} {R R' X b : ℝ} (matrix_linear_le_lem_2088 : 0 ≤ R) (matrix_linear_lt_lem_352 : 0 ≤ R') (s : ∀ i j k, |(D.L.c i j k : ℝ)| ≤ R)
    (core_arithmetic_le_lem_1694 : ‖mvpoly_poly_eq_lem_10 D.y₀‖ ≤ R + 1) (CoreArithmeticNs3954 : G * c.B = 1) (G2 : ∀ i j, ‖G i j‖ ≤ R') (hX : X = D.n * (D.n * R * (D.n * (R + 1))) + D.n * R' + (R + 1))
    (hb : 200 * X ^ 4 ≤ b) : ∃ (Φ : (Fin D.n → Fin D.n → ℂ) → Fin c.N → ℂ) (T : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ), 0 < b⁻¹ ∧ 0 < b ∧
    DifferentiableOn ℂ Φ (ball (polynomial_rings_eq_lem_74 1) b⁻¹) ∧ (∀ h ∈ ball (polynomial_rings_eq_lem_74 1) b⁻¹, ‖Φ h - c.cd D.y₀‖ ≤ b * ‖h - polynomial_rings_eq_lem_74 1‖) ∧
    (∀ Z, fderiv ℂ Φ (polynomial_rings_eq_lem_74 1) (polynomial_rings_eq_lem_74 (ad D.L ℂ Z)) = T Z ∧ c.B *ᵥ T Z = D.pm D.y₀ *ᵥ Z) ∧
    ∀ h, CombinatoricsGraphNs1064.CoreArithmeticNs1730 D h → polynomial_rings_eq_lem_74 (h.map ofReal) ∈ ball (polynomial_rings_eq_lem_74 1) b⁻¹ → c.pt (Φ (polynomial_rings_eq_lem_74 (h.map ofReal))) = h *ᵥ D.y₀ := by
  have m0 := CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 (D := D)
  have t1 : (0 : ℝ) ≤ D.n * (D.n * R * (D.n * (R + 1))) := by positivity
  have t2 : (0 : ℝ) ≤ D.n * R' := by positivity
  have MatrixLinearNs766 : 0 < X := by linarith
  have matrix_linear_eq_lem_4104 : 0 < b := lt_of_lt_of_le (by positivity) hb
  obtain ⟨f, hf⟩ : ∃ f : (Fin D.n → Fin D.n → ℂ) →ₗ[ℂ] IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 D.n ℂ, ∀ g v, f g v = ad D.L ℂ (of g *ᵥ mvpoly_poly_eq_lem_10 D.y₀) *ᵥ v :=
    ⟨toLin'.toLinearMap ∘ₗ matrixDef_478 D.L ℂ ∘ₗ LinearMap.applyₗ (mvpoly_poly_eq_lem_10 D.y₀) ∘ₗ toLin'.toLinearMap ∘ₗ (ofLinearEquiv ℂ).toLinearMap, fun _ _ => rfl⟩
  have fb : ∀ g v, ‖f g v‖ ≤ X * ‖g‖ * ‖v‖ := fun g v => by
    have u := (norm_le_of_matrix_lem_16 (M := of g) (norm_nonneg g) (fun i j => (norm_le_pi_norm (g i) j).trans (norm_le_pi_norm g i)) _).trans
      (mul_le_mul_of_nonneg_left core_arithmetic_le_lem_1694 (by positivity))
    rw [hf]
    generalize of g *ᵥ mvpoly_poly_eq_lem_10 D.y₀ = w at u
    have := norm_le_of_matrix_lem_16 (M := ad D.L ℂ w) (by positivity) (fun i j => le_of_eq_of_le (by
      simp [ad, Matrix.sum_apply, mulVec, dotProduct, mul_comm]) ((norm_le_pi_norm _ ()).trans ((norm_le_of_matrix_lem_16 (M := of fun _ k =>
        (D.L.c k i j : ℂ)) matrix_linear_le_lem_2088 (fun _ k => (norm_intCast _).trans_le (s k i j)) w).trans
          (mul_le_mul_of_nonneg_left u (by positivity))))) v
    rw [Fintype.card_fin] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right (show
      D.n * (D.n * R * (D.n * (R + 1))) ≤ (X : ℝ) by linarith) (norm_nonneg g))) (norm_nonneg v))
  obtain ⟨a, a1, a2⟩ : ∃ a : (Fin D.n → Fin D.n → ℂ) →L[ℂ] IsPolynomialRingsEqPred490 D.n ℂ →L[ℂ] IsPolynomialRingsEqPred490 D.n ℂ, ‖a‖ ≤ X ∧ ∀ g v,
      a (polynomial_rings_eq_lem_74 g) v = ad D.L ℂ (g *ᵥ mvpoly_poly_eq_lem_10 D.y₀) *ᵥ v := ⟨f.mkContinuous₂ X fb, f.mkContinuous₂_norm_le MatrixLinearNs766.le fb, fun g => hf _⟩
  obtain ⟨F, f1, f2⟩ : ∃ F : IsPolynomialRingsEqPred490 D.n ℂ →L[ℂ] Fin c.N → ℂ, ‖F‖ ≤ X ∧ ∀ v, F v = G *ᵥ v := ⟨_, G.mulVecLin.mkContinuous_norm_le MatrixLinearNs766.le
    fun v => (norm_le_of_matrix_lem_16 matrix_linear_lt_lem_352 G2 v).trans (mul_le_mul_of_nonneg_right (by rw [Fintype.card_fin]; linarith) (norm_nonneg v)), fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : _ → IsPolynomialRingsEqPred490 D.n ℂ →L[ℂ] IsPolynomialRingsEqPred490 D.n ℂ, ∀ g, q g = (2 : ℂ)⁻¹ • (I • 1 - a g) := ⟨_, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : _ → IsPolynomialRingsEqPred490 D.n ℂ →L[ℂ] IsPolynomialRingsEqPred490 D.n ℂ, ∀ g, M g = q g * a g * (q (polynomial_rings_eq_lem_74 1) * a (polynomial_rings_eq_lem_74 1)) +
    (1 - q g * a g) * (1 - q (polynomial_rings_eq_lem_74 1) * a (polynomial_rings_eq_lem_74 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : _ → Fin c.N → ℂ, ∀ g, Φ g = F (I • Ring.inverse (M g) (q g (a g (mvpoly_poly_eq_lem_10 D.y₀)))) := ⟨_, fun _ => rfl⟩
  have witt_subspace_eq_lem_336 : ∀ g v, q g v = (2 : ℂ)⁻¹ • (I • v - a g v) := fun g v => by rw [hq]; rfl
  have e1 : (1 : CoreArithmeticNs1920 D.n ℝ).map ofReal = 1 := Matrix.map_one _ ofReal_zero ofReal_one
  have p1 : ∀ (g : CoreArithmeticNs1920 D.n ℝ) v, q (polynomial_rings_eq_lem_74 (g.map ofReal)) (a (polynomial_rings_eq_lem_74 (g.map ofReal)) v) = D.pm (g *ᵥ D.y₀) *ᵥ v := fun g v => by
    rw [witt_subspace_eq_lem_336, a2, a2, ← matrix_linear_eq_of_matrix_lem_1158, PolynomialRingsNs280.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
  have p0 := p1 1
  rw [e1, one_mulVec] at p0
  have p2 : ∀ (g : CoreArithmeticNs1920 D.n ℝ) v, M (polynomial_rings_eq_lem_74 (g.map ofReal)) v = (D.pm (g *ᵥ D.y₀) * D.pm D.y₀ + (1 - D.pm (g *ᵥ D.y₀)) * (1 - D.pm D.y₀)) *ᵥ v :=
    fun g v => by
      simp only [hM, _root_.add_apply, ContinuousLinearMap.mul_apply, _root_.sub_apply,
        ContinuousLinearMap.one_apply, p0, p1, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec]
  obtain ⟨d1, d2, d3⟩ := matrixLinearDef_184 a F (e := polynomial_rings_eq_lem_74 1) (show (1 : ℝ) ≤ X by linarith) a1 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by rw [polynomial_rings_eq_lem_74, one_apply]; split_ifs <;> simp) f1 (by linarith) hb
    (by rw [a2, one_mulVec, matrix_linear_eq_zero_lem_986]) hq hM (ContinuousLinearMap.ext fun v => by
      rw [← e1, p2]
      simp only [add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub, MatrixLinearNs806.Ab.core_arithmetic_eq_lem_6354 m0, ContinuousLinearMap.one_apply]
      abel) hΦ
  have core_arithmetic_ne_zero_lem_70 : ∀ g : CoreArithmeticNs1920 D.n ℝ, g *ᵥ D.y₀ ∈ D.X → polynomial_rings_eq_lem_74 (g.map ofReal) ∈ ball (polynomial_rings_eq_lem_74 1) (b : ℝ)⁻¹ → Φ (polynomial_rings_eq_lem_74 (g.map ofReal)) = c.cd (g *ᵥ D.y₀) :=
    fun g u m => by
      have k := fun w => (p2 g _).symm.trans (ContinuousLinearMap.ext_iff.1 (Ring.mul_inverse_cancel _ (d2 _ m).1) w)
      have i := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun w => ⟨_, k w⟩))
      rw [hΦ, p1, f2, ← one_mulVec (c.cd _), ← CoreArithmeticNs3954, ← mulVec_mulVec, (c.bij.2 _ u).2.2]
      exact congrArg (fun w => G *ᵥ I • w) ((one_mulVec _).symm.trans ((congrArg (· *ᵥ _) i.symm).trans ((mulVec_mulVec _ _ _).symm.trans
        (congrArg _ (k _)))))
  have matrix_linear_le_lem_512 := core_arithmetic_ne_zero_lem_70 1 (by rwa [one_mulVec]) (e1.symm ▸ mem_ball_self (inv_pos.2 matrix_linear_eq_lem_4104))
  have core_arithmetic_iff_lem_736 := (d2 _ (mem_ball_self (inv_pos.2 matrix_linear_eq_lem_4104))).2
  rw [e1, one_mulVec] at matrix_linear_le_lem_512
  rw [sub_self, norm_zero, mul_zero, norm_le_zero_iff, matrix_linear_le_lem_512] at core_arithmetic_iff_lem_736
  refine ⟨Φ, G.mulVecLin ∘ₗ (D.pm D.y₀).mulVecLin, inv_pos.2 matrix_linear_eq_lem_4104, matrix_linear_eq_lem_4104, d1, fun g m => by rw [core_arithmetic_iff_lem_736, sub_zero]; exact (d2 g m).2,
    fun Z => ⟨?_, ?_⟩, fun g r m => (congrArg c.pt (core_arithmetic_ne_zero_lem_70 g (r.2 _ m0) m)).trans (c.bij.2 _ (r.2 _ m0)).2.1⟩
  · have j := congrArg (· *ᵥ Z) (matrix_linear_eq_lem_2648 D.mem)
    simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec] at j
    rw [d3, f2, witt_subspace_eq_lem_336, a2, a2, one_mulVec, matrix_eq_lem_1910 _ (mvpoly_poly_eq_lem_10 D.y₀), matrix_eq_lem_1910 Z, mulVec_neg, neg_neg, j, sub_neg_eq_add, smul_comm, smul_add, smul_smul,
      I_mul_I, neg_one_smul, neg_add_eq_sub]
    refine congrArg (G *ᵥ ·) ?_
    rw [mulVecLin_apply, PolynomialRingsNs280.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
  · obtain ⟨w, hw⟩ := ComplexAnalyticNs6.ComplexAnalyticNs104.submodule_abs_le_of_matrix_lem c matrix_linear_eq_lem_10916 submodule_eq_lem_448 Z
    show c.B *ᵥ G *ᵥ D.pm D.y₀ *ᵥ Z = _
    rw [← hw, mulVec_mulVec w G, CoreArithmeticNs3954, one_mulVec]

end PureShimuraBounds.MatrixLinearNs2236
