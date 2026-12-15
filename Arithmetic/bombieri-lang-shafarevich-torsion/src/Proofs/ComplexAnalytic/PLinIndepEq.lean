import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
import Proofs.ComplexAnalytic.ComplexAnalyticNs202MatrixLinearEq
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P
open MvPolynomial CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 PolynomialRingsNs410 CoreArithmeticNs3620 ComplexAnalyticNs202
open scoped Matrix
variable {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ}

theorem ComplexAnalyticNs202.lin_indep_eq_of_matrix_lem (s : MatrixLinearNs1282 W) (c : MatrixLinearNs1568 (Fin h) 4 → ℂ) (z : ∀ v, ∑ b, c b * suppCoeffDef 4 W v b = 0) (b : MatrixLinearNs1568 (Fin h) 4) : c b = 0 := by
  have z' : ∀ w, ∑ b, c b * CoreArithmeticNs1168.K.mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 W) w = 0 := fun w => by
    have := z ((((4 : ℕ) : ℝ))⁻¹ • w)
    simp only [suppCoeffDef, smul_inv_smul₀ (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)] at this
    exact this
  let χ : MatrixLinearNs1568 (Fin h) 4 → Multiplicative ((Fin h → ℤ) × (Fin h → ℤ)) →* ℂ := fun b =>
    { toFun := fun l => ex ((2 * sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem l.toAdd) : ℝ) : ℂ)
      map_one' := by
        have : sym (IsConvexMeasureExistsPred2 b) (0 : V (Fin h)) = 0 := by simp [sym]
        rw [toAdd_one, matrix_linear_eq_zero_lem_854, this, mul_zero, Complex.ofReal_zero, torus_fourier_ne_zero_lem]
      map_mul' := fun l l' => by rw [toAdd_mul, matrix_linear_lt_lem_124, matrix_linear_eq_lem_9632, mul_add, Complex.ofReal_add, artin_galois_eq_lem_10166] }
  have inj : Function.Injective χ := fun b b' q => by
    have k : ∀ l, ∃ m : ℤ, sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem l) - sym (IsConvexMeasureExistsPred2 b') (polynomial_rings_ne_zero_of_matrix_abs_lem l) = m := fun l => complex_analytic_eq_lem_458 (mul_right_cancel₀ (torus_fourier_ne_zero_lem_4 ((2 * sym (IsConvexMeasureExistsPred2 b') (polynomial_rings_ne_zero_of_matrix_abs_lem l) : ℝ) : ℂ)) (by
      rw [one_mul, ← artin_galois_eq_lem_10166, ← Complex.ofReal_add, ← mul_add, sub_add_cancel]
      exact DFunLike.congr_fun q (Multiplicative.ofAdd l)))
    have f : ∀ (u u' : Fin 4) (m : ℤ), ((u : ℕ) : ℝ) / (4 : ℕ) - ((u' : ℕ) : ℝ) / (4 : ℕ) = m → u = u' := fun u u' m a => by
      have : ((u : ℕ) : ℝ) - (u' : ℕ) = 4 * m := by push_cast at a; linarith
      have : ((u : ℕ) : ℤ) - (u' : ℕ) = 4 * m := by exact_mod_cast this
      omega
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · obtain ⟨m, a⟩ := k (0, Pi.single i 1)
      rw [complex_analytic_eq_zero_lem_50] at a
      simp only [sym, dotProduct_single, dotProduct_zero, mul_one, sub_zero] at a
      exact f _ _ m a
    · obtain ⟨m, a⟩ := k (Pi.single i 1, 0)
      rw [complex_analytic_eq_lem_60] at a
      simp only [sym, dotProduct_single, dotProduct_zero, mul_one, zero_sub, neg_sub_neg] at a
      exact (f _ _ m a).symm
  obtain ⟨w, hw⟩ := (abs_ne_zero_lem_146 s (IsConvexMeasureExistsPred2 b)).nonempty
  have a := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom _ ℂ).comp χ inj) (fun b => c b * CoreArithmeticNs1168.K.mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 W) w) (funext fun l => by
    have q := z' (w + polynomial_rings_ne_zero_of_matrix_abs_lem l.toAdd)
    simp only [complex_analytic_eq_lem_326 s] at q
    refine mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero (l.toAdd.1 ⬝ᵥ l.toAdd.2) (neg_ne_zero.2 (one_ne_zero (α := ℂ)))) (torus_fourier_ne_zero_lem_4 (-(sym (polynomial_rings_ne_zero_of_matrix_abs_lem l.toAdd) w : ℝ)))) ?_
    rw [Finset.sum_apply, Finset.mul_sum, Pi.zero_apply, mul_zero, ← q]
    refine Finset.sum_congr rfl fun b _ => ?_
    show _ * (c b * CoreArithmeticNs1168.K.mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 W) w * ex ((2 * sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem l.toAdd) : ℝ) : ℂ)) = _
    ring) b
  exact (mul_eq_zero.1 a).resolve_right (mul_ne_zero (torus_fourier_ne_zero_lem_4 _) (add_comm (IsConvexMeasureExistsPred2 b) w ▸ hw))

theorem complex_analytic_eq_lem_818 (norm_sum_exists_of_card_lem : CanonicalHeights.IsDiffContNormExistsPred) : CanonicalHeights.IsMatrixLinearEqPred806 := by
  intro h e W c₀ ε θ finrankDef_12 T _ x τ ρ matrix_linear_nonempty_lem_12
  have s := finrankDef_12.sg
  obtain ⟨π, hπ⟩ := s.polynomial_rings_prop_lem_1754
  have mvpoly_poly_ideal_mem_lem_34 : ∀ z, ∃ v, convex_measure_exists_lem_240 W v = z := fun z => hπ ▸ π.surjective z
  have mvpolyPolyDef_596 : AnalyticOnNhd ℂ (abelianHeightsDef_556 4 W) Set.univ :=
    analytic_eq_of_diff_on_diff_lem_10 (Ω := fun _ => W) (z := fun u => u) isOpen_univ (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => s) 4
  have valDef_38 : ∀ a (v : V (Fin h)), ρ a = v → ∃ t : ℂ, t ≠ 0 ∧ suppCoeffDef 4 W v = t • (e ∘ x a) := fun a v q => (matrix_linear_nonempty_lem_12.val a v q).imp fun t k =>
    ⟨fun z => s.abelian_heights_ne_zero_lem_360 (m := 4) (by decide) (by decide) v (by rw [k, z, zero_smul]), k⟩
  have up : ∀ a (q : Q), ∃ (t : ℂ) (v : V (Fin h)), e ∘ (q • x a) = t • suppCoeffDef 4 W v := fun a q => by
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := QuotientAddGroup.mk_surjective (ρ a)
    obtain ⟨t, t0, k⟩ := valDef_38 a v core_arithmetic_eq_lem_15176.symm
    refine ⟨e q * t⁻¹, v, ?_⟩
    rw [k, mul_smul, inv_smul_smul₀ t0]
    exact funext fun i => map_mul e q (x a i)
  have IsConvexMeasureLePred102 : DenseRange (linear_recurrence_eq_of_computable_lem : PolynomialRingsStruct384 (Fin h) → V (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ))
  have matrix_det_eq_lem_252 : ∀ P, PolynomialRingsNs2168 x P ↔ ∀ (t : ℂ) z, eval₂ e (t • abelianHeightsDef_556 4 W z) P = 0 := fun P => ⟨fun q t z => by
    obtain ⟨v, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 z
    have matrix_linear_le_lem_368 : Continuous fun v => eval₂ e (t • abelianHeightsDef_556 4 W (convex_measure_exists_lem_240 W v)) P :=
      (matrix_linear_eq_lem_6810 e (Y := fun z => t • abelianHeightsDef_556 4 W z) (fun p _ => (mvpolyPolyDef_596 p trivial).const_smul (c := t)) P).continuous.comp (hπ ▸ π.continuous : Continuous (convex_measure_exists_lem_240 W))
    refine IsConvexMeasureLePred102.induction_on v (isClosed_eq matrix_linear_le_lem_368 continuous_const) fun a => ?_
    obtain ⟨u, -, k⟩ := valDef_38 _ _ (matrix_linear_nonempty_lem_12.tor a)
    rw [s.complex_analytic_eq_lem_190] at k
    rw [(eq_inv_smul_iff₀ (torus_fourier_ne_zero_lem_4 _)).2 k, smul_smul, smul_smul]
    exact all e _ P (q _) _, fun q a u => e.injective (by
    obtain ⟨t, v, k⟩ := up a u
    rw [ev, k, s.complex_analytic_eq_lem_190, smul_smul, q, map_zero])⟩
  refine ⟨fun P P' q => (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 e mvpolyPolyDef_596 P P' ((matrix_det_eq_lem_252 _).1 q)).imp (matrix_det_eq_lem_252 _).2 (matrix_det_eq_lem_252 _).2, fun P q p => ?_, fun P P' n c nz hc q => ?_⟩
  · obtain ⟨c, rfl⟩ := ComplexAnalyticNs202.mvpoly_poly_eq_lem p
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [(map_eq_zero e).1 (lin_indep_eq_of_matrix_lem s (fun b => e (c b)) (fun v => ?_) b), map_zero, zero_mul]
    have := (matrix_det_eq_lem_252 _).1 q (ex ((4 : ℕ) ^ 2 * (artinGaloisDef_132 v.1 ⬝ᵥ convex_measure_exists_lem_240 W v))) (convex_measure_exists_lem_240 W v)
    rw [← s.complex_analytic_eq_lem_190, eval₂_sum] at this
    simpa only [eval₂_mul, eval₂_C, eval₂_X] using this
  obtain ⟨d, r, r1, r2⟩ := sum_eq_lem_20 e (norm_sum_exists_of_card_lem h) mvpolyPolyDef_596 P P' n c (fun a => nz ((matrix_det_eq_lem_252 _).2 a)) hc ((matrix_det_eq_lem_252 _).1 q)
  obtain ⟨R, hR⟩ : ∃ R : V (Fin h) → ℂ, R = fun v => ex ((4 : ℕ) ^ 2 * (artinGaloisDef_132 v.1 ⬝ᵥ convex_measure_exists_lem_240 W v)) * r (convex_measure_exists_lem_240 W v) := ⟨_, rfl⟩
  have ArtinGaloisNs1956 : ∀ (t : ℂ) v, eval₂ e (t • suppCoeffDef 4 W v) P = R v * (t * eval₂ e (t • suppCoeffDef 4 W v) P') := fun t v => by
    rw [s.complex_analytic_eq_lem_190, smul_smul, r2, hR]; ring
  have CoreArithmeticNs286 : Continuous R := ComplexAnalyticNs154.cont_eq_lem_16 (Ω := W) (k := 16) ⟨r, r1, fun v => by rw [hR]; beta_reduce; congr 3; norm_num⟩
  have ArtinGaloisNs2232 : ∀ l v, R (v + polynomial_rings_ne_zero_of_matrix_abs_lem l) = ex ((4 : ℕ) ^ 2 * sym v (polynomial_rings_ne_zero_of_matrix_abs_lem l)) * R v := fun l => by
    have c1 : Continuous fun v : V (Fin h) => ex ((4 : ℕ) ^ 2 * sym v (polynomial_rings_ne_zero_of_matrix_abs_lem l)) := by unfold ex sym dotProduct; fun_prop
    refine congrFun (Continuous.ext_on (d.preimage π.toHomeomorph.isOpenMap) (show Continuous fun v => R (v + polynomial_rings_ne_zero_of_matrix_abs_lem l) by fun_prop) (c1.mul CoreArithmeticNs286) fun v m => ?_)
    obtain ⟨t, m⟩ := m
    have m : t * eval₂ e (t • abelianHeightsDef_556 4 W (convex_measure_exists_lem_240 W v)) P' ≠ 0 := by rw [← hπ]; exact m
    rw [(eq_inv_smul_iff₀ (torus_fourier_ne_zero_lem_4 _)).2 (s.complex_analytic_eq_lem_190 4 v).symm, smul_smul] at m
    have linear_recurrence_eq_lem_476 := torus_fourier_ne_zero_lem_4 ((4 : ℕ) ^ 2 * sym v (polynomial_rings_ne_zero_of_matrix_abs_lem l))
    have t0 := mul_ne_zero (left_ne_zero_of_mul m) (inv_ne_zero (torus_fourier_ne_zero_lem_4 ((4 : ℕ) ^ 2 * (artinGaloisDef_132 v.1 ⬝ᵥ convex_measure_exists_lem_240 W v))))
    have m' := right_ne_zero_of_mul m
    generalize t * (ex ((4 : ℕ) ^ 2 * (artinGaloisDef_132 v.1 ⬝ᵥ convex_measure_exists_lem_240 W v)))⁻¹ = u at t0 m'
    have a := ArtinGaloisNs1956 (u * (ex ((4 : ℕ) ^ 2 * sym v (polynomial_rings_ne_zero_of_matrix_abs_lem l)))⁻¹) (v + polynomial_rings_ne_zero_of_matrix_abs_lem l)
    rw [s.complex_analytic_eq_lem_546 (by decide), mul_smul, inv_smul_smul₀ linear_recurrence_eq_lem_476, ArtinGaloisNs1956, ← mul_assoc, ← mul_assoc, mul_left_inj' m', mul_comm u, ← mul_assoc, mul_left_inj' t0] at a
    show R (v + polynomial_rings_ne_zero_of_matrix_abs_lem l) = _ * R v
    rw [a, mul_comm, inv_mul_cancel_right₀ linear_recurrence_eq_lem_476]
  have core_arithmetic_exists_lem_1208 : ((4 : ℕ) : ℝ) ≠ 0 := by norm_num
  obtain ⟨γ, hγ⟩ := s.submodule_abs_le_of_matrix_lem (m := 4) (F := fun a => R (((4 : ℕ) : ℝ)⁻¹ • a)) (by decide) (by decide)
    ⟨fun z => r ((4 : ℂ)⁻¹ • z), r1.comp (differentiable_id.const_smul (4 : ℂ)⁻¹), fun a => by
      have e1 : convex_measure_exists_lem_240 W (((4 : ℕ) : ℝ)⁻¹ • a) = (4 : ℂ)⁻¹ • convex_measure_exists_lem_240 W a := by
        rw [← hπ, map_smul]
        funext i
        simp
      have e2 : artinGaloisDef_132 (((4 : ℕ) : ℝ)⁻¹ • a).1 = (4 : ℂ)⁻¹ • artinGaloisDef_132 a.1 := funext fun i => by simp [artinGaloisDef_132]
      rw [hR]
      beta_reduce
      rw [e1, e2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 2
      push_cast
      ring⟩ fun l => funext fun a => by
      show ex _ * R _ = R _
      rw [smul_add, inv_smul_smul₀ core_arithmetic_exists_lem_1208, ArtinGaloisNs2232, ← mul_assoc, ← artin_galois_eq_lem_10166, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_5380, matrix_linear_eq_zero_lem_214 a]
      refine (fun (A B : ℂ) (z : A = 0) => show ex A * B = B by rw [z, torus_fourier_ne_zero_lem, one_mul]) _ _ ?_
      push_cast
      ring
  have ArtinGaloisNs1226 : ∀ v, R v = ∑ b, γ b * suppCoeffDef 4 W v b := fun v => by
    have := congrFun hγ (((4 : ℕ) : ℝ) • v)
    rw [inv_smul_smul₀ core_arithmetic_exists_lem_1208, Finset.sum_apply] at this
    exact this
  obtain ⟨p, hp⟩ := complex_analytic_eq_lem_252 e
  refine ⟨∑ b, C (p (γ b)) * X b, IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_C_mul_X _ _, fun a u => ?_⟩
  obtain ⟨t, v, k⟩ := up a u
  have g : e (eval (u • x a) P) = ∑ b, γ b * e ((u • x a) b * eval (u • x a) P') := by
    rw [ev, k, ArtinGaloisNs1956, ← k, ← ev, ArtinGaloisNs1226, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, show e ((u • x a) b) = t * suppCoeffDef 4 W v b from congrFun k b]
    ring
  rw [map_sub, map_mul, map_sum, ← (hp (eval _ P)).1, g, map_sum, Finset.sum_mul, sub_eq_zero]
  exact Finset.sum_congr rfl fun b _ => by rw [(hp _).2, map_mul, eval_C, eval_X, mul_assoc]

end CanonicalHeights.P
