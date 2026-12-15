import Proofs.MatrixLinear.MatrixLinearNs826MatrixDetPrime
import Proofs.CoreArithmetic.PMatrixLinearLe
import Proofs.MatrixLinear.GMul
import Proofs.ComplexAnalytic.ComplexAnalyticNs144ComplexAnalyticNs176
import Proofs.MatrixLinear.LMatrixLinearMemPart3

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.K
open Matrix Complex Filter Topology
open PureShimura.L (artinGaloisDef_1108 matrix_eq_lem_940 matrix_linear_eq_lem_8980 matrix_eq_lem_2850 matrix_eq_lem_870 submodule_abs_mem_lem_16 bij_subset_lem)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730 IsDiffAbsExistsPred IsAbsPropPred2)
open CombinatoricsGraphNs1064.P (CoreArithmeticNs3660 polynomial_rings_iff_lem_422 core_arithmetic_mem_lem_1202 det_norm_ne_zero_lem core_arithmetic_eq_lem_21562 mvpoly_poly_coeff_le_lem_62)
open ComplexAnalyticNs6 (ComplexAnalyticNs30)
open ComplexAnalyticNs6.ComplexAnalyticNs144 (matrix_linear_prop_of_mvpoly_poly_lem_16 tensor_liouville_eq_lem_346 diff_prop_of_deriv_lem_2)
variable {D : PolynomialRingsNs280} {g : CoreArithmeticNs1920 D.n ℝ} {f : IsMatrixDetPrimeExistsPred2 D} {y : IsPolynomialRingsEqPred490 D.n ℝ} {k M : ℕ} {γ : matrixLinearDef_768 D.n}

theorem core_arithmetic_eq_lem_6522 (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (c : ComplexAnalyticNs30 D) (h : CoreArithmeticNs1730 D g) :
    DifferentiableOn ℂ (fun v => c.cd (g *ᵥ c.pt v)) c.Ω := fun v core_arithmetic_eq_lem_15176 => by
  obtain ⟨l, e⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have e' : ∀ y ∈ D.X, c.cd y = l (D.co D.y₀ y) := fun y hy =>
    (LinearMap.congr_fun e _).symm.trans (congrArg l (c.bij.2 y hy).2.2)
  have a2 : ∀ y ∈ D.X, DifferentiableAt ℝ (fun y => l (D.co D.y₀ y)) y := fun y h =>
    ((matrix_linear_prop_of_mvpoly_poly_lem_16 (l.restrictScalars ℝ) _).comp (tensor_liouville_eq_lem_346 hc ce mvpoly_poly_coeff_le_lem_62 h)).differentiableAt
  have n := c.op.1.mem_nhds core_arithmetic_eq_lem_15176
  have m := fun x (hx : x ∈ c.Ω) => h.2 _ (c.bij.1 x hx).1
  obtain ⟨m1, log_sum_prod_exists_lem, -⟩ := c.bij.2 _ (m v core_arithmetic_eq_lem_15176)
  have d1 : HasFDerivAt (fun v => g *ᵥ c.pt v) _ v :=
    g.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp v (c.matrix_linear_eq_lem_6810.1 v core_arithmetic_eq_lem_15176).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c.cd (g *ᵥ c.pt v)) v := (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v
    (a2 _ (m v core_arithmetic_eq_lem_15176)) d1.differentiableAt).congr_of_eventuallyEq (mem_of_superset n fun x hx => e' _ (m x hx))
  have d3 := (c.matrix_linear_eq_lem_6810.1 _ m1).differentiableAt.hasFDerivAt
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (g *ᵥ c.pt v)) v d3 d2.hasFDerivAt).unique
    (d1.congr_of_eventuallyEq (mem_of_superset n fun x hx => (c.bij.2 _ (m x hx)).2.1))
  have e2 := (HasFDerivAt.comp (f := c.pt) _ (a2 _ (c.bij.1 _ m1).1).hasFDerivAt d3).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (mem_of_superset (c.op.1.mem_nhds m1) fun x hx =>
      (e' _ (c.bij.1 x hx).1).symm.trans (c.bij.1 x hx).2))
  have matrix_linear_eq_lem_9940 : ∀ w, fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w) =
      g *ᵥ fderiv ℝ c.pt v w := fun w => congrArg (· w) e1
  refine (diff_prop_of_deriv_lem_2 d2 fun w => Function.LeftInverse.injective (f := fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)))
    (g := fderiv ℝ (fun y => l (D.co D.y₀ y)) (c.pt (c.cd (g *ᵥ c.pt v)))) (fun w => congrArg (· w) e2)
      ?_).differentiableWithinAt
  rw [matrix_linear_eq_lem_9940, c.cr v core_arithmetic_eq_lem_15176, c.cr _ m1, matrix_linear_eq_lem_9940, log_sum_prod_exists_lem, mulVec_neg, mulVec_mulVec, mulVec_mulVec, h.1.2]

theorem core_arithmetic_mem_lem_486 (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (c : ComplexAnalyticNs30 D) (h : CoreArithmeticNs1730 D g) (m : f ∈ D.IsNormAbsExistsPred8) :
    (fun y => f (g *ᵥ y)) ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (core_arithmetic_eq_lem_15176 : v ∈ c.Ω) => c.bij.2 _ (h.2 _ (c.bij.1 v core_arithmetic_eq_lem_15176).1)
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(polynomial_rings_iff_lem_422 c).2 ((((polynomial_rings_iff_lem_422 c).1 a).comp (core_arithmetic_eq_lem_6522 hc ce c h) fun v core_arithmetic_eq_lem_15176 => (mm v core_arithmetic_eq_lem_15176).1).congr
    fun v core_arithmetic_eq_lem_15176 => congrArg f (mm v core_arithmetic_eq_lem_15176).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (h.2 _ hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

theorem schemes_curves_prop_lem_94 (c : ComplexAnalyticNs30 D) (h : ∀ y ∈ D.X, IsMatrixLinearEventuallyPred26 D f y) : D.ComplexAnalyticNs154 f := (polynomial_rings_iff_lem_422 c).2 fun v core_arithmetic_eq_lem_15176 => by
  obtain ⟨φ, a, b⟩ := h _ (c.bij.1 v core_arithmetic_eq_lem_15176).1
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v core_arithmetic_eq_lem_15176 => by
    rw [← (c.bij.2 _ (c.bij.1 v core_arithmetic_eq_lem_15176).1).2.2, (c.bij.1 v core_arithmetic_eq_lem_15176).2]
  rw [e v core_arithmetic_eq_lem_15176] at a
  exact (DifferentiableAt.comp (f := c.B.mulVec) v a.differentiableAt
    c.B.mulVecLin.toContinuousLinearMap.differentiableAt).differentiableWithinAt.congr_of_eventuallyEq_of_mem
      (((((c.matrix_linear_eq_lem_6810.1.continuousOn v core_arithmetic_eq_lem_15176).tendsto_nhdsWithin fun x hx => (c.bij.1 x hx).1).eventually b).and
        self_mem_nhdsWithin).mono fun x h => h.1.trans (congrArg φ (e x h.2))) core_arithmetic_eq_lem_15176

theorem matrix_eq_lem_332 (γ : matrixLinearDef_768 D.n) : CombinatoricsGraphNs1064.idealIdealDef D γ k f = idealIdealDef D (artinGaloisDef_1108 ℝ γ) k f :=
  funext fun y => congrArg (f (arithmeticAction γ y) / D.detDef_26 · y ^ k) (Matrix.ext fun _ _ => (ofReal_intCast _).symm)

theorem matrix_linear_mem_lem_54 {g : CoreArithmeticNs1920 D.n ℚ} (h : D.MatrixLinearNs62 D g) : CoreArithmeticNs1730 D (submoduleMatrixMatrixDef_2 g) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (bij_subset_lem h).1.2), submodule_abs_mem_lem_16 h.2.2⟩, h.2.2.2⟩

theorem matrix_det_eq_lem_346 {g : CoreArithmeticNs1920 D.n ℚ} (h : D.MatrixLinearNs62 D g) : submoduleMatrixMatrixDef_2 g * submoduleMatrixMatrixDef_2 g⁻¹ = 1 :=
  (matrix_eq_lem_2850 _ _).symm.trans ((congrArg submoduleMatrixMatrixDef_2 (mul_nonsing_inv g (Ne.isUnit fun z => (matrix_linear_mem_lem_54 h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det g).symm.trans ((congrArg _ z).trans (map_zero _)))))).trans matrix_eq_lem_870)

theorem den {n : ℕ} (A : CoreArithmeticNs1920 n ℚ) : (Int.castRingHom ℝ).mapMatrix A.num = (A.den : ℝ) • submoduleMatrixMatrixDef_2 A := Matrix.ext fun i j => by
  simpa [submoduleMatrixMatrixDef_2, mul_comm] using
    congrArg (Rat.cast : ℚ → ℝ) ((div_eq_iff (Nat.cast_ne_zero.2 A.den_ne_zero)).1 (A.num_div_den i j))

theorem abelian_heights_eq_lem_8 {G : Type} [Group G] {Γ Λ : Subgroup G} (h : Γ.relIndex Λ ≠ 0) :
    ∃ Δ : Set G, Δ.Finite ∧ Δ ⊆ Λ ∧ ∀ γ ∈ Λ, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ Γ := by
  have := Subgroup.index_ne_zero_iff_finite.1 h
  refine ⟨Set.range fun q : Λ ⧸ Γ.subgroupOf Λ => (q.out⁻¹).1, Set.finite_range _,
    Set.range_subset_iff.2 fun q => (q.out⁻¹).2, fun γ a => ⟨_, ⟨QuotientGroup.mk ⟨γ, a⟩⁻¹, rfl⟩, ?_⟩⟩
  simpa [Subgroup.mem_subgroupOf] using
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Γ.subgroupOf Λ) ⟨γ, a⟩⁻¹)).symm

variable (cn : IsDiffAbsExistsPred)
include cn
theorem IsAbsPropPred42 (h : CoreArithmeticNs1730 D g) (hy : y ∈ D.X) : D.detDef_26 (g.map ofReal) y ≠ 0 ∧
    ∀ G, D.detDef_26 (G * g.map ofReal) y = D.detDef_26 G (g *ᵥ y) * D.detDef_26 (g.map ofReal) y :=
  ((cn D).1 _ (CombinatoricsGraphNs1064.G.CoreArithmeticNs1730.c h) y hy _ (((cn D).2.1 g h).2 y hy)).imp_right And.left

theorem matrix_eq_lem_2272 (g' : CoreArithmeticNs1920 D.n ℝ) (h : CoreArithmeticNs1730 D g) (hy : y ∈ D.X) : idealIdealDef D g k (idealIdealDef D g' k f) y = idealIdealDef D (g' * g) k f y := by
  unfold idealIdealDef
  rw [mulVec_mulVec, div_div, ← mul_pow, ← (IsAbsPropPred42 cn h hy).2]
  exact congrArg (_ / D.detDef_26 · y ^ k) (Matrix.map_mul (f := ofRealHom)).symm

theorem ideal_iff_lem_122 (hy : y ∈ D.X) : idealIdealDef D 1 k f y = f y := by
  unfold idealIdealDef
  rw [one_mulVec, Matrix.map_one _ ofReal_zero ofReal_one, core_arithmetic_eq_lem_21562 cn hy, one_pow, div_one]

theorem core_arithmetic_mem_lem_978 (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (c : ComplexAnalyticNs30 D) (h : CoreArithmeticNs1730 D g) (m : f ∈ D.IsNormAbsExistsPred8) : idealIdealDef D g k f ∈ D.IsNormAbsExistsPred8 :=
  core_arithmetic_mem_lem_1202 (core_arithmetic_mem_lem_486 hc ce c h ((CoreArithmeticNs3660 D).mul_mem m ((CoreArithmeticNs3660 D).pow_mem (det_norm_ne_zero_lem cn (g⁻¹.map ofReal)) k))) fun y hy => by
    have e := (IsAbsPropPred42 cn h hy).2 (g⁻¹.map ofReal)
    rw [show g⁻¹.map ofReal * g.map ofReal = 1 from CombinatoricsGraphNs1064.G.matrix_eq_lem_2070 (nonsing_inv_mul g h.1.1), core_arithmetic_eq_lem_21562 cn hy] at e
    unfold idealIdealDef
    rw [div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl

theorem det_eq_lem_310 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : CoreArithmeticNs1730 D (artinGaloisDef_1108 ℝ γ) := (cn D).2.2.1 γ (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 h)

theorem core_arithmetic_eq_lem_1752 (β : matrixLinearDef_768 D.n) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (hy : y ∈ D.X) : CombinatoricsGraphNs1064.idealIdealDef D γ k (CombinatoricsGraphNs1064.idealIdealDef D β k f) y = CombinatoricsGraphNs1064.idealIdealDef D (β * γ) k f y := by
  rw [matrix_eq_lem_332, matrix_eq_lem_332, matrix_eq_lem_332, matrix_eq_lem_2272 cn _ (det_eq_lem_310 cn h) hy, matrix_eq_lem_940]

theorem artin_galois_eq_lem_3544 (h : CoreArithmeticNs1730 D (artinGaloisDef_1108 ℝ γ)) : IsMatrixLinearEqPred634 D.L D.y₀ γ :=
  have mp : ∀ y : IsPolynomialRingsEqPred490 D.n ℤ, (ad D.L ℤ y).map (Int.castRingHom ℝ) = ad D.L ℝ fun i => y i := fun y =>
    Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply, -zsmul_eq_mul]
  ⟨fun x => Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective (Matrix.map_mul.trans ((congrArg _ (mp x)).trans
    ((h.1.2 _).trans ((congrArg (· * _) ((congrArg (ad D.L ℝ) (funext fun i =>
      ((Int.castRingHom ℝ).map_mulVec γ.1 x i).symm)).trans (mp _).symm)).trans Matrix.map_mul.symm)))),
    (Set.image_subset_iff.2 h.2).antisymm fun y hy => ⟨_, ((cn D).2.1 _ h).1.2 y hy,
      (mulVec_mulVec _ _ _).trans (by rw [mul_nonsing_inv _ h.1.1, one_mulVec])⟩⟩

theorem conj (lv : F.CanonicalHeights) {g : CoreArithmeticNs1920 D.n ℚ} (h : D.MatrixLinearNs62 D g) : ∃ d, 0 < d ∧ ∀ M, ∀ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * d), ∃ β' ∈ D.core_arithmetic_eq_of_matrix_lem_476 M,
    artinGaloisDef_1108 ℝ β' * submoduleMatrixMatrixDef_2 g = submoduleMatrixMatrixDef_2 g * artinGaloisDef_1108 ℝ β := by
  have u := matrix_det_eq_lem_346 h
  have u' := mul_eq_one_comm.1 u
  refine ⟨g.den * g⁻¹.den, Nat.pos_of_ne_zero (mul_ne_zero g.den_ne_zero g⁻¹.den_ne_zero), fun M β b => ?_⟩
  have key : ∀ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * (g.den * g⁻¹.den)), ∃ T : CoreArithmeticNs1920 D.n ℤ, MatrixLinearNs774 M T 1 ∧
      (Int.castRingHom ℝ).mapMatrix T = submoduleMatrixMatrixDef_2 g * artinGaloisDef_1108 ℝ β * submoduleMatrixMatrixDef_2 g⁻¹ := fun β b => by
    choose S hS using (((lv D _).1 β).1 b).2
    refine ⟨1 + M • (g.num * of S * g⁻¹.num), fun i j => ⟨_, by rw [add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩, ?_⟩
    rw [show artinGaloisDef_1108 ℝ β = 1 + ((M : ℝ) * (g.den * g⁻¹.den)) • (Int.castRingHom ℝ).mapMatrix (of S) from Matrix.ext fun i j =>
      (congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hS i j))).trans (by simp [one_apply]), map_add, map_one, map_nsmul,
      map_mul, map_mul, den, den, mul_add, add_mul, mul_one, u]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨T, t1, t2⟩ := key β b
  obtain ⟨T', -, matrix_linear_le_lem_2088⟩ := key _ (inv_mem b)
  have e : T * T' = 1 := Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective
    (show (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix 1 by
      rw [map_mul, t2, matrix_linear_le_lem_2088, map_one]
      simp only [mul_assoc]
      rw [← mul_assoc (submoduleMatrixMatrixDef_2 g⁻¹), u', one_mul, ← mul_assoc (artinGaloisDef_1108 ℝ β), (matrix_linear_eq_lem_8980 β).1, one_mul, u])
  exact ⟨⟨T, T', e, mul_eq_one_comm.1 e⟩, ((lv D M).1 _).2 ⟨artin_galois_eq_lem_3544 cn ((congrArg (CoreArithmeticNs1730 D) t2).mpr (CombinatoricsGraphNs1064.G.CoreArithmeticNs1730.mul (CombinatoricsGraphNs1064.G.CoreArithmeticNs1730.mul
    (matrix_linear_mem_lem_54 h) (det_eq_lem_310 cn b)) (inv_eq_right_inv u ▸ ((cn D).2.1 _ (matrix_linear_mem_lem_54 h)).1))), t1⟩,
    (congrArg (· * submoduleMatrixMatrixDef_2 g) t2).trans (by simp only [mul_assoc, u', mul_one])⟩

end PureShimura.MatrixLinearNs826.K
