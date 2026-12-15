import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceExists
import Proofs.MatrixLinear.MatrixLinearNs766CoreArithmeticEq
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace PolynomialRingsNs226
variable {m n r N : ℕ}

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (B : E n →L[ℂ] E n) (w : E n) (b : Fin n) : B w b = ∑ k, w k * B (Pi.single k 1) b := by
  conv_lhs => rw [pi_eq_sum_univ' w]
  simp [map_sum, Finset.sum_apply]

theorem core_arithmetic_eq_lem_17920 (A : Fin r → E (r * n) →L[ℂ] E n) (B : Fin r → E n →L[ℂ] E n) (D : E (r * n) →L[ℝ] E (r * n))
    (hD : ∀ w, D w = core_arithmetic_exists_of_log_surj_lem fun i => A i w) :
    (Matrix.of fun a b : Fin r × Fin n => B b.1 (A b.1 (Pi.single (finProdFinEquiv a) 1)) b.2).det =
      (∏ i, (Matrix.of fun a b => B i (Pi.single a 1) b).det) * (matrix_linear_eq_lem_128 D).det := by
  rw [← det_blockDiagonal, ← det_submatrix_equiv_self (Equiv.prodComm (Fin r) (Fin n)) (blockDiagonal _),
    ← det_transpose (matrix_linear_eq_lem_128 D), ← det_submatrix_equiv_self finProdFinEquiv (matrix_linear_eq_lem_128 D)ᵀ, mul_comm (_ : ℂ), ← det_mul]
  congr 1
  ext a b
  rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b.1, of_apply, matrix_linear_prop_of_mvpoly_poly_lem_16]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [matrix_linear_eq_lem_128, hD, core_arithmetic_exists_of_log_surj_lem, blockDiagonal_apply, -finProdFinEquiv_symm_apply]
  · intro i _ h
    simp [blockDiagonal_apply, h]
  · simp

theorem deriv_eq_lem_884 {τ : Fin r → E (r * n) → E n} {y : E (r * n)} (h : ∀ i, AnalyticAt ℂ (τ i) y) (w : E (r * n)) :
    fderiv ℝ (fun y => core_arithmetic_exists_of_log_surj_lem fun i => τ i y) y w = core_arithmetic_exists_of_log_surj_lem fun i => fderiv ℂ (τ i) y w := by
  have d : HasFDerivAt (fun y => core_arithmetic_exists_of_log_surj_lem fun i => τ i y) _ y := hasFDerivAt_pi.2 fun a =>
    hasFDerivAt_pi'.1 ((h (finProdFinEquiv.symm a).1).differentiableAt.hasFDerivAt.restrictScalars ℝ)
      (finProdFinEquiv.symm a).2
  rw [d.fderiv]
  rfl

theorem deriv_eq_lem_24 {F : E m → E N} {τ : E m → E n} {κ : E n → E n} {y : E m} {j : Fin N} {b : Fin n} (polynomial_rings_le_lem_80 : AnalyticAt ℂ F y)
    (h_step_hyp_44574 : AnalyticAt ℂ τ y) (h_step_hyp_2278 : AnalyticAt ℂ κ (τ y)) (e : ∀ᶠ z in 𝓝 y, F z j = κ (τ z) b) (k : Fin m) :
    derivDef F y k j = fderiv ℂ κ (τ y) (fderiv ℂ τ y (Pi.single k 1)) b :=
  congrArg (· (Pi.single k 1)) ((hasFDerivAt_pi'.1 polynomial_rings_le_lem_80.differentiableAt.hasFDerivAt j).unique
    ((hasFDerivAt_pi'.1 (h_step_hyp_2278.differentiableAt.hasFDerivAt.comp y h_step_hyp_44574.differentiableAt.hasFDerivAt) b).congr_of_eventuallyEq e))

theorem complex_analytic_eq_lem_576 (g : CoreArithmeticNs1920 N) {p : E n → E N} {y : E n} (h : AnalyticAt ℂ p y) (j : Fin N) :
    AnalyticAt ℂ (fun z => (g *ᵥ p z) j) y :=
  analyticAt_pi_iff.1 (((LinearMap.toContinuousLinearMap g.mulVecLin).analyticAt _).comp h) j

theorem mvpoly_poly_supp_le_lem_98 {p : E n → E N} {y : E n} (h : AnalyticAt ℂ p y) (f : MatrixLinearNs2040 N) : AnalyticAt ℂ (fun z => eval (p z) f) y :=
  AnalyticAt.comp (g := fun x => eval x f) (AnalyticOnNhd.eval_mvPolynomial f _ (Set.mem_univ _)) h

end PolynomialRingsNs226

open PolynomialRingsNs226 in
theorem complex_analytic_eq_lem_810 : MatrixLinearStruct34 → IsMatrixExistsPred110 → IsDetExistsPred8 → IsDetIffPred2 := by
  intro o t1 log_sum_prod_exists_lem σ J J' G G' P Z ε hP pj G₁ X ε₁ g Ω h_step_hyp_34336 matrixLinearDef_936 hg h_step_hyp_61992
  obtain ⟨⟨e, he⟩, hl⟩ := log_sum_prod_exists_lem σ J J' G G' P Z ε hP pj g⁻¹ (isUnit_nonsing_inv_det g (Ne.isUnit matrixLinearDef_936)).ne_zero
  obtain ⟨val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := hl e he
  have gg : ∀ x, g *ᵥ (g⁻¹ *ᵥ x) = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit matrixLinearDef_936), one_mulVec]
  have ex : ∀ i z, ∃ x, ε₁ x = e i z := fun i z => by
    obtain ⟨x, m, r⟩ := pj.lines.2.le ⟨z, rfl⟩
    obtain ⟨⟨β, b⟩, h⟩ := hP.matrix_linear_nonempty_lem_12 ℂ (RingHom.id ℂ) x ((o.MatrixLinearNs1394 _ _ _ _).1.2 m)
    refine h_step_hyp_34336.lines.2.ge ⟨_, (hg _).2 ?_, (he x m β z i b r.symm).symm⟩
    rw [gg]
    exact (o.MatrixLinearNs1394 _ _ _ _).1.1 ((h β b).1 i)
  choose ψ hψ using ex
  obtain rfl : (fun i z => ε₁ (ψ i z)) = e := funext fun i => funext (hψ i)
  have h_step_hyp_31174 : ∀ i, Continuous (ψ i) := fun i => h_step_hyp_34336.lines.1.continuous_iff.2 (continuous_iff_continuousAt.2 fun z => by
    obtain ⟨c, q, -, m, h⟩ := val_fld_1682 i z
    have h0 := h.self_of_nhds
    have : ContinuousAt (fun x => matrix_linear_iff_of_submodule_lem_24 (q (c x))) z := ContinuousAt.comp (g := matrix_linear_iff_of_submodule_lem_24) (f := fun x => q (c x))
      ((o.MatrixLinearNs1394 _ J G _).2.2.2.1 h0.2.1).1 (ContinuousAt.comp (g := q) h0.1.continuousAt (c.continuousAt m))
    refine this.congr ?_
    filter_upwards [(c.continuousAt m).eventually h, c.open_source.mem_nhds m] with x a b
    rw [a.2.2, c.left_inv b]
    rfl)
  refine ⟨ψ, he, h_step_hyp_31174, fun z => ?_⟩
  obtain ⟨c, p₀, hc, hp⟩ : ∃ (c : ComplexAnalyticNs64 (σ.r * σ.n) Z.M), ∃ p₀, IsDiffMemPred c ∧ ConvexMeasureNs1122 G' ε c p₀ z :=
    ((pj.artin_galois_prop_lem_1672 _).1 (Z.artin_galois_prop_lem_1672 z) z (mem_chart_source _ z)).elim fun p h => ⟨_, p, Z.artin_galois_prop_lem_1672 z, h⟩
  have ex : ∀ i, ∃ (c' : ComplexAnalyticNs64 σ.n X.M), ∃ p₁, IsDiffMemPred c' ∧ ConvexMeasureNs1122 G₁ ε₁ c' p₁ (ψ i z) := fun i =>
    ((h_step_hyp_34336.artin_galois_prop_lem_1672 _).1 (X.artin_galois_prop_lem_1672 (ψ i z)) _ (mem_chart_source _ _)).elim fun p h => ⟨_, p, X.artin_galois_prop_lem_1672 _, h⟩
  choose c' p₁ hc' hp₁ using ex
  have h0 := hp.2.self_of_nhds
  obtain ⟨β, hβ⟩ : ∃ β, eval (p₀ (c z)) (P.h β) ≠ 0 := (hP.matrix_linear_nonempty_lem_12 ℂ (RingHom.id ℂ) _ ((o.MatrixLinearNs1394 _ _ _ _).1.2 h0.2.1)).1
  have artin_galois_eq_lem_8148 := (mvpoly_poly_supp_le_lem_98 h0.1.1 (P.h β)).continuousAt.eventually_ne hβ
  let κ : Fin σ.r → E σ.n → E σ.n := fun i u b => (g *ᵥ p₁ i u) (σ.S β i b) / (g *ᵥ p₁ i u) (σ.l β i)
  have k : ∀ i, AnalyticAt ℂ (matrixLinearDef_1486 (ψ i) c (c' i)) (c z) ∧ AnalyticAt ℂ (κ i) (matrixLinearDef_1486 (ψ i) c (c' i) (c z)) ∧
      ∀ᶠ y in 𝓝 (c z), ∀ b, P.IsConvexMeasureExistsPred2 (RingHom.id ℂ) β (p₀ y) i (σ.S β i b) = κ i (matrixLinearDef_1486 (ψ i) c (c' i) y) b := fun i => by
    have h_lt_hyp_930 : matrixLinearDef_1486 (ψ i) c (c' i) (c z) = c' i (ψ i z) := congrArg (fun x => c' i (ψ i x)) (c.left_inv hp.1)
    have matrix_linear_le_lem_368 : Tendsto (fun y => ψ i (c.symm y)) (𝓝 (c z)) (𝓝 (ψ i z)) :=
      (h_step_hyp_31174 i).continuousAt.tendsto.comp (c.tendsto_symm hp.1)
    have val_exists_lem_152 : Tendsto (matrixLinearDef_1486 (ψ i) c (c' i)) (𝓝 (c z)) (𝓝 (c' i (ψ i z))) :=
      ((c' i).continuousAt (hp₁ i).1).tendsto.comp matrix_linear_le_lem_368
    have im : IsDerivEqZeroPred8 (p₁ i) (matrixLinearDef_1486 (ψ i) c (c' i) (c z)) := by
      rw [h_lt_hyp_930]
      exact (hp₁ i).2.self_of_nhds.1
    have hq := (polynomial_rings_mem_of_mvpoly_poly_lem_170 c p₀ z β i hc hp hβ).2.2
    obtain ⟨h_step_hyp_44574, s, -, sum_eq_lem_1098⟩ := (o.CoreArithmeticNs1150 _ _ _ (p₁ i) _ _ _ im hq.self_of_nhds.1).1 (by rw [ContinuousAt, h_lt_hyp_930]; exact val_exists_lem_152)
      hq.self_of_nhds.2.1 (by
        filter_upwards [hq, val_exists_lem_152.eventually (hp₁ i).2, matrix_linear_le_lem_368.eventually ((c' i).open_source.mem_nhds (hp₁ i).1)] with y a b l
        exact a.2.2.trans (b.2.2.1.trans (congrArg ε₁ ((c' i).left_inv l))).symm)
    have e2 : ∀ᶠ y in 𝓝 (c z), s y * (g *ᵥ p₁ i (matrixLinearDef_1486 (ψ i) c (c' i) y)) (σ.l β i) = 1 ∧
        ∀ j, P.IsConvexMeasureExistsPred2 (RingHom.id ℂ) β (p₀ y) i j = s y * (g *ᵥ p₁ i (matrixLinearDef_1486 (ψ i) c (c' i) y)) j := by
      filter_upwards [sum_eq_lem_1098, artin_galois_eq_lem_8148] with y a b
      have t := congrArg (g *ᵥ ·) a.2
      simp only [gg, mulVec_smul] at t
      refine ⟨(congrFun t _).symm.trans ?_, congrFun t⟩
      rw [ConvexMeasureNs1584.IsConvexMeasureExistsPred2, ((hP.hom β).2.2 i).1]
      exact div_self b
    refine ⟨h_step_hyp_44574, analyticAt_pi_iff.2 fun b => (complex_analytic_eq_lem_576 g im.1 _).div (complex_analytic_eq_lem_576 g im.1 _)
      (right_ne_zero_of_mul_eq_one e2.self_of_nhds.1), e2.mono fun y a b => ?_⟩
    rw [a.2, eq_inv_of_mul_eq_one_left a.1, inv_mul_eq_div]
  refine ⟨c, c', fun y => eval (p₀ y) (P.u β) / eval (p₀ y) (P.h β) *
    ∏ i, (Matrix.of fun a b => fderiv ℂ (κ i) (matrixLinearDef_1486 (ψ i) c (c' i) y) (Pi.single a 1) b).det, hc, hp.1,
    (AnalyticAt.eventually_analyticAt ?_).mono fun _ h => h.differentiableAt,
    fun i => ⟨hc' i, (hp₁ i).1, (k i).1.eventually_analyticAt.mono fun _ h => h.differentiableAt⟩, ?_⟩
  · refine ((mvpoly_poly_supp_le_lem_98 h0.1.1 _).div (mvpoly_poly_supp_le_lem_98 h0.1.1 _) hβ).mul (Finset.analyticAt_fun_prod _ fun i _ => ?_)
    refine (MatrixLinearNs766.det_ne_zero_lem_122 (k := ω) fun a b => AnalyticAt.contDiffAt ?_).analyticAt
    exact analyticAt_pi_iff.1 (AnalyticAt.comp (g := fun u => derivDef (κ i) u a) (MatrixLinearNs766.cont_deriv_ne_zero_lem (k i).2.1 a) (k i).1) b
  · filter_upwards [((o.PolynomialRingsNs1846 _ _ 0 _ _ G' ε c c p₀ p₀ z).1 hp).2, c.eventually_right_inverse' hp.1, artin_galois_eq_lem_8148, hp.2,
      eventually_all.2 fun i => (k i).1.eventually_analyticAt,
      eventually_all.2 fun i => (k i).1.continuousAt.eventually (k i).2.1.eventually_analyticAt,
      eventually_all.2 fun i => (k i).2.2.eventually_nhds] with y a b h1 h2 h3 h4 h5
    have t := h_step_hyp_61992.2 c p₀ _ β hc a (by rw [b]; exact h1)
    rw [b] at t
    obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := (t1 σ J J' G G' P Z ε hP pj).2.2 p₀ y β h2.1.1 h1
    rw [t, core_arithmetic_eq_lem_20322, mul_assoc, ← core_arithmetic_eq_lem_17920 _ _ _ (deriv_eq_lem_884 h3)]
    congr 2
    ext a b
    exact deriv_eq_lem_24 (u1 b.1) (h3 b.1) (h4 b.1) ((h5 b.1).mono fun _ h => h b.2) _

end ProjectiveVarieties.CoreArithmeticNs3214
