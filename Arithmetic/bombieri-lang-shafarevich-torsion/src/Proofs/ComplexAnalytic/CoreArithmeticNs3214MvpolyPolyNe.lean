import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceExists
import Proofs.MatrixLinear.MatrixLinearNs766CoreArithmeticEq
import Proofs.PolynomialRings.CoreArithmeticNs3214MvpolyPolyCoeff
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace MatrixLinearSysNs
variable {m n r N e : ℕ} {f h : MatrixLinearNs2040 N} {x : E N}

def mvpoly_poly_ne_zero_lem_320 (f h : MatrixLinearNs2040 N) (x : E N) : ℂ := eval x f / eval x h

theorem mvpoly_poly_supp_le_lem_98 (f : MatrixLinearNs2040 N) (x : E N) : AnalyticAt ℂ (fun z => eval z f) x := AnalyticOnNhd.eval_mvPolynomial f _ (Set.mem_univ _)
theorem matrix_linear_eq_lem_6810 (h0 : eval x h ≠ 0) : AnalyticAt ℂ (mvpoly_poly_ne_zero_lem_320 f h) x := (mvpoly_poly_supp_le_lem_98 f x).div (mvpoly_poly_supp_le_lem_98 h x) h0

theorem polynomial_rings_iff_lem_290 (h0 : eval x h ≠ 0) (w : E N) :
    ∑ i, eval x (h * pderiv i f - f * pderiv i h) / eval x h ^ 2 * w i = fderiv ℂ (mvpoly_poly_ne_zero_lem_320 f h) x w := by
  have d2 := (PolynomialRingsNs1272.mvpoly_poly_coeff_ne_zero_lem_2 (PolynomialRingsNs1272.poly_eq_lem_2 x w) f).fun_div (PolynomialRingsNs1272.mvpoly_poly_coeff_ne_zero_lem_2 (PolynomialRingsNs1272.poly_eq_lem_2 x w) h) (by simpa using h0)
  rw [(PolynomialRingsNs1272.matrixDef_2 (matrix_linear_eq_lem_6810 h0).differentiableAt w).unique d2]
  simp only [zero_smul, add_zero, map_sub, map_mul]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem matrixDef_2 (L : Fin r × Fin n → E (r * n) →L[ℂ] ℂ) (u : Fin r × Fin n → E (r * n)) :
    (Matrix.of fun a b => L b (u a)).det = (Matrix.of fun a k => u a (finProdFinEquiv k)).det *
      (Matrix.of fun k b => L b (Pi.single (finProdFinEquiv k) 1)).det := by
  rw [← det_mul]
  congr 1
  ext a b
  rw [mul_apply, of_apply]
  conv_lhs => rw [pi_eq_sum_univ' (u a), map_sum, ← finProdFinEquiv.sum_comp]
  simp only [map_smul, smul_eq_mul, of_apply]

section
variable (hf : f.IsHomogeneous e) (hh : h.IsHomogeneous e)
include hf hh
theorem matrix_linear_eq_of_mvpoly_poly_lem_4 {t : ℂ} (t0 : t ≠ 0) (x : E N) : mvpoly_poly_ne_zero_lem_320 f h (t • x) = mvpoly_poly_ne_zero_lem_320 f h x := by
  rw [mvpoly_poly_ne_zero_lem_320, mvpoly_poly_ne_zero_lem_320, PolynomialRingsNs1272.matrix_linear_eq_of_mvpoly_poly_lem_4 hf, PolynomialRingsNs1272.matrix_linear_eq_of_mvpoly_poly_lem_4 hh, mul_div_mul_left _ _ (pow_ne_zero _ t0)]
theorem artin_galois_exists_lem_598 (h0 : eval x h ≠ 0) {t : ℂ} (t0 : t ≠ 0) (a : ℂ) (w : E N) :
    fderiv ℂ (mvpoly_poly_ne_zero_lem_320 f h) (t • x) (t • (a • x + w)) = fderiv ℂ (mvpoly_poly_ne_zero_lem_320 f h) x w := by
  have h1 : eval (t • x) h ≠ 0 := by
    rw [PolynomialRingsNs1272.matrix_linear_eq_of_mvpoly_poly_lem_4 hh]
    exact mul_ne_zero (pow_ne_zero _ t0) h0
  have e1 : fderiv ℂ (mvpoly_poly_ne_zero_lem_320 f h) x x = 0 := (PolynomialRingsNs1272.matrixDef_2 (matrix_linear_eq_lem_6810 h0).differentiableAt x).unique
    ((hasDerivAt_const (0 : ℂ) (mvpoly_poly_ne_zero_lem_320 f h x)).congr_of_eventuallyEq (by
      filter_upwards [(by fun_prop : ContinuousAt (fun s : ℂ => 1 + s) 0).eventually_ne (y := 0) (by simp)] with s s0
      rw [← matrix_linear_eq_of_mvpoly_poly_lem_4 hf hh s0 x, add_smul, one_smul]))
  have e2 := (PolynomialRingsNs1272.matrixDef_2 (matrix_linear_eq_lem_6810 (f := f) h1).differentiableAt (t • (a • x + w))).unique
    ((PolynomialRingsNs1272.matrixDef_2 (matrix_linear_eq_lem_6810 (f := f) h0).differentiableAt (a • x + w)).congr_of_eventuallyEq (.of_forall fun s => by
      dsimp only
      rw [smul_comm s t, ← smul_add, matrix_linear_eq_of_mvpoly_poly_lem_4 hf hh t0]))
  rw [e2, map_add, map_smul, e1, smul_zero, zero_add]
end

variable {σ : WittSubspaceNs8} {J J' : Type} {G : J → MatrixLinearNs2040 σ.N} {G' : J' → MatrixLinearNs2040 σ.N'} {P : ConvexMeasureNs1584 σ ℂ} {β : Fin σ.q}

theorem matrix_det_deriv_eq_lem_18 {x : E σ.N'} (h0 : eval x (P.h β) ≠ 0) (w : Fin σ.r × Fin σ.n → E σ.N') : P.sum_eq_lem_32 (RingHom.id ℂ) β x w =
    mvpoly_poly_ne_zero_lem_320 (P.u β) (P.h β) x * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
      fderiv ℂ (mvpoly_poly_ne_zero_lem_320 (P.ψ β b.1 (σ.S β b.1 b.2)) (P.h β)) x (w a)).det :=
  congrArg₂ (fun a b : ℂ => a * b) rfl (congrArg det (Matrix.ext fun a _ => polynomial_rings_iff_lem_290 h0 (w a)))

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 {p : E (σ.r * σ.n) → E σ.N'} {y : E (σ.r * σ.n)} (h0 : eval (p y) (P.h β) ≠ 0)
    (u : Fin σ.r × Fin σ.n → E (σ.r * σ.n)) : P.sum_eq_lem_32 (RingHom.id ℂ) β (p y) (fun a => fderiv ℂ p y (u a)) =
      (Matrix.of fun a k => u a (finProdFinEquiv k)).det * P.sum_eq_lem_32 (RingHom.id ℂ) β (p y) (matrixLinearDef_1116 p y) := by
  rw [matrix_det_deriv_eq_lem_18 h0 (matrixLinearDef_1116 p y), mul_left_comm, matrix_det_deriv_eq_lem_18 h0]
  exact congrArg₂ (fun a b : ℂ => a * b) rfl (matrixDef_2 (fun b => fderiv ℂ (mvpoly_poly_ne_zero_lem_320 (P.ψ β b.1 (σ.S β b.1 b.2)) (P.h β)) (p y) ∘L fderiv ℂ p y) u)

theorem hom (hP : ConvexMeasureStruct14 G G' P) {x : E σ.N'} (h0 : eval x (P.h β) ≠ 0) {t : ℂ} (t0 : t ≠ 0) : eval (t • x) (P.h β) ≠ 0 ∧
    ∀ (a : Fin σ.r × Fin σ.n → ℂ) (w : Fin σ.r × Fin σ.n → E σ.N'),
      P.sum_eq_lem_32 (RingHom.id ℂ) β (t • x) (fun i => t • (a i • x + w i)) = P.sum_eq_lem_32 (RingHom.id ℂ) β x w := by
  obtain ⟨a1, a2, a3⟩ := hP.hom β
  have h1 : eval (t • x) (P.h β) ≠ 0 := by
    rw [PolynomialRingsNs1272.matrix_linear_eq_of_mvpoly_poly_lem_4 a1]
    exact mul_ne_zero (pow_ne_zero _ t0) h0
  refine ⟨h1, fun a w => ?_⟩
  rw [matrix_det_deriv_eq_lem_18 h0, matrix_det_deriv_eq_lem_18 h1, matrix_linear_eq_of_mvpoly_poly_lem_4 a2 a1 t0]
  exact congrArg₂ (fun a b : ℂ => a * b) rfl (congrArg det (Matrix.ext fun i b => artin_galois_exists_lem_598 ((a3 _).2 _) a1 h0 t0 _ _))

theorem matrix_det_eq_lem_112 {p : E (σ.r * σ.n) → E σ.N'} {y : E (σ.r * σ.n)} (a : AnalyticAt ℂ p y) (h0 : eval (p y) (P.h β) ≠ 0) :
    (∀ i, AnalyticAt ℂ (fun z => P.IsConvexMeasureExistsPred2 (RingHom.id ℂ) β (p z) i) y) ∧ P.sum_eq_lem_32 (RingHom.id ℂ) β (p y) (matrixLinearDef_1116 p y) =
      eval (p y) (P.u β) / eval (p y) (P.h β) * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
        derivDef (fun z => P.IsConvexMeasureExistsPred2 (RingHom.id ℂ) β (p z) b.1) y (finProdFinEquiv a) (σ.S β b.1 b.2)).det := by
  have k : ∀ i, AnalyticAt ℂ (fun z => P.IsConvexMeasureExistsPred2 (RingHom.id ℂ) β (p z) i) y := fun i =>
    analyticAt_pi_iff.2 fun j => AnalyticAt.comp (g := mvpoly_poly_ne_zero_lem_320 (P.ψ β i j) (P.h β)) (matrix_linear_eq_lem_6810 h0) a
  refine ⟨k, (matrix_det_deriv_eq_lem_18 h0 _).trans (congrArg₂ (fun a b : ℂ => a * b) rfl (congrArg det (Matrix.ext fun i b => ?_)))⟩
  exact congrArg (· (Pi.single (finProdFinEquiv i) 1))
    (((matrix_linear_eq_lem_6810 (f := P.ψ β b.1 (σ.S β b.1 b.2)) h0).differentiableAt.hasFDerivAt.comp y a.differentiableAt.hasFDerivAt).unique
      (hasFDerivAt_pi'.1 (k b.1).differentiableAt.hasFDerivAt (σ.S β b.1 b.2)))

theorem polynomial_rings_prop_of_matrix_det_lem_6 (hP : ConvexMeasureStruct14 G G' P) {p p' : E (σ.r * σ.n) → E σ.N'} {τ : E (σ.r * σ.n) → E (σ.r * σ.n)}
    {s : E (σ.r * σ.n) → ℂ} {y : E (σ.r * σ.n)} (a : AnalyticAt ℂ p y) (a' : AnalyticAt ℂ p' (τ y)) (h_step_hyp_44574 : AnalyticAt ℂ τ y)
    (as : AnalyticAt ℂ s y) (q : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (h0 : eval (p y) (P.h β) ≠ 0) :
    eval (p' (τ y)) (P.h β) ≠ 0 ∧ (matrix_linear_eq_lem_128 (fderiv ℝ τ y)).det * P.sum_eq_lem_32 (RingHom.id ℂ) β (p' (τ y)) (matrixLinearDef_1116 p' (τ y)) =
      P.sum_eq_lem_32 (RingHom.id ℂ) β (p y) (matrixLinearDef_1116 p y) := by
  obtain ⟨s0, e0⟩ := q.self_of_nhds
  obtain ⟨h1, h2⟩ := hom hP h0 s0
  have d : ∀ w, fderiv ℂ p' (τ y) (fderiv ℂ τ y w) = s y • fderiv ℂ p y w + fderiv ℂ s y w • p y := fun w =>
    congrArg (· w) ((a'.differentiableAt.hasFDerivAt.comp y h_step_hyp_44574.differentiableAt.hasFDerivAt).unique
      ((as.differentiableAt.hasFDerivAt.fun_smul a.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        (q.mono fun _ h => h.2)))
  rw [← e0] at h1
  refine ⟨h1, ?_⟩
  rw [← h2 fun i => (s y)⁻¹ * fderiv ℂ s y (Pi.single (finProdFinEquiv i) 1), ← e0, ← det_transpose,
    ← det_submatrix_equiv_self finProdFinEquiv, (h_step_hyp_44574.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine (matrix_linear_prop_of_mvpoly_poly_lem_16 h1 fun i => fderiv ℂ τ y (Pi.single (finProdFinEquiv i) 1)).symm.trans (congrArg _ (funext fun i => ?_))
  rw [d, smul_add, smul_smul, mul_inv_cancel_left₀ s0, add_comm]
  rfl

end MatrixLinearSysNs

open MatrixLinearSysNs in
theorem complex_analytic_eq_lem_240 : MatrixLinearStruct34 → IsMatrixExistsPred110 := by
  intro o σ J J' G G' P Z ε hP pj
  have pt := o.PolynomialRingsNs1846 (σ.r * σ.n) σ.N' 0 J' Z.M G' ε
  have cl := o.MatrixLinearNs1394 σ.N' J' G'
  choose Q hQ using fun x : Z.M => (pj.artin_galois_prop_lem_1672 _).1 (Z.artin_galois_prop_lem_1672 x) x (mem_chart_source _ x)
  refine ⟨?_, fun t x m β w hw => ?_, fun p y β => matrix_det_eq_lem_112⟩
  · have k := fun x => hP.matrix_linear_nonempty_lem_12 ℂ (RingHom.id ℂ) _ ((cl _).1.2 (hQ x).2.self_of_nhds.2.1)
    choose B hB using fun x => (k x).1
    have key : ∀ (c : ComplexAnalyticNs64 (σ.r * σ.n) Z.M) p x β, ConvexMeasureNs1122 G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
        detDef_4 (fun x => P.sum_eq_lem_32 (RingHom.id ℂ) (B x) (Q x (chartAt (E (σ.r * σ.n)) x x))
          (matrixLinearDef_1116 (Q x) (chartAt (E (σ.r * σ.n)) x x))) c (c x) = P.sum_eq_lem_32 (RingHom.id ℂ) β (p (c x)) (matrixLinearDef_1116 p (c x)) := by
      intro c p x β hp h0
      obtain ⟨-, t, s, core_arithmetic_eq_lem_10620, w⟩ := (pt c _ p (Q x) x).2 ((pt c c p p x).1 hp).1 ((pt _ c _ p x).1 (hQ x)).1
      have u := (hQ x).2.self_of_nhds
      have e : (chartAt (E (σ.r * σ.n)) x ∘ c.symm) (c x) = chartAt (E (σ.r * σ.n)) x x := congrArg _ (c.left_inv hp.1)
      obtain ⟨h1, h2⟩ := polynomial_rings_prop_of_matrix_det_lem_6 (p' := Q x) hP hp.2.self_of_nhds.1.1 (by rw [e]; exact u.1.1) t core_arithmetic_eq_lem_10620 w h0
      rw [e] at h1 h2
      rw [detDef_4, toP, c.left_inv hp.1, ← h2]
      exact congrArg₂ (fun a b : ℂ => a * b) rfl ((((k x).2 β h1).2 _ (hB x)).2 _ fun a =>
        ((cl _).2.1 u.2.1 _).2 ((u.2.2.2 _).2 ⟨0, Pi.single (finProdFinEquiv a) 1, by rw [zero_smul, zero_add]; rfl⟩))
    refine ⟨_, fun x => ⟨_, Z.artin_galois_prop_lem_1672 x, mem_chart_source _ x, ?_⟩, fun c p x β _ => key c p x β⟩
    have q := hQ x
    have n0 : eval (Q x (chartAt (E (σ.r * σ.n)) x x)) (P.h (B x)) ≠ 0 := hB x
    generalize chartAt (E (σ.r * σ.n)) x = c at q n0 ⊢
    generalize Q x = p at q n0
    generalize B x = β at n0
    have a := q.2.self_of_nhds.1.1
    have f : AnalyticAt ℂ (fun y => mvpoly_poly_ne_zero_lem_320 (P.u β) (P.h β) (p y) * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
        derivDef (fun z => P.IsConvexMeasureExistsPred2 (RingHom.id ℂ) β (p z) b.1) y (finProdFinEquiv a) (σ.S β b.1 b.2)).det) (c x) := by
      refine (AnalyticAt.comp (g := mvpoly_poly_ne_zero_lem_320 (P.u β) (P.h β)) (matrix_linear_eq_lem_6810 n0) a).mul ?_
      simp only [det_apply', of_apply]
      exact Finset.analyticAt_fun_sum _ fun π _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ =>
        analyticAt_pi_iff.1 (MatrixLinearNs766.cont_deriv_ne_zero_lem ((matrix_det_eq_lem_112 a n0).1 _) _) _)
    refine (f.congr ?_).eventually_analyticAt.mono fun _ => AnalyticAt.differentiableAt
    filter_upwards [((pt c c p p x).1 q).2, (AnalyticAt.comp (g := fun z => eval z (P.h β)) (mvpoly_poly_supp_le_lem_98 _ _) a).continuousAt.eventually_ne n0,
      c.eventually_right_inverse' q.1, q.2] with y r n1 m u
    have t := key c p _ β r (by rw [m]; exact n1)
    rw [m] at t
    exact (t.trans (matrix_det_eq_lem_112 u.1.1 n1).2).symm
  · by_cases h0 : eval x (P.h β) = 0
    · exact mul_eq_zero_of_left (div_eq_zero_iff.2 (.inr h0)) _
    obtain ⟨z, e⟩ := pj.lines.2.ge ⟨x, m, rfl⟩
    have q := hQ z
    have hc := Z.artin_galois_prop_lem_1672 z
    generalize chartAt (E (σ.r * σ.n)) z = c at q hc
    generalize Q z = p at q
    have u := q.2.self_of_nhds
    rw [c.left_inv q.1, e] at u
    obtain ⟨a, a0, rfl⟩ := (((cl _).2.2.2.1 u.2.1.1).2.2 x m.1).1 u.2.2.1
    have h1 := (hom hP h0 (inv_ne_zero a0)).1
    rw [inv_smul_smul₀ a0] at h1
    choose b v core_arithmetic_eq_lem_15176 using fun i => (u.2.2.2 (w i)).1
      (((((cl _).2.2.2.2 _ pj.form u.2.1).2 a a0).2 _).1 (((cl _).2.1 m _).1 (hw i)))
    have e1 : w = fun i => a • ((a⁻¹ * b i) • p (c z) + fderiv ℂ p (c z) (a⁻¹ • v i)) := funext fun i => by
      rw [core_arithmetic_eq_lem_15176, map_smul, mul_smul, ← smul_add, smul_inv_smul₀ a0]
    rw [e1, (hom hP h1 a0).2, matrix_linear_prop_of_mvpoly_poly_lem_16 h1, ← t.2 c p z β hc q h1, detDef_4, Pi.zero_apply, mul_zero, mul_zero]

end ProjectiveVarieties.CoreArithmeticNs3214
