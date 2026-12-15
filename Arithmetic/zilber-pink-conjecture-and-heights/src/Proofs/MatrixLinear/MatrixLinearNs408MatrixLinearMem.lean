import Proofs.MatrixLinear.MatrixLinearNs408Ext
import Proofs.PolynomialRings.BPolynomialRings1212
import Proofs.CoreArithmetic.GPolynomialRingsNs2228
import Proofs.ArtinGalois.MatrixLinearNs832CoreArithmeticNs2402
import Proofs.MatrixLinear.MatrixLinearNs1066PolynomialRingsEq
import Proofs.MatrixLinear.CoreArithmeticNs170SubmoduleAbsMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832.MatrixLinearNs408
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.MatrixLinearNs14.B Filter
open PureShimura.MatrixLinearNs14.G (PolynomialRingsNs2228 submoduleMatrixDef mk coreArithmeticDef_1672 core_arithmetic_eq_lem_20770 matrix_linear_mem_lem_1170)
open PureShimura.CombinatoricsGraphNs1064.P (CoreArithmeticNs3660 polynomial_rings_iff_lem_422 mvpoly_poly_coeff_le_lem_62)
open PureShimura.MatrixLinearNs806.Ab (matrix_linear_exists_lem lam)
open PureShimura.PolynomialRingsNs2190 (matrix_linear_eq_of_mvpoly_poly_lem_112)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
variable {D D₁ : PolynomialRingsNs280} {α : Matrix (Fin D.n) (Fin D₁.n) ℚ} {z : IsPolynomialRingsEqPred490 D.n ℝ} (l : Top.SchemesCurvesNs922 D₁ D α z)
include l

open Complex in
theorem matrix_linear_mem_lem_2756 (Y : PolynomialRingsNs2228) {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (k : f ∈ D.IsNormAbsExistsPred8) : (fun y => f (submoduleMatrixMatrixDef_2 α *ᵥ y + z)) ∈ D₁.IsNormAbsExistsPred8 := by
  obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.matrix_linear_le_lem_368 D₁) (Y.matrix_linear_le_lem_368 D)
  obtain ⟨o, C, k, b⟩ := k
  have m : ∀ x ∈ c.Ω, submoduleMatrixMatrixDef_2 α *ᵥ c.pt x + z ∈ D.X := fun x hx => l.mem _ (c.bij.1 x hx).1
  obtain ⟨A, p, e⟩ := (submoduleMatrixMatrixDef_2 α).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(polynomial_rings_iff_lem_422 c).2 ((((polynomial_rings_iff_lem_422 c').1 o).comp (f := fun v => c'.cd (submoduleMatrixMatrixDef_2 α *ᵥ c.pt v + z)) (fun v h => ?_) fun v h =>
    (c'.bij.2 _ (m v h)).1).congr fun v h => congrArg f (c'.bij.2 _ (m v h)).2.1.symm), |C| * (1 + A + ‖z‖) ^ k, k, fun y hy =>
      (b _ (l.mem y hy)).trans ?_⟩
  · obtain ⟨G, e, -⟩ := matrix_linear_exists_lem c' Y.hc Y.ce (m v h)
    have a1 : (submoduleMatrixMatrixDef_2 α).map ofReal * D₁.artinGaloisDef_152 (c.pt v) = D.artinGaloisDef_152 (submoduleMatrixMatrixDef_2 α *ᵥ c.pt v + z) * (submoduleMatrixMatrixDef_2 α).map ofReal := by
      rw [PolynomialRingsNs280.artinGaloisDef_152, PolynomialRingsNs280.artinGaloisDef_152, L.matrix_eq_lem_400, L.matrix_eq_lem_400]
      exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) ((MatrixLinearNs806.CoreArithmeticNs170.submodule_abs_mem_lem_12 l.lie _).trans (by
        rw [L.matrix_linear_eq_lem_7480, Matrix.add_mul, l.cen.1, add_zero]))).trans (Matrix.map_mul (f := ofRealHom)))
    have a2 : (submoduleMatrixMatrixDef_2 α).map ofReal * D₁.pm (c.pt v) = D.pm (submoduleMatrixMatrixDef_2 α *ᵥ c.pt v + z) * (submoduleMatrixMatrixDef_2 α).map ofReal := by
      simp only [PolynomialRingsNs280.pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc, a1, Matrix.mul_assoc, a1]
    generalize submoduleMatrixMatrixDef_2 α = g at m e a2 ⊢
    obtain ⟨F, -, hF⟩ := ComplexAnalyticNs6.MatrixLinearNs984.left c'
    have o := c.op.1.eventually_mem h
    have d1 := ((LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.matrix_linear_eq_lem_6810.1 v h).differentiableAt.hasFDerivAt).add_const z
    have d2 : DifferentiableAt ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v :=
      (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v + z) v ((ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 (F.restrictScalars ℝ) _).comp
        (ComplexAnalyticNs6.ComplexAnalyticNs144.tensor_liouville_eq_lem_346 Y.hc Y.ce mvpoly_poly_coeff_le_lem_62 (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
          (o.mono fun x hx => (hF _ (m x hx)).symm)
    obtain ⟨m1, log_sum_prod_exists_lem, -⟩ := c'.bij.2 _ (m v h)
    have e1 := (HasFDerivAt.comp (g := c'.pt) (f := fun v => c'.cd (g *ᵥ c.pt v + z)) v
      (c'.matrix_linear_eq_lem_6810.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
        (d1.congr_of_eventuallyEq (o.mono fun x hx => (c'.bij.2 _ (m x hx)).2.1))
    refine (hasFDerivAt_of_restrictScalars ℝ (f' := LinearMap.toContinuousLinearMap (G * (g.map ofReal * (D₁.pm (c.pt v) * c.B))).mulVecLin)
      d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)).differentiableAt.differentiableWithinAt
    have e2 : fderiv ℝ c'.pt (c'.cd (g *ᵥ c.pt v + z)) (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
      congrArg (· w) e1
    have q := lam c' Y.hc Y.ce m1 (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v w)
    rw [e2, log_sum_prod_exists_lem, L.matrix_linear_eq_of_matrix_lem_1158, mulVec_mulVec, ← a2, ← mulVec_mulVec, lam c Y.hc Y.ce h, mulVec_smul] at q
    change (G * _) *ᵥ w = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero q, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc, e, one_mulVec]
  have : ‖submoduleMatrixMatrixDef_2 α *ᵥ y + z‖ ≤ A * ‖y‖ + ‖z‖ := (norm_add_le _ _).trans (add_le_add (e y) le_rfl)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y, norm_nonneg z]) k) (by positivity) (abs_nonneg C)
open MvPolynomial Top.MatrixLinearNs1066 MatrixLinearNs806 in
theorem matrixLinearDef_1292 (abs_subset_lem : F.IsAbsMemPred16) (pd : ArtinGaloisNs40) (lp : IsMatrixLinearIffPred88) (complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392) (sp : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (mvpoly_poly_le_of_submodule_lem : IsMatrixLinearExistsPred224) (C : D.LinearRecurrenceNs6) (C₁ : D₁.LinearRecurrenceNs6) {x} (hx : x ∈ D₁.X) :
    {x' ∈ D.X | ∀ n (Q : MvPolynomial (_ × _) AlgebraicNumbers), Q.IsHomogeneous n → (∀ y ∈ D₁.X, aeval (fun p => C₁.θ 3 y p.1 *
      C.θ 3 (submoduleMatrixMatrixDef_2 α *ᵥ y + z) p.2) Q = 0) → aeval (fun p => C₁.θ 3 x p.1 * C.θ 3 x' p.2) Q = 0}.Countable := by
  obtain ⟨E, e, combinatorics_graph_eq_lem_5482⟩ := pd D₁ D
  obtain ⟨U, -, -, hU⟩ := (sp D₁).1
  obtain ⟨G, matrixLinearDef_1292⟩ := (complex_analytic_eq_lem_166 D₁ D E e combinatorics_graph_eq_lem_5482).1 U α
  have h_eq_hyp_3632 := ((complex_analytic_eq_lem_166 D₁ D E e combinatorics_graph_eq_lem_5482).2.2 U α G matrixLinearDef_1292).2.1
  obtain ⟨y₁, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (abs_subset_lem D₁).2.2 ⊤ D₁.y₀ ⟨mvpoly_poly_coeff_le_lem_62, fun _ _ _ _ => trivial, L.matrix_linear_mem_lem_2534⟩⟩
  obtain ⟨val_le_lem_230, matrix_linear_iff_lem_120⟩ := matrix_linear_prop_lem_2202 l.lie l.cen cm (l.mem _ cm.1) (hU _ cm.1).1
  obtain ⟨⟨⟨T, t1, t2⟩, -⟩, polynomial_rings_prop_lem_664⟩ := mvpoly_poly_le_of_submodule_lem D₁ D E e combinatorics_graph_eq_lem_5482 C₁ C 3 U α G y₁ _ three_pos dvd_rfl matrix_linear_iff_lem_120 matrixLinearDef_1292
  have sg : ∀ y y', artin_galois_exists_lem_240 e (C₁.θ 3) (C.θ 3) (card_abs_prod_le_lem e y y') = fun p => C₁.θ 3 y p.1 * C.θ 3 y' p.2 := fun y y' =>
    _root_.funext fun p => by rw [artin_galois_exists_lem_240, matrix_linear_eq_lem_8066, matrix_linear_exists_lem_1056]
  refine (abs_le_lem_6 (z := z) e lp combinatorics_graph_eq_lem_5482 h_eq_hyp_3632 y₁ x).mono fun x' ⟨h1, h2⟩ => t2.ge ⟨(combinatorics_graph_eq_lem_5482.2.1 x x').2 ⟨hx, h1⟩, fun f hf => ?_⟩
  obtain ⟨n, P, a, -, rfl⟩ := t1 hf
  refine (Submodule.span_le (p := LinearMap.ker (aeval (artin_galois_exists_lem_240 e (C₁.θ 3) (C.θ 3) (card_abs_prod_le_lem e x x'))).toLinearMap)).2 ?_ (polynomial_rings_prop_lem_664 cm val_le_lem_230 n P a fun τ b => (t2.le b).2 _ hf)
  rintro Q ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩
  obtain ⟨Q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap AlgebraicNumbers ℂ) (x := Q)).2 fun c k => by
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 k; exact ⟨⟨_, core_arithmetic_exists_lem_182 d⟩, rfl⟩
  refine (aeval_map_algebraMap ℂ _ Q).trans (sg x x' ▸ h2 n Q (.of_map Subtype.val_injective witt_subspace_eq_lem_336) fun y hy => sg y _ ▸
    (aeval_map_algebraMap ℂ _ Q).symm.trans (matrix_linear_ne_zero_lem_334 _ (WittSubspaceNs26.polynomial_rings_mem_lem_546 _ _ ⟨(combinatorics_graph_eq_lem_5482.2.1 _ _).2 ⟨hy, l.mem y hy⟩, ?_⟩)))
  rw [convex_measure_ne_of_zmod_lem_2, h_eq_hyp_3632, add_sub_add_right_eq_sub, mulVec_sub]
  exact ⟨sub_mem (hU y hy).2.1 (hU _ cm.1).2.1, rfl⟩
omit l
variable {T : CombinatoricsGraphNs618} (o : ArtinGaloisNs300 T D) {C : D.LinearRecurrenceNs6} {M : ℕ} {m : T.MatrixLinearNs1644}
theorem matrix_linear_mem_lem_1800 (t : ℂˣ) (f : T.R) : (fun y => T.ev (t • o.sec y) f) ∈ CoreArithmeticNs3660 D := by
  obtain ⟨N, g, d, rfl⟩ := T.matrixLinearDef_1292 f
  refine Set.mem_of_eq_of_mem (by ext; simp [fun j => matrix_linear_eq_lem_2862 (d j)]) (sum_mem fun j (_ : j ∈ Finset.range N) =>
    (CoreArithmeticNs3660 D).smul_mem (x := fun y => T.ev (o.sec y) (g j)) ?_ (t.1 ^ j))
  obtain ⟨A, a, b⟩ := T.val_lt_lem_294 (g j)
  obtain ⟨M, p, q⟩ := (o.op A).1 a
  exact ((o.polynomial_rings_iff_lem_218 M j _ p).2 ⟨1, fun _ => 1, fun _ => g j, fun _ => ⟨d j, fun a γ s t => b a (q a γ s t)⟩, by simp⟩).1
variable {o}
open MvPolynomial in
theorem coreArithmeticDef_1682 (mvpolyPolyDef_720 : MatrixLinearNs14.IsComplexAnalyticExistsPred80) (p : 0 < M) (t : 3 ∣ M) (is : Is o 1 C M m) (x : T.X) : ∃ (B : _ → MvPolynomial m.κ AlgebraicNumbers) (s : T.X → ℂ), s x ≠ 0 ∧
    ∀ x i, aeval (fun k => T.ev x (m.z k)) (B i) = C.θ 3 (o.pr x) i * s x := by
  obtain ⟨A, l⟩ := matrix_abs_exists_lem_16 (D' := D) o 1 3
  obtain ⟨a, w, b, dg, vr, -⟩ := combinatorics_graph_ne_zero_lem_314 (ConvexMeasureNs1604.schemes_curves_mem_lem_272 D).choose_spec p t is mvpolyPolyDef_720 3 A three_pos dvd_rfl l
  simp only [ConvexMeasureNs1604.IsConvexMeasureExistsPred2, ConvexMeasureNs1604.matrix_linear_ne_zero_lem_240] at vr
  choose s s0 e using vr
  obtain ⟨k, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (matrix_linear_mem_lem_2062 (o := o) x))
  choose B q using fun I => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full (b I)).1 fun g k =>
    (dg I).2 g ((l g).2 (((is.core_arithmetic_eq_of_matrix_lem_476 g).1 k).imp fun _ => And.imp_left fun s => MatrixLinearNs806.core_arithmetic_le_lem_6248 t s)))
  exact ⟨fun i => B (Fin.cons i fun _ => k), fun x => s x * C.θ 3 (o.pr x) k ^ a, mul_ne_zero (s0 x) (pow_ne_zero _ n), fun x i =>
    (comp_aeval_apply _ _ _).symm.trans ((congrArg _ (q _)).trans ((e x _).trans (by simp [Fin.prod_univ_succ, mul_left_comm])))⟩
theorem polynomial_rings_eq_lem_4250 (Y : PolynomialRingsNs2228) (sum_le_lem_556 : MatrixLinearNs14.IsAnalyticNormEventuallyPred) (mvpolyPolyDef_720 : MatrixLinearNs14.IsComplexAnalyticExistsPred80) (pd : MatrixLinearNs806.ArtinGaloisNs40) (lp : MatrixLinearNs806.IsMatrixLinearIffPred88) (complex_analytic_eq_lem_166 : MatrixLinearNs806.IsMatrixLinearExistsPred392) (sp : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (mvpoly_poly_le_of_submodule_lem : MatrixLinearNs806.IsMatrixLinearExistsPred224) (abs_lt_lem_418 : IsPolyIffPred4) :
    IsMatrixLinearExistsPred172 := by
  intro D C M T o m p t is D₁ C₁ M₁ T₁ o₁ m₁ p₁ t₁ h_eq_hyp_6804 α z l
  obtain ⟨T', m', e, can, abs_lt_lem_418⟩ := abs_lt_lem_418 D₁ C₁ M₁ T₁ o₁ m₁ p₁ t₁ h_eq_hyp_6804
  obtain ⟨c, -⟩ := Y.matrix_linear_le_lem_368 D₁
  haveI := MatrixLinearNs14.G.matrix_linear_prop_of_mvpoly_poly_lem_2 Y (D := D₁)
  haveI := MatrixLinearNs14.G.norm_integral_eq_of_measurable_lem c Y sum_le_lem_556
  choose τ h_step_hyp_22512 using fun x => (o₁.im.2 _ x).1 (o₁.sc _ (matrix_linear_mem_lem_2062 x)).1
  have mvpolyPolyIdealDef_138 : ∀ {T D} (o : ArtinGaloisNs300 T D) (t : ℂˣ), ∀ y ∈ D.X, o.pr (t • o.sec y) = y := fun o t y k => ((o.im.2 _ _).2 ⟨t, rfl⟩).symm.trans (o.sc y k).1
  have artin_galois_le_lem_818 : ∀ f, (fun y => T.ev (o.sec (submoduleMatrixMatrixDef_2 α *ᵥ y + z)) f) ∈ D₁.IsNormAbsExistsPred8 := fun f => by simpa only [one_smul] using matrix_linear_mem_lem_2756 l Y (matrix_linear_mem_lem_1800 o 1 f)
  obtain ⟨S, s1, s2, witt_subspace_eq_lem_2272⟩ : ∃ S : AbelianHeightsNs16 m m₁ (submoduleMatrixDef D₁), (∀ y, S.σ y = o₁.sec y) ∧ (∀ x, S.π x = o₁.pr x) ∧ ∀ y, S.l y = o.sec (submoduleMatrixMatrixDef_2 α *ᵥ y + z) :=
    ⟨⟨_, fun x => ⟨_, matrix_linear_mem_lem_2062 x⟩, τ, _, fun x => (h_step_hyp_22512 x).symm, fun t y => ⟨Subtype.ext (mvpolyPolyIdealDef_138 o₁ t y y.2), (inv_mul_eq_one.1 (ConvexMeasureNs1604.artin_galois_le_lem_368 (m := m₁)
      (x := o₁.sec y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 ((h_step_hyp_22512 _).trans (by rw [mvpolyPolyIdealDef_138 o₁ t y y.2]))]))⟩, fun t f => (mk (matrix_linear_mem_lem_1800 o₁ t f)).2,
      fun f => (mk (artin_galois_le_lem_818 f)).2, fun x₁ => ⟨_, (matrixLinearDef_1292 l Y.abs_subset_lem pd lp complex_analytic_eq_lem_166 sp mvpoly_poly_le_of_submodule_lem C C₁ (matrix_linear_mem_lem_2062 (o := o₁) x₁)).image o.sec, fun x h => by
        refine ((o.im.2 _ x).1 (o.sc _ (matrix_linear_mem_lem_2062 x)).1).imp fun s q => ⟨_, ⟨_, ⟨matrix_linear_mem_lem_2062 x, fun n Q a b => ?_⟩, rfl⟩, q⟩
        obtain ⟨⟨B, u, u0, i⟩, B₁, v, v0, j⟩ := And.intro (coreArithmeticDef_1682 mvpolyPolyDef_720 p t is x) (coreArithmeticDef_1682 mvpolyPolyDef_720 p₁ t₁ h_eq_hyp_6804 x₁)
        have k : ∀ x₁ x, MvPolynomial.aeval (submoduleDef_176 m m₁ x₁ x) (MvPolynomial.aeval (fun p => (B₁ p.1).rename .inl * (B p.2).rename .inr) Q) =
            MvPolynomial.aeval (fun p => C₁.θ 3 (o₁.pr x₁) p.1 * C.θ 3 (o.pr x) p.2) Q * (v x₁ * u x) ^ n := fun x₁ x => by
          rw [MvPolynomial.comp_aeval_apply, ← matrix_linear_eq_of_mvpoly_poly_lem_112 a]
          simp only [map_mul, MvPolynomial.aeval_rename, submoduleDef_176, Sum.elim_comp_inl, Sum.elim_comp_inr, i, j, mul_mul_mul_comm]
        exact (mul_eq_zero.1 ((k _ _).symm.trans (h _ fun y t s => by
          rw [k, mvpolyPolyIdealDef_138 o₁ t y y.2, mvpolyPolyIdealDef_138 o s _ (l.mem y y.2), b y y.2, zero_mul]))).resolve_right (pow_ne_zero _ (mul_ne_zero v0 u0))⟩⟩,
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨b, matrix_linear_eq_lem_4104, N, W, ok, polynomial_rings_iff_lem_290⟩ := S.SchemesCurvesNs32
  choose ι n0 using fun y => m.prod_ne_zero_lem_6 (S.l y)
  obtain ⟨s, ws⟩ : ∃ s : Fin N → D₁.X → ℂ, ∀ a i y, W a i y = s a y * S.η i y :=
    ⟨fun a y => W a (ι y) y / S.η (ι y) y, fun a i y => (eq_div_of_mul_eq (n0 y) ((ok a).2 i _ y)).trans (mul_div_right_comm _ _ _)⟩
  have hs : ∀ a, DifferentiableOn ℂ (fun v => coreArithmeticDef_1672 (s a) (c.pt v)) c.Ω := fun a v h => by
    have d := (polynomial_rings_iff_lem_422 c).1 (artin_galois_le_lem_818 (m.z (ι ⟨_, (c.bij.1 v h).1⟩))).1 v h
    have n := witt_subspace_eq_lem_2272 _ ▸ n0 ⟨_, (c.bij.1 v h).1⟩
    refine (((polynomial_rings_iff_lem_422 c).1 (matrix_linear_mem_lem_1170 ⟨_, ((ok a).1 (ι ⟨_, (c.bij.1 v h).1⟩)).1⟩).1 v h).mul (d.inv n)).congr_of_eventuallyEq_of_mem ?_ h
    filter_upwards [Tendsto.eventually_ne d.continuousWithinAt n, self_mem_nhdsWithin] with u q r
    refine (eq_mul_inv_iff_mul_eq₀ q).2 ?_
    simp only [core_arithmetic_eq_lem_20770 _ (c.bij.1 u r).1, ws, AbelianHeightsNs16.η, witt_subspace_eq_lem_2272]
  have sc : ∀ (t : ℂˣ) y, S.π (e.x (t • y)) = S.π (e.x y) ∧ S.τ (e.x (t • y)) = t * S.τ (e.x y) := fun t y => by
    have := S.e' (t * S.τ (e.x y)) (S.π (e.x y)); rwa [mul_smul, S.e, ← (e.act y).1] at this
  let σ (a y) := (S.τ (e.x y)).1 ^ b * s a (S.π (e.x y))
  let Λ (a) : T.R →ₐ[AlgebraicNumbers] (T'.X → ℂ) := Pi.algHom _ _ fun y =>
    (Polynomial.eval₂AlgHom (T.ev (S.l (S.π (e.x y)))) (σ a y) fun _ => .all _ _).comp T.artinGaloisDef_1432
  have ev : ∀ a j f, T.PolynomialRingsNs64 j f → ∀ y, Λ a f y = σ a y ^ j * T.ev (S.l (S.π (e.x y))) f := fun a j f d y =>
    (congrArg (Polynomial.eval₂ _ _) (artin_galois_eq_lem_9866 d)).trans ((Polynomial.eval₂_monomial _ _).trans (mul_comm _ _))
  have hm : ∀ a j f, T.PolynomialRingsNs64 j f → MatrixLinearNs2814 (b * j) (Λ a f) := fun a j f d t y => by
    simp only [ev a j f d, σ, sc, Units.val_mul, mul_pow, pow_mul, mul_assoc]
  have k : ∀ a j f, T.PolynomialRingsNs64 j f → (E T').toRingHom.IsIntegralElem (Λ a f) → Λ a f ∈ (E T').range := fun a j f d ⟨P, q, r⟩ =>
    ((abs_lt_lem_418 _ _ (hm a j f d)).2 ⟨(polynomial_rings_iff_lem_422 c).2 ((((hs a).pow j).mul ((polynomial_rings_iff_lem_422 c).1 (artin_galois_le_lem_818 f).1)).congr fun v h => by
      have := S.e' 1 ⟨_, (c.bij.1 v h).1⟩
      rw [one_smul, s1] at this
      simp [ev a j f d, σ, this, core_arithmetic_eq_lem_20770 _ (c.bij.1 v h).1, witt_subspace_eq_lem_2272]), P, q, fun y =>
      (Polynomial.hom_eval₂ P _ (Pi.evalRingHom (fun _ => ℂ) y) _).symm.trans (congrFun r y)⟩).imp fun _ => funext
  let ψ := (AlgEquiv.ofInjective (E T') fun _ _ q => polynomial_rings_eq_of_mvpoly_poly_lem_898 (congrFun q)).symm
  have h_step_hyp_13224 : ∀ u, E T' (ψ u) = u := fun u => congrArg Subtype.val (ψ.symm_apply_apply u)
  have r : ∀ a f, Λ a f ∈ (E T').range := fun a f => by
    have u : ∀ f ∈ m.A ⊤ ⊤, Λ a f ∈ (E T').range := m.core_arithmetic_le_lem_2526 (S := ((E T').range.comap (Λ a)).toSubring)
      (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => let ⟨P, q, r⟩ := ((ok a).1 i).2
        k a 1 _ (m.matrix_linear_mem_lem_1776 i) ⟨_, q.map (e.r : T₁.R →+* T'.R), (Polynomial.eval₂_map _ _ _).trans ((Polynomial.eval₂_congr
          (RingHom.ext fun f => funext fun y => by exact (e.act y).2.2 f) (funext fun y => by simp [ev a 1 _ (m.matrix_linear_mem_lem_1776 i), σ, ws, AbelianHeightsNs16.η, mul_assoc]; rfl) rfl).trans
          ((Polynomial.hom_eval₂ P _ (Pi.ringHom fun y => Pi.evalRingHom (fun _ => ℂ) (e.x y)) _).symm.trans ((congrArg _ r).trans (map_zero _))))⟩
    obtain ⟨n, g, d, rfl⟩ := T.matrixLinearDef_1292 f
    letI := (E T').toRingHom.toAlgebra
    exact map_sum (Λ a) _ _ ▸ sum_mem fun j _ => k a j _ (d j) ((m.artin_galois_mem_lem_254 (g j)).map_of_comp_eq (ψ.toAlgHom.toRingHom.comp
      (((Λ a).toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict (E T').range fun f => u f f.2)) (Λ a).toRingHom (RingHom.ext fun f => h_step_hyp_13224 ⟨_, u f f.2⟩) :)
  refine ⟨T', m', e, ⟨_, N, fun a => ψ.toAlgHom.comp ((Λ a).codRestrict _ (r a)), σ, b, ⟨matrix_linear_eq_lem_4104, fun a j f d =>
    ⟨(h_step_hyp_13224 ⟨_, r a f⟩).symm.subst (motive := MatrixLinearNs2814 _) (hm a j f d), fun y => (congrFun (h_step_hyp_13224 _) y).trans (ev a j f d y)⟩⟩, fun y =>
      (polynomial_rings_iff_lem_290 (S.π (e.x y))).imp fun a ⟨i, n⟩ => mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (left_ne_zero_of_mul (ws a i _ ▸ n))⟩,
    can, fun y => ?_, fun j f d => ((abs_lt_lem_418 j _ d).1 ⟨f, fun _ => rfl⟩).1⟩
  rw [← s2]
  exact (congrArg o.pr (witt_subspace_eq_lem_2272 _)).trans (o.sc _ (l.mem _ (S.π _).2)).1

end PureShimura.MatrixLinearNs832.MatrixLinearNs408
