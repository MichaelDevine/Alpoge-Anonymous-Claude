import Proofs.ComplexAnalytic.PolynomialRingsNs120ContInjCard
import Proofs.ComplexAnalytic.ComplexAnalyticNs172SuppCoeffEq
import Proofs.MatrixLinear.PureShimuraMatrixLinearEq
import Proofs.CoreArithmetic.CoreArithmeticNs1408MatrixLinearEq
import Proofs.MatrixLinear.NContSubmoduleExp
import Proofs.CoreArithmetic.LCoreArithmetic1290

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.ComplexAnalyticNs172
open PureShimura Matrix Complex Metric Filter Topology Function.Periodic
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open PureShimura.N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 matrix_linear_prop_lem_28 injDef_100 core_arithmetic_eq_lem_13730 det_eq_lem_66)
open PureShimura.CombinatoricsGraphNs1064.P (CombinatoricsGraphNs820 computable_eq_lem_48 E mvpoly_poly_coeff_le_lem_62 matrix_linear_eq_lem_7698 matrix_eq_lem_1374)
open scoped Real
structure PolynomialRingsNs2228 : Prop where
  (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (ev : N.IsContSubmoduleExpEqZeroPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10)
variable {D : PolynomialRingsNs280} {x y y' e : IsPolynomialRingsEqPred490 D.n ℝ} {A g : CoreArithmeticNs1920 D.n ℂ}

def IsMultiplicativeSpectrumPoint (A : CoreArithmeticNs1920 D.n ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := y ∈ D.X ∧ D.mvpoly_poly_coeff_ne_zero_lem y * A = A ∧ ∃ u, A * u = D.mvpoly_poly_coeff_ne_zero_lem y
theorem IsMultiplicativeSpectrumPoint.mvpoly_poly_eq_lem_4 (h : IsMultiplicativeSpectrumPoint A x) (a : MatrixLinearNs34 D g) (t : IsTensorLiouvilleMemPred2 D g x y) : IsMultiplicativeSpectrumPoint (g * A) y := by
  obtain ⟨hx, h, u, k⟩ := h
  have m := CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_120 hx a t
  refine ⟨t.1, by rw [← h, ← mul_assoc g, matrix_eq_lem_1374 m.a], u * (g⁻¹ * D.mvpoly_poly_coeff_ne_zero_lem y), ?_⟩
  rw [mul_assoc, matrix_eq_lem_1374 k, m.b, mul_nonsing_inv_cancel_left _ _ m.u]
theorem IsMultiplicativeSpectrumPoint.to (h : IsMultiplicativeSpectrumPoint A x) (a : MatrixLinearNs34 D g) (h' : IsMultiplicativeSpectrumPoint (g * A) y) : IsTensorLiouvilleMemPred2 D g x y := by
  obtain ⟨-, h, u, k⟩ := h
  obtain ⟨hy, h', u', k'⟩ := h'
  have s := (a.2 (mvpoly_poly_eq_lem_10 x)).symm
  have q : matrix_linear_prop_lem_28 (ad D.L ℂ (g *ᵥ mvpoly_poly_eq_lem_10 x)) * g = g * D.mvpoly_poly_coeff_ne_zero_lem x := by
    simp only [matrix_linear_prop_lem_28, PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.artinGaloisDef_152, sq, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, s, matrix_eq_lem_1374 s]
  have t : ∀ {a b}, matrix_linear_prop_lem_28 (ad D.L ℂ b) * matrix_linear_prop_lem_28 (ad D.L ℂ a) = matrix_linear_prop_lem_28 (ad D.L ℂ a) → injDef_100 (ad D.L ℂ a) * injDef_100 (ad D.L ℂ b) = injDef_100 (ad D.L ℂ a) :=
    fun h => transpose_injective (det_eq_lem_66 (L.det_ne_zero_lem_14 D.mem) (by rw [transpose_mul, mul_assoc, core_arithmetic_eq_lem_13730, ← mul_assoc, core_arithmetic_eq_lem_13730, mul_assoc, h]))
  refine ⟨hy, N.CoreArithmeticNs322.core_arithmetic_eq_lem_25422 (N.CoreArithmeticNs322.convexMeasureDef_370 (N.CoreArithmeticNs322.convexMeasureDef_696 hy) (t (det_eq_lem_66 a.1.ne_zero ?_)) (t ?_))⟩
  · rw [mul_assoc, q, ← k, ← mul_assoc g]; exact matrix_eq_lem_1374 h' u
  · show _ * D.mvpoly_poly_coeff_ne_zero_lem y = D.mvpoly_poly_coeff_ne_zero_lem y
    rw [← k', mul_assoc g, matrix_eq_lem_1374 q, mul_assoc, matrix_eq_lem_1374 h]
theorem IsMultiplicativeSpectrumPoint.mul (h : IsMultiplicativeSpectrumPoint A y) (d : g.det ≠ 0) : IsMultiplicativeSpectrumPoint (A * g) y :=
  ⟨h.1, matrix_eq_lem_1374 h.2.1 g, h.2.2.elim fun u k => ⟨g⁻¹ * u, by rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, k]⟩⟩
theorem IsMultiplicativeSpectrumPoint.smul (h : IsMultiplicativeSpectrumPoint A y) {t : ℂ} (n : t ≠ 0) : IsMultiplicativeSpectrumPoint (t • A) y :=
  ⟨h.1, by rw [mul_smul_comm, h.2.1], h.2.2.elim fun u k => ⟨t⁻¹ • u, by rw [smul_mul_smul_comm, mul_inv_cancel₀ n, one_smul, k]⟩⟩
theorem complex_analytic_prop_of_tendsto_lem {l : Filter ℂ} [l.NeBot] {a b : ℂ → IsPolynomialRingsEqPred490 D.n ℝ} (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y)) (m : y ∈ D.X)
    (h : ∀ᶠ s in l, IsTensorLiouvilleMemPred2 D g (a s) (b s)) : IsTensorLiouvilleMemPred2 D g x y := by
  have c : Continuous (mvpoly_poly_eq_lem_10 : IsPolynomialRingsEqPred490 D.n ℝ → _) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
  have c2 : Continuous D.mvpoly_poly_coeff_ne_zero_lem := by unfold PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem PolynomialRingsNs280.artinGaloisDef_152 ad mvpoly_poly_eq_lem_10; fun_prop
  have matrix_linear_eq_lem_12938 : Continuous fun p : IsPolynomialRingsEqPred490 D.n ℝ × IsPolynomialRingsEqPred490 D.n ℝ => mvpoly_poly_eq_lem_10 p.2 - g *ᵥ mvpoly_poly_eq_lem_10 p.1 :=
    (c.comp continuous_snd).sub ((continuous_const (y := g)).matrix_mulVec (c.comp continuous_fst))
  have combinatoricsGraphDef_634 : Continuous fun p : IsPolynomialRingsEqPred490 D.n ℝ × IsPolynomialRingsEqPred490 D.n ℝ => D.mvpoly_poly_coeff_ne_zero_lem p.2 := c2.comp continuous_snd
  have := (isClosed_eq (combinatoricsGraphDef_634.matrix_mulVec matrix_linear_eq_lem_12938) matrix_linear_eq_lem_12938).mem_of_tendsto (ha.prodMk_nhds hb) (h.mono fun _ u => u.2)
  exact ⟨m, this⟩

def coreArithmeticDef_2528 (A : CoreArithmeticNs1920 D.n ℂ) (o : Option (Fin D.n × Fin D.n)) : ℂ :=
  o.elim (computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) A).det fun q => (A * (computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) A).adjugate) q.1 q.2
theorem complex_analytic_mem_lem_164 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {A : X → CoreArithmeticNs1920 D.n ℂ} (h : PolynomialRingsRingNs 𝓡 A) (o) : (fun s => coreArithmeticDef_2528 (A s) o) ∈ 𝓡 := by
  have k : PolynomialRingsRingNs 𝓡 fun s => computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) (A s) := (((PolynomialRingsRingNs.const _).mul h).mul (PolynomialRingsRingNs.const _)).add (PolynomialRingsRingNs.const _)
  let B : CoreArithmeticNs1920 D.n 𝓡 := of fun i j => ⟨_, k i j⟩
  let φ := fun s => (Pi.evalRingHom (fun _ => ℂ) s).comp 𝓡.val.toRingHom
  rcases o with _ | q
  exacts [(congrArg (· ∈ 𝓡) (funext fun s => (φ s).map_det B)).mp B.det.2, h.mul (fun i j => (congrArg (· ∈ 𝓡)
    (funext fun s => congrFun (congrFun ((φ s).map_adjugate B) i) j)).mp (B.adjugate i j).2) q.1 q.2]
theorem complex_analytic_eq_lem_140 {Z Z' : IsPolynomialRingsEqPred490 D.n ℂ} (c : ad D.L ℂ Z * ad D.L ℂ Z' = ad D.L ℂ Z' * ad D.L ℂ Z) (t : ad D.L ℂ Z * ad D.L ℂ Z' * ad D.L ℂ Z' = 0)
    (t' : ad D.L ℂ Z * ad D.L ℂ Z * ad D.L ℂ Z' = 0) : D.e2 (Z + Z') = D.e2 Z * D.e2 Z' :=
  (congrArg L.matrixLinearDef_1088 (L.matrix_linear_eq_lem_7480 _ _)).trans (L.core_arithmetic_eq_lem_11994 c t t')
theorem artin_galois_ne_zero_lem_586 : D.e2 0 = 1 := by rw [PolynomialRingsNs280.e2, L.sum_eq_zero_lem_176]; simp
theorem matrix_linear_eq_lem_12938 (h : ad D.L ℝ e ^ 3 = 0) : ad D.L ℂ (mvpoly_poly_eq_lem_10 e) * ad D.L ℂ (mvpoly_poly_eq_lem_10 e) * ad D.L ℂ (mvpoly_poly_eq_lem_10 e) = 0 := by
  have := congrArg ofRealHom.mapMatrix h
  rwa [map_pow, map_zero, pow_three', show ofRealHom.mapMatrix _ = _ from (L.matrix_eq_lem_400 e).symm] at this
theorem complex_analytic_lt_lem_18 (h : ad D.L ℝ e ^ 3 = 0) (w z : ℂ) : D.e2 ((w + z) • mvpoly_poly_eq_lem_10 e) = D.e2 (w • mvpoly_poly_eq_lem_10 e) * D.e2 (z • mvpoly_poly_eq_lem_10 e) := by
  rw [add_smul, complex_analytic_eq_lem_140] <;> simp only [L.matrix_linear_eq_zero_lem_1314, smul_mul_smul_comm, matrix_linear_eq_lem_12938 h, smul_zero, mul_comm w z]

variable (H : PolynomialRingsNs2228)
include H
theorem IsMultiplicativeSpectrumPoint.eq (h : IsMultiplicativeSpectrumPoint A y) (h' : IsMultiplicativeSpectrumPoint A y') : y' = y := (((H.artinGaloisDef_260 D).2.2 y h.1).2.2.2 1 y N.CoreArithmeticNs322.matrix_linear_eq_zero_lem_90 (N.CoreArithmeticNs322.det_ne_zero_lem_2 h.1)).1 _
  (h.to N.CoreArithmeticNs322.matrix_linear_eq_zero_lem_90 ((one_mul A).symm ▸ h'))
theorem complex_analytic_eq_zero_lem_20 (h : y ∈ D.X) : IsMultiplicativeSpectrumPoint (E D y * D.mvpoly_poly_coeff_ne_zero_lem D.y₀) y :=
  IsMultiplicativeSpectrumPoint.mvpoly_poly_eq_lem_4 ⟨mvpoly_poly_coeff_le_lem_62, matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62, 1, mul_one _⟩ (CombinatoricsGraphNs1064.P.artin_galois_eq_lem_7100 H.ch H.artinGaloisDef_260 h).1 (CombinatoricsGraphNs1064.P.artin_galois_eq_lem_7100 H.ch H.artinGaloisDef_260 h).2.1
theorem log_le_lem (h : ad D.L ℝ e ^ 3 = 0) (m : x ∈ D.X) : IsTensorLiouvilleMemPred2 D (D.e2 (mvpoly_poly_eq_lem_10 e)) x (NormedSpace.exp (ad D.L ℝ e) *ᵥ x) :=
  (H.ev.2 D).2 e h ▸ MatrixLinearNs826.CoreArithmeticNs1408.core_arithmetic_eq_lem_1526 ((L.det_mem_lem_16 D e).2 x m)
theorem complex_analytic_exists_lem_94 (h : ad D.L ℝ e ^ 3 = 0) (w : ℂ) : MatrixLinearNs34 D (D.e2 (w • mvpoly_poly_eq_lem_10 e)) :=
  (H.artinGaloisDef_260 D).1 _ (by rw [L.matrix_linear_eq_zero_lem_1314, smul_pow, pow_three' (ad _ _ _), matrix_linear_eq_lem_12938 h, smul_zero])
theorem tensor_liouville_le_lem_2 (h : ad D.L ℝ e ^ 3 = 0) {w : ℂ} (i : w.im = 0) (m : x ∈ D.X) : ∃ y, IsTensorLiouvilleMemPred2 D (D.e2 (w • mvpoly_poly_eq_lem_10 e)) x y :=
  ⟨_, (show mvpoly_poly_eq_lem_10 (w.re • e) = w • mvpoly_poly_eq_lem_10 e from funext fun k => (ofReal_mul _ _).trans (congrArg (· * _) (Complex.ext rfl i.symm))) ▸
    log_le_lem H (by rw [L.matrix_linear_eq_zero_lem_1314, smul_pow, h, smul_zero]) m⟩
theorem matrix_linear_prop_of_mvpoly_poly_lem_2 (D : PolynomialRingsNs280) : ∃ (n : ℕ) (K : AbelianHeightsNs490 n (Fin D.n × Fin D.n)) (pt : _ → IsPolynomialRingsEqPred490 D.n ℝ) (B : _ →L[ℂ] IsPolynomialRingsEqPred490 D.n ℂ),
    (∀ v ∈ K.Ω, pt v ∈ D.X ∧ D.co D.y₀ (pt v) = B v ∧ ContinuousAt pt v) ∧ (∀ y ∈ D.X, ∃ v ∈ K.Ω, pt v = y) ∧
    ∀ A, (ArtinGaloisNs636 K (coreArithmeticDef_2528 A) → IsMultiplicativeSpectrumPoint A (pt (K.Λ (val_iff_lem_8 (coreArithmeticDef_2528 A))))) ∧ ∀ y, A * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = A → IsMultiplicativeSpectrumPoint A y → ArtinGaloisNs636 K (coreArithmeticDef_2528 A) := by
  obtain ⟨c, -⟩ := H.matrix_linear_le_lem_368 D
  have pm : ∀ v, D.pm D.y₀ *ᵥ c.B *ᵥ v = c.B *ᵥ v := fun v => by rw [mulVec_mulVec, c.op.2.2.2.2]
  have co : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v u => by rw [← (c.bij.2 _ (c.bij.1 v u).1).2.2, (c.bij.1 v u).2]
  obtain ⟨S, hS⟩ := (LinearMap.mulRight ℂ (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) ∘ₗ L.matrixDef_478 D.L ℂ ∘ₗ c.B.mulVecLin).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v z => c.op.2.2.2.1 ((CoreArithmeticNs388.inj mvpoly_poly_coeff_le_lem_62 (pm v) fun u w => by
      rw [← CoreArithmeticNs388.matrix_linear_mem_lem_1780 w, mulVec_mulVec, show ad D.L ℂ (c.B *ᵥ v) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = 0 from z, zero_mulVec]).trans (mulVec_zero _).symm))
  let K : AbelianHeightsNs490 c.N (Fin D.n × Fin D.n) := ⟨c.Ω, fun v q => (D.e2 (c.B *ᵥ v) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀) q.1 q.2, LinearMap.toContinuousLinearMap
    (S ∘ₗ LinearMap.mulLeft ℂ (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀ - D.pm D.y₀) ∘ₗ IsLinearMap.mk' (fun φ => of fun i j => φ (i, j)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩),
    ⟨c.op.1, c.op.2.1, c.op.2.2.1⟩, differentiable_pi.2 fun q v => AnalyticAt.differentiableAt ((N.CoreArithmeticNs322.core_arithmetic_iff_lem_476.2
      ((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt v)).e2.mul (PolynomialRingsRingNs.const _) q.1 q.2), fun v =>
    (congrArg S (show _ * (_ * _) = ad D.L ℂ (c.B *ᵥ v) * _ from ext_iff_mulVec.2 fun u => by
      simp only [← mulVec_mulVec]; exact (CoreArithmeticNs388.matrix_linear_eq_lem_10890 (CoreArithmeticNs388.matrix_linear_eq_lem_1808 mvpoly_poly_coeff_le_lem_62 (pm v)) (ArtinGaloisNs2422.matrix_linear_eq_lem_9022 mvpoly_poly_coeff_le_lem_62 u)).2)).trans (LinearMap.congr_fun hS v)⟩
  refine ⟨_, K, c.pt, LinearMap.toContinuousLinearMap c.B.mulVecLin, fun v u => ⟨(c.bij.1 v u).1, co v u, (c.matrix_linear_eq_lem_6810.1 v u).continuousAt⟩,
    fun y u => ⟨_, (c.bij.2 y u).1, (c.bij.2 y u).2.1⟩, fun A => ⟨fun ⟨n, v, u, k⟩ => ?_, fun y a ⟨m, b, u, k⟩ => ?_⟩⟩
  · replace n : (computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) A).det ≠ 0 := n
    have := (complex_analytic_eq_zero_lem_20 H (c.bij.1 v u).1).mul n
    rwa [E, co v u, show D.e2 _ * _ = (computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) A).det⁻¹ • (A * adjugate (computable_eq_lem_48 _ A)) from Matrix.ext fun i j => congrFun k (i, j),
      smul_mul_assoc, mul_assoc, adjugate_mul, mul_smul_comm, mul_one, inv_smul_smul₀ n, ← K.matrix_linear_eq_lem_6810.2 v, k] at this
  have p := matrix_linear_eq_lem_7698 (D := D) mvpoly_poly_coeff_le_lem_62
  have d : (computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) A).det ≠ 0 := (isUnit_det_of_right_inverse ((CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_13306 p A (u * E D y)).symm.trans (CombinatoricsGraphNs1064.P.core_arithmetic_eq_zero_lem_1030 (by
    rw [a, matrix_eq_lem_1374 k, mul_assoc, mul_assoc, (CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_278 H.ch H.artinGaloisDef_260 m).a, matrix_eq_lem_1374 (CombinatoricsGraphNs1064.P.artin_galois_eq_lem_7100 H.ch H.artinGaloisDef_260 m).2.2, p])))).ne_zero
  have e1 : E D y * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) A = A := by
    rw [computable_eq_lem_48, mul_assoc, mul_add, mul_sub, mul_one, p, sub_self, add_zero, mul_assoc, a, matrix_eq_lem_1374 p, show D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * A = (E D y)⁻¹ * A by
      rw [← b, matrix_eq_lem_1374 (CombinatoricsGraphNs1064.P.polynomialRingsDef_1072 H.ch H.artinGaloisDef_260 m), mul_assoc], mul_nonsing_inv_cancel_left _ _ (CombinatoricsGraphNs1064.P.artin_galois_eq_lem_7100 H.ch H.artinGaloisDef_260 m).1.1]
  refine ⟨d, _, (c.bij.2 y m).1, funext fun q => congrFun (congrFun (show D.e2 (c.B *ᵥ c.cd y) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ =
    (computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) A).det⁻¹ • (A * adjugate (computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) A)) from ?_) q.1) q.2⟩
  rw [(c.bij.2 y m).2.2, eq_inv_smul_iff₀ d, ← mul_one (D.e2 _ * _), ← mul_smul_comm, ← mul_adjugate, ← mul_assoc, e1]

theorem nat_deg_exists_lem_2 : MatrixStruct18 := fun D e h x hx b w i x' hx' => by
  rcases i.eq_or_lt with i | i
  · exact tensor_liouville_le_lem_2 H h i.symm hx'
  obtain ⟨n, K, pt, B, d1, d2, d3⟩ := matrix_linear_prop_of_mvpoly_poly_lem_2 H D
  obtain ⟨v₀, m₀, rfl⟩ := d2 x hx
  obtain ⟨v, m, rfl⟩ := d2 x' hx'
  have k : ∀ v ∈ K.Ω, ∀ w : ℂ, ArtinGaloisNs636 K (coreArithmeticDef_2528 (D.e2 (w • mvpoly_poly_eq_lem_10 e) * (D.e2 (B v) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀))) ↔ ∃ y, IsTensorLiouvilleMemPred2 D (D.e2 (w • mvpoly_poly_eq_lem_10 e)) (pt v) y := fun v u w =>
    have s : IsMultiplicativeSpectrumPoint (D.e2 (B v) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀) (pt v) := (d1 v u).2.1 ▸ complex_analytic_eq_zero_lem_20 H (d1 v u).1
    ⟨fun a => ⟨_, s.to (complex_analytic_exists_lem_94 H h w) ((d3 _).1 a)⟩, fun ⟨y, t⟩ => (d3 _).2 y (by rw [mul_assoc, mul_assoc, matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62]) (s.mvpoly_poly_eq_lem_4 (complex_analytic_exists_lem_94 H h w) t)⟩
  have := matrix_linear_eq_zero_lem_662 (f := fun q => coreArithmeticDef_2528 (D.e2 ((q.2 - I) • mvpoly_poly_eq_lem_10 e) * (D.e2 (B q.1) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀))) (complex_analytic_mem_lem_164 ((MatrixLinearNs2564.e2 fun i => mul_mem
    (sub_mem analytic_mem_lem_10 ((MatrixLinearNs816 _).algebraMap_mem I)) ((MatrixLinearNs816 _).algebraMap_mem _)).mul ((MatrixLinearNs2564.e2 fun i => sum_mem_of_analytic_lem fun v _ =>
      analyticAt_pi_iff.1 (B.analyticAt v) i).mul (PolynomialRingsRingNs.const _)))) (fun v u τ t => (k v u _).2 (tensor_liouville_le_lem_2 H h (sub_eq_zero.2 t) (d1 v u).1)) m₀
    (fun τ t => (k _ m₀ _).2 (b _ (sub_nonneg.2 t))) v m (w + I) (lt_add_of_pos_left _ i)
  exact (k v m w).1 (by simpa only [add_sub_cancel_right] using this)

theorem analytic_mem_of_diff_exp_lem (h : ad D.L ℝ e ^ 3 = 0) {m : ℂ → CoreArithmeticNs1920 D.n ℂ} {C : ℝ} {k : ℕ} (a : ∀ z ∈ MatrixLinearNs1188, (∀ i j, DifferentiableAt ℂ (m · i j) z) ∧
      m (z + 1) = m z ∧ m z * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = m z ∧ ∃ y, IsMultiplicativeSpectrumPoint (D.e2 (z • mvpoly_poly_eq_lem_10 e) * m z) y)
    (matrixLinearDef_1292 : ∀ z : ℂ, 0 < z.im → ∀ i j, ‖m z i j‖ ≤ C * Real.exp (k * z.im)) : MatrixLinearProductsNs e ∧ ∃ β : ℂ → IsPolynomialRingsEqPred490 D.n ℝ, Set.MapsTo β matrixDetMatrixDef_18 D.X ∧
      AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) matrixDetMatrixDef_18 ∧ ∀ z ∈ MatrixLinearNs1188, IsMultiplicativeSpectrumPoint (m z) (β (qParam 1 z)) := by
  obtain ⟨n, K, pt, B, d1, -, d3⟩ := matrix_linear_prop_of_mvpoly_poly_lem_2 H D
  choose M AlgClosureLoc2 core_arithmetic_le_lem_5014 using fun i j => matrix_linear_le_of_mvpoly_poly_lem_2 (f := fun z => qParam 1 z ^ k * m z i j) (C := C)
    (fun z u => ((differentiable_qParam z).pow k).mul ((a z u).1 i j)) (fun z u => by
      rw [(a z u).2.1, qParam, qParam, mul_add, add_div, exp_add, ofReal_one, mul_one, div_one (2 * π * I), exp_two_pi_mul_I, mul_one])
    fun z u => by
      rw [norm_mul, norm_pow, norm_qParam, ← Real.exp_nat_mul]
      refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (show _ ≤ -(k * z.im) from ?_)) (norm_nonneg _)).trans ?_
      · rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by nlinarith [Real.two_le_pi]) k.cast_nonneg
      · rw [Real.exp_neg, inv_mul_le_iff₀' (Real.exp_pos _)]; exact matrixLinearDef_1292 z u i j
  have q0 : ∀ z, qParam 1 z ^ k ≠ 0 := fun z => pow_ne_zero k (exp_ne_zero _)
  obtain ⟨f, f1, f2⟩ : ∃ f : ℂ × ℂ → _ → ℂ, (∀ o, (f · o) ∈ MatrixLinearNs816 matrixDetMatrixDef_18) ∧ ∀ z ∈ MatrixLinearNs1188, ∀ w, f (qParam 1 z, w) = coreArithmeticDef_2528 (qParam 1 z ^ k • (D.e2 (w • mvpoly_poly_eq_lem_10 e) * m z)) :=
    ⟨fun q => coreArithmeticDef_2528 (D.e2 (q.2 • mvpoly_poly_eq_lem_10 e) * of fun i j => M i j q.1), complex_analytic_mem_lem_164 ((MatrixLinearNs2564.e2 fun i => mul_mem analytic_mem_lem_10 ((MatrixLinearNs816 _).algebraMap_mem _)).mul
      fun i j => sum_mem_of_analytic_lem (AlgClosureLoc2 i j)), fun z u w => congrArg coreArithmeticDef_2528 ((congrArg (D.e2 (w • mvpoly_poly_eq_lem_10 e) * ·) (show _ = qParam 1 z ^ k • m z from
        Matrix.ext fun i j => core_arithmetic_le_lem_5014 i j z u)).trans (mul_smul_comm _ _ (m z)))⟩
  have g1 : ∀ z ∈ MatrixLinearNs1188, ∀ w, (∀ x ∈ D.X, ∃ y, IsTensorLiouvilleMemPred2 D (D.e2 ((w - z) • mvpoly_poly_eq_lem_10 e)) x y) → ArtinGaloisNs636 K (f (qParam 1 z, w)) := fun z u w t => by
    obtain ⟨y, s⟩ := (a z u).2.2.2
    obtain ⟨y', t⟩ := t y s.1
    have := (s.mvpoly_poly_eq_lem_4 (complex_analytic_exists_lem_94 H h _) t).smul (q0 z)
    rw [← mul_assoc, ← complex_analytic_lt_lem_18 h, sub_add_cancel] at this
    rw [f2 z u w]
    exact (d3 _).2 y' (by rw [smul_mul_assoc, mul_assoc, (a z u).2.2.1]) this
  obtain ⟨F, PolynomialRingsNs1186, MatrixLinearNs1124⟩ := norm_exists_lem_242 f1 fun z u w i => g1 z u w fun x => tensor_liouville_le_lem_2 H h (sub_eq_zero.2 i)
  have g2 : ∀ z ∈ MatrixLinearNs1188, ∀ w, ArtinGaloisNs636 K (F (qParam 1 z, w)) → IsMultiplicativeSpectrumPoint (D.e2 (w • mvpoly_poly_eq_lem_10 e) * m z) (pt (K.Λ (val_iff_lem_8 (F (qParam 1 z, w))))) := fun z u w s => by
    obtain ⟨t, t0, measurableDef_2⟩ := (PolynomialRingsNs1186 _ (submodule_le_lem_132.2 u) w).2 (exp_ne_zero _)
    rw [measurableDef_2, f2 z u] at s ⊢
    have := ((d3 _).1 ((complex_analytic_iff_lem_2 t0).1 s)).smul (inv_ne_zero (q0 z))
    rwa [inv_smul_smul₀ (q0 z), ← complex_analytic_iff_lem_42 t0] at this
  have coreArithmeticDef_2204 : ∀ w, ∀ x ∈ matrixDetMatrixDef_18, ArtinGaloisNs636 K (F (x, w)) → K.Λ (val_iff_lem_8 (F (x, w))) ∈ K.Ω ∧ AnalyticAt ℂ (fun x => K.Λ (val_iff_lem_8 (F (x, w)))) x := fun w x u s =>
    ⟨s.2.elim fun v t => by rw [← t.2, K.matrix_linear_eq_lem_6810.2]; exact t.1, (K.Λ.analyticAt _).comp (f := fun x => val_iff_lem_8 (F (x, w)))
      (complex_analytic_eq_lem_746 (f := fun x => F (x, w)) ((PolynomialRingsNs1186 x u w).1.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl) s.1)⟩
  have h0 : ∀ w : ℂ, 0 ≤ w.im → w ∈ MatrixLinearNs1188 := fun w u => lt_of_lt_of_le (by norm_num) u
  have m0 : (0 : ℂ) ∈ matrixDetMatrixDef_18 := mem_ball_self (Real.exp_pos _)
  have artin_galois_eq_lem_10278 : ∀ w ∈ MatrixLinearNs1188, ∀ᶠ x in 𝓝 0, ArtinGaloisNs636 K (F (x, w)) := fun w u => mem_of_superset (ball_mem_nhds 0 (norm_pos_iff.2 (exp_ne_zero _)))
    fun x v => MatrixLinearNs1124 w u x (mem_ball_zero_iff.1 v)
  have artin_galois_eq_lem_1364 := fun w u => coreArithmeticDef_2204 w 0 m0 (artin_galois_eq_lem_10278 w u).self_of_nhds
  have artin_galois_eq_lem_4184 : ∀ w ∈ MatrixLinearNs1188, Tendsto (fun x => pt (K.Λ (val_iff_lem_8 (F (x, w))))) (𝓝[≠] 0) (𝓝 (pt (K.Λ (val_iff_lem_8 (F (0, w)))))) := fun w u =>
    ((d1 _ (artin_galois_eq_lem_1364 w u).1).2.2.tendsto.comp (artin_galois_eq_lem_1364 w u).2.continuousAt).mono_left nhdsWithin_le_nhds
  have matrix_linear_eq_lem_266 : ∀ z ∈ MatrixLinearNs1188, ArtinGaloisNs636 K (F (qParam 1 z, 0)) → IsMultiplicativeSpectrumPoint (m z) (pt (K.Λ (val_iff_lem_8 (F (qParam 1 z, 0))))) := fun z u s => by
    simpa only [zero_smul, artin_galois_ne_zero_lem_586, one_mul] using g2 z u 0 s
  have mvpolyPolyIdealDef_138 : MatrixLinearProductsNs e := nat_deg_exists_lem_2 H D e h _ (d1 _ (artin_galois_eq_lem_1364 0 (h0 0 le_rfl)).1).1 fun w i => ⟨_, complex_analytic_prop_of_tendsto_lem (artin_galois_eq_lem_4184 0 (h0 0 le_rfl)) (artin_galois_eq_lem_4184 w (h0 w i))
    (d1 _ (artin_galois_eq_lem_1364 w (h0 w i)).1).1 (eventually_nhdsWithin_iff.2 (((artin_galois_eq_lem_10278 0 (h0 0 le_rfl)).and ((artin_galois_eq_lem_10278 w (h0 w i)).and
      (isOpen_ball.mem_nhds m0))).mono fun x u v => by
        obtain ⟨z, hz, rfl⟩ := combinatorics_graph_eq_lem_462 u.2.2 v
        exact (matrix_linear_eq_lem_266 z hz u.1).to (complex_analytic_exists_lem_94 H h w) (g2 z hz w u.2.1)))⟩
  have matrix_linear_eq_lem_11610 : ∀ x ∈ matrixDetMatrixDef_18, ArtinGaloisNs636 K (F (x, 0)) := fun x u => (lt_or_ge ‖x‖ ‖qParam 1 0‖).elim (MatrixLinearNs1124 0 (h0 0 le_rfl) x) fun v => by
    obtain ⟨z, hz, rfl⟩ := combinatorics_graph_eq_lem_462 u (norm_pos_iff.1 ((norm_pos_iff.2 (exp_ne_zero _)).trans_le v))
    obtain ⟨t, t0, measurableDef_2⟩ := (PolynomialRingsNs1186 _ u 0).2 (exp_ne_zero _)
    rw [measurableDef_2]
    exact (complex_analytic_iff_lem_2 t0).2 (g1 z hz 0 (mvpolyPolyIdealDef_138 _ (sub_nonneg.2 (core_arithmetic_eq_lem_5852.1 v))))
  exact ⟨mvpolyPolyIdealDef_138, fun x => pt (K.Λ (val_iff_lem_8 (F (x, 0)))), fun x u => (d1 _ (coreArithmeticDef_2204 0 x u (matrix_linear_eq_lem_11610 x u)).1).1, fun x u =>
    ((B.analyticAt _).comp (coreArithmeticDef_2204 0 x u (matrix_linear_eq_lem_11610 x u)).2).congr (mem_of_superset (isOpen_ball.mem_nhds u) fun x u =>
      (d1 _ (coreArithmeticDef_2204 0 x u (matrix_linear_eq_lem_11610 x u)).1).2.1.symm), fun z u => matrix_linear_eq_lem_266 z u (matrix_linear_eq_lem_11610 _ (submodule_le_lem_132.2 u))⟩
end PureShimuraBounds.PolynomialRingsNs120.ComplexAnalyticNs172
