import Proofs.CombinatoricsGraph.HArtinGalois260

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.H
open Matrix Complex Filter Topology
open W (norm_integral_eq_of_measurable_lem artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs SchemesCurvesNs450)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2 IsDiffAbsExistsPred CoreArithmeticNs1730 AbelianHeightsNs314 MatrixLinearNs2538)
open N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 coreArithmeticDef_1116 core_arithmetic_iff_lem_476)
open CombinatoricsGraphNs1064.Y (IsCombinatoricsGraphExistsPred combinatorics_graph_eq_lem_30 polynomial_rings_eq_lem_5700 card_exists_lem_116 core_arithmetic_eq_lem_9512 combinatorics_graph_eq_zero_lem_30 norm_eq_lem_106 core_arithmetic_eq_lem_1408 combinatorics_graph_mem_lem_288 combinatorics_graph_eq_lem_2154 combinatorics_graph_eq_lem_4870 artinGaloisDef_1432)
open CombinatoricsGraphNs1064.P (schemesCurvesDef_654 core_arithmetic_mem_lem_812 mvpoly_poly_coeff_le_lem_62)
open U
open scoped N.CoreArithmeticNs3758
open CombinatoricsGraphNs1064.P (computable_eq_lem_48 matrix_linear_le_lem_12 E core_arithmetic_mem_lem_278 matrix_linear_eq_lem_9996 matrix_linear_eq_lem_11858 matrix_linear_eq_zero_lem_1088)
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem core_arithmetic_le_lem_5316 {m : ℕ} (j i : Fin m) : 0 ≤ (Pi.single j 1 : IsPolynomialRingsEqPred490 m ℝ) i := by by_cases e : i = j <;> simp [e]
def ArtinGaloisNs2100 (y : IsPolynomialRingsEqPred490 D.n ℝ) (v : IsPolynomialRingsEqPred490 D.n ℂ) : ℝ := 𝐐[D, y] (re ∘ v) (re ∘ v) + 𝐐[D, y] (im ∘ v) (im ∘ v)
variable (hy : y ∈ D.X)
include hy
theorem core_arithmetic_le_lem_6064 {A B : CoreArithmeticNs1920 D.n ℝ} {r : ℝ} (a : ∀ u, 𝐐[D, y] (A *ᵥ u) (A *ᵥ u) ≤ r * 𝐐[D, y] u u)
    (b : ∀ u, 𝐐[D, y] (B *ᵥ u) (B *ᵥ u) ≤ r * 𝐐[D, y] u u) (v : IsPolynomialRingsEqPred490 D.n ℂ) :
    ArtinGaloisNs2100 y ((A.map ofReal + I • B.map ofReal) *ᵥ v) ≤ 4 * r * ArtinGaloisNs2100 y v := by
  have e1 : re ∘ ((A.map ofReal + I • B.map ofReal) *ᵥ v) = A *ᵥ (re ∘ v) - B *ᵥ (im ∘ v) := funext fun i => by
    simp [mulVec, dotProduct, Finset.sum_sub_distrib]
  have e2 : im ∘ ((A.map ofReal + I • B.map ofReal) *ᵥ v) = A *ᵥ (im ∘ v) + B *ᵥ (re ∘ v) := funext fun i => by
    simp [mulVec, dotProduct, Finset.sum_add_distrib]
  rw [ArtinGaloisNs2100, e1, e2, ArtinGaloisNs2100]
  linarith [(matrix_linear_le_lem_368 hy).tensor_liouville_eq_lem_36 (A *ᵥ (re ∘ v)) (B *ᵥ (im ∘ v)), (matrix_linear_le_lem_368 hy).core_arithmetic_eq_lem_16788 (A *ᵥ (im ∘ v)) (B *ᵥ (re ∘ v)), a (re ∘ v), a (im ∘ v),
    b (re ∘ v), b (im ∘ v)]
theorem core_arithmetic_le_lem_4158 (Z : IsPolynomialRingsEqPred490 D.n ℝ) {r σ : ℝ} (s : σ ^ 2 = 1) (a : 𝐐[D, y] Z Z ≤ r) (b : 𝐐[D, y] Z Z ^ 2 ≤ r) (v : IsPolynomialRingsEqPred490 D.n ℂ) :
    ArtinGaloisNs2100 y (((σ : ℂ) • D.artinGaloisDef_152 Z ^ 2 + I • D.artinGaloisDef_152 Z) *ᵥ v) ≤ 4 * r * ArtinGaloisNs2100 y v := by
  have := core_arithmetic_le_lem_6064 hy (A := σ • (ad D.L ℝ Z * ad D.L ℝ Z)) (B := ad D.L ℝ Z) (r := r) (fun u => by
    rw [smul_mulVec, N.A.matrix_linear_le_lem_2160, s, one_mul, ← mulVec_mulVec]
    exact ((matrix_linear_le_lem_368 hy).mvpoly_poly_lin_indep_le_lem Z _).trans ((mul_le_mul_of_nonneg_left ((matrix_linear_le_lem_368 hy).mvpoly_poly_lin_indep_le_lem Z u) ((matrix_linear_le_lem_368 hy).complex_analytic_le_lem_20 Z)).trans (by
      rw [← mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right b ((matrix_linear_le_lem_368 hy).complex_analytic_le_lem_20 u))))
    (fun u => ((matrix_linear_le_lem_368 hy).mvpoly_poly_lin_indep_le_lem Z u).trans (mul_le_mul_of_nonneg_right a ((matrix_linear_le_lem_368 hy).complex_analytic_le_lem_20 u))) v
  rwa [show (σ • (ad D.L ℝ Z * ad D.L ℝ Z)).map ofReal = (σ : ℂ) • D.artinGaloisDef_152 Z ^ 2 by
    rw [sq, N.CoreArithmeticNs322.matrix_eq_lem_994, ← complexAnalyticDef_6]; ext; simp, ← N.CoreArithmeticNs322.matrix_eq_lem_994] at this
theorem det_ne_zero_lem_32 {Z : IsPolynomialRingsEqPred490 D.n ℝ} {ν : ℝ} (n : D.n + 1 ≤ ν) (h : 16 * ν ^ 2 * 𝐐[D, y] Z Z < 1) :
    (computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem y) (D.e2 ((2 * I) • mvpoly_poly_eq_lem_10 Z))).det ≠ 0 := fun d => by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 d
  have pp : ∀ u, D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ u = D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ u := fun u => by rw [mulVec_mulVec, CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_7698 hy]
  rw [computable_eq_lem_48, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at e
  have e1 := congrArg (D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ ·) e
  simp only [mulVec_add, mulVec_sub, pp, sub_self, add_zero, mulVec_zero] at e1
  rw [e1, zero_add, sub_eq_zero] at e
  rw [← e, show D.e2 ((2 * I) • mvpoly_poly_eq_lem_10 Z) = 1 + (2 : ℂ) • (((-1 : ℝ) : ℂ) • D.artinGaloisDef_152 Z ^ 2 + I • D.artinGaloisDef_152 Z) by
    rw [PolynomialRingsNs280.e2, L.matrix_linear_eq_zero_lem_1314, smul_pow, mul_pow, I_sq, ← PolynomialRingsNs280.artinGaloisDef_152]; push_cast; module, add_mulVec, one_mulVec, mulVec_add, ← e,
    smul_mulVec, mulVec_smul] at e1
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have z := (matrix_linear_le_lem_368 hy).complex_analytic_le_lem_20 Z
  have q := matrix_linear_le_lem_1386 (L.matrix_linear_mem_lem_2604 hy)
  have matrix_linear_mem_lem_1776 : 𝐐[D, y] Z Z ≤ 1 := by nlinarith [mul_nonneg z (show 0 ≤ ν ^ 2 - 1 by nlinarith)]
  have linear_recurrence_eq_lem_486 := core_arithmetic_le_lem_4158 hy Z (σ := -1) (by norm_num) le_rfl (by nlinarith) v
  generalize (((-1 : ℝ) : ℂ) • D.artinGaloisDef_152 Z ^ 2 + I • D.artinGaloisDef_152 Z) *ᵥ v = u at e1 linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_500 := core_arithmetic_le_lem_4158 hy y (σ := 1) (r := ν ^ 2) (by norm_num) (by nlinarith)
    (pow_le_pow_left₀ ((matrix_linear_le_lem_368 hy).complex_analytic_le_lem_20 y) (by linarith) 2) u
  rw [show (((1 : ℝ) : ℂ) • D.artinGaloisDef_152 y ^ 2 + I • D.artinGaloisDef_152 y) *ᵥ u = v by
    rw [show ((1 : ℝ) : ℂ) • D.artinGaloisDef_152 y ^ 2 + I • D.artinGaloisDef_152 y = (-2 : ℂ) • D.mvpoly_poly_coeff_ne_zero_lem y by rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem]; push_cast; module, smul_mulVec]
    linear_combination (norm := module) (-1 : ℂ) • e1] at linear_recurrence_eq_lem_500
  have a := (matrix_linear_le_lem_368 hy).complex_analytic_le_lem_20 (re ∘ v)
  have b := (matrix_linear_le_lem_368 hy).complex_analytic_le_lem_20 (im ∘ v)
  have linear_recurrence_eq_lem_320 : ArtinGaloisNs2100 y v ≤ 0 := by
    have := linear_recurrence_eq_lem_500.trans (mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_486 (by positivity))
    nlinarith [add_nonneg a b, show ArtinGaloisNs2100 y v = _ from rfl]
  rw [ArtinGaloisNs2100] at linear_recurrence_eq_lem_320
  exact v0 (funext fun i => Complex.ext (congrFun ((matrix_linear_le_lem_368 hy).core_arithmetic_eq_zero_lem_608 (by linarith : 𝐐[D, y] (re ∘ v) (re ∘ v) = 0)) i)
    (congrFun ((matrix_linear_le_lem_368 hy).core_arithmetic_eq_zero_lem_608 (by linarith : 𝐐[D, y] (im ∘ v) (im ∘ v) = 0)) i))
variable {a : D.MatrixLinearNs1498} {c : IsPolynomialRingsEqPred490 a.m ℝ}
theorem det_norm_exists_lem (ζ : ℂ) : ‖CoreArithmeticNs2170 a c y ζ‖ = matrixMatrixDef_4 D y * ‖(computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem y) (G a c ζ)).det‖ := by
  rw [CoreArithmeticNs2170, CombinatoricsGraphNs1064.P.det_norm_eq_lem_22, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_4392, ← norm_mul, ← (core_arithmetic_mem_lem_278 complex_analytic_eq_lem_4 artinGaloisDef_260 hy).det (core_arithmetic_mem_lem_278 complex_analytic_eq_lem_4 artinGaloisDef_260 hy).matrix_linear_le_lem_12, CombinatoricsGraphNs1064.P.det_norm_eq_lem_4, tensorKronecker]
theorem core_arithmetic_exists_lem_68 {S : Set ℂ} (p : IsPreconnected S) (z : 0 ∈ S) (h : ∀ ζ ∈ S, CoreArithmeticNs2170 a c y (I * (2 * ζ.im : ℝ)) ≠ 0) :
    ∀ ζ ∈ S, ∃ x, IsTensorLiouvilleMemPred2 D (G a c ζ) y x := by
  obtain ⟨C, _, b, -⟩ := (combinatoricsGraphDef_36 D).2.2.2.2
  have cG : Continuous (G a c) := matrix_linear_eq_lem_9996.comp (f := fun ζ : ℂ => a.sumDef_266 (ζ • mvpoly_poly_eq_lem_10 c)) (by simp only [matrix_linear_eq_zero_lem_604]; fun_prop)
  have val_lt_lem_128 : ∀ g, Continuous fun q => D.detDef_26 (g * G a c q) y := fun g => continuous_iff_continuousAt.2 fun q => (poly_nat_deg_exists_lem_2 a c g y q).continuousAt
  have w : Continuous fun q : ℂ × IsPolynomialRingsEqPred490 D.n ℝ => mvpoly_poly_eq_lem_10 q.2 - G a c q.1 *ᵥ mvpoly_poly_eq_lem_10 y :=
    (matrix_linear_eq_lem_11858.comp continuous_snd).sub ((cG.comp continuous_fst).matrix_mulVec continuous_const)
  have cl : IsClosed {q : ℂ × IsPolynomialRingsEqPred490 D.n ℝ | IsTensorLiouvilleMemPred2 D (G a c q.1) y q.2} := ((L.matrix_linear_eq_lem_10916 _ D.L _ D.mem).2.2.2.1.preimage
    continuous_snd).inter (isClosed_eq ((matrix_linear_eq_zero_lem_1088.comp continuous_snd).matrix_mulVec w) w)
  refine p.subset_of_closure_inter_subset (u := {ζ | ∃ x, IsTensorLiouvilleMemPred2 D (G a c ζ) y x}) (isOpen_iff_mem_nhds.2 fun ζ ⟨x, t⟩ =>
    (polynomial_rings_eq_lem_5700 artinGaloisDef_260 IsNormAbsLtPred hy (discr_eq_zero_lem a c ζ) (matrix_linear_prop_lem_1686 a c) t).1.mono fun q h => ⟨_, h⟩) ⟨0, z, y, (combinatorics_graph_eq_lem_5910 a c).symm ▸ N.CoreArithmeticNs322.det_ne_zero_lem_2 hy⟩
    fun ζ ⟨m, s⟩ => ?_
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := mem_closure_iff_seq_limit.1 m
  choose x t using u1
  have l1 : Tendsto (fun i => ‖CoreArithmeticNs2170 a c y (I * (2 * (u i).im : ℝ))‖) atTop (𝓝 ‖CoreArithmeticNs2170 a c y (I * (2 * ζ.im : ℝ))‖) :=
    ((((val_lt_lem_128 (tensorKronecker D y)).comp (f := fun q : ℂ => I * (2 * q.im : ℝ)) (by fun_prop)).tendsto ζ).comp core_arithmetic_eq_lem_20322).norm
  have p0 := norm_pos_iff.2 (h ζ s)
  have sqrtNormIntegralDef := ((((((val_lt_lem_128 1).tendsto ζ).comp core_arithmetic_eq_lem_20322).norm.pow 2).const_mul C).div l1 p0.ne').eventually_le_const (lt_add_one _)
  obtain ⟨x', -, φ, h_mvpoly_poly_hyp_26, h_mem_hyp_3796⟩ := tendsto_subseq_of_frequently_bounded (x := x) (Metric.isBounded_closedBall (x := 0))
    ((sqrtNormIntegralDef.and (l1.eventually_const_lt p0)).mono fun i k => mem_closedBall_zero_iff.2 (le_trans ((le_div_iff₀ k.2).2 (by
      rw [← matrix_linear_eq_lem_12938 hy (t i), ← mul_assoc]
      simp only [Function.comp, one_mul]
      exact mul_le_mul_of_nonneg_right (b _ (t i).1).2.2.1 (sq_nonneg _))) k.1)).frequently
  exact ⟨x', cl.mem_of_tendsto ((core_arithmetic_eq_lem_20322.comp h_mvpoly_poly_hyp_26.tendsto_atTop).prodMk_nhds h_mem_hyp_3796) (.of_forall fun i => t (φ i))⟩
theorem injDef_122 (c0 : ∀ j, 0 ≤ c j) (ζ : ℂ) (h : 0 ≤ ζ.im) : ∃ x, IsTensorLiouvilleMemPred2 D (G a c ζ) y x :=
  a.pos (ζ • mvpoly_poly_eq_lem_10 c) (fun j => by simpa [mvpoly_poly_eq_lem_10] using mul_nonneg h (c0 j)) y hy
omit hy

theorem convex_measure_eq_lem_4730 : IsPolynomialRingsFrequentlyPred := fun n => ⟨2048 * (n + 1) ^ 4, by positivity, fun D l a j s y hy s0 h => by
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have n1 : (D.n : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ l
  push_cast at h
  rw [matrix_linear_eq_zero_lem_976] at h
  generalize (n : ℝ) + 1 = ν at h n1
  have h_lt_hyp_206 : 0 < ν := by linarith
  have R : 2 * s ≤ 8 * ν * s := by nlinarith
  have T := core_arithmetic_exists_lem_68 hy (a := a) (c := Pi.single j 1) (convex_halfSpace_im_gt (-(8 * ν * s))).isPreconnected
    (show -(8 * ν * s) < 0 by linarith) fun ζ (m : -(8 * ν * s) < ζ.im) => (le_total 0 ζ.im).elim
      (fun k => (injDef_122 hy (core_arithmetic_le_lem_5316 j) _ (by simpa using k)).elim fun _ t => combinatorics_graph_ne_zero_lem_42 hy t) fun k => by
        rw [← norm_ne_zero_iff, det_norm_exists_lem hy, G, matrix_linear_eq_zero_lem_604, combinatorics_graph_eq_lem_728, show (I * (2 * ζ.im : ℝ)) • mvpoly_poly_eq_lem_10 (card_iff_lem_18 (a.N j)) =
          (2 * I) • mvpoly_poly_eq_lem_10 (ζ.im • card_iff_lem_18 (a.N j)) from funext fun i => by simp only [mvpoly_poly_eq_lem_10, Pi.smul_apply, smul_eq_mul]; push_cast; ring]
        refine mul_ne_zero (combinatorics_graph_le_lem_2564 hy).ne' (norm_ne_zero_iff.2 (det_ne_zero_lem_32 hy n1 ?_))
        have := mul_le_mul_of_nonneg_right (show ζ.im ^ 2 ≤ (8 * ν * s) ^ 2 by nlinarith)
          (mul_nonneg (sq_nonneg ν) ((matrix_linear_le_lem_368 hy).complex_analytic_le_lem_20 (card_iff_lem_18 (a.N j))))
        rw [N.A.matrix_linear_le_lem_2160]
        linarith
  have T' : ∀ z : ℂ, -2 * s < z.im → _ := fun z m => combinatorics_graph_eq_lem_30 (T z (show -(8 * ν * s) < z.im by linarith))
  refine ⟨fun z => IsCombinatoricsGraphExistsPred y (G a (Pi.single j 1) z), fun t => ‖CoreArithmeticNs2170 a (Pi.single j 1) y (I * (2 * t : ℝ))‖ / matrixMatrixDef_4 D y,
    (convex_measure_eq_lem_1766 hy j).atTop_div_const (combinatorics_graph_le_lem_2564 hy), ?_, fun f hf z m => (combinatorics_graph_eq_lem_1546 hy (T' z m) hf).differentiableAt.differentiableWithinAt,
    fun z m => ⟨(matrix_linear_mem_lem_1858 a j z).subst (motive := fun g => IsTensorLiouvilleMemPred2 D g y _) (T' z m), by
      rw [← matrix_linear_mem_lem_1858, matrix_linear_eq_lem_12938 hy (T' z m), div_mul_cancel₀ _ (combinatorics_graph_le_lem_2564 hy).ne']⟩⟩
  obtain ⟨δ, δ0, e⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ν = 1 / 4 := ⟨1 / (4 * ν), by positivity, by field_simp⟩
  have h_step_hyp_59176 : δ ≤ 1 := by nlinarith
  have k := norm_le_lem_1012 hy T (u := 0) (v := I * (2 * -s : ℝ)) (t := 1 + -δ) (by linarith) (by linarith) fun r m => by
    have m : r.im ≤ -(8 * ν * s) := not_lt.1 m
    have linear_recurrence_eq_lem_486 := norm_sub_norm_le r (I * (2 * -s : ℝ))
    have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_left (((le_neg.1 m).trans (neg_le_abs _)).trans (abs_im_le_norm r)) δ0.le
    rw [norm_mul, norm_I, norm_real, Real.norm_of_nonpos (by linarith), norm_sub_rev] at linear_recurrence_eq_lem_486
    rw [zero_sub, norm_neg]
    linarith [congrArg (· * s) e]
  rw [norm_mem_lem_24] at k
  refine (le_div_iff₀ (combinatorics_graph_le_lem_2564 hy)).2 (le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ (one_add_mul_le_pow (by linarith) _))
    (combinatorics_graph_le_lem_2564 hy).le) k)
  push_cast
  nlinarith⟩
theorem core_arithmetic_eq_lem_1732 : IsMatrixLinearEqPred1992 := fun _ _ _ => convex_measure_eq_lem_4730

end PureShimura.CoreArithmeticNs3740.H
