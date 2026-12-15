import Proofs.ArtinGalois.PolynomialRingsNs2102CoreArithmeticInj
import Proofs.MatrixLinear.CoreArithmeticNs1540CardEqInj
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.PolynomialRings.JMatrixEq1402

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.CoreArithmeticNs1540
open Matrix Filter Topology Metric CoreArithmeticNs192.MatrixLinearNs1270
open CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred)
open CombinatoricsGraphNs1064.P (polynomial_rings_mem_lem_578 core_arithmetic_eq_lem_248 core_arithmetic_eq_lem_24950 matrix_eq_lem_372 schemesCurvesDef_654 matrix_linear_le_lem_14)

theorem _root_.PureShimuraBounds.PolynomialRingsNs2102.PolynomialRingsNs1550.polynomial_rings_mem_of_norm_lem_4 (cn : IsDiffAbsExistsPred) {D : PolynomialRingsNs280} (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) {M a k : ℕ} {Γ : Subgroup (matrixLinearDef_768 D.n)} (le : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 M)
    {h : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {C : ℝ} (hh : D.ComplexAnalyticNs154 h) (b : ∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) (IsNormNormLePred : 2 * (a + 2 * (D.n * D.n + 2)) ≤ k) :
    AbelianHeightsNs16.sumDef_340 D Γ k h ∈ D.IsNormAbsExistsPred8 ∧ AbelianHeightsNs16.CoreArithmeticNs1810 D Γ k (AbelianHeightsNs16.sumDef_340 D Γ k h) := by
  have matrix_linear_le_lem_2338 : Summable fun A : CoreArithmeticNs1920 D.n ℤ => (1 + ∑ p : Fin D.n × Fin D.n, |(A p.1 p.2 : ℝ)|)⁻¹ ^ (D.n * D.n + 2) := by
    haveI : PureShimuraBounds.CoreArithmeticNs3752.Sc := ⟨ack 6, ack_mono_right 6, fun _ => le_rfl⟩
    have o : ∀ A : CoreArithmeticNs1920 D.n ℤ, 1 ≤ 1 + ∑ p : Fin D.n × Fin D.n, |(A p.1 p.2 : ℝ)| := fun A => le_add_of_nonneg_right (by positivity)
    have h := card_eq_of_inj_abs_lem (fun (A : CoreArithmeticNs1920 D.n ℤ) (p : Fin D.n × Fin D.n) => A p.1 p.2) (fun A B e => Matrix.ext fun i j =>
      congrFun e (i, j)) _ 1 1 o fun A p => by
        linarith [Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(A p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)]
    rwa [one_mul, Fintype.card_prod, Fintype.card_fin] at h
  generalize D.n * D.n + 2 = m at matrix_linear_le_lem_2338 IsNormNormLePred
  have la : ∀ γ : Γ, IsMatrixLinearEqPred634 D.L D.y₀ γ.1 := fun γ => ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 (le γ.2)
  obtain ⟨C₁, e, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₂, p₂, z⟩ := CombinatoricsGraphNs1064.P.norm_abs_exists_lem_24 (D := D) L.matrix_linear_eq_lem_10916
  obtain ⟨u, hu, h1⟩ : ∃ u : Γ → ℝ, Summable u ∧ ∀ γ, ∀ x ∈ D.X, ((1 + ‖x‖) * (1 + ‖arithmeticAction γ.1 x‖))⁻¹ ^ m ≤ u γ :=
    ⟨_, (matrix_linear_le_lem_2338.comp_injective (i := fun γ : Γ => γ.1.1) (Units.val_injective.comp Subtype.val_injective)).mul_left
      ((1 + D.n * D.n * C₂) ^ m), fun γ x hx => by
        rw [Function.comp, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_mul, one_mul]
        exact add_le_add (one_le_mul_of_one_le_of_one_le (matrix_linear_le_lem_14 _) (matrix_linear_le_lem_14 _)) ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          z γ.1 (la γ) x hx p.1 p.2).trans_eq (by simp [mul_assoc]))⟩
  have q : ∀ y ∈ D.X, √(CombinatoricsGraphNs1064.matrixMatrixDef_4 D y) ^ 2 * (1 + ‖y‖) ≤ 1 + |C₁| := fun y hy => by
    rw [Real.sq_sqrt (g y hy).1.le]
    linarith [(g y hy).2.1, (g y hy).2.2.1, le_abs_self C₁]
  have K : CombinatoricsGraphNs D.X (fun γ : Γ => arithmeticAction γ.1) (fun γ => D.detDef_26 (IsAbsPropPred2 D γ.1)) (fun y => √(CombinatoricsGraphNs1064.matrixMatrixDef_4 D y)) fun y => 1 + ‖y‖ :=
    ⟨fun γ _ u => polynomial_rings_mem_lem_578 (la γ) u, fun y _ => core_arithmetic_eq_lem_248 y, fun γ δ y u => ⟨core_arithmetic_eq_lem_24950 _ _ y,
      (congrArg (D.detDef_26 · y) (matrix_eq_lem_372 γ.1 δ.1)).trans ((schemesCurvesDef_654 cn (la δ) u).2.1 _)⟩, fun γ y u => by
        rw [← (schemesCurvesDef_654 cn (la γ) u).2.2, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm],
      fun y u => ⟨Real.sqrt_pos.2 (g y u).1, matrix_linear_le_lem_14 y⟩, ⟨_, 2, two_pos, q⟩, m, u, hu, h1⟩
  obtain ⟨E, PolynomialRingsNs1206, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖h y‖ * √(CombinatoricsGraphNs1064.matrixMatrixDef_4 D y) ^ k ≤ E * (1 + ‖y‖)⁻¹ ^ (2 * m) :=
    ⟨|C| * (1 + |C₁|) ^ (a + 2 * m), by positivity, fun y hy => by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ((b y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
        (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (g y hy).2.1) IsNormNormLePred)
        (by positivity) (by positivity)) (by positivity)).trans (le_of_eq_of_le (by
          generalize 1 + ‖y‖ = t, √(CombinatoricsGraphNs1064.matrixMatrixDef_4 D y) = s
          ring) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (q y hy) _) (abs_nonneg C)))⟩
  have ho : ∀ γ : Γ, D.ComplexAnalyticNs154 (CombinatoricsGraphNs1064.idealIdealDef D γ.1 k h) := fun γ => CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_2016 (CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_998 c (la γ) ⟨hh, C, a, b⟩).1
    (CombinatoricsGraphNs1064.P.det_norm_ne_zero_lem cn _).1 (fun y hy => (schemesCurvesDef_654 cn (la γ) hy).1) k
  have IsMvpolyPolyCardExistsPred10 : ∀ γ : Γ, 0 ≤ E * |C₁| ^ k * u γ ∧ ∀ y ∈ D.X, ‖CombinatoricsGraphNs1064.idealIdealDef D γ.1 k h y‖ ≤ E * |C₁| ^ k * u γ * (1 + ‖y‖) ^ (m + e * k) :=
    fun γ => ⟨mul_nonneg (by positivity) (le_trans (by positivity) (h1 γ _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)), fun y hy => by
      obtain ⟨matrixLinearDef_936, g1, -, g2, -⟩ := g y hy
      have linear_recurrence_eq_lem_486 := (K.norm (h := h) k γ hy).trans_le ((hE _ (K.mem γ y hy)).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one
        (by positivity) (inv_le_one_of_one_le₀ (matrix_linear_le_lem_14 _)) (show m ≤ 2 * m by omega)).trans (le_of_eq_of_le (by
          rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by positivity)]) (mul_le_mul_of_nonneg_left (h1 γ y hy)
            (pow_nonneg (zero_le_one.trans (matrix_linear_le_lem_14 y)) m)))) PolynomialRingsNs1206))
      refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (g2.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (le_abs_self C₁) (by positivity)) (Real.le_sqrt_of_sq_le (pow_le_of_le_one matrixLinearDef_936.le g1 two_ne_zero)) matrixLinearDef_936.le
          (by positivity))))).trans ?_
      rw [mul_pow, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_486 (by positivity)).trans_eq ?_
      generalize 1 + ‖y‖ = t
      ring⟩
  exact ⟨(CombinatoricsGraphNs1064.P.sum_mem_of_norm_lem_2 c ho (hu.mul_left _) IsMvpolyPolyCardExistsPred10).1, fun γ i y hy => K.schemes_curves_eq_lem_2 k ⟨γ, i⟩ hy⟩
end PureShimura.CoreArithmeticNs3740.CoreArithmeticNs1540

namespace PureShimura.CoreArithmeticNs3740.J
open CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred IsAnalyticCompactExpExistsPred)
open CombinatoricsGraphNs1064.P (CoreArithmeticNs3660 polynomial_rings_mem_lem_578 core_arithmetic_eq_lem_248 core_arithmetic_eq_lem_24950 matrix_linear_le_lem_14 core_arithmetic_eq_lem_21562)

theorem _root_.PureShimuraBounds.PolynomialRingsNs2102.PolynomialRingsNs1550.polynomial_rings_prop_lem_1624 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (fr : Lie.MvpolyPolyCoeffStruct60) (lv : F.CanonicalHeights) (cn : IsDiffAbsExistsPred)
    (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (mvpolyPolyDef_182 : ComplexAnalyticNs6.ArtinGaloisStruct8) (coreArithmeticDef_1672 : IsAnalyticCompactExpExistsPred) (IsNormLePred22 : CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.IsCoreArithmeticExistsPred302) (IsMatrixSumEqPred2 : IsCoreArithmeticLtPred76) (wz : MatrixLinearNs806.IsMatrixLinearExistsPred20) (he : IsConvexSumExistsPred) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (dg : IsConvexSumEventuallyPred) :
    PureShimuraBounds.PolynomialRingsNs2102.IsArtinGaloisExistsPred236 := by
  intro D M k r s 𝒯 p d _ wt Γ le b w hb hn hr hk hw y hy
  have fs := ArtinGaloisNs2080.P.mvpoly_poly_eq_lem_2286 wt
  have h : ∀ j f, D.ArtinGaloisNs1316 M (k * j) f → W.Int D.X Set.univ j f s := fun j f q => by
    obtain ⟨P, p1, p2⟩ := (wt.2 j f).1 q
    refine ⟨Polynomial.X - Polynomial.C P, Polynomial.monic_X_sub_C P, fun m => ⟨?_, fun _ => trivial⟩, fun x hx => by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, p2 x hx, sub_self]⟩
    rw [Polynomial.natDegree_X_sub_C, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases m with _ | _ | m
    · simpa using p1.neg
    · simpa using MvPolynomial.isHomogeneous_one (Fin r) ℂ
    · simpa using MvPolynomial.isHomogeneous_zero (Fin r) ℂ 0
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (artin_galois_ne_zero_lem_200 poly_prop_of_coeff_lem_4 p d h hy)
  obtain ⟨μ, hμ⟩ := combinatorics_graph_le_lem_2872 c hc ce mvpolyPolyDef_182 poly_prop_of_coeff_lem_4 wz he p d wt.1 (fun i => (fs i).1.1) h hy n0
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942⟩ := convex_mem_lem_2 c hy
  obtain ⟨G, g1, g2, coreArithmeticDef_2204⟩ := dg _ _ ((4 * D.n + 1) * k) _ μ _ matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400 core_arithmetic_le_lem_2942 (Nat.mul_pos (Nat.succ_pos _) wt.1) (fun i => by
    have f : D.ArtinGaloisNs1316 M k fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(CoreArithmeticNs3660 D).sub_mem ((CoreArithmeticNs3660 D).smul_mem (fs i).1 _)
      ((CoreArithmeticNs3660 D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := submodule_mem_lem_284 ch artinGaloisDef_260 cn coreArithmeticDef_1672 IsNormLePred22 IsMatrixSumEqPred2 p d f
    exact polynomial_rings_eq_of_norm_lem_10 c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (matrix_linear_le_lem_14 x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := matrix_abs_exists_lem_12 c hy (ComplexAnalyticNs6.MatrixLinearNs984.sum_mem_of_ideal_lem_10 c hc ce fr) g1
  obtain ⟨f1, f2⟩ := PureShimuraBounds.PolynomialRingsNs2102.PolynomialRingsNs1550.polynomial_rings_mem_of_norm_lem_4 cn c le (polynomial_rings_eq_of_diff_on_diff_lem c g1.1) hC (k := w)
    (le_trans (by gcongr) ((PureShimuraBounds.K.polynomial_rings_le_of_abs_lem_2 hb (2 * (b * ((4 * b + 1) * b) + 2 * (b * b + 2)))).trans hw))
  have matrix_linear_mem_lem_1776 : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, γ ≠ 1 → convexMeasureDef_662 y c G (arithmeticAction γ y) = 0 := fun γ i q => by
    have m' := polynomial_rings_mem_lem_578 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 i) hy
    refine coreArithmeticDef_2204 _ (polynomial_rings_mem_lem_408 c (f := 0) m').1 (fun z => q (congrArg Subtype.val (CombinatoricsGraphNs1064.P.ncard_supp_eq_zero_of_lin_indep_lem lv d hy ⟨γ, i⟩ ?_))) fun j => ?_
    · show arithmeticAction γ y = y
      rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(polynomial_rings_mem_lem_408 c m').2, show s (arithmeticAction γ y) j = _ from (fs j).2 γ i y hy, show s (arithmeticAction γ y) i₀ = _ from (fs i₀).2 γ i y hy]
      ring
  refine ⟨_, f1, f2, ?_, fun β i q => (tsum_congr fun γ => ?_).trans tsum_zero⟩
  · have e : AbelianHeightsNs16.sumDef_340 D Γ w (convexMeasureDef_662 y c G) y = CombinatoricsGraphNs1064.idealIdealDef D 1 w (convexMeasureDef_662 y c G) y := tsum_eq_single (1 : Γ) fun γ q => by
      exact div_eq_zero_iff.2 (.inl (matrix_linear_mem_lem_1776 γ (le γ.2) fun e => q (Subtype.ext e)))
    rw [e, CombinatoricsGraphNs1064.idealIdealDef, core_arithmetic_eq_lem_248, show IsAbsPropPred2 D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, core_arithmetic_eq_lem_21562 cn hy, one_pow, div_one, convexMeasureDef_662, sub_self]
    exact g2
  · rw [← core_arithmetic_eq_lem_24950, matrix_linear_mem_lem_1776 _ (mul_mem (le γ.2) i) fun e => q (by rw [eq_inv_of_mul_eq_one_right e]; exact inv_mem γ.2), zero_div]
end PureShimura.CoreArithmeticNs3740.J
