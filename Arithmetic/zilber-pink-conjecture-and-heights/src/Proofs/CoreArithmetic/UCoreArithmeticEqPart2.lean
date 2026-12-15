import Proofs.PolynomialRings.UPolynomialRingsExists
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740DetAbsLe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.U
open Matrix Complex
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 toR PolynomialRingsNs660 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568 matrixMatrixDef_250 matrix_linear_eq_zero_of_mvpoly_poly_lem_124)
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 SchemesCurvesNs450 norm_integral_eq_of_measurable_lem IsPolynomialRingsNeZeroPred)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 IsAbsPropPred2)
open CombinatoricsGraphNs1064.Y (grw coreArithmeticDef_292 card_exists_lem_116 core_arithmetic_eq_lem_9512 artinGaloisDef_1432)
open CombinatoricsGraphNs1064.P (core_arithmetic_mem_lem_812)
open R (contDef_18 complex_analytic_eq_lem_734)
open H (artinGaloisDef_260 IsArtinGaloisLtPred22 G IsCoreArithmeticExistsPred90 prod_eq_lem_152 combinatorics_graph_le_lem_2564 combinatorics_graph_ne_zero_lem_238)
open N (IsTensorLiouvilleMemPred2)
open MatrixLinearNs1676.MatrixLinearNs2118 (core_arithmetic_iff_lem_556 polynomial_rings_eq_lem_90)
open scoped N.CoreArithmeticNs3758
variable {D : PolynomialRingsNs280} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {𝒥 f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
  {Γ : Subgroup (matrixLinearDef_768 D.n)} {S : Matrix (artinGaloisDef_1040 g) (Fin g) ℝ}
variable (h : ConvexMeasureNs1758 D 1 r τ B q)
include h
variable (mvpolyPolyDef_720 : CoreArithmeticNs1748 D 1 τ p b 𝒥)
include mvpolyPolyDef_720
omit h mvpolyPolyDef_720
theorem core_arithmetic_eq_lem_2690 (poly_prop_of_coeff_lem_4 : PureShimuraBounds.CoreArithmeticNs3752.IsConvexMeasureEqPred2) (matrix_linear_exists_lem_470 : PureShimuraBounds.CoreArithmeticNs3752.IsArtinGaloisExistsPred504) (lw : PureShimuraBounds.CoreArithmeticNs3752.IsMatrixLinearExistsPred50) (red : IsArtinGaloisExistsPred504) (sg : IsMvpolyPolyDerivExistsPred10) (up : MatrixLinearNs2050) : MatrixLinearNs2556 := fun g => (lw g).core_arithmetic_eq_lem_240 fun M₀ =>
    And.imp_right fun lv M M0 d D r τ B q p b 𝒥 s h mvpolyPolyDef_720 => ⟨fun N n P => (lv _ (Nat.mul_pos M0 n) (d.mul_right N)).elim fun _ L =>
      log_exists_lem_10 h mvpolyPolyDef_720 L, fun Γ Y k f L hf => by
  obtain ⟨𝒯, L₀⟩ := lv M M0 d
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := core_arithmetic_mem_lem_1116 up s h one_pos
  obtain ⟨R, -, hR⟩ := card_exists_lem (core_arithmetic_eq_lem_19992 L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using artin_galois_eq_lem_7100 h mvpolyPolyDef_720 L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.core_arithmetic_eq_of_matrix_lem_476 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (coreArithmeticDef_292 artinGaloisDef_260 (polynomial_rings_eq_lem_90 z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, linear_recurrence_eq_lem_476⟩ := derivDef_82 L₀
  obtain ⟨C₀, c1, e⟩ := mvpolyPolyDef_720.norm_integral_eq_of_measurable_lem
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, coreArithmeticDef_2204⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ coreArithmeticDef_2204
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, core_arithmetic_le_lem_3474⟩ := u _ d3.2
  have linear_recurrence_eq_lem_486 := (s2 (coreArithmeticDef_292 artinGaloisDef_260 (polynomial_rings_eq_lem_90 d2) a) (arithmeticAction δ (arithmeticAction γ y)) ⟨t, t0, arithmeticAction δ x, Set.mem_image_of_mem _ a2, (CombinatoricsGraphNs1064.Y.core_arithmetic_eq_lem_2210 artinGaloisDef_260 (polynomial_rings_eq_lem_90 d2) a _).symm.subst
    (motive := fun Z => D.SchemesCurvesNs116 Z _ _) (CombinatoricsGraphNs1064.Y.core_arithmetic_prop_lem_3974 artinGaloisDef_260 (polynomial_rings_eq_lem_90 d2) a _ (a.matrix_linear_exists_lem_198.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have linear_recurrence_eq_lem_500 := (linear_recurrence_eq_lem_476 _ (matrix_linear_mem_lem_2426 ε' (core_arithmetic_eq_lem_3370 h m))).1 _ (s1 (coreArithmeticDef_292 artinGaloisDef_260 (polynomial_rings_eq_lem_90 d2) a))
  rw [← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, MatrixLinearNs1676.MatrixLinearNs2118.core_arithmetic_eq_lem_5260 H.combinatoricsGraphDef_36 (L.1 d3.1) m ((core_arithmetic_iff_lem_556.1 hf).2 _ d3.1 _ m), core_arithmetic_le_lem_3474 y m, H.finrank_abs_zmod_eq_lem] at linear_recurrence_eq_lem_486
  rw [norm_eq_lem_282 L₀ _ (core_arithmetic_eq_lem_3370 h m)] at linear_recurrence_eq_lem_500
  generalize SchemesCurvesNs400 (MatrixLinearNs2372.arithmeticAction ε'.1 (τ y)) (S (coreArithmeticDef_292 artinGaloisDef_260 (polynomial_rings_eq_lem_90 d2) a)) = w at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  haveI : Nonempty (MatrixLinearNs2372.MatrixLinearNs1568 g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have matrixLinearDef_936 := combinatorics_graph_le_lem_2564 m
  have n0 := (core_arithmetic_eq_lem_3370 h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (core_arithmetic_eq_lem_310 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos matrixLinearDef_936 (p * k))
  calc _ = ‖f y‖ ^ 2 * matrixMatrixDef_4 D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * matrixMatrixDef_4 D y ^ (p * k) * (nu_2 M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * matrixMatrixDef_4 D y ^ (p * k) * w ^ (b * k) * (nu_2 M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (nu_2 M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_486 (by rw [nu_2]; positivity)
    _ = |C'| * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [nu_2]; ring
    _ = _ := by rw [← e y (val_lt_lem_18 m)]; ring⟩
end PureShimura.CoreArithmeticNs3740.U
