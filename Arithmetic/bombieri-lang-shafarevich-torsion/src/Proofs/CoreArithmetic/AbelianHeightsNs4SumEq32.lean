import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.SchemesCurves.SchemesCurvesNs854SchemesCurves134Part2
import Proofs.SchemesCurves.SchemesCurvesNs854SchemesCurves134
import Proofs.MatrixLinear.SchemesCurvesNs854MatrixLinearEq
import Proofs.WittSubspace.TPow
import Proofs.PolynomialRings.CoreArithmeticNs2522ArtinGaloisIff

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K SchemesCurvesGaloisNs4 Matrix CategoryTheory
open scoped ComplexOrder

namespace SchemesCurvesNs854

variable {g m : ℕ} {Ω N H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → Fin m → ℂ}

noncomputable def sum_eq_lem_32 (Ω N H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ) (i : Fin m)
    (a : V (Fin g)) : ℂ :=
  Complex.exp (-(Real.pi / 2) * SchemesCurvesNs286.T.coreArithmeticDef_20 H (N *ᵥ convex_measure_exists_lem_240 Ω a) (N *ᵥ convex_measure_exists_lem_240 Ω a)) * ϑ (N *ᵥ convex_measure_exists_lem_240 Ω a) i

theorem core_arithmetic_eq_lem_19732 (z y : Fin g → ℂ) :
    SchemesCurvesNs286.T.coreArithmeticDef_20 ((16 : ℂ) • (Nᴴ * H * N)) z y = 16 * SchemesCurvesNs286.T.coreArithmeticDef_20 H (N *ᵥ z) (N *ᵥ y) := by
  simp only [SchemesCurvesNs286.T.coreArithmeticDef_20, smul_mulVec, ← mulVec_mulVec, dotProduct_smul, dotProduct_mulVec, star_mulVec, smul_eq_mul]

theorem artin_galois_prop_lem_1672 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (core_arithmetic_eq_lem_19180 : H.IsHermitian) (diff : Differentiable ℂ ϑ)
    (hs : ∀ a b, (SchemesCurvesNs286.T.coreArithmeticDef_20 H (N *ᵥ convex_measure_exists_lem_240 Ω a) (N *ᵥ convex_measure_exists_lem_240 Ω b)).im = sym a b) (i : Fin m) : ComplexAnalyticNs154 Ω 1 (sum_eq_lem_32 Ω N H ϑ i) := by
  have h_eq_hyp_6680 : ((16 : ℂ) • (Nᴴ * H * N)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, (isHermitian_conjTranspose_mul_mul N core_arithmetic_eq_lem_19180).eq, star_ofNat]
  obtain ⟨f, f1, f2⟩ := SchemesCurvesNs286.T.WittSubspaceNs1196.artin_galois_prop_lem_1672 h_step_hyp_61992 h_eq_hyp_6680 fun a b => by
    rw [core_arithmetic_eq_lem_19732, Complex.mul_im, hs]
    norm_num
  refine ⟨fun z => Complex.exp (-(Real.pi / 32) * f z) * ϑ (N *ᵥ z) i,
    ((f1.const_mul _).cexp).mul ((differentiable_pi.1 diff i).comp
      (LinearMap.toContinuousLinearMap (mulVecLin N)).differentiable), fun a => ?_⟩
  simp only [sum_eq_lem_32, f2, core_arithmetic_eq_lem_19732, ex, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf

theorem core_arithmetic_eq_lem_206 {Λ : AddSubgroup (Fin g → ℂ)} (matrix_linear_eq_zero_of_norm_lem_2 : SchemesCurvesNs286.T.MatrixLinearNs948 Λ H ϑ)
    (hs : ∀ a b, (SchemesCurvesNs286.T.coreArithmeticDef_20 H (N *ᵥ convex_measure_exists_lem_240 Ω a) (N *ᵥ convex_measure_exists_lem_240 Ω b)).im = sym a b) {l : V (Fin g)}
    (hl : N *ᵥ convex_measure_exists_lem_240 Ω l ∈ Λ) : ∃ χ : ℂ, ∀ i, mvpoly_poly_eq_lem_4 1 l (sum_eq_lem_32 Ω N H ϑ i) = χ • sum_eq_lem_32 Ω N H ϑ i := by
  obtain ⟨χ, -, h⟩ := matrix_linear_eq_zero_of_norm_lem_2.convex_measure_exists_lem_240 _ hl
  refine ⟨χ, fun i => funext fun a => ?_⟩
  set x := N *ᵥ convex_measure_exists_lem_240 Ω a
  set y := N *ᵥ convex_measure_exists_lem_240 Ω l
  have hs' : (SchemesCurvesNs286.T.coreArithmeticDef_20 H x y).im = sym a l := hs a l
  have e : N *ᵥ convex_measure_exists_lem_240 Ω (a + l) = x + y := by rw [matrix_linear_eq_lem_7036, mulVec_add]
  have key : ex (1 * sym l a) * Complex.exp (-(Real.pi / 2) * SchemesCurvesNs286.T.coreArithmeticDef_20 H (x + y) (x + y)) *
      Complex.exp (Real.pi * (SchemesCurvesNs286.T.coreArithmeticDef_20 H x y + SchemesCurvesNs286.T.coreArithmeticDef_20 H y y / 2)) =
        Complex.exp (-(Real.pi / 2) * SchemesCurvesNs286.T.coreArithmeticDef_20 H x x) := by
    rw [ex, ← Complex.exp_add, ← Complex.exp_add, SchemesCurvesNs286.T.WittSubspaceNs1196.matrix_mem_lem_150, SchemesCurvesNs286.T.WittSubspaceNs1196.diff_exists_lem_4 matrix_linear_eq_zero_of_norm_lem_2.core_arithmetic_eq_lem_19180 x y]
    congr 1
    have c := Complex.sub_conj (SchemesCurvesNs286.T.coreArithmeticDef_20 H x y)
    have s : sym l a = -sym a l := by simp only [sym, dotProduct_comm l.1, dotProduct_comm l.2]; ring
    rw [s, ← hs']
    push_cast at c ⊢
    linear_combination (Real.pi / 2 : ℂ) * c
  simp only [mvpoly_poly_eq_lem_4, sum_eq_lem_32, e, h, Pi.smul_apply, smul_eq_mul]
  linear_combination (χ * ϑ x i) * key

end SchemesCurvesNs854

theorem core_arithmetic_eq_lem_11004 : SchemesCurvesNs854 := by
  intro K _ A e m c U t u hu
  have hΛ := SchemesCurvesNs854.schemes_curves_prop_lem_134 hu
  obtain ⟨H, ϑ, matrix_linear_eq_zero_of_norm_lem_2, co⟩ := SchemesCurvesNs854.core_arithmetic_eq_of_ideal_prime_lem_2 c hu hΛ
  have ne : ϑ ≠ 0 := fun z => by
    obtain ⟨j, -, hj, -⟩ := co 0
    exact hj.ne_zero (by rw [z]; rfl)
  obtain ⟨Ω, N, k, h_step_hyp_61992, hN, k₀, ker, exp, hs⟩ :=
    SchemesCurvesNs854.matrix_det_exists_lem_24 hΛ (SchemesCurvesNs854.matrix_linear_prop_of_finrank_lem c hΛ matrix_linear_eq_zero_of_norm_lem_2 co) (SchemesCurvesNs286.T.MatrixLinearNs948.nat_deg_exists_lem_2 matrix_linear_eq_zero_of_norm_lem_2 hΛ ne).2.1
  let cover : V (Fin (dim A)) →+ ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers)) :=
    .mk' (fun a => u (N *ᵥ convex_measure_exists_lem_240 Ω a)) fun a b => by rw [matrix_linear_eq_lem_7036, mulVec_add, map_add]
  exact ⟨k, ⟨{
    Ω := Ω
    linear := N
    cover := cover
    form := SchemesCurvesNs854.sum_eq_lem_32 Ω N H ϑ
    absDef_314 := h_step_hyp_61992
    det_ne_zero := hN
    ne_zero := k₀
    schemes_curves_eq_lem_2768 := fun _ => rfl
    kernel := fun a h => ker a h
    exponent := fun l => exp l
    mvpolyPolyDef_1202 := fun a => (WittSubspaceNs1084.SchemesCurvesNs414.artin_galois_iff_lem_26 (co (N *ᵥ convex_measure_exists_lem_240 Ω a))).2
      ⟨Units.mk0 _ (Complex.exp_ne_zero (-(Real.pi / 2) * SchemesCurvesNs286.T.coreArithmeticDef_20 H (N *ᵥ convex_measure_exists_lem_240 Ω a) (N *ᵥ convex_measure_exists_lem_240 Ω a))),
        funext fun _ => rfl⟩
    coreArithmeticDef_1122 := SchemesCurvesNs854.artin_galois_prop_lem_1672 h_step_hyp_61992 matrix_linear_eq_zero_of_norm_lem_2.core_arithmetic_eq_lem_19180 matrix_linear_eq_zero_of_norm_lem_2.diff hs
    periodic := fun l h => SchemesCurvesNs854.core_arithmetic_eq_lem_206 matrix_linear_eq_zero_of_norm_lem_2 hs h }⟩⟩

end CoreArithmeticNs2522.AbelianHeightsNs4
