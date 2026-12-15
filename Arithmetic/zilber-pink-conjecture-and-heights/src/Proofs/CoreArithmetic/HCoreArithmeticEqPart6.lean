import Proofs.CoreArithmetic.HMatrixLinearExists
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.CoreArithmetic.HCoreArithmeticLePart3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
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
theorem core_arithmetic_eq_lem_11676 (u : MatrixLinearNs1356) (galois_mem_lem : MatrixLinearNs1898) (qx : IsDiffOnDiffTendstoLePred) : MatrixLinearNs2138 := fun n => by
  obtain ⟨c₂, -, galois_mem_lem⟩ := galois_mem_lem n
  obtain ⟨c₃, -, ry⟩ := core_arithmetic_le_lem_2142 n
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u (c₂ + (c₃ + 4)) n
  refine ⟨c, fun D X l s d Γ Y t B k κ f v a tt ⟨q, q0, witt_subspace_eq_lem_336, deriv_norm_integral_le_lem_2⟩ linear_recurrence_eq_lem_476 hf b y m mvpoly_poly_eq_lem_1152 => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + Y + B + k + κ) l s (d.trans (by exact_mod_cast (by omega : X ≤ X + Y + B + k + κ))) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := det_mem_lem_34 a
  have deriv_coeff_nat_deg_le_lem_2 : IsMatrixMatrixExistsPred24 T t := ⟨q, q0, by omega, deriv_norm_integral_le_lem_2⟩
  have e := core_arithmetic_eq_lem_24206 (by omega) S r.1 deriv_coeff_nat_deg_le_lem_2 m.2
  obtain ⟨P, b', ψ, -, K, mvpolyPolyMvpolyDef_202⟩ := log_exists_lem_38 S
  have ex : artin_galois_iff_lem_86 t *ᵥ x = x := by
    have := core_arithmetic_le_lem_536 (h := -h) r.1 (by rw [mulVec_neg, e]) m.2
    rwa [mvpolyPolyMvpolyDef_202, abs_le_of_sum_lem] at this
  obtain ⟨s', τ, κ', F, -⟩ := L.core_arithmetic_eq_lem_10876 _ D.L x (L.matrix_linear_mem_lem_2604 K.1) h ((L.submodule_eq_lem_448 D x K.1).2.1.ge S.pt.2.2.1)
  have s0 : 0 < s' := Nat.pos_of_ne_zero fun z => mvpoly_poly_eq_lem_1152 (by
    subst z
    rw [S.pt.2.2.2, F.sum.trans (Fin.sum_univ_zero _), L.sum_eq_zero_lem_176, NormedSpace.exp_zero, one_mulVec]
    exact K.IsConvexMeasureLePred100 (by exact_mod_cast t2))
  obtain ⟨a', j, n1, polynomial_rings_not_lem_24⟩ := (galois_mem_lem D l T _ y x h s' τ κ' (by omega) S F).2.2.2 t s0 r tt deriv_coeff_nat_deg_le_lem_2 ex e
  have MatrixLinearNs352 := K.2.1
  have MatrixLinearNs2180 : (0 : ℝ) < T ^ 2 := by positivity
  obtain ⟨β, p, p1, p2, -, matrix_linear_le_lem_512⟩ := ry D l a' j (T ^ 2) y m.1 MatrixLinearNs2180 (by
    rw [pow_add, mul_assoc, mul_le_iff_le_one_right (by positivity), pow_add] at polynomial_rings_not_lem_24
    rw [← pow_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (matrix_linear_le_lem_1394 le_rfl MatrixLinearNs352) (by positivity))
      (matrix_linear_eq_zero_lem_976 y _ ▸ (matrix_linear_le_lem_368 m.1).complex_analytic_le_lem_20 _)).trans polynomial_rings_not_lem_24)
  replace matrix_linear_le_lem_512 : ∀ z : ℂ, -2 * T ^ 2 < z.im → IsTensorLiouvilleMemPred2 D (G a' (Pi.single j 1) z) y (β z) ∧
      matrixMatrixDef_4 D (β z) * ‖D.detDef_26 (G a' (Pi.single j 1) z) y‖ ^ 2 = p z.im * matrixMatrixDef_4 D y := fun z h => by rw [matrix_linear_mem_lem_1858]; exact matrix_linear_le_lem_512 z h
  clear galois_mem_lem ry u
  obtain ⟨γ, g1, coreArithmeticDef_2204⟩ := core_arithmetic_le_lem_2790 a' j
  obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero v.2.1.ne' g1
  have cm : ∀ z, Commute ((artin_galois_iff_lem_86 t).map ofReal) (G a' (Pi.single j 1) z) := fun z => by
    have k : Commute ((artin_galois_iff_lem_86 t).map ofReal) (D.artinGaloisDef_152 (card_iff_lem_18 (a'.N j))) := by
      rw [Commute, SemiconjBy, N.CoreArithmeticNs322.matrix_eq_lem_994, ← complexAnalyticDef_6, ← complexAnalyticDef_6, r.1.2, show artin_galois_iff_lem_86 t *ᵥ _ = _ from n1]
    rw [sum_eq_lem_1440, combinatorics_graph_eq_lem_728]
    exact ((Commute.one_right _).add_right (k.smul_right _)).add_right (((k.pow_right 2).smul_right _).smul_right _)
  have fx : ∀ z : ℂ, -2 * T ^ 2 < z.im → β z ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 t) := fun z hz => ⟨(matrix_linear_le_lem_512 z hz).1.1, by
    have k := ((combinatoricsGraphDef_36 D).2.1 _ r).2
    have A := (core_arithmetic_eq_lem_9512 artinGaloisDef_260 m.1 (matrix_linear_prop_lem_1686 _ _ z) (matrix_linear_le_lem_512 z hz).1 (det_eq_lem_268 r.1)).1 (k _ (matrix_linear_le_lem_512 z hz).1.1)
    have B := k y m.1
    rw [m.2] at B
    rw [cm, ← core_arithmetic_eq_lem_9512 artinGaloisDef_260 m.1 (det_eq_lem_268 r.1) B (matrix_linear_prop_lem_1686 _ _ z)] at A
    exact (card_exists_lem_116 artinGaloisDef_260 m.1 (matrix_linear_prop_lem_1686 _ _ z) A).symm.trans (card_exists_lem_116 artinGaloisDef_260 m.1 (matrix_linear_prop_lem_1686 _ _ z) (matrix_linear_le_lem_512 z hz).1)⟩
  have matrix_linear_prop_of_prime_lem_26 : matrixMatrixDef_106 (γ ^ w) * t = t * matrixMatrixDef_106 (γ ^ w) := Matrix.ext fun i i' => by
    have := congrFun₂ (coreArithmeticDef_2204 w ▸ cm _ : Commute ((artin_galois_iff_lem_86 t).map ofReal) (IsAbsPropPred2 D (γ ^ w))).eq i i'
    simp only [mul_apply, map_apply, artin_galois_iff_lem_86, IsAbsPropPred2, matrixMatrixDef_106, ofReal_ratCast] at this ⊢
    refine Rat.cast_injective (α := ℂ) ?_
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using this.symm
  have matrixLinearDef_936 := pow_nonneg (combinatorics_graph_le_lem_2564 m.1).le k
  have key : ∀ z : ℂ, -2 * T ^ 2 < z.im → ‖IsCoreArithmeticExistsPred90 a' (Pi.single j 1) k f y z * √(matrixMatrixDef_4 D y ^ k)‖ ^ 2 * p z.im ^ k ≤ 1 := fun z hz => by
    rw [norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt matrixLinearDef_936, mul_assoc, ← mul_pow, mul_comm (matrixMatrixDef_4 D y),
      ← (matrix_linear_le_lem_512 z hz).2, matrix_linear_eq_lem_12938 m.1 (matrix_linear_le_lem_512 z hz).1, norm_eq_lem_280 m.1 (matrix_linear_le_lem_512 z hz).1]
    exact pow_le_one₀ sqrt_norm_le_lem_8 (b _ (fx z hz))
  have w' : (0 : ℝ) < 6 * w := by positivity
  have Q := qx (fun z => IsCoreArithmeticExistsPred90 a' (Pi.single j 1) k f y z * √(matrixMatrixDef_4 D y ^ k)) (T ^ 2) (6 * w) (Real.exp k) MatrixLinearNs2180 w'
    (fun z hz => ((combinatorics_graph_eq_lem_5738 m.1 (matrix_linear_le_lem_512 z hz).1 hf.1.1).differentiableAt.mul_const _).differentiableWithinAt)
    (fun z hz => congrArg (· * _) (combinatorics_graph_eq_lem_424 m.1 (matrix_linear_le_lem_512 z hz).1 (combinatorics_graph_le_lem_676 complexAnalyticDef_128) (coreArithmeticDef_2204 w) (hf.2 _ complexAnalyticDef_38 matrix_linear_prop_of_prime_lem_26 _ (fx z hz))))
    (fun z hz => by
      have linear_recurrence_eq_lem_486 := key z (by linarith)
      rw [hz] at linear_recurrence_eq_lem_486
      have linear_recurrence_eq_lem_500 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) p2 k) (sq_nonneg _)).trans linear_recurrence_eq_lem_486
      rw [one_div, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul] at linear_recurrence_eq_lem_500
      refine (abs_le_of_sq_le_sq' (linear_recurrence_eq_lem_500.trans ?_) (Real.exp_pos _).le).2
      rw [← Real.exp_one_pow, pow_right_comm]
      exact pow_le_pow_left₀ zero_le_two (by nlinarith [Real.add_one_le_exp 1]) k)
    (by
      have l1 : Tendsto (fun z : ℂ => p z.im ^ k) (comap im atTop) atTop := (tendsto_pow_atTop linear_recurrence_eq_lem_476.ne').comp (p1.comp tendsto_comap)
      refine squeeze_zero_norm' (a := fun z : ℂ => √((p z.im ^ k)⁻¹)) ?_ (by
        simpa only [Real.sqrt_zero, Pi.inv_apply] using l1.inv_tendsto_atTop.sqrt)
      filter_upwards [l1.eventually_gt_atTop 0, (tendsto_comap (f := im)).eventually_gt_atTop (-2 * T ^ 2)] with z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
      exact Real.le_sqrt_of_sq_le (by rw [inv_eq_one_div, le_div_iff₀ matrix_linear_mem_lem_1776]; exact key z matrix_linear_ne_zero_lem_38))
  rw [combinatorics_graph_exists_lem_458 _ _ m.1, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.exp_add] at Q
  refine Q.trans (Real.exp_le_exp.2 ?_)
  have linear_recurrence_eq_lem_486 : (k : ℝ) + κ ≤ T := by exact_mod_cast (by omega : k + κ ≤ T)
  have linear_recurrence_eq_lem_500 : (w : ℝ) ≤ T := by exact_mod_cast (by have := abelianHeightsDef_260.trans v.2.2; omega : w ≤ T)
  have : (k : ℝ) + κ ≤ 2 * Real.pi * T ^ 2 / (6 * w) := (le_div_iff₀ w').2 (by
    nlinarith [mul_le_mul linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 w.cast_nonneg T.cast_nonneg, mul_le_mul_of_nonneg_right Real.pi_gt_three.le MatrixLinearNs2180.le])
  linarith
theorem core_arithmetic_eq_lem_10976 : IsMatrixLinearEqPred114 := fun _ u _ r q _ => core_arithmetic_eq_lem_11676 u r q
end PureShimura.CoreArithmeticNs3740.H
