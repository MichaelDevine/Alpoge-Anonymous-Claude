module
public import Proofs.MatrixLinear.CoreArithmeticEntriesNsModuleCoeffDegSum
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
open ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}

def convexMeasureDef_462 (D : Data2 M k) (v : Fin k) (a : ℤ) : Submodule K M.W := linearRecurrenceDef ((D.z v).step a)

private theorem det_ne_zero_lem_110 (a : K) : matrixDef_26 (a : OnePoint K) = !![1, -a; 0, 1] := rfl

variable {D : Data2 M k} {b : Fin k → K}
theorem matrix_linear_lt_lem_306 (v : Fin k) : Antitone (convexMeasureDef_462 D v) := fun _ _ h => matrix_linear_le_lem_818 ((D.z v).anti (Int.cast_le.2 h))
theorem matrix_linear_le_lem_1412 (v : Fin k) (a : ℤ) (ha : (D.R v : ℤ) < a) : convexMeasureDef_462 D v a = ⊥ := by
  have hle := CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 ((D.z v).anti (by exact_mod_cast ha : (D.R v : ℝ) + 1 ≤ a))
  rw [(D.int v).2.2] at hle
  refine eq_bot_iff.2 fun x hx => ?_
  simpa [Submodule.mem_bot, funext_iff] using hle (matrix_linear_iff_lem_1232.1 hx)

variable (hg : ∀ v, D.g v = matrixDef_26 (b v : OnePoint K))
include hg
theorem inj_eq_lem_276 : Function.Injective b := by
  intro v w h
  by_contra hvw
  simpa [hg, det_ne_zero_lem_110, h] using D.IsMatrixLePred24 hvw
theorem matrix_linear_iff_lem_956 : D.matrix_linear_le_lem_1336 = prodDef_20 b fun v => 2 * D.R v := by
  refine Finset.prod_congr rfl fun v _ => ?_
  simp [hg v, det_ne_zero_lem_110, matrixMatrixDef_274, sub_eq_add_neg]
theorem matrix_linear_iff_lem_268 {e : ℕ} {x : Fin e → M.W} : x ∈ (D.polynomialRingsDef_1168 e).1 ↔ ∀ v, ∃ u : Fin e → M.W,
    (∀ j : Fin e, u j ∈ convexMeasureDef_462 D v (D.R v - (j : ℕ))) ∧ arithmeticAction M.W (matrixDef_736 (matrixDef_26 (b v : OnePoint K)) e) u = x := by
  rw [Data2.polynomialRingsDef_1168, ← Finset.inf_univ_eq_iInf, CoreArithmeticNs170.Sub.matrix_eq_lem_854, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]
  refine forall_congr' fun v => ?_
  rw [← hg v, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
  refine exists_congr fun u => and_congr_left' ?_
  simp only [matrix_linear_iff_lem_502, convexMeasureDef_462, matrix_linear_iff_lem_1232]
  push_cast
  rfl

theorem matrix_linear_prop_lem_1674 {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.polynomialRingsDef_1168 e).1) {c : ℤ} (hc : c + e ≤ D.PolynomialRingsNs1248 + 1) :
    CoreArithmeticStepNs2 b (convexMeasureDef_462 D) c ((matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b D.R))⁻¹ • IsCoreArithmeticEqPred10 K e x) := by
  refine ⟨fun v => ?_, fun s hs => matrix_linear_mem_of_submodule_lem_194 (convex_measure_mem_lem_6 (inj_exists_lem_26 D.R hs))
    (by rw [matrix_coeff_eq_zero_of_sum_lem]; exact sum_mem fun i _ => matrix_linear_mem_of_submodule_lem_130 (core_arithmetic_mem_lem_1258 s _) trivial), ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (matrix_linear_iff_lem_268 hg).1 hx v
    obtain ⟨q, polynomial_rings_eq_lem_1442, h_eq_hyp_1520⟩ := core_arithmetic_ne_zero_of_inj_lem_4 D.R (inj_eq_lem_276 hg) v
    rw [matrix_linear_prop_of_sum_lem_42, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    have e1 : (matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b D.R))⁻¹ * matrix_linear_eq_of_mvpoly_poly_lem_274 ((X - C (b v)) ^ (j : ℕ)) =
        threeSiteGhzOrWittVar (b v) ^ (-((D.R v : ℤ) - (j : ℕ))) * (matrix_linear_eq_of_mvpoly_poly_lem_274 q)⁻¹ := by
      rw [h_eq_hyp_1520, map_mul, map_pow, map_pow, core_arithmetic_ne_zero_lem_144, neg_sub, zpow_sub₀ (core_arithmetic_ne_zero_lem_172 _), zpow_natCast, zpow_natCast]
      field_simp
    rw [smul_tmul', smul_eq_mul, e1, ← smul_eq_mul, ← smul_tmul']
    exact matrix_linear_mem_lem_784 _ (convex_measure_mem_lem_6 polynomial_rings_eq_lem_1442) (hu j)
  · rw [smul_smul, matrix_coeff_eq_zero_of_sum_lem, Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, inv_mul_eq_div]
    refine matrix_linear_mem_of_submodule_lem_130 (core_arithmetic_mem_of_nat_deg_lem_6 c (nat_deg_sum_ne_zero_lem_4 b D.R) ?_) trivial
    rw [natDegree_X_pow, nat_deg_sum_ne_zero_lem]
    simp only [Data2.PolynomialRingsNs1248] at hc
    omega

theorem matrix_linear_mem_lem_808 {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.polynomialRingsDef_1168 e).1) {c : ℤ} (hc : c + e ≤ D.PolynomialRingsNs1248 + 1) :
    IsCoreArithmeticEqPred10 K e x ∈ gen b (convexMeasureDef_462 D) c := by
  exact (Submodule.smul_mem_iff _ (inv_ne_zero (artin_galois_iff_lem_594 (nat_deg_sum_ne_zero_lem_4 _ _)))).1
    (Submodule.subset_span (s := {w | CoreArithmeticStepNs2 b (convexMeasureDef_462 D) c w}) (matrix_linear_prop_lem_1674 hg hx hc))

theorem matrix_linear_mem_lem_474 {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W} (hx : x ∈ (D.matrix_linear_le_lem_1634 e e').1) {c : ℤ}
    (hc : c + e ≤ D.PolynomialRingsNs1248 + 1) : IsCoreArithmeticEqPred10 K e' x ∈ gen b (convexMeasureDef_462 D) c := by
  rw [Data2.matrix_linear_le_lem_1634, ConvexMeasureNs826.convex_measure_eq_lem_132] at hx
  refine Submodule.iSup_induction _ (motive := fun x => IsCoreArithmeticEqPred10 K e' x ∈ gen b (convexMeasureDef_462 D) c) hx (fun i y hy => ?_)
    (by simp) (fun _ _ hy hy' => by simpa using add_mem hy hy')
  obtain ⟨x0, hx0, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  rw [matrix_linear_eq_of_nat_deg_lem_20 (by rw [natDegree_X_pow]; omega)]
  exact Submodule.smul_mem _ _ (matrix_linear_mem_lem_808 hg hx0 hc)

theorem matrix_linear_mem_lem_398 {e : ℕ} {y : Fin e → M.W} (hy : y ∈ (D.matrix_linear_le_lem_2438 e e).1) {c : ℤ} (hc : c + e ≤ D.PolynomialRingsNs1248 + 1) :
    IsCoreArithmeticEqPred10 K e y ∈ gen b (convexMeasureDef_462 D) c := by
  have h := matrix_linear_mem_lem_474 hg ((min_le_left _ _).trans (Nat.le_add_right e (2 * D.PolynomialRingsNs1248))) hy
    (c := c) (by push_cast; omega)
  rw [matrix_linear_eq_of_nat_deg_lem_20 (le_of_eq (by rw [matrix_linear_iff_lem_956 hg, nat_deg_sum_ne_zero_lem, Data2.PolynomialRingsNs1248, Finset.mul_sum]))] at h
  exact (Submodule.smul_mem_iff _ (artin_galois_iff_lem_594 (matrix_linear_iff_lem_956 hg ▸ nat_deg_sum_ne_zero_lem_4 _ _))).1 h

theorem matrix_linear_mem_of_sum_lem_12 {e : ℕ} (v : Fin k) {u : Fin e → M.W} {w} (hw : w ∈ MatrixLinearNs596 (b v) (convexMeasureDef_462 D v))
    (h : ∑ j : Fin e, matrix_linear_eq_of_mvpoly_poly_lem_274 ((X - C (b v)) ^ (j : ℕ)) ⊗ₜ[K] u j = matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b D.R) • w) (j : Fin e) :
    u j ∈ convexMeasureDef_462 D v (D.R v - (j : ℕ)) := by
  by_contra hj
  obtain ⟨φ, h_step_hyp_52698, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hj inferInstance
  have h_ne_zero_hyp_34 : ∀ y ∈ convexMeasureDef_462 D v (D.R v - (j : ℕ)), φ y = 0 := fun y hy => by
    simpa [hφ] using Submodule.mem_map_of_mem (f := φ) hy
  have hO := matrix_linear_mem_lem_1894 (matrix_linear_lt_lem_306 v) h_ne_zero_hyp_34 hw
  obtain ⟨q, -, h_eq_hyp_1520⟩ := core_arithmetic_ne_zero_of_inj_lem_4 D.R (inj_eq_lem_276 hg) v
  have matrix_linear_eq_lem_10524 := congrArg (co φ) h
  rw [sum_eq_lem_472, LinearMap.map_smul, h_eq_hyp_1520, map_mul, map_pow, core_arithmetic_ne_zero_lem_144, smul_eq_mul] at matrix_linear_eq_lem_10524
  have hR : threeSiteGhzOrWittVar (b v) ^ D.R v = threeSiteGhzOrWittVar (b v) ^ ((j : ℕ) + 1) * threeSiteGhzOrWittVar (b v) ^ (((D.R v : ℤ) - (j : ℕ)) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (core_arithmetic_ne_zero_lem_172 _)]; congr 1; push_cast; ring
  refine h_step_hyp_52698 (core_arithmetic_eq_zero_of_sum_lem_6 (fun i => φ (u i)) j (core_arithmetic_dvd_lem_172 (mul_mem (core_arithmetic_mem_lem_1258 _ q) hO) ?_))
  rw [matrix_linear_eq_lem_10524, hR]; ring

variable [IsAlgClosed K]
theorem matrix_linear_exists_lem_1370 {c : ℤ} {w} (hw : CoreArithmeticStepNs2 b (convexMeasureDef_462 D) c w) {e : ℕ} (he : (D.PolynomialRingsNs1248 : ℤ) < c + e) :
    ∃ x ∈ (D.polynomialRingsDef_1168 e).1, IsCoreArithmeticEqPred10 K e x = matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b D.R) • w := by
  have hP := artin_galois_iff_lem_594 (nat_deg_sum_ne_zero_lem_4 b D.R)
  have hreg : ∀ s : K, matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b D.R) • w ∈ cont_eventually_lem_24 (s : OnePoint K) (⊤ : Submodule K M.W) := fun s => by
    by_cases hs : ∃ v, s = b v
    · obtain ⟨v, rfl⟩ := hs
      obtain ⟨q, -, h_eq_hyp_1520⟩ := core_arithmetic_ne_zero_of_inj_lem_4 D.R (inj_eq_lem_276 hg) v
      rw [h_eq_hyp_1520, map_mul, map_pow, core_arithmetic_ne_zero_lem_144, mul_comm, mul_smul]
      exact matrix_linear_mem_of_submodule_lem_194 (core_arithmetic_mem_lem_1258 _ _) (submodule_mem_lem_258 (matrix_linear_le_lem_1412 v) (hw.node v))
    · exact matrix_linear_mem_of_submodule_lem_194 (core_arithmetic_mem_lem_1258 _ _) (hw.off s (not_exists.1 hs))
  obtain ⟨e0, y, hy⟩ := core_arithmetic_exists_lem_738 hreg
  have hinf : (RatFunc.X ^ c * (matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b D.R))⁻¹) • IsCoreArithmeticEqPred10 K e0 y ∈ cont_eventually_lem_24 OnePoint.infty (⊤ : Submodule K M.W) := by
    rw [← hy, mul_smul, inv_smul_smul₀ hP]; exact hw.infty
  obtain ⟨x, hx⟩ := matrix_linear_eq_of_submodule_nat_deg_lem y (nat_deg_sum_ne_zero_lem_4 b D.R) (by rw [nat_deg_sum_ne_zero_lem]; exact he) hinf
  refine ⟨x, (matrix_linear_iff_lem_268 hg).2 fun v => ?_, hx.trans hy.symm⟩
  have h_step_hyp_16948 : arithmeticAction M.W (matrixDef_736 (matrixDef_26 (b v : OnePoint K)) e)
      (arithmeticAction M.W (matrixDef_736 (matrixDef_26 ((-b v : K) : OnePoint K)) e) x) = x := by
    rw [core_arithmetic_eq_lem_6568, ← polynomial_rings_eq_of_matrix_lem_104, show matrixDef_26 ((-b v : K) : OnePoint K) * matrixDef_26 (b v : OnePoint K) = 1 by
      simp [det_ne_zero_lem_110, Matrix.one_fin_two], matrix_det_coeff_ne_zero_lem, core_arithmetic_eq_lem_248]
  refine ⟨_, fun j => matrix_linear_mem_of_sum_lem_12 hg v (hw.node v) ?_ j, h_step_hyp_16948⟩
  rw [← matrix_linear_prop_of_sum_lem_42, h_step_hyp_16948, hx, hy]

theorem matrix_linear_mem_lem_2438 {c : ℤ} {w} (hw : w ∈ gen b (convexMeasureDef_462 D) c) {s : K} {x : M.W} (hx : MatrixLinearNs1646 s w x) :
    x ∈ linearRecurrenceDef ((D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1)).step c) := by
  have hle : gen b (convexMeasureDef_462 D) c ≤ clear (D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 c)).sat.mul := by
    refine Submodule.span_le.2 fun w' hw' => ?_
    obtain ⟨y, hy, hy'⟩ := matrix_linear_exists_lem_1370 hg hw' (e := D.IsArtinGaloisLtPred2 c) (by simp only [Data2.IsArtinGaloisLtPred2, Int.ceil_intCast]; omega)
    exact ⟨prodDef_20 b D.R, nat_deg_sum_ne_zero_lem_4 _ _, D.IsArtinGaloisLtPred2 c, y, CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (D.matrix_linear_ne_zero_lem_210 le_rfl) hy, hy'.symm⟩
  rw [CoreArithmeticNs2430.convex_measure_eq_lem_120, ConvexMeasureRingNs.convex_measure_eq_lem_1106]
  exact prod_iff_lem (D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 c)) (hle hw) hx

theorem prod_eq_zero_of_coeff_lem {c : ℤ} {s : K} {x : M.W} (hx : x ∈ linearRecurrenceDef ((D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1)).step c)) :
    ∃ w ∈ gen b (convexMeasureDef_462 D) c, MatrixLinearNs1646 s w x := by
  rw [CoreArithmeticNs2430.convex_measure_eq_lem_120, ConvexMeasureRingNs.convex_measure_eq_lem_1106] at hx
  change x ∈ linearRecurrenceDef ((D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 c)).convex_measure_eq_lem_120 (s, 1)) at hx
  rw [Data2.matrix_linear_eq_lem_7538 _ _ (by simp : ((s, 1) : K × K) ≠ 0), matrix_linear_iff_lem_1232, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  refine ⟨IsCoreArithmeticEqPred10 K (D.IsArtinGaloisLtPred2 c) y, ?_, ?_⟩
  · by_cases h : c + (D.IsArtinGaloisLtPred2 c : ℤ) ≤ D.PolynomialRingsNs1248 + 1
    · exact matrix_linear_mem_lem_398 hg hy h
    · have h0 : D.IsArtinGaloisLtPred2 c = 0 := by simp only [Data2.IsArtinGaloisLtPred2, Int.ceil_intCast] at h ⊢; omega
      rw [matrix_coeff_eq_zero_of_sum_lem, Finset.sum_eq_zero  fun i _ => absurd i.isLt (by omega)]
      exact zero_mem _
  · simpa only [hxy] using submodule_nat_deg_exists_lem s (D.IsArtinGaloisLtPred2 c) y

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
