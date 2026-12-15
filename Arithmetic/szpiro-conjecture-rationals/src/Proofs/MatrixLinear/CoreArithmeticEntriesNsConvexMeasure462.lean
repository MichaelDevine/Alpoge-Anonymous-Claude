module

public import Proofs.MatrixLinear.CoreArithmeticEntriesNsModuleCoreArithmeticEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
open ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}

def convexMeasureDef_462 (D : Data2 M k) (v : Fin k) (a : ℤ) : Submodule K M.W := linearRecurrenceDef ((D.z v).step a)

variable {D : Data2 M k} {b : Fin k → K}
theorem matrix_linear_lt_lem_306 (v : Fin k) : Antitone (convexMeasureDef_462 D v) := fun _ _ h => matrix_linear_le_lem_818 ((D.z v).anti (Int.cast_le.2 h))
theorem matrix_linear_le_lem_1412 (v : Fin k) (a : ℤ) (ha : (D.R v : ℤ) < a) : convexMeasureDef_462 D v a = ⊥ := by
  have h : (D.z v).step a ≤ ⊥ := (D.int v).2.2 ▸ (D.z v).anti (by exact_mod_cast ha)
  exact bot_unique fun x hx => congrFun (show (fun _ : Unit => x) = 0 from h hx) ()

variable (hg : ∀ v, D.g v = matrixDef_26 (b v : OnePoint K))
include hg
theorem inj_eq_lem_276 : Function.Injective b := fun v w h => by_contra fun coeff_ne_zero_of_val_lem => by
  simpa [hg, matrixDef_26, h] using D.IsMatrixLePred24 coeff_ne_zero_of_val_lem
theorem matrix_linear_iff_lem_956 : D.matrix_linear_le_lem_1336 = prodDef_20 b fun v => 2 * D.R v :=
  Finset.prod_congr rfl fun v _ => by simp [hg, matrixMatrixDef_274, matrixDef_26, sub_eq_add_neg]
theorem matrix_linear_iff_lem_268 {e : ℕ} {x : Fin e → M.W} : x ∈ (D.polynomialRingsDef_1168 e).1 ↔ ∀ v, ∃ u : Fin e → M.W,
    (∀ j : Fin e, u j ∈ convexMeasureDef_462 D v (D.R v - (j : ℕ))) ∧ arithmeticAction M.W (matrixDef_736 (matrixDef_26 (b v : OnePoint K)) e) u = x := by
  rw [Data2.polynomialRingsDef_1168, ← Finset.inf_univ_eq_iInf, CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_1006]
  simp only [Finset.mem_univ, forall_const, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, matrix_linear_iff_lem_502, hg, convexMeasureDef_462, matrix_linear_iff_lem_1232, Int.cast_sub, Int.cast_natCast]

theorem matrix_linear_prop_lem_1674 {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.polynomialRingsDef_1168 e).1) {c : ℤ} (hc : c + e ≤ D.PolynomialRingsNs1248 + 1) :
    CoreArithmeticStepNs2 b (convexMeasureDef_462 D) c ((matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b D.R))⁻¹ • IsCoreArithmeticEqPred10 K e x) := by
  refine ⟨fun v => ?_, fun s hs => matrix_linear_mem_of_submodule_lem_194 (convex_measure_mem_lem_6 (inj_exists_lem_26 _ hs)) (submodule_mem_lem_264 (submodule_nat_deg_exists_lem s e x)),
    ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (matrix_linear_iff_lem_268 hg).1 hx v
    obtain ⟨q, hq, e⟩ := core_arithmetic_ne_zero_of_inj_lem_4 D.R (inj_eq_lem_276 hg) v
    rw [matrix_linear_prop_of_sum_lem_42, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    convert matrix_linear_mem_lem_784 _ (convex_measure_mem_lem_6 hq) (hu j) using 1
    rw [smul_tmul', smul_tmul', e, map_mul, map_pow, map_pow, core_arithmetic_ne_zero_lem_144, neg_sub, zpow_sub₀ (core_arithmetic_ne_zero_lem_172 _),
      zpow_natCast, zpow_natCast, smul_eq_mul, smul_eq_mul]
    congr 1; ring
  · rw [matrix_coeff_eq_zero_of_sum_lem, smul_smul, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv]
    refine matrix_linear_mem_of_submodule_lem_130 (core_arithmetic_mem_of_nat_deg_lem_6 c (nat_deg_sum_ne_zero_lem_4 _ _) ?_) trivial
    rw [natDegree_X_pow, nat_deg_sum_ne_zero_lem]
    have := j.2
    rw [Data2.PolynomialRingsNs1248] at hc
    omega

theorem matrix_linear_mem_lem_808 {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.polynomialRingsDef_1168 e).1) {c : ℤ} (hc : c + e ≤ D.PolynomialRingsNs1248 + 1) :
    IsCoreArithmeticEqPred10 K e x ∈ gen b (convexMeasureDef_462 D) c :=
  (Submodule.smul_mem_iff _ (inv_ne_zero (artin_galois_iff_lem_594 (nat_deg_sum_ne_zero_lem_4 b D.R)))).1
    (Submodule.subset_span (matrix_linear_prop_lem_1674 hg hx hc))

theorem matrix_linear_mem_lem_474 {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W} (hx : x ∈ (D.matrix_linear_le_lem_1634 e e').1) {c : ℤ}
    (hc : c + e ≤ D.PolynomialRingsNs1248 + 1) : IsCoreArithmeticEqPred10 K e' x ∈ gen b (convexMeasureDef_462 D) c := by
  have matrix_eq_zero_lem_168 : (D.matrix_linear_le_lem_1634 e e').1 ≤ ((gen b (convexMeasureDef_462 D) c).restrictScalars K).comap (IsCoreArithmeticEqPred10 K e') := by
    rw [Data2.matrix_linear_le_lem_1634, ← Finset.sup_univ_eq_iSup, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11370]
    refine Finset.sup_le fun i _ => ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have hi : e + (X ^ (i : ℕ) : K[X]).natDegree ≤ e' := by
      have := i.2
      rw [natDegree_X_pow]; omega
    rw [Submodule.mem_comap, matrix_linear_eq_of_nat_deg_lem_20 hi]
    exact Submodule.smul_mem (gen b (convexMeasureDef_462 D) c) _ (matrix_linear_mem_lem_808 hg hγ hc)
  exact matrix_eq_zero_lem_168 hx

theorem matrix_linear_mem_lem_398 {e : ℕ} {y : Fin e → M.W} (hy : y ∈ (D.matrix_linear_le_lem_2438 e e).1) {c : ℤ} (hc : c + e ≤ D.PolynomialRingsNs1248 + 1) :
    IsCoreArithmeticEqPred10 K e y ∈ gen b (convexMeasureDef_462 D) c := by
  have h := matrix_linear_mem_lem_474 hg (c := c) (by omega) (CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 hy) (by omega)
  rw [matrix_linear_iff_lem_956 hg, matrix_linear_eq_of_nat_deg_lem_20 (by simp [nat_deg_sum_ne_zero_lem, Data2.PolynomialRingsNs1248, Finset.mul_sum])] at h
  exact (Submodule.smul_mem_iff _ (artin_galois_iff_lem_594 (nat_deg_sum_ne_zero_lem_4 _ _))).1 h

theorem matrix_linear_mem_of_sum_lem_12 {e : ℕ} (v : Fin k) {u : Fin e → M.W} {w} (hw : w ∈ MatrixLinearNs596 (b v) (convexMeasureDef_462 D v))
    (h : ∑ j : Fin e, matrix_linear_eq_of_mvpoly_poly_lem_274 ((X - C (b v)) ^ (j : ℕ)) ⊗ₜ[K] u j = matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b D.R) • w) (j : Fin e) :
    u j ∈ convexMeasureDef_462 D v (D.R v - (j : ℕ)) := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
  obtain ⟨q, -, e⟩ := core_arithmetic_ne_zero_of_inj_lem_4 D.R (inj_eq_lem_276 hg) v
  have hr := matrix_linear_mem_lem_1894 (matrix_linear_lt_lem_306 v) ((Submodule.mem_dualAnnihilator φ).1 hφ) hw
  refine core_arithmetic_eq_zero_of_sum_lem_6 (c := b v) (fun j => φ (u j)) j
    (core_arithmetic_dvd_lem_172 (mul_mem (core_arithmetic_mem_lem_1258 (b v) q) hr) ?_)
  have hu : threeSiteGhzOrWittVar (b v) ^ D.R v = threeSiteGhzOrWittVar (b v) ^ ((j : ℕ) + 1) * threeSiteGhzOrWittVar (b v) ^ ((D.R v : ℤ) - (j : ℕ) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (core_arithmetic_ne_zero_lem_172 _)]
    congr 1; push_cast; ring
  rw [← sum_eq_lem_472, h, map_smul, e, map_mul, map_pow, core_arithmetic_ne_zero_lem_144, hu, smul_eq_mul]
  ring

variable [IsAlgClosed K]
theorem matrix_linear_exists_lem_1370 {c : ℤ} {w} (hw : CoreArithmeticStepNs2 b (convexMeasureDef_462 D) c w) {e : ℕ} (he : (D.PolynomialRingsNs1248 : ℤ) < c + e) :
    ∃ x ∈ (D.polynomialRingsDef_1168 e).1, IsCoreArithmeticEqPred10 K e x = matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b D.R) • w := by
  have hP := artin_galois_iff_lem_594 (nat_deg_sum_ne_zero_lem_4 b D.R)
  obtain ⟨e', y, hy⟩ := core_arithmetic_exists_lem_738 (w := matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b D.R) • w) fun s => by
    by_cases hs : ∀ v, s ≠ b v
    · exact matrix_linear_mem_of_submodule_lem_194 (core_arithmetic_mem_lem_1258 s _) (hw.off s hs)
    · obtain ⟨v, rfl⟩ : ∃ v, s = b v := by simpa using hs
      obtain ⟨q, -, e⟩ := core_arithmetic_ne_zero_of_inj_lem_4 D.R (inj_eq_lem_276 hg) v
      rw [e, mul_comm, map_mul, mul_smul, map_pow, core_arithmetic_ne_zero_lem_144]
      exact matrix_linear_mem_of_submodule_lem_194 (core_arithmetic_mem_lem_1258 _ q) (submodule_mem_lem_258  (matrix_linear_le_lem_1412 v) (hw.node v))
  obtain ⟨x, hx⟩ := matrix_linear_eq_of_submodule_nat_deg_lem y (nat_deg_sum_ne_zero_lem_4 b D.R) (c := c) (e := e) (by rwa [nat_deg_sum_ne_zero_lem])
    (by rw [← hy, mul_smul, inv_smul_smul₀ hP]; exact hw.infty)
  refine ⟨x, (matrix_linear_iff_lem_268 hg).2 fun v => ?_, hx.trans hy.symm⟩
  have hd : IsUnit (matrixDef_736 (matrixDef_26 (b v : OnePoint K)) e).det :=
    (det_ne_zero_of_matrix_lem_50 (by rw [det_ne_zero_lem_108]; exact one_ne_zero) e).isUnit
  have hu : arithmeticAction M.W (matrixDef_736 (matrixDef_26 (b v : OnePoint K)) e)
      (arithmeticAction M.W (matrixDef_736 (matrixDef_26 (b v : OnePoint K)) e)⁻¹ x) = x := by
    rw [core_arithmetic_eq_lem_6568, Matrix.mul_nonsing_inv _ hd, core_arithmetic_eq_lem_248]
  exact ⟨_, matrix_linear_mem_of_sum_lem_12 hg v (hw.node v) (by rw [← matrix_linear_prop_of_sum_lem_42, hu, hx, hy]), hu⟩

theorem matrix_linear_mem_lem_2438 {c : ℤ} {w} (hw : w ∈ gen b (convexMeasureDef_462 D) c) {s : K} {x : M.W} (hx : MatrixLinearNs1646 s w x) :
    x ∈ linearRecurrenceDef ((D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1)).step c) := by
  refine prod_iff_lem (D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 c)) ((Submodule.span_le (p := clear _)).2 (fun w hw => ?_) hw) hx
  obtain ⟨y, hy, e⟩ := matrix_linear_exists_lem_1370 hg hw (e := D.IsArtinGaloisLtPred2 c) (by rw [Data2.IsArtinGaloisLtPred2, Int.ceil_intCast]; omega)
  exact ⟨_, nat_deg_sum_ne_zero_lem_4 b D.R, _, y, D.matrix_linear_ne_zero_lem_210 le_rfl hy, e.symm⟩

theorem prod_eq_zero_of_coeff_lem {c : ℤ} {s : K} {x : M.W} (hx : x ∈ linearRecurrenceDef ((D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1)).step c)) :
    ∃ w ∈ gen b (convexMeasureDef_462 D) c, MatrixLinearNs1646 s w x := by
  rw [D.convex_measure_eq_lem_4358, D.matrix_linear_eq_lem_7538 _ (by simp)] at hx
  obtain ⟨y, hy, e⟩ := hx
  refine ⟨_, ?_, (show _ = x from congrFun e ()) ▸ submodule_nat_deg_exists_lem s _ y⟩
  rcases le_or_gt (c + D.IsArtinGaloisLtPred2 c) (D.PolynomialRingsNs1248 + 1) with hc | hc
  · exact matrix_linear_mem_lem_398 hg hy hc
  · have h₀ : D.IsArtinGaloisLtPred2 c = 0 := by rw [Data2.IsArtinGaloisLtPred2, Int.ceil_intCast] at hc ⊢; omega
    have : IsEmpty (Fin (D.IsArtinGaloisLtPred2 c)) := h₀ ▸ Fin.isEmpty
    simp [matrix_coeff_eq_zero_of_sum_lem]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
