module

public import Proofs.ConvexMeasure.MatrixLinearNs370CardZmodEq
public import Proofs.ConvexMeasure.MatrixLinearNs370PolyExists16

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
open ConvexMeasureNs34
namespace ConvexMeasureNs1730

def coreArithmeticDef_210 (X : ConvexMeasureNs34 a) (j : ℕ) (c : ConvexMeasureNs20 M) (v : ArtinGaloisStruct14 p) : M.F :=
  (zmodDef_148 fun s => X.F (absZmodDef_4 v s)).convexMeasureDef_436 j (0 : K) c
structure ConvexMeasureNs1206 (X : ConvexMeasureNs34 a) (j : ℕ) (c : ConvexMeasureNs20 M) (η : ℝ) : Prop where
  inv : ∀ g, a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) c.z = c.z ∧ a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) c.z' = c.z'
  polynomial_rings_prop_lem_2038 : ∀ x, X.IsMatrixLinearEqPred1266 0 x → FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' x
  sum_ne_zero_of_abs_lem : dist (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z) (X.f 0) ≤ η
  mvpoly_poly_val_iff_lem_2 : dist (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z') (X.h 0) ≤ η

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_eq_lem_4978 {n n' m m' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (h' : FilteredRingGrading.ConvexMeasureShiftNs m m') (e : n = m) (e' : n' = m') (j θ ϱ) :
    convexMeasureDef_230 p h j θ ϱ = convexMeasureDef_230 p h' j θ ϱ := by subst e e'; rfl
omit [Infinite K] [Algebra (ZMod p) K] in
theorem convex_measure_prop_lem_1804 (hM : M.mass_2 = 1) (X : ConvexMeasureNs34 a) (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) :
    ConvexMeasureNs1206 X j (convexMeasureDef_230 p X.matrix_linear_eq_lem_3368 j θ ϱ) (dist (X.f 0) ((X.f 0).convex_measure_le_lem_8 ϱ) + 2 / p ^ j) := by
  have Q : (ConvexMeasureNs412.convexMeasureDef_12 K p).Q j = (p : ℝ≥0) ^ j := Nat.cast_pow p j
  refine ⟨fun g => ?_, fun x => convex_measure_eq_lem_3668 X.matrix_linear_eq_lem_3368 j θ ϱ, ?_, ?_⟩
  · have matrix_linear_eq_lem_3368 := (convex_measure_eq_lem_2072 (a.hom (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g)) (a.matrixLinearDef_900 _ Unit)).2 X.matrix_linear_eq_lem_3368
    have h := convex_measure_eq_lem_806 (p := p) X.matrix_linear_eq_lem_3368 j θ ϱ _ _ matrix_linear_eq_lem_3368
    rw [convex_measure_eq_lem_4978 (p := p) matrix_linear_eq_lem_3368 X.matrix_linear_eq_lem_3368 (convex_measure_eq_lem_1458 X g) (convex_measure_eq_lem_3106 X g)] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · rw [Q]; exact (convex_measure_le_lem_1830 X.matrix_linear_eq_lem_3368 j θ ϱ hM hθ).1
  · rw [Q]; exact (convex_measure_le_lem_1830 X.matrix_linear_eq_lem_3368 j θ ϱ hM hθ).2

variable (X : ConvexMeasureNs34 a) (j : ℕ) (c : ConvexMeasureNs20 M)
theorem convex_measure_eq_lem_450 : coreArithmeticDef_210 X j c (e p 0) = (zmodDef_148 fun s => X.F (absZmodDef_34 s)).convexMeasureDef_436 j (0 : K) c := by rw [coreArithmeticDef_210, zmod_eq_lem_36]
theorem zmod_ne_zero_lem_36 : norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 = zmodDef_400 fun s => X.F (absZmodDef_34 s) := rfl
theorem convex_measure_eq_of_zmod_lem_520 {r : ZMod p} (hr : r ≠ 0) (v : ArtinGaloisStruct14 p) : coreArithmeticDef_210 X j c (r • v) = coreArithmeticDef_210 X j c v := by
  obtain ⟨γ, h₁, h₂⟩ := zmod_eq_lem_928 hr
  simp only [coreArithmeticDef_210, convex_measure_eq_of_zmod_lem_626 X hr h₁ h₂]
  rw [← zmod_eq_lem_362 (p := p), convex_measure_eq_of_zmod_lem_82 (fun s => X.F (absZmodDef_4 v s)), h₂, mul_zero]
theorem convex_measure_eq_lem_6702 : (coreArithmeticDef_210 X j c (e p 0)).schemes_curves_eq_lem_2 = X.convexMeasureDef_654.schemes_curves_eq_lem_2 := by rw [convex_measure_eq_lem_450, convex_measure_eq_lem_598, convexMeasureDef_654]
theorem convex_measure_eq_zero_lem_1024 : norm_integral_eq_of_measurable_lem (coreArithmeticDef_210 X j c (e p 0)) = norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 := by rw [convex_measure_eq_lem_450, zmod_le_lem_78, zmod_ne_zero_lem_36]
theorem convex_measure_eq_zero_lem_958 : (coreArithmeticDef_210 X j c (e p 0)).integrable_integral_eq_of_tendsto_lem = 0 := by
  rw [FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, convex_measure_eq_lem_6702, ← FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, convexMeasureDef_654, sum_le_lem_1480]
  exact Finset.sum_eq_zero fun s _ => X.convex_measure_eq_zero_lem_364 (matrix_linear_ne_zero_of_zmod_lem_20 s)
theorem convex_measure_eq_lem_5794 (A : ℝ≥0) : dist (coreArithmeticDef_210 X j c (e p 0)) ((coreArithmeticDef_210 X j c (e p 0)).convex_measure_le_lem_8 A) =
    dist X.convexMeasureDef_654 (X.convexMeasureDef_654.convex_measure_le_lem_8 A) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, FilteredRingGrading.measurable_abs_integral_le_lem_2, FilteredRingGrading.measurable_abs_integral_le_lem_2, convex_measure_eq_lem_6702]
theorem convex_measure_prop_lem_1796 (θ : ℝ) (ϱ : ℕ) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) {n n' : N.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n')
    (hk : ∀ x, FilteredRingGrading.WittSubspacePointsNs4 n n' (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x)) : ∑ s, tensorLiouvilleDef_126 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (X.F (absZmodDef_34 s))) n ≤
      tensorLiouvilleDef_126 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (coreArithmeticDef_210 X j (convexMeasureDef_230 p X.matrix_linear_eq_lem_3368 j θ ϱ) (e p 0))) n := by
  have matrix_linear_eq_lem_3368 := (convex_measure_eq_lem_2072 φ hφ).2 X.matrix_linear_eq_lem_3368
  obtain ⟨hz, hz'⟩ := convex_measure_eq_lem_806 (p := p) X.matrix_linear_eq_lem_3368 j θ ϱ φ hφ matrix_linear_eq_lem_3368
  rw [convex_measure_eq_lem_450, convex_measure_eq_lem_6302 _ _ _ _ φ hφ _ hz hz']
  exact sum_le_lem_950 _ _ _ (convex_measure_eq_lem_3668 matrix_linear_eq_lem_3368 j θ ϱ (convex_measure_prop_lem_638 matrix_linear_eq_lem_3368 hn (hk _) (hk _)).1)

namespace ConvexMeasureNs1206
variable {X j c} {η : ℝ} (h : ConvexMeasureNs1206 X j c η)
include h
theorem convex_measure_eq_lem_516 (g : MatrixLinearNs2728 p) {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) (coreArithmeticDef_210 X j c v) = coreArithmeticDef_210 X j c (g.1 v) := by
  rw [coreArithmeticDef_210, ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_6302 _ _ _ _ _ _ c (h.inv g).1.symm (h.inv g).2.symm, coreArithmeticDef_210]
  congr 2
  funext s
  exact (X.prop_fld_178 _ _ (abs_exists_lem_502 core_arithmetic_eq_lem_15176 s)).trans (congrArg X.F (zmod_exists_lem_46 g v s))
theorem nat_deg_exists_lem_2 {Z : M.F} (IsConvexMeasureExistsPred82 : X.IsMatrixLinearEqPred1266 0 Z) : ∑ s, tensorLiouvilleDef_126 (X.F (absZmodDef_34 s)) Z ≤ tensorLiouvilleDef_126 (coreArithmeticDef_210 X j c (e p 0)) Z := by
  rw [convex_measure_eq_lem_450]; exact sum_le_lem_950 _ _ _ (h.polynomial_rings_prop_lem_2038 Z IsConvexMeasureExistsPred82)
theorem convex_measure_eq_lem_4278 : tensorLiouvilleDef_126 (coreArithmeticDef_210 X j c (e p 0)) X.V = (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 ∧ ConvexMeasureNs1122 X.V X.V' (coreArithmeticDef_210 X j c (e p 0)) := by
  obtain ⟨eq, -, par⟩ := sum_eq_lem_1004 j (0 : K) X.matrix_linear_ne_zero_lem_712 (convex_measure_eq_lem_6226 X) (h.polynomial_rings_prop_lem_2038 _ (convex_measure_eq_lem_1374 X))
    (h.polynomial_rings_prop_lem_2038 _ (convex_measure_eq_lem_866 X))
  rw [← convex_measure_eq_lem_450] at eq par
  simp only [convex_measure_eq_lem_2226, card_zmod_eq_of_sum_lem_2] at eq
  exact ⟨eq, par⟩
omit [Infinite K] [Algebra (ZMod p) K] in
theorem abelian_heights_le_lem_270 {y : M.F} (hy : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' y) : defect (X.f 0) (X.h 0) y ≤ 2 * η * norm_integral_eq_of_measurable_lem y := by
  set δ := ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹
  have par : ConvexMeasureNs1122 (δ • c.z) (δ • c.z') y := ConvexMeasureNs1122.abs_eq_lem_10 ((c.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 y).1 hy) δ
  have h₁ := (convex_measure_le_lem_66 y _ _).trans (mul_le_mul_of_nonneg_left h.sum_ne_zero_of_abs_lem (convex_measure_eq_zero_lem_728 y))
  have h₂ := (convex_measure_le_lem_66 y _ _).trans (mul_le_mul_of_nonneg_left h.mvpoly_poly_val_iff_lem_2 (convex_measure_eq_zero_lem_728 y))
  rw [ConvexMeasureNs1122] at par
  rw [defect]; linarith
theorem convex_measure_le_lem_1772 : defect (X.f 0) (X.h 0) (coreArithmeticDef_210 X j c (e p 0)) ≤ 2 * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 := by
  rw [← convex_measure_eq_zero_lem_1024 X j c]; exact h.abelian_heights_le_lem_270 (ConvexMeasureNs1422.convex_measure_eq_zero_lem_156 _ _ _ _)
theorem convex_measure_eq_lem_3238 : tensorLiouvilleDef_126 (coreArithmeticDef_210 X j c (e p 0)) (X.f 1) =
    tensorLiouvilleDef_126 (coreArithmeticDef_210 X j c (e p 0)) (X.h 0) + (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 := by
  rw [convex_measure_eq_lem_2672, ConvexMeasureNs1122.convex_measure_le_lem_3684 X.matrix_linear_ne_zero_lem_712 (convex_measure_eq_lem_5306 X) h.convex_measure_eq_lem_4278.2, h.convex_measure_eq_lem_4278.1]
theorem convex_measure_eq_lem_908 :
    defect (X.f 1) (X.h 1) (coreArithmeticDef_210 X j c (e p 0)) = defect (X.f 0) (X.h 0) (coreArithmeticDef_210 X j c (e p 0)) := by
  have par := h.convex_measure_eq_lem_4278.2
  rw [defect, defect, h.convex_measure_eq_lem_3238, convex_measure_eq_zero_lem_640,
    ConvexMeasureNs1122.convex_measure_le_lem_3684 ((convex_measure_eq_lem_5090 _ _).trans X.matrix_linear_ne_zero_lem_712) (convex_measure_eq_lem_6888 X).symm par.symm, ← h.convex_measure_eq_lem_4278.1]
  rw [ConvexMeasureNs1122] at par
  linarith
theorem convex_measure_le_lem_2476 : defect (X.f 2) (X.h 2) (coreArithmeticDef_210 X j c (e p 0)) ≤ 0 := by
  have h₁ := h.nat_deg_exists_lem_2 (abs_eq_lem_738 X 2)
  have h₂ := h.nat_deg_exists_lem_2 (abs_eq_lem_248 X 2)
  simp only [convex_measure_exists_lem_520, convex_measure_eq_zero_lem_302, Finset.sum_const_zero] at h₁ h₂
  rw [defect]; linarith
omit [Infinite K] [Algebra (ZMod p) K] in
theorem tensor_liouville_le_lem_6 : 0 ≤ η := dist_nonneg.trans h.sum_ne_zero_of_abs_lem
theorem abs_le_lem_984 (i : ℕ) (hi : i ≤ 2) : defect (X.f i) (X.h i) (coreArithmeticDef_210 X j c (e p 0)) ≤ 2 * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 := by
  have := h.tensor_liouville_le_lem_6
  have := convex_measure_eq_zero_lem_728 X.convexMeasureDef_654
  interval_cases i
  · exact h.convex_measure_le_lem_1772
  · exact h.convex_measure_eq_lem_908.trans_le h.convex_measure_le_lem_1772
  · exact h.convex_measure_le_lem_2476.trans (by positivity)
theorem abs_le_lem_1332 : |tensorLiouvilleDef_126 (coreArithmeticDef_210 X j c (e p 0)) (X.f 0) + tensorLiouvilleDef_126 (coreArithmeticDef_210 X j c (e p 0)) (X.f 1) - (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2| ≤
    2 * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 := by
  have h₁ := h.convex_measure_le_lem_1772
  have h₂ := X.matrix_linear_eq_lem_3368.convex_measure_iff_lem_230 (coreArithmeticDef_210 X j c (e p 0))
  rw [defect] at h₁
  rw [h.convex_measure_eq_lem_3238, abs_le]
  constructor <;> linarith
end ConvexMeasureNs1206

theorem convex_measure_eq_of_zmod_lem_84 (Y : ConvexMeasureNs34 a) (s : OnePoint (ZMod p)) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (Y.F (absZmodDef_34 s)) (zmodDef_148 fun s => X.F (absZmodDef_34 s)) =
      ConvexMeasureNs1422.convex_measure_le_lem_46 (0 : K) (Y.f 0) (zmodDef_148 fun s => X.F (absZmodDef_34 s)) := by
  classical
  obtain ⟨g, γ, h₀, hg⟩ := artin_galois_eq_lem_5160 (a := a) s
  have polynomial_rings_mem_of_has_deriv_deriv_lem : (zmodDef_148 fun s => X.F (absZmodDef_34 s)).hom (a.hom g) (a.matrixLinearDef_900 g Unit) =
      (zmodDef_148 fun s => X.F (absZmodDef_34 s)).artin_galois_eq_zero_of_mvpoly_poly_lem_20 (γ.map (algebraMap (ZMod p) K)) := by
    rw [← convex_measure_eq_lem_5450, ← zmod_eq_lem_520]
    exact congrArg zmodDef_148 (funext (hg X))
  have label : ConvexMeasureNs826.matrix_linear_prop_lem_2170 (a.hom g) (a.matrixLinearDef_900 g Unit) (Y.f 0) = Y.F (absZmodDef_34 s) := by
    rw [← h₀, ← hg Y, zmod_eq_lem_100, ConvexMeasureNs1594.convexMeasureDef_370]
  rw [← ConvexMeasureNs1422.convex_measure_eq_lem_1708 _ (0 : K) (Y.f 0) (a.hom g) (a.matrixLinearDef_900 g Unit), polynomial_rings_mem_of_has_deriv_deriv_lem, label, (ConvexMeasureNs1422.convex_measure_eq_lem_6728 _ 0 _ _ _).2.2,
    ← zmod_eq_lem_362 (p := p), ← convex_measure_prop_of_zmod_lem_308, h₀]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_eq_of_zmod_lem_258 {Y : ConvexMeasureNs34 a} (hY : X.IsMatrixLinearEqPred1266 0 (Y.f 0)) (s : OnePoint (ZMod p)) :
    dist (X.F (absZmodDef_34 s)) (Y.F (absZmodDef_34 s)) = norm_integral_eq_of_measurable_lem (Y.f 0 ⊞₂ X.h 0) := by
  obtain ⟨g, hg⟩ := abs_eq_of_zmod_lem_4 s
  have matrix_linear_eq_lem_3368 : X.h 0 ⊞₂ X.f 0 = 0 := (convex_measure_eq_lem_5090 _ _).trans X.matrix_linear_eq_lem_3368
  rw [← hg, ← X.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0), ← Y.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0), ConvexMeasureNs1594.convexMeasureDef_370, ConvexMeasureNs1594.convexMeasureDef_370, (convex_measure_eq_lem_5174 _ _).dist_eq,
    ← ConvexMeasureNs1122.convex_measure_eq_lem_7224 matrix_linear_eq_lem_3368 (convex_measure_eq_lem_6922 X 0).symm (ConvexMeasureNs1122.symm ((X.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 hY)), dist_comm,
    show X.F (e p 0) ⊞₂ X.h 0 = 0 from X.matrix_linear_eq_lem_3368, norm_integral_eq_of_measurable_lem]
variable {X j c} in
theorem ConvexMeasureNs1206.polynomialRingsDef_42 {η : ℝ} (h : ConvexMeasureNs1206 X j c η) {Y : ConvexMeasureNs34 a} (hY : X.IsMatrixLinearEqPred1266 0 (Y.f 0)) :
    Y.matrixLinearDef_20 ≤ X.matrixLinearDef_20 + 2 * (p + 1) * tensorLiouvilleDef_126 (coreArithmeticDef_210 X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) +
      2 * ((p + 1) * norm_integral_eq_of_measurable_lem (Y.f 0 ⊞₂ X.h 0)) ^ 2 + 4 * (p + 1) * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 := by
  set ξ : CurveReduction p M := zmodDef_148 fun s => X.F (absZmodDef_34 s)
  set δ := ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹
  have env := ((convex_measure_eq_lem_352 fun s => X.F (absZmodDef_34 s)).linearRecurrenceDef_4 (convex_measure_eq_lem_352 fun s => Y.F (absZmodDef_34 s))).2
  simp only [sum_eq_lem_2370, sum_mem_lem_1756, sum_mem_of_zmod_lem_28, convex_measure_eq_of_zmod_lem_84, convex_measure_eq_of_zmod_lem_258 X hY, card_zmod_eq_of_sum_lem_2, sum_eq_lem_296] at env
  have S := convex_measure_eq_zero_lem_728 X.convexMeasureDef_654
  have h7 := ξ.convex_measure_le_lem_3764 j (0 : K) c (Y.f 0)
  rw [convex_measure_eq_lem_5256 c (h.polynomial_rings_prop_lem_2038 _ hY), ← convex_measure_eq_lem_450, convex_measure_eq_lem_500] at h7
  have IsSumZmodLePred8 := ξ.matrix_linear_le_lem_2242 (0 : K) (δ • c.z) (X.f 0)
  rw [sum_eq_lem_296, ← zmod_ne_zero_lem_36] at IsSumZmodLePred8
  have h_eq_hyp_6858 := convex_measure_le_lem_66 (coreArithmeticDef_210 X j c (e p 0)) (Y.f 0 ⊞₂ δ • c.z') (Y.f 0 ⊞₂ X.h 0)
  have box := convex_measure_eq_lem_7224 (Y.f 0) (δ • c.z') (Y.f 0) (X.h 0)
  rw [dist_self, zero_add] at box
  rw [convex_measure_eq_zero_lem_1024] at h_eq_hyp_6858
  have con : ConvexMeasureNs1422.convex_measure_le_lem_46 (0 : K) (Y.f 0) ξ - ConvexMeasureNs1422.convex_measure_le_lem_46 (0 : K) (X.f 0) ξ ≤
      tensorLiouvilleDef_126 (coreArithmeticDef_210 X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) + 2 * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 := by
    nlinarith [mul_le_mul_of_nonneg_right h.sum_ne_zero_of_abs_lem S, mul_le_mul_of_nonneg_left (box.trans h.mvpoly_poly_val_iff_lem_2) S]
  have k : (0 : ℝ) ≤ p + 1 := by positivity
  rw [matrixLinearDef_20, matrixLinearDef_20, zmod_ne_zero_lem_36 Y, zmod_ne_zero_lem_36 X] at *
  nlinarith [mul_le_mul_of_nonneg_left con k]

end ConvexMeasureNs1730
end PlacedTensorLiouville.MatrixLinearNs370
