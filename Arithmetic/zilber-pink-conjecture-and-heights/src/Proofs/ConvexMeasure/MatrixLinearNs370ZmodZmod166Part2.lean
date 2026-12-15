module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic210Part2
import Proofs.ConvexMeasure.MatrixLinearNs370SumEq2062Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
open ConvexMeasureNs34
namespace ConvexMeasureNs1730
variable (X : ConvexMeasureNs34 a)
def zmodZmodDef_166 (i : OnePoint (ZMod p)) (r : ZMod p) : M.F := X.F (zmodDef_72 matrixLinearDef_636 (absZmodDef_34 i) + r • e p 0)
def zmodZmodDef_128 (y : M.F) (i : OnePoint (ZMod p)) (t : OnePoint (ZMod p)) : M.F :=
  t.elim y (zmodZmodDef_166 X i)
def zmodZmodDef_170 (r r' : ZMod p) (t : OnePoint (ZMod p)) : M.F :=
  t.elim (zmodZmodDef_166 X OnePoint.infty r') fun s => zmodZmodDef_166 X s (r + s * r')
section ConvexMeasureNs544
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem abs_zmod_exists_lem_2 (i r) : norm_integral_eq_of_measurable_lem (zmodZmodDef_166 X i r) = norm_integral_eq_of_measurable_lem (X.f 0) := by
  refine X.matrix_linear_eq_lem_3124 fun h0 => ?_
  obtain rfl : r = 0 := by simpa [convex_measure_ne_zero_lem_36] using congrArg (IsZmodEventuallyPred p 0) h0
  rw [zero_smul, add_zero, ← map_zero (zmodDef_72 (p := p) matrixLinearDef_636)] at h0
  exact matrix_linear_ne_zero_of_zmod_lem_20 i (inj_eq_lem_320 matrixLinearDef_636 h0)
theorem zmod_eq_lem_296 : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
    ∀ i, zmodZmodDef_128 X (X.f 0) i = fun t => X.F (absZmodDef_4 (absZmodDef_34 i) (γ • t)) := by
  obtain ⟨γ, hinf, h0, hs⟩ := zmod_ne_zero_lem_102 (p := p)
  refine ⟨γ, hinf, fun i => funext fun t => ?_⟩
  induction t using OnePoint.rec with
  | infty => simp [zmodZmodDef_128, hinf, absZmodDef_4]
  | coe s =>
    by_cases hs0 : s = 0
    · subst hs0; simp [zmodZmodDef_128, zmodZmodDef_166, h0, absZmodDef_4]
    · rw [hs s hs0]
      simp only [zmodZmodDef_128, zmodZmodDef_166, OnePoint.elim_some, absZmodDef_4]
      conv_rhs => rw [← X.convex_measure_eq_lem_2454 s _ hs0]
      rw [smul_add, _root_.smul_smul, mul_inv_cancel₀ hs0, one_smul, add_comm]
theorem convex_measure_eq_of_zmod_lem_612 (r r' : ZMod p) :
    zmodZmodDef_170 X r r' = fun t => X.F (poly_exists_lem_16 (e p 1 + r • e p 0) (e p 2 + r' • e p 0) t) := by
  funext t
  induction t using OnePoint.rec with
  | infty => simp [zmodZmodDef_170, zmodZmodDef_166, poly_exists_lem_16, absZmodDef_34]
  | coe s =>
    simp only [zmodZmodDef_170, zmodZmodDef_166, poly_exists_lem_16, absZmodDef_34, OnePoint.elim_some, map_add, map_smul, matrix_linear_eq_lem_4856,
      zmod_eq_lem_886]
    congr 1
    module
theorem abs_sum_eq_lem_24 (y y' : M.F) (i) :
    ∑ t, dist (zmodZmodDef_128 X y i t) (zmodZmodDef_128 X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty (fun t _ ht => ?_) (by simp)]
  · rfl
  · induction t using OnePoint.rec with
    | infty => exact absurd rfl ht
    | coe s => simp [zmodZmodDef_128]
end ConvexMeasureNs544
private theorem convex_measure_eq_lem_4672 (g : MatrixLinearNs2728 p) : zmodDef_400 (fun s => a.convexMeasureDef_370 g (X.F (absZmodDef_34 s))) = norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 :=
  convex_measure_eq_lem_2740 (fun s => X.F (absZmodDef_34 s)) (a.hom g) (a.matrixLinearDef_900 g Unit)
theorem zmod_eq_lem_638 (g : MatrixLinearNs2728 p) :
    zmodDef_400 (fun s => X.F (poly_exists_lem_16 (g.1 (e p 0)) (g.1 (e p 1)) s)) = norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 := by
  rw [← convex_measure_eq_lem_4672 X g]
  congr 1 with s
  rw [X.prop_fld_178 g _ (matrix_linear_ne_zero_of_zmod_lem_20 s), convex_measure_lt_lem_260, convex_measure_eq_zero_lem_590]
theorem convex_measure_eq_of_zmod_lem_336 (r r' : ZMod p) : zmodDef_400 (zmodZmodDef_170 X r r') = norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 := by
  obtain ⟨g, hg0, hg1⟩ := convex_measure_eq_lem_2122 (u := e p 1 + r • e p 0) (w := e p 2 + r' • e p 0)
    (i := 1) (k := 2) (by simp) (by simp) (by simp) (by simp)
  rw [convex_measure_eq_of_zmod_lem_612, ← hg0, ← hg1]
  exact zmod_eq_lem_638 X g
private theorem convex_measure_eq_of_zmod_lem_332 (i : OnePoint (ZMod p)) :
    zmodDef_400 (fun s => X.F (absZmodDef_4 (absZmodDef_34 i) s)) = norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 := by
  obtain ⟨g, hg⟩ := abs_eq_of_zmod_lem_4 (p := p) i
  rw [← convex_measure_eq_lem_4672 X (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g)]
  congr 1 with s
  rw [X.prop_fld_178 _ _ (matrix_linear_ne_zero_of_zmod_lem_20 s), ← hg, ← zmod_exists_lem_46, zmod_eq_lem_36]
private theorem sum_le_lem_490 (j : ℕ) (c : ConvexMeasureNs20 M) :
    ∑ i, zmodDef_400 (zmodZmodDef_128 X (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z) i) ^ 2 + ∑ r, ∑ r', zmodDef_400 (zmodZmodDef_170 X r r') ^ 2 -
        p * (norm_integral_eq_of_measurable_lem (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z) ^ 2 + ∑ i, ∑ r, norm_integral_eq_of_measurable_lem (zmodZmodDef_166 X i r) ^ 2) ≤
      norm_integral_eq_of_measurable_lem (zmodZmodDef_176 (fun i => (zmodDef_148 (zmodZmodDef_128 X (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z) i)).convexMeasureDef_436 j
        OnePoint.infty c) OnePoint.infty ⊞₂ (p : ℝ≥0) • ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z') ^ 2 := by
  simp only [← sum_eq_lem_296, convex_measure_eq_lem_6996]
  exact _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs350 j c (zmodZmodDef_166 X) OnePoint.infty
omit [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem schemes_curves_exists_lem_204 : (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) * (p + 1) = p := by
  push_cast
  field_simp
namespace ConvexMeasureNs1206
variable {X} {j : ℕ} {c : ConvexMeasureNs20 M} {η : ℝ} (h : ConvexMeasureNs1206 X j c η)
include h
theorem convex_measure_eq_lem_1358 (i) : norm_integral_eq_of_measurable_lem (coreArithmeticDef_210 X j c (absZmodDef_34 i)) = norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 := by
  rw [coreArithmeticDef_210, zmod_le_lem_78, convex_measure_eq_of_zmod_lem_332]
theorem convex_measure_le_lem_3010 (i) : norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 - η ≤ zmodDef_400 (zmodZmodDef_128 X (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z) i) := by
  obtain ⟨γ, -, hγ⟩ := zmod_eq_lem_296 X
  have h1 := sum_le_lem_704 (zmodZmodDef_128 X (X.f 0) i) (zmodZmodDef_128 X (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z) i)
  rw [abs_sum_eq_lem_24, dist_comm, hγ i, convex_measure_eq_of_zmod_lem_442 (fun t => X.F (absZmodDef_4 (absZmodDef_34 i) t)) γ,
    convex_measure_eq_of_zmod_lem_332] at h1
  linarith [h.sum_ne_zero_of_abs_lem]
theorem convex_measure_le_lem_3098 (i) :
    dist ((zmodDef_148 (zmodZmodDef_128 X (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z) i)).convexMeasureDef_436 j OnePoint.infty c)
      (coreArithmeticDef_210 X j c (absZmodDef_34 i)) ≤ η := by
  obtain ⟨γ, hinf, hγ⟩ := zmod_eq_lem_296 X
  have e := convex_measure_eq_of_zmod_lem_82 (K := K) (fun t => X.F (absZmodDef_4 (absZmodDef_34 i) t)) j c γ OnePoint.infty
  rw [core_arithmetic_eq_lem_6088, hinf, zmod_eq_lem_362, ← hγ i] at e
  rw [coreArithmeticDef_210, ← e]
  refine (ConvexMeasureNs1422.convex_measure_le_lem_1392 _ _ j _ c).trans ((sum_le_lem_380 _ _).trans ?_)
  exact (abs_sum_eq_lem_24 X _ _ i).trans_le h.sum_ne_zero_of_abs_lem
theorem combinatorics_graph_le_lem_242 :
    norm_integral_eq_of_measurable_lem (zmodZmodDef_176 (fun i => (zmodDef_148 (zmodZmodDef_128 X (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z) i)).convexMeasureDef_436 j OnePoint.infty c)
      OnePoint.infty ⊞₂ (p : ℝ≥0) • ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z') ≤
    zmodDef_400 (fun s => coreArithmeticDef_210 X j c (absZmodDef_34 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) + (2 * p + 1) * η := by
  set q := ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  set G := fun i => (zmodDef_148 (zmodZmodDef_128 X (q • c.z) i)).convexMeasureDef_436 j OnePoint.infty c
  have matrix_linear_mem_lem_1702 : (t : ℝ) * (p + 1) = p := schemes_curves_exists_lem_204
  have hk := convex_measure_eq_lem_1798 G (c.matrix_linear_eq_lem_3368.symm.smul q)
    (fun s => FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_2440 c.matrix_linear_eq_lem_3368.symm (ConvexMeasureNs1422.convex_measure_eq_zero_lem_156 _ j _ c).symm q) t OnePoint.infty
  rw [show ((p : ℝ≥0) + 1) * t = p from mul_div_cancel₀ _ (by positivity)] at hk
  rw [← hk]
  have hd : ∀ s, dist (G s ⊞₂ t • (q • c.z')) (coreArithmeticDef_210 X j c (absZmodDef_34 s) ⊞₂ t • X.h 0) ≤
      η + t * η := fun s => by
    refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add (convex_measure_le_lem_3098 h s) ?_)
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left h.mvpoly_poly_val_iff_lem_2 t.2
  have hsum := Finset.sum_le_sum (s := .univ) fun s _ => hd s
  rw [card_zmod_eq_of_sum_lem_2] at hsum
  have hle := sum_le_lem_704 (fun s => G s ⊞₂ t • (q • c.z'))
    fun s => coreArithmeticDef_210 X j c (absZmodDef_34 s) ⊞₂ t • X.h 0
  change zmodDef_400 _ ≤ _
  nlinarith [h.tensor_liouville_le_lem_6]
theorem convex_measure_le_lem_1816 : zmodDef_400 (fun s => coreArithmeticDef_210 X j c (absZmodDef_34 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
    (p + 1) * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + p * norm_integral_eq_of_measurable_lem (X.f 0) := by
  have hs := Finset.sum_le_sum (s := .univ) fun s _ => by
    have hb := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (coreArithmeticDef_210 X j c (absZmodDef_34 s)) (((p : ℝ≥0) / (p + 1)) • X.h 0) 0 0
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_2852] at hb
    change norm_integral_eq_of_measurable_lem _ ≤ norm_integral_eq_of_measurable_lem _ + norm_integral_eq_of_measurable_lem _ at hb
    rwa [convex_measure_eq_lem_1358 h, CoreArithmeticNs3666.convex_measure_eq_lem_6884, X.convex_measure_eq_lem_7316 (convex_measure_eq_lem_5268 0)] at hb
  rw [card_zmod_eq_of_sum_lem_2] at hs
  refine (sum_le_lem_1134 _).trans (hs.trans (le_of_eq ?_))
  linear_combination (norm_integral_eq_of_measurable_lem (X.f 0)) * schemes_curves_exists_lem_204 (p := p)
theorem CombinatoricsGraphNs350 : (p ^ 2 + p + 1) * (X.matrixLinearDef_20 - p * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2) ≤
    zmodDef_400 (fun s => coreArithmeticDef_210 X j c (absZmodDef_34 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      ((p + 1) * (2 * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654) + p * (2 * η * norm_integral_eq_of_measurable_lem (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + p * norm_integral_eq_of_measurable_lem (X.f 0)) +
        ((2 * p + 1) * η) ^ 2) := by
  set z₀ := ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z
  have h_card_hyp_132 := sum_le_lem_490 X j c
  have hs := Finset.sum_le_sum (s := .univ) fun i _ => (by
    nlinarith [sq_nonneg (zmodDef_400 (zmodZmodDef_128 X z₀ i) - norm_integral_eq_of_measurable_lem X.convexMeasureDef_654),
      mul_nonneg (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 X.convexMeasureDef_654) (sub_nonneg.2 (convex_measure_le_lem_3010 h i))] :
    norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 ^ 2 - 2 * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 ≤ zmodDef_400 (zmodZmodDef_128 X z₀ i) ^ 2)
  have hz : norm_integral_eq_of_measurable_lem z₀ ≤ norm_integral_eq_of_measurable_lem (X.f 0) + η := by unfold norm_integral_eq_of_measurable_lem; linarith [dist_triangle z₀ (X.f 0) 0, h.sum_ne_zero_of_abs_lem]
  simp only [convex_measure_eq_of_zmod_lem_336, abs_zmod_exists_lem_2, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    card_zmod_eq_lem_24] at h_card_hyp_132 hs
  have hz2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) hz 2) p.cast_nonneg
  have hN2 := pow_le_pow_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (combinatorics_graph_le_lem_242 h) 2
  have hE := mul_le_mul_of_nonneg_left (convex_measure_le_lem_1816 h)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * p + 1) h.tensor_liouville_le_lem_6)
  change _ * (norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 ^ 2 - _) ≤ _
  push_cast at h_card_hyp_132 hs
  nlinarith
end ConvexMeasureNs1206
end ConvexMeasureNs1730
end PlacedTensorLiouville.MatrixLinearNs370
