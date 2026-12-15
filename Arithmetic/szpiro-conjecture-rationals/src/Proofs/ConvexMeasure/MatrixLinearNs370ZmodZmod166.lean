module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic210
import Proofs.ConvexMeasure.MatrixLinearNs370SumEq2062

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
open ConvexMeasureNs34
namespace ConvexMeasureNs1730
variable (X : ConvexMeasureNs34 a)

def zmodZmodDef_166 (i : OnePoint (ZMod p)) (r : ZMod p) : M.F := X.F (zmodDef_72 matrixLinearDef_636 (absZmodDef_34 i) + r • e p 0)
def zmodZmodDef_128 (y : M.F) (i : OnePoint (ZMod p)) (t : OnePoint (ZMod p)) : M.F := t.elim y (zmodZmodDef_166 X i)
def zmodZmodDef_170 (r r' : ZMod p) (t : OnePoint (ZMod p)) : M.F :=
  t.elim (zmodZmodDef_166 X OnePoint.infty r') fun s => zmodZmodDef_166 X s (r + s * r')

section ConvexMeasureNs544
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem abs_zmod_exists_lem_2 (i r) : norm_integral_eq_of_measurable_lem (zmodZmodDef_166 X i r) = norm_integral_eq_of_measurable_lem (X.f 0) := by
  refine X.matrix_linear_eq_lem_3124 fun h => ?_
  cases i with
  | infty => simpa [absZmodDef_34] using congrArg (IsZmodEventuallyPred p 2) h
  | coe s => simpa [absZmodDef_34] using congrArg (IsZmodEventuallyPred p 1) h
theorem zmod_eq_lem_296 : ∃ γ : GL (Fin 2) (ZMod p), γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
    ∀ i, zmodZmodDef_128 X (X.f 0) i = fun t => X.F (absZmodDef_4 (absZmodDef_34 i) (γ • t)) := by
  obtain ⟨γ, h₁, h₂, h₃⟩ := zmod_ne_zero_lem_102 (p := p)
  refine ⟨γ, h₁, fun i => funext fun t => ?_⟩
  cases t with
  | infty => simp [h₁, zmodZmodDef_128, absZmodDef_4]
  | coe t =>
    rcases eq_or_ne t 0 with rfl | ht
    · simp [h₂, zmodZmodDef_128, absZmodDef_4, zmodZmodDef_166]
    · rw [h₃ t ht, ← X.convex_measure_eq_lem_2454 t _ ht]
      simp [zmodZmodDef_128, absZmodDef_4, zmodZmodDef_166, smul_inv_smul₀ ht, add_comm]
theorem convex_measure_eq_of_zmod_lem_612 (r r' : ZMod p) :
    zmodZmodDef_170 X r r' = fun t => X.F (poly_exists_lem_16 (e p 1 + r • e p 0) (e p 2 + r' • e p 0) t) := by
  funext t
  cases t with
  | infty => simp [zmodZmodDef_170, zmodZmodDef_166, poly_exists_lem_16, absZmodDef_34]
  | coe t =>
    simp only [zmodZmodDef_170, zmodZmodDef_166, poly_exists_lem_16, absZmodDef_34, OnePoint.elim_some, map_add, _root_.map_smul, matrix_linear_eq_lem_4856, zmod_eq_lem_886]
    congr 1
    module
theorem abs_sum_eq_lem_24 (y y' : M.F) (i) : ∑ t, dist (zmodZmodDef_128 X y i t) (zmodZmodDef_128 X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty _ (by simp)]
  · rfl
  · intro t _ ht
    cases t with
    | infty => exact absurd rfl ht
    | coe t => exact dist_self _
end ConvexMeasureNs544

theorem zmod_eq_lem_638 (g : MatrixLinearNs2728 p) : zmodDef_400 (fun s => X.F (poly_exists_lem_16 (g.1 (e p 0)) (g.1 (e p 1)) s)) = norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 := by
  rw [zmod_ne_zero_lem_36, ← convex_measure_eq_lem_2740 (fun s => X.F (absZmodDef_34 s)) (a.hom g) (a.matrixLinearDef_900 g Unit)]
  refine congrArg zmodDef_400 (funext fun s => ?_)
  rw [← convex_measure_eq_zero_lem_590, ← convex_measure_lt_lem_260, ← X.prop_fld_178 g _ (matrix_linear_ne_zero_of_zmod_lem_20 s), ConvexMeasureNs1594.convexMeasureDef_370]
theorem convex_measure_eq_of_zmod_lem_336 (r r' : ZMod p) : zmodDef_400 (zmodZmodDef_170 X r r') = norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 := by
  obtain ⟨g, h₁, h₂⟩ := convex_measure_eq_lem_2122 (u := e p 1 + r • e p 0) (w := e p 2 + r' • e p 0) (i := 1) (k := 2)
    (by simp) (by simp) (by simp) (by simp)
  rw [convex_measure_eq_of_zmod_lem_612, ← h₁, ← h₂, zmod_eq_lem_638]

namespace ConvexMeasureNs1206
variable {X} {j : ℕ} {c : ConvexMeasureNs20 M} {η : ℝ} (h : ConvexMeasureNs1206 X j c η)
include h
theorem convex_measure_eq_lem_1358 (i) : norm_integral_eq_of_measurable_lem (coreArithmeticDef_210 X j c (absZmodDef_34 i)) = norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 := by
  obtain ⟨g, hg⟩ := abs_eq_of_zmod_lem_4 i
  rw [← hg, ← h.convex_measure_eq_lem_516 g (matrix_linear_ne_zero_lem 0), ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_3402, convex_measure_eq_zero_lem_1024]
theorem convex_measure_le_lem_3010 (i) : norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 - η ≤ zmodDef_400 (zmodZmodDef_128 X (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z) i) := by
  obtain ⟨γ, -, eq⟩ := zmod_eq_lem_296 X
  have IsSumZmodLePred8 := sum_le_lem_704 (zmodZmodDef_128 X (X.f 0) i) (zmodZmodDef_128 X (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z) i)
  rw [abs_sum_eq_lem_24, dist_comm, eq, convex_measure_eq_of_zmod_lem_442 fun s => X.F (absZmodDef_4 (absZmodDef_34 i) s), ← zmod_le_lem_78 _ j (0 : K) c,
    ← coreArithmeticDef_210, h.convex_measure_eq_lem_1358] at IsSumZmodLePred8
  linarith [h.sum_ne_zero_of_abs_lem]
theorem convex_measure_le_lem_3098 (i) : dist ((zmodDef_148 (zmodZmodDef_128 X (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z) i)).convexMeasureDef_436 j OnePoint.infty c)
    (coreArithmeticDef_210 X j c (absZmodDef_34 i)) ≤ η := by
  obtain ⟨γ, hγ, eq⟩ := zmod_eq_lem_296 X
  have fib : coreArithmeticDef_210 X j c (absZmodDef_34 i) = (zmodDef_148 (zmodZmodDef_128 X (X.f 0) i)).convexMeasureDef_436 j OnePoint.infty c := by
    rw [eq, ← core_arithmetic_eq_lem_6088 (p := p), convex_measure_eq_of_zmod_lem_82 fun s => X.F (absZmodDef_4 (absZmodDef_34 i) s), hγ, zmod_eq_lem_362, coreArithmeticDef_210]
  rw [fib]
  exact (ConvexMeasureNs1422.convex_measure_le_lem_1392 ..).trans ((sum_le_lem_380 ..).trans ((abs_sum_eq_lem_24 ..).trans_le h.sum_ne_zero_of_abs_lem))
theorem combinatorics_graph_le_lem_242 : norm_integral_eq_of_measurable_lem (zmodZmodDef_176 (fun i => (zmodDef_148 (zmodZmodDef_128 X (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z) i)).convexMeasureDef_436 j OnePoint.infty c)
      OnePoint.infty ⊞₂ (p : ℝ≥0) • ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z') ≤
    zmodDef_400 (fun s => coreArithmeticDef_210 X j c (absZmodDef_34 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) + (2 * p + 1) * η := by
  set δ := ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹
  set t : ℝ≥0 := p / (p + 1)
  set H := fun i => (zmodDef_148 (zmodZmodDef_128 X (δ • c.z) i)).convexMeasureDef_436 j OnePoint.infty c
  have ht : (p + 1) * t = p := mul_div_cancel₀ _ (by positivity)
  have ht' : ((p : ℝ) + 1) * t = p := by exact_mod_cast ht
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (δ • c.z') (δ • c.z) := convex_measure_eq_zero_lem_706 ((convex_measure_eq_lem_5090 _ _).trans c.matrix_linear_eq_lem_3368) δ
  have polynomial_rings_prop_lem_2038 (i) : FilteredRingGrading.WittSubspacePointsNs4 (δ • c.z') (δ • c.z) (H i) :=
    (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 (ConvexMeasureNs1122.abs_eq_lem_10 (ConvexMeasureNs1122.symm ((c.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (ConvexMeasureNs1422.convex_measure_eq_zero_lem_156 _ _ _ _))) δ)
  have sum_ne_zero_of_abs_lem (i) : dist (H i ⊞₂ t • δ • c.z') (coreArithmeticDef_210 X j c (absZmodDef_34 i) ⊞₂ t • X.h 0) ≤ η + t * η := by
    refine (convex_measure_eq_lem_7224 ..).trans (add_le_add (h.convex_measure_le_lem_3098 i) ?_)
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left h.mvpoly_poly_val_iff_lem_2 t.2
  have keep := convex_measure_eq_lem_1798 H matrix_linear_eq_lem_3368 polynomial_rings_prop_lem_2038 t OnePoint.infty
  rw [ht] at keep
  rw [← keep, ← zmodDef_400]
  refine (sum_le_lem_704 _ _).trans (add_le_add le_rfl ((Finset.sum_le_sum fun i _ => sum_ne_zero_of_abs_lem i).trans_eq ?_))
  rw [card_zmod_eq_of_sum_lem_2, mul_add, ← mul_assoc, ht']; ring
theorem convex_measure_le_lem_1816 : zmodDef_400 (fun s => coreArithmeticDef_210 X j c (absZmodDef_34 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
    (p + 1) * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + p * norm_integral_eq_of_measurable_lem (X.f 0) := by
  have label (s) : norm_integral_eq_of_measurable_lem (coreArithmeticDef_210 X j c (absZmodDef_34 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
      norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + p / (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) := by
    have := convex_measure_eq_lem_7224 (coreArithmeticDef_210 X j c (absZmodDef_34 s)) (((p : ℝ≥0) / (p + 1)) • X.h 0) 0 0
    rw [convex_measure_eq_lem_2852, ← norm_integral_eq_of_measurable_lem, ← norm_integral_eq_of_measurable_lem, ← norm_integral_eq_of_measurable_lem, h.convex_measure_eq_lem_1358, convex_measure_eq_lem_6884, X.convex_measure_eq_lem_7316 (convex_measure_eq_lem_5268 0)] at this
    exact_mod_cast this
  refine (sum_le_lem_1134 _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq ?_)
  rw [card_zmod_eq_of_sum_lem_2]; field_simp
theorem CombinatoricsGraphNs350 : (p ^ 2 + p + 1) * (X.matrixLinearDef_20 - p * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2) ≤
    zmodDef_400 (fun s => coreArithmeticDef_210 X j c (absZmodDef_34 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      ((p + 1) * (2 * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654) + p * (2 * η * norm_integral_eq_of_measurable_lem (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + p * norm_integral_eq_of_measurable_lem (X.f 0)) + ((2 * p + 1) * η) ^ 2) := by
  set δ := ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹
  have count : ∑ i, norm_integral_eq_of_measurable_lem (zmodDef_148 (zmodZmodDef_128 X (δ • c.z) i)) ^ 2 + ∑ r, ∑ r', norm_integral_eq_of_measurable_lem (zmodDef_148 (zmodZmodDef_170 X r r')) ^ 2 -
      p * (norm_integral_eq_of_measurable_lem (δ • c.z) ^ 2 + ∑ i, ∑ r, norm_integral_eq_of_measurable_lem (zmodZmodDef_166 X i r) ^ 2) ≤
      norm_integral_eq_of_measurable_lem (zmodZmodDef_176 (fun i => (zmodDef_148 (zmodZmodDef_128 X (δ • c.z) i)).convexMeasureDef_436 j OnePoint.infty c) OnePoint.infty ⊞₂
        (p : ℝ≥0) • δ • c.z') ^ 2 := MatrixLinearNs370.CombinatoricsGraphNs350 j c (zmodZmodDef_166 X) OnePoint.infty
  have hη := h.tensor_liouville_le_lem_6
  have hS := convex_measure_eq_zero_lem_728 X.convexMeasureDef_654
  have hf := convex_measure_eq_zero_lem_728 (X.f 0)
  have hp : (0 : ℝ) ≤ p := by positivity
  have star (i) : norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 ^ 2 - 2 * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 ≤ norm_integral_eq_of_measurable_lem (zmodDef_148 (zmodZmodDef_128 X (δ • c.z) i)) ^ 2 := by
    have h₁ := h.convex_measure_le_lem_3010 i
    rw [← sum_eq_lem_296] at h₁
    nlinarith [convex_measure_eq_zero_lem_728 (zmodDef_148 (zmodZmodDef_128 X (δ • c.z) i)), sq_nonneg (norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 - norm_integral_eq_of_measurable_lem (zmodDef_148 (zmodZmodDef_128 X (δ • c.z) i)))]
  have stars := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => star i
  have label : norm_integral_eq_of_measurable_lem (δ • c.z) ^ 2 ≤ (norm_integral_eq_of_measurable_lem (X.f 0) + η) ^ 2 := by
    refine pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) ?_ 2
    unfold norm_integral_eq_of_measurable_lem
    linarith [dist_triangle (δ • c.z) (X.f 0) 0, h.sum_ne_zero_of_abs_lem]
  have upper := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) h.combinatorics_graph_le_lem_242 2
  have bound := mul_le_mul_of_nonneg_left h.convex_measure_le_lem_1816 (show 0 ≤ 2 * ((2 * p + 1) * η) by positivity)
  simp only [sum_eq_lem_296 (zmodZmodDef_170 X _ _), convex_measure_eq_of_zmod_lem_336, abs_zmod_exists_lem_2, card_zmod_eq_of_sum_lem_2] at count stars
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at count
  rw [matrixLinearDef_20]
  nlinarith [mul_le_mul_of_nonneg_left label hp]
end ConvexMeasureNs1206

end ConvexMeasureNs1730
end PlacedTensorLiouville.MatrixLinearNs370
