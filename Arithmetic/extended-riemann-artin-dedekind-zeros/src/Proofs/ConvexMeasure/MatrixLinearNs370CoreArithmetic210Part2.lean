module

public import Proofs.ConvexMeasure.MatrixLinearNs370CardZmodEqPart3
public import Proofs.MatrixLinear.MatrixLinearNs370PolyExists16

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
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
theorem convex_measure_eq_lem_4978 {n n' m m' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (h' : FilteredRingGrading.ConvexMeasureShiftNs m m') (e : n = m)
    (e' : n' = m') (j θ ϱ) : convexMeasureDef_230 p h j θ ϱ = convexMeasureDef_230 p h' j θ ϱ := by subst e e'; rfl
omit [Infinite K] [Algebra (ZMod p) K] in
theorem convex_measure_prop_lem_1804 (hM : M.mass_2 = 1) (X : ConvexMeasureNs34 a) (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (ϱ : ℕ) : ConvexMeasureNs1206 X j (convexMeasureDef_230 p X.matrix_linear_eq_lem_3368 j θ ϱ) (dist (X.f 0) ((X.f 0).convex_measure_le_lem_8 ϱ) + 2 / p ^ j) := by
  have hQ : (ConvexMeasureNs412.convexMeasureDef_12 K p).Q j = (p : ℝ≥0) ^ j := Nat.cast_pow p j
  have hd := convex_measure_le_lem_1830 (p := p) X.matrix_linear_eq_lem_3368 j θ ϱ hM hθ
  refine ⟨fun g => ?_, fun x => convex_measure_eq_lem_3668 X.matrix_linear_eq_lem_3368 j θ ϱ, hQ ▸ hd.1, hQ ▸ hd.2⟩
  have h' := (convex_measure_eq_lem_2072 (a.hom (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g)) (a.matrixLinearDef_900 _ Unit)).2 X.matrix_linear_eq_lem_3368
  have hc := convex_measure_eq_lem_806 (p := p) X.matrix_linear_eq_lem_3368 j θ ϱ _ _ h'
  rw [convex_measure_eq_lem_4978 h' X.matrix_linear_eq_lem_3368 (convex_measure_eq_lem_1458 X g) (convex_measure_eq_lem_3106 X g)] at hc
  exact ⟨hc.1.symm, hc.2.symm⟩
variable (X : ConvexMeasureNs34 a) (j : ℕ) (c : ConvexMeasureNs20 M)
theorem convex_measure_eq_lem_450 : coreArithmeticDef_210 X j c (e p 0) = (zmodDef_148 fun s => X.F (absZmodDef_34 s)).convexMeasureDef_436 j (0 : K) c := by
  rw [coreArithmeticDef_210, zmod_eq_lem_36]
theorem zmod_ne_zero_lem_36 : norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 = zmodDef_400 fun s => X.F (absZmodDef_34 s) := rfl
theorem convex_measure_eq_of_zmod_lem_520 {r : ZMod p} (hr : r ≠ 0) (v : ArtinGaloisStruct14 p) : coreArithmeticDef_210 X j c (r • v) = coreArithmeticDef_210 X j c v := by
  obtain ⟨γ, h₁, h₂⟩ := zmod_eq_lem_928 hr
  rw [coreArithmeticDef_210, coreArithmeticDef_210, funext (convex_measure_eq_of_zmod_lem_626 X hr h₁ h₂ v), ← zmod_eq_lem_362 (K := K) (p := p),
    convex_measure_eq_of_zmod_lem_82 (fun s => X.F (absZmodDef_4 v s)), h₂, mul_zero]
theorem convex_measure_eq_lem_6702 : (coreArithmeticDef_210 X j c (e p 0)).schemes_curves_eq_lem_2 = X.convexMeasureDef_654.schemes_curves_eq_lem_2 := by
  rw [convex_measure_eq_lem_450, convex_measure_eq_lem_598]; rfl
theorem convex_measure_eq_zero_lem_1024 : norm_integral_eq_of_measurable_lem (coreArithmeticDef_210 X j c (e p 0)) = norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 := by
  rw [convex_measure_eq_lem_450, zmod_le_lem_78]; rfl
theorem convex_measure_eq_zero_lem_958 : (coreArithmeticDef_210 X j c (e p 0)).integrable_integral_eq_of_tendsto_lem = 0 := by
  have hs : X.convexMeasureDef_654.integrable_integral_eq_of_tendsto_lem = 0 := by
    change (zmodZmodDef_176 (fun s => X.F (absZmodDef_34 s)) OnePoint.infty).integrable_integral_eq_of_tendsto_lem = 0
    rw [sum_le_lem_1480]
    exact Finset.sum_eq_zero fun s _ => X.convex_measure_eq_zero_lem_364 (matrix_linear_ne_zero_of_zmod_lem_20 s)
  rw [← hs]; simp only [FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, convex_measure_eq_lem_6702]
theorem convex_measure_eq_lem_5794 (A : ℝ≥0) : dist (coreArithmeticDef_210 X j c (e p 0)) ((coreArithmeticDef_210 X j c (e p 0)).convex_measure_le_lem_8 A) =
    dist X.convexMeasureDef_654 (X.convexMeasureDef_654.convex_measure_le_lem_8 A) := by
  have h₁ := FilteredRingGrading.measurable_abs_integral_le_lem_2 A (coreArithmeticDef_210 X j c (e p 0))
  have h₂ := FilteredRingGrading.measurable_abs_integral_le_lem_2 A X.convexMeasureDef_654
  rw [convex_measure_eq_lem_6702] at h₁
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp (h₁.trans h₂.symm)
theorem convex_measure_prop_lem_1796 (θ : ℝ) (ϱ : ℕ) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) {n n' : N.F}
    (hn : FilteredRingGrading.ConvexMeasureShiftNs n n')
    (hk : ∀ x, FilteredRingGrading.WittSubspacePointsNs4 n n' (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x)) : ∑ s, tensorLiouvilleDef_126 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (X.F (absZmodDef_34 s))) n ≤
      tensorLiouvilleDef_126 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (coreArithmeticDef_210 X j (convexMeasureDef_230 p X.matrix_linear_eq_lem_3368 j θ ϱ) (e p 0))) n := by
  obtain ⟨c', hz, hz'⟩ := convex_measure_prop_lem_284 (convexMeasureDef_230 p X.matrix_linear_eq_lem_3368 j θ ϱ) φ hφ
  have hc := (convex_measure_prop_lem_638 c'.matrix_linear_eq_lem_3368 hn (hz ▸ hk _) (hz' ▸ hk _)).1
  rw [convex_measure_eq_lem_450, convex_measure_eq_lem_6302 _ j _ _ φ hφ c' hz hz']
  exact sum_le_lem_950 _ j _ hc
namespace ConvexMeasureNs1206
variable {X j c} {η : ℝ} (h : ConvexMeasureNs1206 X j c η)
include h
theorem convex_measure_eq_lem_516 (g : MatrixLinearNs2728 p) {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) (coreArithmeticDef_210 X j c v) = coreArithmeticDef_210 X j c (g.1 v) := by
  rw [coreArithmeticDef_210, coreArithmeticDef_210, ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_6302 _ j _ c _ _ c (h.inv g).1.symm (h.inv g).2.symm]
  congr 2
  funext s
  rw [← zmod_exists_lem_46]
  exact X.prop_fld_178 _ _ (abs_exists_lem_502 core_arithmetic_eq_lem_15176 s)
theorem nat_deg_exists_lem_2 {Z : M.F} (IsConvexMeasureExistsPred82 : X.IsMatrixLinearEqPred1266 0 Z) :
    ∑ s, tensorLiouvilleDef_126 (X.F (absZmodDef_34 s)) Z ≤ tensorLiouvilleDef_126 (coreArithmeticDef_210 X j c (e p 0)) Z := by
  rw [convex_measure_eq_lem_450]; exact sum_le_lem_950 _ j _ (h.polynomial_rings_prop_lem_2038 Z IsConvexMeasureExistsPred82)
theorem convex_measure_eq_lem_4278 : tensorLiouvilleDef_126 (coreArithmeticDef_210 X j c (e p 0)) X.V = (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 ∧
    ConvexMeasureNs1122 X.V X.V' (coreArithmeticDef_210 X j c (e p 0)) := by
  have hk := sum_eq_lem_1004 (z := fun s => X.F (absZmodDef_34 s)) j (0 : K) X.matrix_linear_ne_zero_lem_712
    (convex_measure_eq_lem_6226 X) (h.polynomial_rings_prop_lem_2038 _ (convex_measure_eq_lem_1374 X)) (h.polynomial_rings_prop_lem_2038 _ (convex_measure_eq_lem_866 X))
  rw [convex_measure_eq_lem_450]
  exact ⟨by rw [hk.1, Finset.sum_congr rfl fun s _ => convex_measure_eq_lem_2226 X s, card_zmod_eq_of_sum_lem_2], hk.2.2⟩
omit [Infinite K] [Algebra (ZMod p) K] in
theorem abelian_heights_le_lem_270 {y : M.F} (hy : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' y) :
    defect (X.f 0) (X.h 0) y ≤ 2 * η * norm_integral_eq_of_measurable_lem y := by
  set q := ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹
  have hq : tensorLiouvilleDef_126 y (q • c.z) + tensorLiouvilleDef_126 y (q • c.z') = 0 := by
    rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, ← mul_add, (c.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 y).1 hy, mul_zero]
  have d₁ := (le_abs_self _).trans ((abs_le_lem_896 y (q • c.z) (X.f 0)).trans
    (mul_le_mul_of_nonneg_left h.sum_ne_zero_of_abs_lem (convex_measure_eq_zero_lem_728 y)))
  have d₂ := (le_abs_self _).trans ((abs_le_lem_896 y (q • c.z') (X.h 0)).trans
    (mul_le_mul_of_nonneg_left h.mvpoly_poly_val_iff_lem_2 (convex_measure_eq_zero_lem_728 y)))
  change -(tensorLiouvilleDef_126 y (X.f 0) + tensorLiouvilleDef_126 y (X.h 0)) ≤ 2 * η * norm_integral_eq_of_measurable_lem y
  linarith
theorem convex_measure_le_lem_1772 : defect (X.f 0) (X.h 0) (coreArithmeticDef_210 X j c (e p 0)) ≤ 2 * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 := by
  rw [← convex_measure_eq_zero_lem_1024 X j c]
  exact h.abelian_heights_le_lem_270 (by rw [convex_measure_eq_lem_450]; exact ConvexMeasureNs1422.convex_measure_eq_zero_lem_156 (zmodDef_148 fun s => X.F (absZmodDef_34 s)) j _ c)
theorem convex_measure_eq_lem_3238 : tensorLiouvilleDef_126 (coreArithmeticDef_210 X j c (e p 0)) (X.f 1) =
    tensorLiouvilleDef_126 (coreArithmeticDef_210 X j c (e p 0)) (X.h 0) + (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 := by
  rw [convex_measure_eq_lem_2672 X, ConvexMeasureNs1122.convex_measure_le_lem_3684 X.matrix_linear_ne_zero_lem_712 (convex_measure_eq_lem_5306 X) h.convex_measure_eq_lem_4278.2, h.convex_measure_eq_lem_4278.1]
theorem convex_measure_eq_lem_908 : defect (X.f 1) (X.h 1) (coreArithmeticDef_210 X j c (e p 0)) =
    defect (X.f 0) (X.h 0) (coreArithmeticDef_210 X j c (e p 0)) := by
  have hV := h.convex_measure_eq_lem_4278.2
  change -(_ + _) = -(_ + _)
  rw [convex_measure_eq_lem_2672 X, convex_measure_eq_zero_lem_640 X, ConvexMeasureNs1122.convex_measure_le_lem_3684 X.matrix_linear_ne_zero_lem_712 (convex_measure_eq_lem_5306 X) hV,
    ConvexMeasureNs1122.convex_measure_le_lem_3684 ((convex_measure_eq_lem_5090 _ _).trans X.matrix_linear_ne_zero_lem_712) (convex_measure_eq_lem_6888 X).symm hV.symm]
  unfold ConvexMeasureNs1122 at hV
  linarith
theorem convex_measure_le_lem_2476 : defect (X.f 2) (X.h 2) (coreArithmeticDef_210 X j c (e p 0)) ≤ 0 := by
  have hn : FilteredRingGrading.ConvexMeasureShiftNs (X.f 2) (X.h 2) := X.matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_5268 2) (by simp)
  have hk := sum_eq_lem_1004 (z := fun s => X.F (absZmodDef_34 s)) j (0 : K) hn
    (fun s => (hn.polynomial_rings_iff_lem_330 _).2 (by rw [convex_measure_exists_lem_520, convex_measure_eq_zero_lem_302, add_zero]))
    (h.polynomial_rings_prop_lem_2038 _ (abs_eq_lem_738 X 2)) (h.polynomial_rings_prop_lem_2038 _ (abs_eq_lem_248 X 2))
  rw [convex_measure_eq_lem_450]; change -(_ + _) ≤ 0; rw [hk.2.2, neg_zero]
omit [Infinite K] [Algebra (ZMod p) K] in
theorem tensor_liouville_le_lem_6 : 0 ≤ η := dist_nonneg.trans h.sum_ne_zero_of_abs_lem
theorem abs_le_lem_984 (i : ℕ) (hi : i ≤ 2) :
    defect (X.f i) (X.h i) (coreArithmeticDef_210 X j c (e p 0)) ≤ 2 * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 := by
  interval_cases i
  · exact h.convex_measure_le_lem_1772
  · exact h.convex_measure_eq_lem_908.le.trans h.convex_measure_le_lem_1772
  · exact h.convex_measure_le_lem_2476.trans (mul_nonneg (mul_nonneg zero_le_two h.tensor_liouville_le_lem_6) (convex_measure_eq_zero_lem_728 _))
theorem abs_le_lem_1332 :
    |tensorLiouvilleDef_126 (coreArithmeticDef_210 X j c (e p 0)) (X.f 0) + tensorLiouvilleDef_126 (coreArithmeticDef_210 X j c (e p 0)) (X.f 1) -
      (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2| ≤ 2 * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 := by
  have d₀ := h.convex_measure_le_lem_1772
  unfold defect at d₀
  have hle := X.matrix_linear_eq_lem_3368.convex_measure_iff_lem_230 (coreArithmeticDef_210 X j c (e p 0))
  rw [h.convex_measure_eq_lem_3238, abs_le]; constructor <;> linarith
end ConvexMeasureNs1206
theorem convex_measure_eq_of_zmod_lem_84 (Y : ConvexMeasureNs34 a) (s : OnePoint (ZMod p)) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (Y.F (absZmodDef_34 s)) (zmodDef_148 fun s => X.F (absZmodDef_34 s)) =
      ConvexMeasureNs1422.convex_measure_le_lem_46 (0 : K) (Y.f 0) (zmodDef_148 fun s => X.F (absZmodDef_34 s)) := by
  classical
  obtain ⟨g, γ, hγ, h_cont_hyp_126⟩ := artin_galois_eq_lem_5160 (a := a) s
  have hY := h_cont_hyp_126 Y ((0 : ZMod p) : OnePoint (ZMod p))
  rw [zmod_eq_lem_100, hγ] at hY
  have h_mem_hyp_2010 : (zmodDef_148 fun t => X.F (absZmodDef_34 t)).hom (a.hom g) (a.matrixLinearDef_900 g Unit) =
      (zmodDef_148 fun t => X.F (absZmodDef_34 t)).artin_galois_eq_zero_of_mvpoly_poly_lem_20 (γ.map (algebraMap (ZMod p) K)) := by
    rw [← convex_measure_eq_lem_5450, ← zmod_eq_lem_520]
    exact congrArg zmodDef_148 (funext fun t => h_cont_hyp_126 X t)
  rw [← hY, ConvexMeasureNs1594.convexMeasureDef_370, ← hγ, convex_measure_prop_of_zmod_lem_308, ← (ConvexMeasureNs1422.convex_measure_eq_lem_6728 _
    (zmodDef_148 fun t => X.F (absZmodDef_34 t)) _ _ _).2.2, ← h_mem_hyp_2010, ConvexMeasureNs1422.convex_measure_eq_lem_1708, zmod_eq_lem_362]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_eq_of_zmod_lem_258 {Y : ConvexMeasureNs34 a} (hY : X.IsMatrixLinearEqPred1266 0 (Y.f 0)) (s : OnePoint (ZMod p)) :
    dist (X.F (absZmodDef_34 s)) (Y.F (absZmodDef_34 s)) = norm_integral_eq_of_measurable_lem (Y.f 0 ⊞₂ X.h 0) := by
  obtain ⟨g, γ, hγ, h_cont_hyp_126⟩ := artin_galois_eq_lem_5160 (a := a) s
  rw [← hγ, ← h_cont_hyp_126, ← h_cont_hyp_126, zmod_eq_lem_100, ConvexMeasureNs1594.convexMeasureDef_370, ConvexMeasureNs1594.convexMeasureDef_370, (convex_measure_eq_lem_5174 _ _).dist_eq]
  have e := ConvexMeasureNs1122.convex_measure_eq_lem_7224 ((convex_measure_eq_lem_5090 _ _).trans X.matrix_linear_eq_lem_3368) (ConvexMeasureNs1122.symm ((X.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 hY))
    (convex_measure_eq_lem_1828 X.matrix_linear_eq_lem_3368).symm
  rw [show X.f 0 ⊞₂ X.h 0 = 0 from X.matrix_linear_eq_lem_3368] at e
  rw [dist_comm, ← e]; rfl
variable {X j c} in
theorem ConvexMeasureNs1206.polynomialRingsDef_42 {η : ℝ} (h : ConvexMeasureNs1206 X j c η) {Y : ConvexMeasureNs34 a} (hY : X.IsMatrixLinearEqPred1266 0 (Y.f 0)) :
    Y.matrixLinearDef_20 ≤ X.matrixLinearDef_20 + 2 * (p + 1) * tensorLiouvilleDef_126 (coreArithmeticDef_210 X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) +
      2 * ((p + 1) * norm_integral_eq_of_measurable_lem (Y.f 0 ⊞₂ X.h 0)) ^ 2 + 4 * (p + 1) * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 := by
  have env := ((convex_measure_eq_lem_352 fun s => X.F (absZmodDef_34 s)).linearRecurrenceDef_4 (convex_measure_eq_lem_352 fun s => Y.F (absZmodDef_34 s))).2
  simp only [ConvexMeasureNs1422.PolynomialRingsLemmasNs, sum_mem_lem_1756, sum_mem_of_zmod_lem_28, convex_measure_eq_of_zmod_lem_84, convex_measure_eq_of_zmod_lem_258 X hY, card_zmod_eq_of_sum_lem_2, sum_eq_lem_296,
    ← zmod_ne_zero_lem_36] at env
  have g₁ := ConvexMeasureNs1422.convex_measure_le_lem_3764 (ξ := zmodDef_148 fun s => X.F (absZmodDef_34 s)) (j := j)
    (s := (0 : K)) (c := c) (Y.f 0)
  rw [convex_measure_eq_lem_5256 c (h.polynomial_rings_prop_lem_2038 _ hY), ← convex_measure_eq_lem_450, convex_measure_eq_lem_500] at g₁
  have g₂ := (ConvexMeasureNs1422.matrix_linear_le_lem_2242 (zmodDef_148 fun s => X.F (absZmodDef_34 s)) (0 : K)
    (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z) (X.f 0)).trans (mul_le_mul_of_nonneg_right h.sum_ne_zero_of_abs_lem (convex_measure_eq_zero_lem_728 _))
  rw [sum_eq_lem_296, ← zmod_ne_zero_lem_36] at g₂
  have g₃ := (le_abs_self _).trans ((abs_le_lem_896 (coreArithmeticDef_210 X j c (e p 0))
    (Y.f 0 ⊞₂ ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q j)⁻¹ • c.z') (Y.f 0 ⊞₂ X.h 0)).trans
    (mul_le_mul_of_nonneg_left ((convex_measure_eq_lem_7224 _ _ _ _).trans (by simpa using h.mvpoly_poly_val_iff_lem_2))
      (convex_measure_eq_zero_lem_728 _)))
  rw [convex_measure_eq_zero_lem_1024] at g₃
  have hp : (0 : ℝ) ≤ p + 1 := by positivity
  change norm_integral_eq_of_measurable_lem Y.convexMeasureDef_654 ^ 2 ≤ norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 ^ 2 + _ + _ + _
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add g₁ g₂) g₃) hp]
end ConvexMeasureNs1730
end PlacedTensorLiouville.MatrixLinearNs370
