module

public import Proofs.ConvexMeasure.MatrixLinearNs370AbsZmod4
public import Proofs.PolynomialRings.MatrixLinearNs370CombinatoricsGraphNs4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K}
namespace ConvexMeasureNs1730

section CombinatoricsGraphNs822
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem card_zmod_eq_lem_24 : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [this, Fintype.card_option, ZMod.card]
theorem card_zmod_eq_of_sum_lem_2 (t : ℝ) : ∑ _s : OnePoint (ZMod p), t = (p + 1) * t := by
  rw [Finset.sum_const, Finset.card_univ, card_zmod_eq_lem_24, nsmul_eq_mul]; push_cast; rfl
theorem sum_mem_of_zmod_lem_28 (z : OnePoint (ZMod p) → M.F) (s) : zmodZmodDef_100 p z (linear_recurrence_le_lem (K := K) p s) = z s :=
  congrArg z (Function.leftInverse_invFun (linear_recurrence_le_lem p).injective s)
theorem sum_mem_lem_1756 {A : Type*} [AddCommMonoid A] (F : OnePoint K → A) :
    ∑ v ∈ zmodZmodDef_272 p K, F v = ∑ s, F (linear_recurrence_le_lem p s) := Finset.sum_map _ _ _
theorem convex_measure_mem_lem_248 {P : OnePoint K → Prop} (h : ∀ s, P (linear_recurrence_le_lem p s)) : ∀ v ∈ zmodZmodDef_272 p K, P v := fun v core_arithmetic_eq_lem_15176 => by
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  exact h s
theorem zmod_eq_lem_362 : linear_recurrence_le_lem p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : K) : OnePoint K) := by
  simp [linear_recurrence_le_lem]
theorem core_arithmetic_eq_lem_6088 : linear_recurrence_le_lem p OnePoint.infty = (OnePoint.infty : OnePoint K) := rfl
theorem convex_measure_prop_of_zmod_lem_308 [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) (s : OnePoint (ZMod p)) :
    linear_recurrence_le_lem (K := K) p (γ • s) = γ.map (algebraMap (ZMod p) K) • linear_recurrence_le_lem (K := K) p s := OnePoint.map_smul _ γ s
end CombinatoricsGraphNs822

variable (z z' : OnePoint (ZMod p) → M.F)
theorem convex_measure_eq_lem_6996 : zmodDef_148 z = submoduleDef p (zmodZmodDef_272 p K) (zmodZmodDef_100 p z) := rfl
theorem convex_measure_eq_lem_5890 (t : OnePoint K) : (zmodDef_148 z).convex_measure_eq_lem_120 t = zmodZmodDef_176 z t := convex_measure_eq_lem_6696 ..
theorem convex_measure_eq_lem_352 : ConvexMeasureNs1422.ConvexMeasureNs996 (zmodZmodDef_272 p K) (zmodZmodDef_100 p z) (zmodDef_148 z) := convex_measure_eq_lem_3984 ..
theorem sum_eq_lem_296 : norm_integral_eq_of_measurable_lem (zmodDef_148 z) = zmodDef_400 z := convex_measure_ne_lem_92 ..
theorem sum_eq_lem_2370 (ξ : CurveReduction p M) :
    ConvexMeasureNs1422.PolynomialRingsLemmasNs (zmodZmodDef_272 p K) (zmodZmodDef_100 p z) ξ = ∑ s, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (z s) ξ - ξ.matrix_linear_le_lem_12 := by
  simp only [ConvexMeasureNs1422.PolynomialRingsLemmasNs, sum_mem_lem_1756, sum_mem_of_zmod_lem_28]
theorem sum_le_lem_380 : dist (zmodDef_148 z) (zmodDef_148 z') ≤ ∑ s, dist (z s) (z' s) := by
  simpa only [sum_mem_lem_1756, sum_mem_of_zmod_lem_28] using (convex_measure_eq_lem_352 z).integral_le_lem (convex_measure_eq_lem_352 z')
theorem sum_le_lem_1134 : zmodDef_400 z ≤ ∑ s, norm_integral_eq_of_measurable_lem (z s) := by
  simpa only [sum_mem_lem_1756, sum_mem_of_zmod_lem_28] using! sum_le_lem_898 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p z) OnePoint.infty
theorem sum_le_lem_704 : zmodDef_400 z ≤ zmodDef_400 z' + ∑ s, dist (z s) (z' s) := by
  rw [← sum_eq_lem_296, ← sum_eq_lem_296]
  unfold norm_integral_eq_of_measurable_lem
  linarith [sum_le_lem_380 z z', dist_triangle (zmodDef_148 z) (zmodDef_148 z') 0]
theorem sum_le_lem_1480 (t : OnePoint K) : (zmodZmodDef_176 z t).integrable_integral_eq_of_tendsto_lem = ∑ s, (z s).integrable_integral_eq_of_tendsto_lem := by
  simpa only [sum_mem_lem_1756, sum_mem_of_zmod_lem_28] using! sum_mem_lem_2038 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p z) t
theorem sum_le_lem_34 (y : M.F) : ∑ s, tensorLiouvilleDef_126 (z s) y ≤ tensorLiouvilleDef_126 (zmodDef_148 z) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ y) := by
  have fin : (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 K p) y).ConvexMeasureNs310 := by rw [ConvexMeasureNs1422.ConvexMeasureNs310, ConvexMeasureNs1422.convex_measure_eq_zero_lem_86]; exact ENNReal.zero_ne_top
  simpa only [ConvexMeasureNs1422.sum_le_lem_1438, sum_mem_lem_1756, sum_mem_of_zmod_lem_28, convex_measure_eq_lem_500 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ y)] using (convex_measure_eq_lem_352 z).le _ fin
theorem convex_measure_eq_lem_5450 (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    zmodDef_148 (fun s => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z s)) = (zmodDef_148 z).hom φ hφ := convex_measure_prop_lem_426 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p z) φ hφ
theorem zmod_eq_lem_520 [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) :
    zmodDef_148 (fun s => z (γ • s)) = (zmodDef_148 z).artin_galois_eq_zero_of_mvpoly_poly_lem_20 (γ.map (algebraMap (ZMod p) K)) := by
  classical
  set γ' := γ.map (algebraMap (ZMod p) K)
  have image : (zmodZmodDef_272 p K).image (γ' • ·) = zmodZmodDef_272 p K := by
    refine Finset.eq_of_subset_of_card_le (fun v core_arithmetic_eq_lem_15176 => ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hw
      exact Finset.mem_map.2 ⟨γ • s, Finset.mem_univ _, convex_measure_prop_of_zmod_lem_308 γ s⟩
    · rw [Finset.card_image_of_injective _ (MulAction.injective γ')]
  refine ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun t => ?_
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_1338, convex_measure_eq_lem_6996, convex_measure_eq_lem_6996, convex_measure_eq_lem_6696, convex_measure_eq_lem_6696, ← convex_measure_eq_lem_5206 p _ _ t γ', image]
  refine convex_measure_eq_zero_lem_892 p _ _ _ _ (convex_measure_mem_lem_248 fun s => ?_)
  have : γ'⁻¹ • linear_recurrence_le_lem (K := K) p s = linear_recurrence_le_lem p (γ⁻¹ • s) := by rw [convex_measure_prop_of_zmod_lem_308, map_inv]
  rw [this, sum_mem_of_zmod_lem_28, sum_mem_of_zmod_lem_28, smul_inv_smul]
theorem convex_measure_eq_lem_4240 {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ s, FilteredRingGrading.WittSubspacePointsNs4 n n' (z s)) (t : ℝ≥0) :
    zmodDef_148 (fun s => z s ⊞₂ t • n) = zmodDef_148 z ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (((p + 1) * t) • n) := by
  have := sum_mem_lem_514 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p z) hn (convex_measure_mem_lem_248 fun s => by rw [sum_mem_of_zmod_lem_28]; exact hk s) fun _ => t
  rw [sum_mem_lem_1756, Finset.sum_const, Finset.card_univ, card_zmod_eq_lem_24, nsmul_eq_mul, Nat.cast_succ] at this
  exact this
theorem convex_measure_eq_lem_1798 {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ s, FilteredRingGrading.WittSubspacePointsNs4 n n' (z s)) (t : ℝ≥0) (v : OnePoint K) :
    zmodZmodDef_176 (fun s => z s ⊞₂ t • n) v = zmodZmodDef_176 z v ⊞₂ ((p + 1) * t) • n := by
  have := sum_mem_lem_820 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p z) v hn (convex_measure_mem_lem_248 fun s => by rw [sum_mem_of_zmod_lem_28]; exact hk s) fun _ => t
  rw [sum_mem_lem_1756, Finset.sum_const, Finset.card_univ, card_zmod_eq_lem_24, nsmul_eq_mul, Nat.cast_succ] at this
  exact this
theorem convex_measure_eq_of_zmod_lem_442 (γ : GL (Fin 2) (ZMod p)) : zmodDef_400 (fun s => z (γ • s)) = zmodDef_400 z := by
  classical
  have h := ((zmodDef_148 z).convex_measure_eq_lem_6728 (zmodDef_148 z) OnePoint.infty 0 (γ.map (algebraMap (ZMod p) K))).1
  rw [convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266, ← zmod_eq_lem_520, sum_eq_lem_296, sum_eq_lem_296] at h
  exact (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 h
theorem convex_measure_eq_lem_2740 (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    zmodDef_400 (fun s => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z s)) = zmodDef_400 z := by
  rw [zmodDef_400, ← convex_measure_eq_lem_5890, convex_measure_eq_lem_5450, ConvexMeasureNs1422.matrix_eq_lem_2718, convex_measure_eq_lem_3402, convex_measure_eq_lem_5890, zmodDef_400]

omit [Infinite K] in
theorem convex_measure_eq_lem_5256 (c : ConvexMeasureNs20 M) {y : M.F} (h : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' y) : c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y = y :=
  FilteredRingGrading.ext (funext fun t => c.convex_measure_eq_lem_7164 (h t))
omit [Infinite K] in
theorem convex_measure_prop_lem_284 (c : ConvexMeasureNs20 M) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    ∃ c' : ConvexMeasureNs20 N, c'.z = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z ∧ c'.z' = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z' := by
  refine ⟨⟨_, _, c.R, (convex_measure_eq_lem_2072 φ hφ).2 c.matrix_linear_eq_lem_3368, fun t => ?_, ?_, ?_⟩, rfl, rfl⟩
  · exact congrArg (φ.app Unit) (c.int.1 t)
  · exact (congrArg (φ.app Unit) c.int.2.1).trans (φ.app Unit).map_top'
  · exact (congrArg (φ.app Unit) c.int.2.2).trans (φ.app Unit).map_bot'
theorem convex_measure_prop_lem_1258 (c : ConvexMeasureNs20 M) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (c' : ConvexMeasureNs20 N)
    (hz : c'.z = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z) (hz' : c'.z' = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z') (y : M.F) :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) = c'.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ y) := by
  have IsAbelianHeightsLePred24 : (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) y).hom φ hφ = ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ y) :=
    ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => by rw [ConvexMeasureNs1422.matrix_eq_lem_2718, ConvexMeasureNs1422.convex_measure_eq_lem_5472, ConvexMeasureNs1422.convex_measure_eq_lem_5472]
  rw [← ConvexMeasureNs1422.convex_measure_eq_lem_7330 (Λ := ConvexMeasureNs412.mvpoly_poly_eq_lem K) 0 OnePoint.infty c, ← ConvexMeasureNs1422.convex_measure_eq_lem_7330 (Λ := ConvexMeasureNs412.mvpoly_poly_eq_lem K) 0 OnePoint.infty c',
    ← IsAbelianHeightsLePred24, ConvexMeasureNs1422.convex_measure_prop_lem_840 _ _ _ c φ hφ c' hz hz']

variable (j : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M)
theorem convex_measure_eq_of_zmod_lem_82 (γ : GL (Fin 2) (ZMod p)) (u : OnePoint (ZMod p)) :
    (zmodDef_148 fun s => z (γ • s)).convexMeasureDef_436 j (linear_recurrence_le_lem p u) c = (zmodDef_148 z).convexMeasureDef_436 j (linear_recurrence_le_lem p (γ • u)) c := by
  classical
  rw [zmod_eq_lem_520, ConvexMeasureNs1422.convex_measure_eq_lem_4794, convex_measure_prop_of_zmod_lem_308]
theorem convex_measure_eq_lem_6302 (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
    (c' : ConvexMeasureNs20 N) (hz : c'.z = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z) (hz' : c'.z' = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z') :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ ((zmodDef_148 z).convexMeasureDef_436 j s c) = (zmodDef_148 fun s => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z s)).convexMeasureDef_436 j s c' := by
  rw [convex_measure_eq_lem_5450, ConvexMeasureNs1422.convex_measure_prop_lem_840 _ _ _ c φ hφ c' hz hz']
theorem convex_measure_eq_lem_598 : ((zmodDef_148 z).convexMeasureDef_436 j s c).schemes_curves_eq_lem_2 = (zmodZmodDef_176 z OnePoint.infty).schemes_curves_eq_lem_2 := by
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_3086, ← convex_measure_eq_lem_5890, ConvexMeasureNs1422.convex_measure_eq_lem_6362]
theorem zmod_le_lem_78 : norm_integral_eq_of_measurable_lem ((zmodDef_148 z).convexMeasureDef_436 j s c) = zmodDef_400 z := by rw [ConvexMeasureNs1422.convex_measure_le_lem_2768, sum_eq_lem_296]
variable {c}
omit [Algebra (ZMod p) K] in
theorem convex_measure_le_lem_994 (ξ : CurveReduction p M) {y : M.F} (hy : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' y) :
    tensorLiouvilleDef_126 ξ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ y) ≤ tensorLiouvilleDef_126 (ξ.convexMeasureDef_436 j s c) y := by
  have := ξ.convex_measure_le_lem_284 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ y) j s c
  rwa [ConvexMeasureNs1422.convex_measure_eq_lem_7330, convex_measure_eq_lem_5256 c hy] at this
theorem sum_le_lem_950 {y : M.F} (hy : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' y) : ∑ s, tensorLiouvilleDef_126 (z s) y ≤ tensorLiouvilleDef_126 ((zmodDef_148 z).convexMeasureDef_436 j s c) y :=
  (sum_le_lem_34 z y).trans (convex_measure_le_lem_994 j s _ hy)
variable {z} {n n' : M.F}
theorem sum_eq_lem_1004 (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ s, FilteredRingGrading.WittSubspacePointsNs4 n n' (z s)) (h₁ : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' n)
    (h₂ : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' n') : tensorLiouvilleDef_126 ((zmodDef_148 z).convexMeasureDef_436 j s c) n = ∑ s, tensorLiouvilleDef_126 (z s) n ∧
      tensorLiouvilleDef_126 (zmodDef_148 z) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ n) = ∑ s, tensorLiouvilleDef_126 (z s) n ∧ ConvexMeasureNs1122 n n' ((zmodDef_148 z).convexMeasureDef_436 j s c) := by
  have sum : ∑ s, tensorLiouvilleDef_126 (z s) n + ∑ s, tensorLiouvilleDef_126 (z s) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => (hn.polynomial_rings_iff_lem_330 _).1 (hk s)
  have := hn.convex_measure_iff_lem_230 ((zmodDef_148 z).convexMeasureDef_436 j s c)
  have := sum_le_lem_34 z n
  have := convex_measure_le_lem_994 j s (zmodDef_148 z) h₁
  have := sum_le_lem_950 z j s h₂
  refine ⟨by linarith, by linarith, ?_⟩
  rw [ConvexMeasureNs1122]; linarith
theorem convex_measure_eq_lem_7134 (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ s, FilteredRingGrading.WittSubspacePointsNs4 n n' (z s)) (h₁ : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' n)
    (h₂ : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' n') (t : ℝ≥0) :
    (zmodDef_148 fun s => z s ⊞₂ t • n).convexMeasureDef_436 j s c ⊞₂ ((p + 1) * t) • n' = (zmodDef_148 z).convexMeasureDef_436 j s c := by
  obtain ⟨e₁, e₂, par⟩ := sum_eq_lem_1004 j s hn hk h₁ h₂
  set r : ℝ≥0 := (p + 1) * t
  have abs_le_lem_984 : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (r • n) := (c.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 (ConvexMeasureNs1122.smul ((c.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 h₁) r)
  have IsAbelianHeightsLePred24 : (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 K p) (r • n)).convexMeasureDef_436 j s c = r • n := by rw [ConvexMeasureNs1422.convex_measure_eq_lem_7330, convex_measure_eq_lem_5256 c abs_le_lem_984]
  have box : ConvexMeasureNs1422.convexMeasureDef_436 (zmodDef_148 z ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (r • n)) j s c =
      (zmodDef_148 z).convexMeasureDef_436 j s c ⊞₂ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 K p) (r • n)).convexMeasureDef_436 j s c := by
    refine FilteredRingGrading.convex_measure_eq_lem_5756 _ _ _ _ _ ?_
    change tensorLiouvilleDef_126 ((zmodDef_148 z).convexMeasureDef_436 j s c) ((ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 K p) (r • n)).convexMeasureDef_436 j s c) = _
    rw [IsAbelianHeightsLePred24, ConvexMeasureNs1422.convex_measure_eq_zero_lem_714, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, e₁, e₂]
  rw [convex_measure_eq_lem_4240 z hn hk, box, IsAbelianHeightsLePred24]
  exact ConvexMeasureNs1122.witt_subspace_prop_lem_2 (convex_measure_eq_zero_lem_706 hn r) (par.abs_eq_lem_10 r)

end ConvexMeasureNs1730
end PlacedTensorLiouville.MatrixLinearNs370
