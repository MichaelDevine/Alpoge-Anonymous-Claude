module

public import Proofs.ConvexMeasure.MatrixLinearNs370AbsZmod4Part2
public import Proofs.PolynomialRings.MatrixLinearNs370CombinatoricsGraphNs4Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K}
namespace ConvexMeasureNs1730

section CombinatoricsGraphNs822
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem card_zmod_eq_lem_24 : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  rw [show Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) from rfl,
    Fintype.card_option, ZMod.card]
theorem card_zmod_eq_of_sum_lem_2 (t : ℝ) : ∑ _s : OnePoint (ZMod p), t = (p + 1) * t := by
  rw [Finset.sum_const, Finset.card_univ, card_zmod_eq_lem_24, nsmul_eq_mul]; push_cast; ring
theorem sum_mem_of_zmod_lem_28 (z : OnePoint (ZMod p) → M.F) (s) : zmodZmodDef_100 p z (linear_recurrence_le_lem (K := K) p s) = z s := by
  simp only [zmodZmodDef_100]; rw [Function.leftInverse_invFun (linear_recurrence_le_lem (K := K) p).injective s]
theorem sum_mem_lem_1756 {A : Type*} [AddCommMonoid A] (F : OnePoint K → A) :
    ∑ v ∈ zmodZmodDef_272 p K, F v = ∑ s, F (linear_recurrence_le_lem p s) :=
  Finset.sum_map _ _ _
theorem convex_measure_mem_lem_248 {P : OnePoint K → Prop} (h : ∀ s, P (linear_recurrence_le_lem p s)) : ∀ v ∈ zmodZmodDef_272 p K, P v :=
  fun _ core_arithmetic_eq_lem_15176 => by obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176; exact h s
theorem zmod_eq_lem_362 : linear_recurrence_le_lem p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : K) : OnePoint K) := by
  change OnePoint.map (algebraMap (ZMod p) K) ((0 : ZMod p) : OnePoint (ZMod p)) = _
  simp
theorem core_arithmetic_eq_lem_6088 : linear_recurrence_le_lem p OnePoint.infty = (OnePoint.infty : OnePoint K) := rfl
theorem convex_measure_prop_of_zmod_lem_308 [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) (s : OnePoint (ZMod p)) :
    linear_recurrence_le_lem (K := K) p (γ • s) = γ.map (algebraMap (ZMod p) K) • linear_recurrence_le_lem (K := K) p s :=
  OnePoint.map_smul (algebraMap (ZMod p) K) γ s
private theorem card_zmod_eq_lem_26 : (zmodZmodDef_272 p K).card = p + 1 := by
  simp only [zmodZmodDef_272, Finset.card_map, Finset.card_univ, card_zmod_eq_lem_24]
end CombinatoricsGraphNs822

variable (z z' : OnePoint (ZMod p) → M.F)
theorem convex_measure_eq_lem_6996 : zmodDef_148 z = submoduleDef p (zmodZmodDef_272 p K) (zmodZmodDef_100 p z) := rfl
theorem convex_measure_eq_lem_5890 (t : OnePoint K) : (zmodDef_148 z).convex_measure_eq_lem_120 t = zmodZmodDef_176 z t := convex_measure_eq_lem_6696 p _ _ t
theorem convex_measure_eq_lem_352 : ConvexMeasureNs1422.ConvexMeasureNs996 (zmodZmodDef_272 p K) (zmodZmodDef_100 p z) (zmodDef_148 z) := convex_measure_eq_lem_3984 p _ _
theorem sum_eq_lem_296 : norm_integral_eq_of_measurable_lem (zmodDef_148 z) = zmodDef_400 z := convex_measure_ne_lem_92 p _ _ OnePoint.infty
theorem sum_eq_lem_2370 (ξ : CurveReduction p M) :
    ConvexMeasureNs1422.PolynomialRingsLemmasNs (zmodZmodDef_272 p K) (zmodZmodDef_100 p z) ξ = ∑ s, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (z s) ξ - ξ.matrix_linear_le_lem_12 := by
  unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs; rw [sum_mem_lem_1756]; simp only [sum_mem_of_zmod_lem_28]
theorem sum_le_lem_380 : dist (zmodDef_148 z) (zmodDef_148 z') ≤ ∑ s, dist (z s) (z' s) := by
  simpa only [sum_mem_lem_1756, sum_mem_of_zmod_lem_28] using (convex_measure_eq_lem_352 z).integral_le_lem (convex_measure_eq_lem_352 z')
theorem sum_le_lem_1134 : zmodDef_400 z ≤ ∑ s, norm_integral_eq_of_measurable_lem (z s) := by
  have h := sum_le_lem_898 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p z) OnePoint.infty
  simp only [sum_mem_lem_1756, sum_mem_of_zmod_lem_28] at h; exact h
theorem sum_le_lem_704 : zmodDef_400 z ≤ zmodDef_400 z' + ∑ s, dist (z s) (z' s) := by
  rw [← sum_eq_lem_296 z, ← sum_eq_lem_296 z']; unfold norm_integral_eq_of_measurable_lem
  linarith [dist_triangle (zmodDef_148 z) (zmodDef_148 z') 0, sum_le_lem_380 z z']
theorem sum_le_lem_1480 (t : OnePoint K) : (zmodZmodDef_176 z t).integrable_integral_eq_of_tendsto_lem = ∑ s, (z s).integrable_integral_eq_of_tendsto_lem := by
  have h := sum_mem_lem_2038 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p z) t
  simp only [sum_mem_lem_1756, sum_mem_of_zmod_lem_28] at h; exact h
theorem sum_le_lem_34 (y : M.F) : ∑ s, tensorLiouvilleDef_126 (z s) y ≤ tensorLiouvilleDef_126 (zmodDef_148 z) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ y) := by
  have h := (convex_measure_eq_lem_352 z).le (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ y) (by simp [ConvexMeasureNs1422.ConvexMeasureNs310, ConvexMeasureNs1422.convex_measure_eq_zero_lem_86])
  rw [ConvexMeasureNs1422.sum_le_lem_1438, sum_mem_lem_1756] at h; simp only [sum_mem_of_zmod_lem_28] at h
  exact h.trans_eq (convex_measure_eq_lem_500 _ _)
theorem convex_measure_eq_lem_5450 (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    zmodDef_148 (fun s => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z s)) = (zmodDef_148 z).hom φ hφ :=
  convex_measure_prop_lem_426 p _ _ φ hφ
theorem zmod_eq_lem_520 [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) :
    zmodDef_148 (fun s => z (γ • s)) = (zmodDef_148 z).artin_galois_eq_zero_of_mvpoly_poly_lem_20 (γ.map (algebraMap (ZMod p) K)) := by
  classical
  refine ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun t => ?_
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_1338, convex_measure_eq_lem_5890, convex_measure_eq_lem_5890]
  set γ' := γ.map (algebraMap (ZMod p) K)
  have hinv : ∀ u, γ'⁻¹ • linear_recurrence_le_lem (K := K) p u = linear_recurrence_le_lem p (γ⁻¹ • u) := fun u => by rw [convex_measure_prop_of_zmod_lem_308, map_inv]
  have h_step_hyp_6472 : (zmodZmodDef_272 p K).image (γ' • ·) = zmodZmodDef_272 p K := by
    ext v
    simp only [zmodZmodDef_272, Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨u, hu⟩, core_arithmetic_eq_lem_15176⟩ => ⟨γ • u, by rw [convex_measure_prop_of_zmod_lem_308, hu, core_arithmetic_eq_lem_15176]⟩,
      fun ⟨u, hu⟩ => ⟨linear_recurrence_le_lem p (γ⁻¹ • u), ⟨_, rfl⟩, by rw [← convex_measure_prop_of_zmod_lem_308, smul_inv_smul, hu]⟩⟩
  have h := convex_measure_eq_lem_5206 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p fun s => z (γ • s)) t γ'
  rw [h_step_hyp_6472] at h
  refine h.symm.trans (convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_)
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  rw [hinv, sum_mem_of_zmod_lem_28, smul_inv_smul]; exact (sum_mem_of_zmod_lem_28 z u).symm
theorem convex_measure_eq_lem_4240 {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ s, FilteredRingGrading.WittSubspacePointsNs4 n n' (z s)) (t : ℝ≥0) :
    zmodDef_148 (fun s => z s ⊞₂ t • n) = zmodDef_148 z ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (((p + 1) * t) • n) := by
  have h := sum_mem_lem_514 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p z) hn
    (convex_measure_mem_lem_248 fun s => by rw [sum_mem_of_zmod_lem_28]; exact hk s) (fun _ => t)
  rw [Finset.sum_const, card_zmod_eq_lem_26, nsmul_eq_mul] at h; push_cast at h; exact h
theorem convex_measure_eq_lem_1798 {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ s, FilteredRingGrading.WittSubspacePointsNs4 n n' (z s)) (t : ℝ≥0)
    (v : OnePoint K) :
    zmodZmodDef_176 (fun s => z s ⊞₂ t • n) v = zmodZmodDef_176 z v ⊞₂ ((p + 1) * t) • n := by
  have h := sum_mem_lem_820 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p z) v hn
    (convex_measure_mem_lem_248 fun s => by rw [sum_mem_of_zmod_lem_28]; exact hk s) (fun _ => t)
  rw [Finset.sum_const, card_zmod_eq_lem_26, nsmul_eq_mul] at h; push_cast at h; exact h
theorem convex_measure_eq_of_zmod_lem_442 (γ : GL (Fin 2) (ZMod p)) : zmodDef_400 (fun s => z (γ • s)) = zmodDef_400 z :=
  MatrixLinearNs370.convex_measure_eq_of_zmod_lem_442 γ z
theorem convex_measure_eq_lem_2740 (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    zmodDef_400 (fun s => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z s)) = zmodDef_400 z :=
  convex_measure_eq_of_zmod_lem φ hφ z

omit [Infinite K] in
theorem convex_measure_eq_lem_5256 (c : ConvexMeasureNs20 M) {y : M.F} (h : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' y) : c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y = y :=
  FilteredRingGrading.convex_measure_le_lem_124 dense_univ fun a _ => by rw [ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_1106]; exact c.convex_measure_eq_lem_7164 (h a)
omit [Infinite K] in
theorem convex_measure_prop_lem_284 (c : ConvexMeasureNs20 M) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    ∃ c' : ConvexMeasureNs20 N, c'.z = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z ∧ c'.z' = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z' := by
  obtain ⟨h₁, h₂, h₃⟩ := c.int
  refine ⟨⟨ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z, ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z', c.R, ConvexMeasureNs826.convex_measure_eq_lem_2072 φ hφ c.matrix_linear_eq_lem_3368,
    ⟨fun a => ?_, ?_, ?_⟩⟩, rfl, rfl⟩ <;> simp only [ConvexMeasureNs826.convex_measure_eq_lem_6416]
  · rw [h₁ a]
  · rw [h₂, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_13016]
  · rw [h₃, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968]
theorem convex_measure_prop_lem_1258 (c : ConvexMeasureNs20 M) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (c' : ConvexMeasureNs20 N)
    (hz : c'.z = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z) (hz' : c'.z' = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z') (y : M.F) :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) = c'.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ y) := by
  have e : (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) y).hom φ hφ = ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ y) :=
    FilteredRingGrading.ext (funext fun _ => rfl)
  have h := ConvexMeasureNs1422.convex_measure_prop_lem_840 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) y) 0 OnePoint.infty c φ hφ c' hz hz'
  rwa [e, ConvexMeasureNs1422.convex_measure_eq_lem_7330, ConvexMeasureNs1422.convex_measure_eq_lem_7330, eq_comm] at h

variable (j : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M)
theorem convex_measure_eq_of_zmod_lem_82 (γ : GL (Fin 2) (ZMod p)) (u : OnePoint (ZMod p)) :
    (zmodDef_148 fun s => z (γ • s)).convexMeasureDef_436 j (linear_recurrence_le_lem p u) c = (zmodDef_148 z).convexMeasureDef_436 j (linear_recurrence_le_lem p (γ • u)) c := by
  classical
  rw [zmod_eq_lem_520, ConvexMeasureNs1422.convex_measure_eq_lem_4794, convex_measure_prop_of_zmod_lem_308]
theorem convex_measure_eq_lem_6302 (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
    (c' : ConvexMeasureNs20 N) (hz : c'.z = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z) (hz' : c'.z' = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z') :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ ((zmodDef_148 z).convexMeasureDef_436 j s c) =
      (zmodDef_148 fun s => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z s)).convexMeasureDef_436 j s c' := by
  rw [convex_measure_eq_lem_5450 z φ hφ, ConvexMeasureNs1422.convex_measure_prop_lem_840 _ _ _ _ φ hφ c' hz hz']
theorem convex_measure_eq_lem_598 : ((zmodDef_148 z).convexMeasureDef_436 j s c).schemes_curves_eq_lem_2 = (zmodZmodDef_176 z OnePoint.infty).schemes_curves_eq_lem_2 := by
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_3086, ← convex_measure_eq_lem_5890, ConvexMeasureNs1422.convex_measure_eq_lem_6362]
theorem zmod_le_lem_78 : norm_integral_eq_of_measurable_lem ((zmodDef_148 z).convexMeasureDef_436 j s c) = zmodDef_400 z := by
  rw [ConvexMeasureNs1422.convex_measure_le_lem_2768, sum_eq_lem_296]
variable {c}
omit [Algebra (ZMod p) K] in
theorem convex_measure_le_lem_994 (ξ : CurveReduction p M) {y : M.F} (hy : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' y) :
    tensorLiouvilleDef_126 ξ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ y) ≤ tensorLiouvilleDef_126 (ξ.convexMeasureDef_436 j s c) y := by
  simpa only [ConvexMeasureNs1422.convex_measure_eq_lem_7330, convex_measure_eq_lem_5256 c hy] using ConvexMeasureNs1422.convex_measure_le_lem_284 ξ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ y) j s c
theorem sum_le_lem_950 {y : M.F} (hy : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' y) :
    ∑ s, tensorLiouvilleDef_126 (z s) y ≤ tensorLiouvilleDef_126 ((zmodDef_148 z).convexMeasureDef_436 j s c) y :=
  (sum_le_lem_34 z y).trans (convex_measure_le_lem_994 j s (zmodDef_148 z) hy)
variable {z} {n n' : M.F}
theorem sum_eq_lem_1004 (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ s, FilteredRingGrading.WittSubspacePointsNs4 n n' (z s))
    (h₁ : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' n) (h₂ : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' n') :
    tensorLiouvilleDef_126 ((zmodDef_148 z).convexMeasureDef_436 j s c) n = ∑ s, tensorLiouvilleDef_126 (z s) n ∧
      tensorLiouvilleDef_126 (zmodDef_148 z) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ n) = ∑ s, tensorLiouvilleDef_126 (z s) n ∧ ConvexMeasureNs1122 n n' ((zmodDef_148 z).convexMeasureDef_436 j s c) := by
  have : ∑ s, tensorLiouvilleDef_126 (z s) n + ∑ s, tensorLiouvilleDef_126 (z s) n' = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun u _ => (hn.polynomial_rings_iff_lem_330 (z u)).1 (hk u)
  have := sum_le_lem_950 z j s h₁
  have := sum_le_lem_950 z j s h₂
  have := hn.convex_measure_iff_lem_230 ((zmodDef_148 z).convexMeasureDef_436 j s c)
  have := convex_measure_le_lem_994 j s (zmodDef_148 z) h₁
  have := sum_le_lem_34 z n
  refine ⟨by linarith, by linarith, ?_⟩
  change tensorLiouvilleDef_126 _ n + tensorLiouvilleDef_126 _ n' = 0; linarith
theorem convex_measure_eq_lem_7134 (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ s, FilteredRingGrading.WittSubspacePointsNs4 n n' (z s))
    (h₁ : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' n) (h₂ : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' n') (t : ℝ≥0) :
    (zmodDef_148 fun s => z s ⊞₂ t • n).convexMeasureDef_436 j s c ⊞₂ ((p + 1) * t) • n' =
      (zmodDef_148 z).convexMeasureDef_436 j s c := by
  obtain ⟨e₁, e₂, coreArithmeticDef_1500⟩ := sum_eq_lem_1004 j s hn hk h₁ h₂
  set m : ℝ≥0 := (p + 1) * t
  have hc : (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 K p) (m • n)).convexMeasureDef_436 j s c = m • n := by
    rw [ConvexMeasureNs1422.convex_measure_eq_lem_7330, convex_measure_eq_lem_5256 c (c.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 h₁ m)]
  have hip : tensorLiouvilleDef_126 ((zmodDef_148 z).convexMeasureDef_436 j s c) ((ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 K p) (m • n)).convexMeasureDef_436 j s c) =
      tensorLiouvilleDef_126 (zmodDef_148 z) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (m • n)) := by
    rw [hc, ConvexMeasureNs1422.convex_measure_eq_zero_lem_714, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, e₁, e₂]
  have h := FilteredRingGrading.convex_measure_eq_lem_5756 (ConvexMeasureNs1758.convexMeasureDef_596 j s c) (ConvexMeasureNs1758.convex_measure_eq_lem_7026 j s c) (ConvexMeasureNs1758.convex_measure_eq_lem_2028 j s c) _ _ hip
  change ConvexMeasureNs1422.convexMeasureDef_436 _ j s c = ConvexMeasureNs1422.convexMeasureDef_436 _ j s c ⊞₂ ConvexMeasureNs1422.convexMeasureDef_436 _ j s c at h
  rw [convex_measure_eq_lem_4240 z hn hk t, h, hc]
  exact (hn.smul m).convex_measure_eq_lem_4070 (hn.convex_measure_eq_lem_2440 ((hn.convex_measure_iff_lem_44).2 coreArithmeticDef_1500) m)

end ConvexMeasureNs1730
end PlacedTensorLiouville.MatrixLinearNs370
