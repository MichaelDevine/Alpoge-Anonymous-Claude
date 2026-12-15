module

public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureNs1212
public import Proofs.CoreArithmetic.ConvexMeasureShiftNsWittSubspaceEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1874
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : ConvexMeasureNs826.{0} K}

section Action
variable {Γ : Type} [Group Γ] (a : ConvexMeasureNs1594 Γ M) (g : Γ)
theorem convex_measure_eq_lem_1378 : Isometry (a.convexMeasureDef_370 g) := convex_measure_eq_lem_5174 _ _
theorem convex_measure_eq_lem_7042 (x y : M.F) : tensorLiouvilleDef_126 (a.convexMeasureDef_370 g x) (a.convexMeasureDef_370 g y) = tensorLiouvilleDef_126 x y := convex_measure_eq_lem_2520 _ _ x y
theorem convex_measure_eq_lem_5768 (x : M.F) : norm_integral_eq_of_measurable_lem (a.convexMeasureDef_370 g x) = norm_integral_eq_of_measurable_lem x := convex_measure_eq_lem_3402 _ _ x
theorem convex_measure_eq_lem_1886 (x y : M.F) : a.convexMeasureDef_370 g (x ⊞₂ y) = a.convexMeasureDef_370 g x ⊞₂ a.convexMeasureDef_370 g y := convex_measure_eq_lem_1150 _ _ x y
theorem convex_measure_eq_lem_5700 (t : ℝ≥0) (x : M.F) : a.convexMeasureDef_370 g (t • x) = t • a.convexMeasureDef_370 g x := convex_measure_eq_zero_lem_1064 _ _ t x
theorem convex_measure_eq_lem_2324 (x : M.F) : (a.convexMeasureDef_370 g x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := convex_measure_iff_lem_26 _ _ x
theorem convex_measure_exists_lem_260 {x y z : M.F} (h : FilteredRingGrading.WittSubspacePointsNs4 x y z) :
    FilteredRingGrading.WittSubspacePointsNs4 (a.convexMeasureDef_370 g x) (a.convexMeasureDef_370 g y) (a.convexMeasureDef_370 g z) := (convex_measure_prop_lem_716 _ _).2 h

end Action

theorem convex_measure_eq_lem_4842 {v : ArtinGaloisStruct14 p} {ψ : PolynomialRingsNs232 p} (hψ : MatrixLinearNs2146 p ψ) (h : ψ v = 1) :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = v ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) = ψ := by
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 ![v] ![ψ] (Fin.forall_fin_one.2 hψ) (by simp [h])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 0).2⟩
theorem sum_exists_lem_64 {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) : ∃ ψ : PolynomialRingsNs232 p, MatrixLinearNs2146 p ψ ∧ ψ v = 1 := by
  obtain ⟨φ, hφ, h⟩ := matrix_linear_eq_of_lin_indep_zmod_lem_18 ![v] (linearIndependent_unique_iff.2 (by simpa))
  exact ⟨φ 0, hφ 0, by simpa using h 0 0⟩
theorem artin_galois_eq_lem_5160 {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) : ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = v := by
  obtain ⟨ψ, hψ, h⟩ := sum_exists_lem_64 core_arithmetic_eq_lem_15176
  exact (convex_measure_eq_lem_4842 hψ h).imp fun _ => And.left
theorem core_arithmetic_le_lem_1182 {u v : ArtinGaloisStruct14 p} {φ ψ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hψ : MatrixLinearNs2146 p ψ)
    (h₁ : φ u = 1) (h₂ : φ v = 0) (h₃ : ψ u = 0) (h₄ : ψ v = 1) :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 1) = ψ := by
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 ![u, v] ![φ, ψ] (Fin.forall_fin_two.2 ⟨hφ, hψ⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 1).1, by simpa using (hg 1).2⟩
theorem convex_measure_eq_lem_3234 {j v : ArtinGaloisStruct14 p} {ψ : PolynomialRingsNs232 p} (hj : j ≠ 0) (hψ : MatrixLinearNs2146 p ψ) (h0 : ψ j = 0)
    (h : ψ v = 1) :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = j ∧ g.1 (e p 1) = v ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 1) = ψ := by
  have hind : LinearIndependent (ZMod p) ![j, v] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    obtain rfl : t = 0 := by simpa [h0, h] using congrArg ψ hst
    exact ⟨by simpa [hj] using hst, rfl⟩
  obtain ⟨φ, hφ, hd⟩ := matrix_linear_eq_of_lin_indep_zmod_lem_18 ![j, v] hind
  exact core_arithmetic_le_lem_1182 (hφ 0) hψ (by simpa using hd 0 0) (by simpa using hd 0 1) h0 h
theorem convex_measure_eq_of_zmod_lem_512 {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = absZmodDef_34 s ∧ g.1 (e p 1) = absZmodDef_34 t := by
  have z : ∀ r, absZmodDef_42 r (absZmodDef_34 (p := p) r) = 0 := fun r => matrix_linear_iff_of_zmod_lem_2.2 rfl
  have hs : absZmodDef_42 t (absZmodDef_34 (p := p) s) ≠ 0 := fun h' => h (matrix_linear_iff_of_zmod_lem_2.1 h').symm
  have ht : absZmodDef_42 s (absZmodDef_34 (p := p) t) ≠ 0 := fun h' => h (matrix_linear_iff_of_zmod_lem_2.1 h')
  exact (core_arithmetic_le_lem_1182 (u := absZmodDef_34 s) (v := absZmodDef_34 t)
    ((matrix_linear_eq_of_zmod_lem_28 t).smul (inv_ne_zero hs)) ((matrix_linear_eq_of_zmod_lem_28 s).smul (inv_ne_zero ht))
    (by simp [hs]) (by simp [z]) (by simp [z]) (by simp [ht])).imp fun _ h => ⟨h.1, h.2.1⟩
theorem convex_measure_ne_zero_lem_124 (ι : ℕ ↪ ℕ) {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) : zmodDef_72 ι v ≠ 0 :=
  (map_ne_zero_iff _ (inj_eq_lem_320 ι)).2 core_arithmetic_eq_lem_15176
theorem convex_measure_ne_zero_lem_196 {v : ArtinGaloisStruct14 p} {ψ : PolynomialRingsNs232 p} (h : ψ v ≠ 0) : v ≠ 0 :=
  ne_of_apply_ne ψ (by rwa [map_zero])
theorem convex_measure_eq_lem_6188 : 0 ∉ Set.range matrixLinearDef_636 := fun ⟨n, hn⟩ => by simp at hn
@[simp] theorem convex_measure_eq_lem_7374 (i j n : ℕ) : (primeDef_232 p i j).1 (e p n) = e p (Equiv.swap i j n) :=
  matrix_linear_eq_lem_7648 _ _ n
@[simp] theorem convex_measure_ne_zero_lem_182 (i j n : ℕ) :
    IsAbsZmodEqPred2 (primeDef_232 p i j) (IsZmodEventuallyPred p n) = IsZmodEventuallyPred p (Equiv.swap i j n) := zmod_eq_lem_754 _ _ n

variable {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} (G : ConvexMeasureNs34 a)
theorem convex_measure_eq_lem_4644 (g : MatrixLinearNs2728 p) {v} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) (G.F (zmodDef_72 matrixLinearDef_636 v)) = G.F (zmodDef_72 matrixLinearDef_636 (g.1 v)) := by
  rw [G.prop_fld_178 _ _ (convex_measure_ne_zero_lem_124 matrixLinearDef_636 core_arithmetic_eq_lem_15176), matrix_linear_eq_lem_5276]
theorem convex_measure_eq_lem_6404 (g : MatrixLinearNs2728 p) {ψ} (hψ : MatrixLinearNs2146 p ψ) :
    a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) (G.H (matrixLinearDef_1534 matrixLinearDef_636 ψ)) = G.H (matrixLinearDef_1534 matrixLinearDef_636 (IsAbsZmodEqPred2 g ψ)) :=
  (G.prop_fld_2368 _ _ (hψ.matrixLinearDef_1534 matrixLinearDef_636)).trans (congrArg G.H (matrix_linear_mem_lem_342 matrixLinearDef_636 g ψ))
theorem convex_measure_eq_lem_4360 (g : MatrixLinearNs2728 p) (i : ℕ) :
    a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) (G.f (i + 1)) = G.F (zmodDef_72 matrixLinearDef_636 (g.1 (e p i))) := by
  simpa only [matrix_linear_eq_lem_4856, zmod_eq_lem_886] using convex_measure_eq_lem_4644 G g (matrix_linear_ne_zero_lem (p := p) i)
theorem convex_measure_eq_lem_6834 (g : MatrixLinearNs2728 p) (i : ℕ) :
    a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) (G.h (i + 1)) = G.H (matrixLinearDef_1534 matrixLinearDef_636 (IsAbsZmodEqPred2 g (IsZmodEventuallyPred p i))) := by
  simpa only [matrix_linear_eq_lem_5900, zmod_eq_lem_886] using convex_measure_eq_lem_6404 G g (convex_measure_eq_lem_5268 (p := p) i)
theorem convex_measure_eq_lem_5736 (g : MatrixLinearNs2728 p) : a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) (G.f 0) = G.f 0 :=
  (G.prop_fld_178 _ _ (matrix_linear_ne_zero_lem 0)).trans (congrArg G.F (matrix_linear_eq_lem_11764 matrixLinearDef_636 g convex_measure_eq_lem_6188))
theorem convex_measure_eq_lem_6948 (g : MatrixLinearNs2728 p) : a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) (G.h 0) = G.h 0 :=
  (G.prop_fld_2368 _ _ (convex_measure_eq_lem_5268 0)).trans (congrArg G.H (matrix_linear_eq_lem_11004 matrixLinearDef_636 g convex_measure_eq_lem_6188))
theorem core_arithmetic_eq_lem_16966 (i : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (G.f i) (G.h i) := G.matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_5268 i) (by simp)
theorem convex_measure_prop_lem_1418 {v : ArtinGaloisStruct14 p} {ψ : PolynomialRingsNs232 p} (hψ : MatrixLinearNs2146 p ψ) (h : ψ v ≠ 0) :
    FilteredRingGrading.ConvexMeasureShiftNs (G.F (zmodDef_72 matrixLinearDef_636 v)) (G.H (matrixLinearDef_1534 matrixLinearDef_636 ψ)) := G.matrix_linear_eq_zero_lem_88 (hψ.matrixLinearDef_1534 matrixLinearDef_636) (by rwa [inj_eq_lem_268])
theorem convex_measure_ne_lem_60 {v : ArtinGaloisStruct14 p} {ψ : PolynomialRingsNs232 p} (h : ψ v ≠ 0) :
    G.F (zmodDef_72 matrixLinearDef_636 ((ψ v)⁻¹ • v)) = G.F (zmodDef_72 matrixLinearDef_636 v) := by
  rw [map_smul, G.convex_measure_eq_lem_2454 _ _ (inv_ne_zero h)]
theorem convex_measure_ne_lem_20 {i j : ℕ} (h : i ≠ j) : G.IsMatrixLinearEqPred1266 i (G.f j) :=
  G.matrix_linear_eq_lem_12230.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 i) (by simp) (matrix_linear_ne_zero_lem j) (.inl (by simp [h]))
theorem _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs34.ConvexMeasureNs92.convex_measure_prop_lem_574 {X : ConvexMeasureNs34 a} (hc : X.ConvexMeasureNs92 G)
    {i j : ℕ} (h : j ≠ i) : G.IsMatrixLinearEqPred1266 i (X.h j) :=
  hc.matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 i) (by simp) (convex_measure_eq_lem_5268 j) (.inl (by simp [h]))
theorem convex_measure_eq_zero_lem_778 (ι : ℕ ↪ ℕ) {ξ : M.F} {t : ℝ} (hk : ∀ i, G.IsMatrixLinearEqPred1266 (ι i) ξ)
    (ht : ∀ i, tensorLiouvilleDef_126 ξ (G.h (ι i)) = t) : t = 0 := by
  have up : t ≤ 0 := convex_measure_le_lem_2738 (fun n => (G.matrix_linear_eq_lem_12440 ι n).2.le) fun i => by
    rw [convex_measure_eq_lem_500, ht]
  have down : -t ≤ 0 := convex_measure_le_lem_2738 (fun n => (G.matrix_linear_eq_lem_12440 ι n).1.le) fun i => by
    linarith [(core_arithmetic_eq_lem_16966 G (ι i)).core_arithmetic_eq_lem_22350 (hk i), ht i, convex_measure_eq_lem_500 ξ (G.f (ι i))]
  linarith

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1874
