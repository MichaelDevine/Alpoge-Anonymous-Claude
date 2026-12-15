module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart2
public import Proofs.MatrixLinear.MatrixLinearNs370ArtinGaloisStruct14
import Proofs.MatrixLinear.MatrixLinearNs2060MatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs2060AbsEqZero
import Proofs.CoreArithmetic.CoreArithmeticNs3666ConvexMeasureEq
import Proofs.CoreArithmetic.ConvexMeasureShiftNsWittSubspaceEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : ConvexMeasureNs826.{0} K}
structure ConvexMeasureNs34 (a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M) where
  F : ArtinGaloisStruct14 p → M.F
  H : PolynomialRingsNs232 p → M.F
  prop_fld_178 : ∀ (g : MatrixLinearNs2728 p) d, d ≠ 0 → a.convexMeasureDef_370 g (F d) = F (g.1 d)
  prop_fld_2368 : ∀ (g : MatrixLinearNs2728 p) φ, MatrixLinearNs2146 p φ → a.convexMeasureDef_370 g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  convex_measure_eq_lem_2454 : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  convex_measure_ne_zero_lem_106 : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).integrable_integral_eq_of_tendsto_lem = 0
  matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (F (e p 0)) (H (IsZmodEventuallyPred p 0))
  prop_fld_870 : tensorLiouvilleDef_126 (F (e p 0)) (F (e p 1)) = 0
  prop_fld_1788 : tensorLiouvilleDef_126 (F (e p 0)) (H (IsZmodEventuallyPred p 1)) = 0
  prop_fld_784 : tensorLiouvilleDef_126 (H (IsZmodEventuallyPred p 0)) (H (IsZmodEventuallyPred p 1)) = 0
  convex_measure_eq_of_lin_indep_zmod_lem_2 : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  prop_fld_2308 : H (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) ⊞₂ H (IsZmodEventuallyPred p 1) = H (IsZmodEventuallyPred p 0) ⊞₂ H (IsZmodEventuallyPred p 1)
structure MatrixLinearNs2836 (a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M) where
  F : ArtinGaloisStruct14 p → M.F
  prop_fld_178 : ∀ (g : MatrixLinearNs2728 p) d, d ≠ 0 → a.convexMeasureDef_370 g (F d) = F (g.1 d)
  convex_measure_eq_lem_2454 : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  mean : (F (e p 0)).integrable_integral_eq_of_tendsto_lem = 0
  prop_fld_870 : tensorLiouvilleDef_126 (F (e p 0)) (F (e p 1)) = 0
  convex_measure_eq_of_lin_indep_zmod_lem_2 : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
variable {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
namespace ConvexMeasureNs34
abbrev f (X : ConvexMeasureNs34 a) (i : ℕ) : M.F := X.F (e p i)
abbrev h (X : ConvexMeasureNs34 a) (i : ℕ) : M.F := X.H (IsZmodEventuallyPred p i)
abbrev IsMatrixLinearEqPred1266 (X : ConvexMeasureNs34 a) (i : ℕ) (z : M.F) : Prop := FilteredRingGrading.WittSubspacePointsNs4 (X.f i) (X.h i) z
def Eqv (X Y : ConvexMeasureNs34 a) : Prop := X.f 0 = Y.f 0 ∧ X.h 0 = Y.h 0
def ConvexMeasureNs92 (X Y : ConvexMeasureNs34 a) : Prop :=
  Y.IsMatrixLinearEqPred1266 0 (X.f 0) ∧ Y.IsMatrixLinearEqPred1266 0 (X.h 0) ∧ Y.IsMatrixLinearEqPred1266 0 (X.f 1) ∧ Y.IsMatrixLinearEqPred1266 0 (X.h 1)
def convex_measure_eq_lem_6218 (X : ConvexMeasureNs34 a) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (X.F (absZmodDef_34 s) ⊞₂ X.H (absZmodDef_42 s))
abbrev convex_measure_eq_lem_828 (X Y : ConvexMeasureNs34 a) : ℝ := tensorLiouvilleDef_126 (X.f 0) (Y.f 0)
def V (X : ConvexMeasureNs34 a) : M.F := X.f 0 ⊞₂ X.f 1
def V' (X : ConvexMeasureNs34 a) : M.F := X.h 0 ⊞₂ X.h 1
variable {X Y Z : ConvexMeasureNs34 a}

section CombinatoricsGraphNs704
open MatrixLinearNs2060
variable {u v : ArtinGaloisStruct14 p} {φ ψ : PolynomialRingsNs232 p}
private theorem matrix_linear_eq_lem_11804 (X : ConvexMeasureNs34 a) (g : MatrixLinearNs2728 p) (i : ℕ) : a.convexMeasureDef_370 g (X.f i) = X.F (g.1 (e p i)) :=
  X.prop_fld_178 g _ (matrix_linear_ne_zero_lem i)
private theorem matrix_linear_eq_lem_8298 (X : ConvexMeasureNs34 a) (g : MatrixLinearNs2728 p) (i : ℕ) : a.convexMeasureDef_370 g (X.h i) = X.H (IsAbsZmodEqPred2 g (IsZmodEventuallyPred p i)) :=
  X.prop_fld_2368 g _ (convex_measure_eq_lem_5268 i)
private structure ConvexMeasureNs1152 (a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M) (g : MatrixLinearNs2728 p) (u v : ArtinGaloisStruct14 p) (φ ψ : PolynomialRingsNs232 p) : Prop where
  f₀ : ∀ X : ConvexMeasureNs34 a, X.F u = a.convexMeasureDef_370 g (X.f 0)
  f₁ : ∀ X : ConvexMeasureNs34 a, X.F v = a.convexMeasureDef_370 g (X.f 1)
  h₀ : ∀ X : ConvexMeasureNs34 a, X.H φ = a.convexMeasureDef_370 g (X.h 0)
  h₁ : ∀ X : ConvexMeasureNs34 a, X.H ψ = a.convexMeasureDef_370 g (X.h 1)
private theorem polynomial_rings_exists_lem_268 (a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M) (h : MatrixLinearNs718 u v φ ψ) : ∃ g, ConvexMeasureNs1152 a g u v φ ψ := by
  have normed : MatrixLinearNs718 u v ((φ u)⁻¹ • φ) ((ψ v)⁻¹ • ψ) :=
    ⟨h.integrable_eq_fld_4.smul (inv_ne_zero h.val_fld_1588), h.integrable_eq_fld_2.smul (inv_ne_zero h.val_fld_186), by simp [h.val_fld_1588], by simp [h.val_fld_186],
      by simp [h.eq₁], by simp [h.eq₂]⟩
  obtain ⟨g, e₀, e₁, s₀, s₁⟩ := normed.matrix_linear_eq_lem_2362 (by simp [h.val_fld_1588]) (by simp [h.val_fld_186])
  exact ⟨g, fun X => by rw [matrix_linear_eq_lem_11804, e₀], fun X => by rw [matrix_linear_eq_lem_11804, e₁],
    fun X => by rw [matrix_linear_eq_lem_8298, s₀, X.convex_measure_ne_zero_lem_106 _ _ (inv_ne_zero h.val_fld_1588)],
    fun X => by rw [matrix_linear_eq_lem_8298, s₁, X.convex_measure_ne_zero_lem_106 _ _ (inv_ne_zero h.val_fld_186)]⟩
private theorem matrix_linear_eq_lem_2596 (g : MatrixLinearNs2728 p) (x y : M.F) : tensorLiouvilleDef_126 (a.convexMeasureDef_370 g x) (a.convexMeasureDef_370 g y) = tensorLiouvilleDef_126 x y := convex_measure_eq_lem_2520 _ _ x y
private theorem matrix_linear_prop_lem_458 (g : MatrixLinearNs2728 p) {x y z : M.F} (h : FilteredRingGrading.WittSubspacePointsNs4 x y z) :
    FilteredRingGrading.WittSubspacePointsNs4 (a.convexMeasureDef_370 g x) (a.convexMeasureDef_370 g y) (a.convexMeasureDef_370 g z) := (convex_measure_prop_lem_716 _ _).2 h
private theorem matrix_linear_eq_lem_3596 (a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M) (hu : u ≠ 0) : ∃ g, ∀ X : ConvexMeasureNs34 a, X.F u = a.convexMeasureDef_370 g (X.f 0) := by
  obtain ⟨_, _, _, fr⟩ := matrix_linear_exists_lem_878 hu
  exact (polynomial_rings_exists_lem_268 a fr).imp fun _ m => m.f₀
private theorem matrix_linear_eq_lem_10692 (a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M) (hφ : MatrixLinearNs2146 p φ) :
    ∃ g, ∀ X : ConvexMeasureNs34 a, X.H φ = a.convexMeasureDef_370 g (X.h 0) := by
  obtain ⟨_, _, _, fr⟩ := matrix_linear_exists_lem_1420 hφ
  exact (polynomial_rings_exists_lem_268 a fr).imp fun _ m => m.h₀
private theorem matrix_linear_eq_lem_13154 (a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M) (hφ : MatrixLinearNs2146 p φ) (h : φ u ≠ 0) :
    ∃ g, ∀ X : ConvexMeasureNs34 a, X.F u = a.convexMeasureDef_370 g (X.f 0) ∧ X.H φ = a.convexMeasureDef_370 g (X.h 0) := by
  obtain ⟨_, _, fr⟩ := matrix_linear_exists_lem_370 hφ h
  exact (polynomial_rings_exists_lem_268 a fr).imp fun _ m X => ⟨m.f₀ X, m.h₀ X⟩
end CombinatoricsGraphNs704
open MatrixLinearNs2060

theorem Eqv.F (h : Eqv X Y) {d} (hd : d ≠ 0) : X.F d = Y.F d := by
  obtain ⟨g, m⟩ := matrix_linear_eq_lem_3596 a hd
  rw [m, m, h.1]
theorem Eqv.H (h : Eqv X Y) {φ} (hφ : MatrixLinearNs2146 p φ) : X.H φ = Y.H φ := by
  obtain ⟨g, m⟩ := matrix_linear_eq_lem_10692 a hφ
  rw [m, m, h.2]
theorem matrix_linear_eq_zero_lem_88 (X : ConvexMeasureNs34 a) {d φ} (hφ : MatrixLinearNs2146 p φ) (h : φ d ≠ 0) : FilteredRingGrading.ConvexMeasureShiftNs (X.F d) (X.H φ) := by
  obtain ⟨g, m⟩ := matrix_linear_eq_lem_13154 a hφ h
  rw [(m X).1, (m X).2]
  exact (convex_measure_eq_lem_2072 _ _).2 X.matrix_linear_eq_lem_3368
theorem convex_measure_eq_zero_lem_364 (X : ConvexMeasureNs34 a) {d} (hd : d ≠ 0) : (X.F d).integrable_integral_eq_of_tendsto_lem = 0 := by
  obtain ⟨g, m⟩ := matrix_linear_eq_lem_3596 a hd
  rw [m]
  exact (convex_measure_iff_lem_26 _ _ _).trans X.mean
theorem matrix_linear_eq_zero_lem_978 (X : ConvexMeasureNs34 a) {φ} (hφ : MatrixLinearNs2146 p φ) : (X.H φ).integrable_integral_eq_of_tendsto_lem = 0 := by
  obtain ⟨d, hd⟩ := matrix_linear_exists_lem_324 hφ
  rw [(X.matrix_linear_eq_zero_lem_88 hφ hd).integrable_integral_eq_of_tendsto_lem, X.convex_measure_eq_zero_lem_364 fun e => hd (by simp [e]), neg_zero]
theorem matrix_linear_eq_lem_3124 (X : ConvexMeasureNs34 a) {d} (hd : d ≠ 0) : norm_integral_eq_of_measurable_lem (X.F d) = norm_integral_eq_of_measurable_lem (X.f 0) := by
  obtain ⟨g, m⟩ := matrix_linear_eq_lem_3596 a hd
  rw [m]
  exact convex_measure_eq_lem_3402 _ _ _
theorem convex_measure_eq_lem_7316 (X : ConvexMeasureNs34 a) {φ} (hφ : MatrixLinearNs2146 p φ) : norm_integral_eq_of_measurable_lem (X.H φ) = norm_integral_eq_of_measurable_lem (X.f 0) := by
  obtain ⟨d, hd⟩ := matrix_linear_exists_lem_324 hφ
  rw [(X.matrix_linear_eq_zero_lem_88 hφ hd).witt_subspace_eq_of_matrix_zmod_lem, X.matrix_linear_eq_lem_3124 fun e => hd (by simp [e])]

private theorem matrix_linear_exists_lem_1434 (a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M) : ∃ g, ConvexMeasureNs1152 a g (e p 1) (e p 0) (IsZmodEventuallyPred p 1) (IsZmodEventuallyPred p 0) :=
  polynomial_rings_exists_lem_268 a (zmod_ne_lem_68 one_ne_zero)
private theorem matrix_linear_eq_zero_lem_590 (X : ConvexMeasureNs34 a) : tensorLiouvilleDef_126 (X.f 1) (X.h 0) = 0 := by
  obtain ⟨g, m⟩ := matrix_linear_exists_lem_1434 a
  rw [f, h, m.f₀, m.h₁, matrix_linear_eq_lem_2596, X.prop_fld_1788]
theorem matrix_linear_eq_lem_12230 (X : ConvexMeasureNs34 a) : ConvexMeasureNs92 X X :=
  ⟨X.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640, X.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1652,
    (X.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 (by rw [convex_measure_eq_lem_500 _ (X.F _), X.prop_fld_870, X.matrix_linear_eq_zero_lem_590, add_zero]),
    (X.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 (by rw [convex_measure_eq_lem_500 _ (X.F _), X.prop_fld_1788, convex_measure_eq_lem_500, X.prop_fld_784, add_zero])⟩
private theorem ConvexMeasureNs92.matrix_linear_prop_lem_2146 (h : ConvexMeasureNs92 X Y) {u v φ ψ} (fr : MatrixLinearNs718 u v φ ψ) :
    FilteredRingGrading.WittSubspacePointsNs4 (Y.F u) (Y.H φ) (X.F u) ∧ FilteredRingGrading.WittSubspacePointsNs4 (Y.F u) (Y.H φ) (X.H φ) ∧
      FilteredRingGrading.WittSubspacePointsNs4 (Y.F u) (Y.H φ) (X.F v) ∧ FilteredRingGrading.WittSubspacePointsNs4 (Y.F u) (Y.H φ) (X.H ψ) := by
  obtain ⟨g, m⟩ := polynomial_rings_exists_lem_268 a fr
  simp only [m.f₀, m.f₁, m.h₀, m.h₁]
  exact ⟨matrix_linear_prop_lem_458 g h.1, matrix_linear_prop_lem_458 g h.2.1, matrix_linear_prop_lem_458 g h.2.2.1, matrix_linear_prop_lem_458 g h.2.2.2⟩
theorem ConvexMeasureNs92.symm (h : ConvexMeasureNs92 X Y) : ConvexMeasureNs92 Y X := by
  have sum_ne_zero_of_abs_lem := convex_measure_prop_lem_638 X.matrix_linear_eq_lem_3368 Y.matrix_linear_eq_lem_3368 h.1 h.2.1
  have mvpolyPolyMvpolyDef_272 := h.matrix_linear_prop_lem_2146 (zmod_ne_lem_68 one_ne_zero)
  have log_eventually_lem_8 := convex_measure_prop_lem_638 X.matrix_linear_eq_lem_3368 (Y.matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_5268 1) (by simp)) mvpolyPolyMvpolyDef_272.2.2.1 mvpolyPolyMvpolyDef_272.2.2.2
  exact ⟨sum_ne_zero_of_abs_lem.1, sum_ne_zero_of_abs_lem.2, log_eventually_lem_8.1, log_eventually_lem_8.2⟩
theorem ConvexMeasureNs92.congr {X' Y'} (h : ConvexMeasureNs92 X Y) (hX : Eqv X X') (hY : Eqv Y Y') : ConvexMeasureNs92 X' Y' := by
  have f₁ : X.f 1 = X'.f 1 := hX.F (matrix_linear_ne_zero_lem 1)
  have h₁ : X.h 1 = X'.h 1 := hX.H (convex_measure_eq_lem_5268 1)
  rw [ConvexMeasureNs92, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, ← hX.1, ← hX.2, ← hY.1, ← hY.2, ← f₁, ← h₁]
  exact h
theorem ConvexMeasureNs92.matrix_linear_prop_of_zmod_lem_18 (h : ConvexMeasureNs92 X Y) {d φ v} (hφ : MatrixLinearNs2146 p φ) (hd : φ d ≠ 0) (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) : FilteredRingGrading.WittSubspacePointsNs4 (Y.F d) (Y.H φ) (X.F v) := by
  obtain hf | ⟨c, rfl⟩ := hf
  · obtain ⟨_, fr⟩ := matrix_linear_exists_lem_300 hφ hd core_arithmetic_eq_lem_15176 hf
    exact (h.matrix_linear_prop_lem_2146 fr).2.2.1
  · obtain ⟨_, _, fr⟩ := matrix_linear_exists_lem_370 hφ hd
    rw [X.convex_measure_eq_lem_2454 c d (left_ne_zero_of_smul core_arithmetic_eq_lem_15176)]
    exact (h.matrix_linear_prop_lem_2146 fr).1
theorem ConvexMeasureNs92.matrix_linear_prop_of_zmod_lem_30 (h : ConvexMeasureNs92 X Y) {d φ ψ} (hφ : MatrixLinearNs2146 p φ) (hd : φ d ≠ 0) (hψ : MatrixLinearNs2146 p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) : FilteredRingGrading.WittSubspacePointsNs4 (Y.F d) (Y.H φ) (X.H ψ) := by
  obtain hf | ⟨c, rfl⟩ := hf
  · obtain ⟨_, fr⟩ := matrix_linear_exists_lem_848 hφ hd hψ hf
    exact (h.matrix_linear_prop_lem_2146 fr).2.2.2
  · obtain ⟨_, _, fr⟩ := matrix_linear_exists_lem_370 hφ hd
    rw [X.convex_measure_ne_zero_lem_106 c φ (left_ne_zero_of_smul hψ.1)]
    exact (h.matrix_linear_prop_lem_2146 fr).2.1
theorem matrix_linear_eq_lem_12440 (X : ConvexMeasureNs34 a) (ι : ℕ ↪ ℕ) (n) :
    norm_integral_eq_of_measurable_lem (absDef_120 (fun i => X.f (ι i)) n) ^ 2 = norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 * n ∧
      norm_integral_eq_of_measurable_lem (absDef_120 (fun i => X.h (ι i)) n) ^ 2 = norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 * n := by
  have matrix_linear_eq_lem_3368 : ∀ i, FilteredRingGrading.ConvexMeasureShiftNs (X.f (ι i)) (X.h (ι i)) := fun i => X.matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_5268 _) (by simp)
  have fr : ∀ {i k}, i < k → MatrixLinearNs718 (e p (ι k)) (e p (ι i)) (IsZmodEventuallyPred p (ι k)) (IsZmodEventuallyPred p (ι i)) :=
    fun hik => zmod_ne_lem_68 (ι.injective.ne hik.ne')
  refine ⟨core_arithmetic_eq_lem_20356 matrix_linear_eq_lem_3368 (fun i => X.matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_lem _)) (fun i k hik => ?_) n,
    core_arithmetic_eq_lem_20356 (fun i => (matrix_linear_eq_lem_3368 i).symm) (fun i => X.convex_measure_eq_lem_7316 (convex_measure_eq_lem_5268 _)) (fun i k hik => ?_) n⟩
  · obtain ⟨g, m⟩ := polynomial_rings_exists_lem_268 a (fr hik)
    exact ⟨(matrix_linear_eq_lem_3368 k).matrix_linear_eq_of_matrix_lem_4 (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_2146 (fr hik)).2.2.1, by rw [f, f, m.f₀, m.f₁, matrix_linear_eq_lem_2596, X.prop_fld_870]⟩
  · obtain ⟨g, m⟩ := polynomial_rings_exists_lem_268 a (fr hik)
    exact ⟨((matrix_linear_eq_lem_3368 k).matrix_linear_eq_of_matrix_lem_4 (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_2146 (fr hik)).2.2.2).symm, by rw [h, h, m.h₀, m.h₁, matrix_linear_eq_lem_2596, X.prop_fld_784]⟩

private theorem matrix_linear_le_lem_2150 (X Y : ConvexMeasureNs34 a) : (tensorLiouvilleDef_126 (X.f 1) (Y.f 0) ≤ 0 ∧ tensorLiouvilleDef_126 (X.f 1) (Y.h 0) ≤ 0) ∧
    tensorLiouvilleDef_126 (X.h 1) (Y.f 0) ≤ 0 ∧ tensorLiouvilleDef_126 (X.h 1) (Y.h 0) ≤ 0 := by
  choose g m using fun i : ℕ => polynomial_rings_exists_lem_268 a (zmod_ne_lem_68 (p := p) (Nat.succ_ne_zero i).symm)
  have lines := fun n => (X.matrix_linear_eq_lem_12440 matrixLinearDef_636 n).1.le
  have hyps := fun n => (X.matrix_linear_eq_lem_12440 matrixLinearDef_636 n).2.le
  refine ⟨⟨convex_measure_le_lem_2738 (ξ := Y.f 0) lines fun i => ?_, convex_measure_le_lem_2738 (ξ := Y.h 0) lines fun i => ?_⟩,
    convex_measure_le_lem_2738 (ξ := Y.f 0) hyps fun i => ?_, convex_measure_le_lem_2738 (ξ := Y.h 0) hyps fun i => ?_⟩
  · rw [← matrix_linear_eq_lem_2596 (g i), ← (m i).f₁, ← (m i).f₀]; rfl
  · rw [← matrix_linear_eq_lem_2596 (g i), ← (m i).f₁, ← (m i).h₀]; rfl
  · rw [← matrix_linear_eq_lem_2596 (g i), ← (m i).h₁, ← (m i).f₀]; rfl
  · rw [← matrix_linear_eq_lem_2596 (g i), ← (m i).h₁, ← (m i).h₀]; rfl
private structure MatrixLinearNs28 (X Y : ConvexMeasureNs34 a) (u v : ArtinGaloisStruct14 p) (φ ψ : PolynomialRingsNs232 p) : Prop where
  coreArithmeticDef_2528 : tensorLiouvilleDef_126 (X.F u) (Y.F u) = convex_measure_eq_lem_828 X Y
  IsDiffExistsPred6 : tensorLiouvilleDef_126 (X.F u) (Y.H φ) = -convex_measure_eq_lem_828 X Y
  HF : tensorLiouvilleDef_126 (X.H φ) (Y.F u) = -convex_measure_eq_lem_828 X Y
  HH : tensorLiouvilleDef_126 (X.H φ) (Y.H φ) = convex_measure_eq_lem_828 X Y
  prop_fld_1496 : tensorLiouvilleDef_126 (X.F v) (Y.F u) = 0
  prop_fld_2372 : tensorLiouvilleDef_126 (X.F v) (Y.H φ) = 0
  prop_fld_92 : tensorLiouvilleDef_126 (X.H ψ) (Y.F u) = 0
  prop_fld_984 : tensorLiouvilleDef_126 (X.H ψ) (Y.H φ) = 0
private theorem ConvexMeasureNs92.mvpoly_poly_nat_deg_le_lem (h : ConvexMeasureNs92 X Y) {u v φ ψ} (fr : MatrixLinearNs718 u v φ ψ) : MatrixLinearNs28 X Y u v φ ψ := by
  obtain ⟨g, m⟩ := polynomial_rings_exists_lem_268 a fr
  obtain ⟨⟨n₁, n₂⟩, n₃, n₄⟩ := matrix_linear_le_lem_2150 X Y
  have k₁ := (Y.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 h.1
  have k₂ := (Y.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 h.2.1
  have k₃ := (Y.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 h.2.2.1
  have k₄ := (Y.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 h.2.2.2
  have h_le_hyp_6352 := (X.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 h.symm.1
  rw [convex_measure_eq_lem_500 _ (X.F _), convex_measure_eq_lem_500 _ (X.H _)] at h_le_hyp_6352
  constructor <;> simp only [m.f₀, m.f₁, m.h₀, m.h₁, matrix_linear_eq_lem_2596] <;> linarith
theorem ConvexMeasureNs92.lin_indep_integral_zmod_eq_zero_lem_2 (h : ConvexMeasureNs92 X Y) {d} (hd : d ≠ 0) : tensorLiouvilleDef_126 (X.F d) (Y.F d) = convex_measure_eq_lem_828 X Y := by
  obtain ⟨_, _, _, fr⟩ := matrix_linear_exists_lem_878 hd
  exact (h.mvpoly_poly_nat_deg_le_lem fr).coreArithmeticDef_2528
theorem ConvexMeasureNs92.lin_indep_integral_zmod_eq_zero_lem (h : ConvexMeasureNs92 X Y) {φ} (hφ : MatrixLinearNs2146 p φ) : tensorLiouvilleDef_126 (X.H φ) (Y.H φ) = convex_measure_eq_lem_828 X Y := by
  obtain ⟨_, _, _, fr⟩ := matrix_linear_exists_lem_1420 hφ
  exact (h.mvpoly_poly_nat_deg_le_lem fr).HH
theorem ConvexMeasureNs92.integral_eq_lem_466 (h : ConvexMeasureNs92 X Y) {d φ} (hφ : MatrixLinearNs2146 p φ) (hd : d ≠ 0) :
    tensorLiouvilleDef_126 (X.F d) (Y.H φ) = if φ d = 0 then 0 else -convex_measure_eq_lem_828 X Y := by
  split_ifs with h₀
  · obtain ⟨_, _, fr⟩ := submodule_prime_zmod_exists_lem hφ hd h₀
    exact (h.mvpoly_poly_nat_deg_le_lem fr).prop_fld_2372
  · obtain ⟨_, _, fr⟩ := matrix_linear_exists_lem_370 hφ h₀
    exact (h.mvpoly_poly_nat_deg_le_lem fr).IsDiffExistsPred6
theorem ConvexMeasureNs92.matrix_linear_eq_zero_of_lin_indep_zmod_lem_2 (h : ConvexMeasureNs92 X Y) {u v} (huv : LinearIndependent (ZMod p) ![u, v]) :
    tensorLiouvilleDef_126 (X.F u) (Y.F v) = 0 := by
  obtain ⟨_, _, fr, -⟩ := matrix_linear_exists_of_lin_indep_zmod_lem_2 huv
  exact (h.mvpoly_poly_nat_deg_le_lem fr.symm).prop_fld_1496
theorem ConvexMeasureNs92.matrix_linear_eq_zero_of_lin_indep_zmod_lem (h : ConvexMeasureNs92 X Y) {φ ψ} (hφ : MatrixLinearNs2146 p φ) (hψ : MatrixLinearNs2146 p ψ)
    (huv : LinearIndependent (ZMod p) ![φ, ψ]) : tensorLiouvilleDef_126 (X.H φ) (Y.H ψ) = 0 := by
  obtain ⟨_, _, fr, -⟩ := matrix_linear_exists_of_lin_indep_zmod_lem hφ hψ huv
  exact (h.mvpoly_poly_nat_deg_le_lem fr.symm).prop_fld_984
private theorem core_arithmetic_eq_lem_24402 (g : MatrixLinearNs2728 p) (x y : M.F) : a.convexMeasureDef_370 g (x ⊞₂ y) = a.convexMeasureDef_370 g x ⊞₂ a.convexMeasureDef_370 g y := convex_measure_eq_lem_1150 _ _ x y
theorem matrix_linear_eq_of_lin_indep_submodule_lem_18 (X : ConvexMeasureNs34 a) {u v u' v'} (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.F u ⊞₂ X.F v = X.F u' ⊞₂ X.F v' := by
  refine matrix_linear_eq_of_lin_indep_submodule_lem_22 (P := ⊤) (B := fun u v => X.F u ⊞₂ X.F v) (fun _ _ => convex_measure_eq_lem_5090 _ _)
    (fun c u v hc => by rw [X.convex_measure_eq_lem_2454 c u hc]) (fun u _ v _ huv => ?_) trivial trivial h hs
  obtain ⟨φ, ψ, fr, h₁, h₂⟩ := matrix_linear_exists_of_lin_indep_zmod_lem_2 huv
  obtain ⟨g, rfl, rfl, -⟩ := fr.matrix_linear_eq_lem_2362 h₁ h₂
  have ne : e p 0 + e p 1 ≠ 0 := fun e => by simpa using congrArg (IsZmodEventuallyPred p 0) e
  rw [← map_add, ← X.prop_fld_178 g _ ne, ← matrix_linear_eq_lem_11804, ← matrix_linear_eq_lem_11804, ← core_arithmetic_eq_lem_24402, ← core_arithmetic_eq_lem_24402, X.convex_measure_eq_of_lin_indep_zmod_lem_2]
theorem matrix_linear_eq_of_lin_indep_submodule_lem_6 (X : ConvexMeasureNs34 a) {u v u' v'} (hu : MatrixLinearNs2146 p u) (core_arithmetic_eq_lem_15176 : MatrixLinearNs2146 p v)
    (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.H u ⊞₂ X.H v = X.H u' ⊞₂ X.H v' := by
  refine matrix_linear_eq_of_lin_indep_submodule_lem_22 (P := submoduleZmodPrimeDef p) (B := fun u v => X.H u ⊞₂ X.H v) (fun _ _ => convex_measure_eq_lem_5090 _ _)
    (fun c u v hc => by rw [X.convex_measure_ne_zero_lem_106 c u hc]) (fun φ hφ ψ hψ huv => ?_) hu.2 core_arithmetic_eq_lem_15176.2 h hs
  obtain ⟨u, v, fr, h₁, h₂⟩ := matrix_linear_exists_of_lin_indep_zmod_lem ⟨huv.ne_zero 0, hφ⟩ ⟨huv.ne_zero 1, hψ⟩ huv
  obtain ⟨g, -, -, rfl, rfl⟩ := fr.matrix_linear_eq_lem_2362 h₁ h₂
  have fin : MatrixLinearNs2146 p (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) := ⟨fun e => by simpa using LinearMap.congr_fun e (MatrixLinearNs370.e p 0),
    (submoduleZmodPrimeDef p).add_mem (convex_measure_eq_lem_5268 0).2 (convex_measure_eq_lem_5268 1).2⟩
  rw [← LinearMap.add_comp, ← X.prop_fld_2368 g _ fin, ← matrix_linear_eq_lem_8298, ← matrix_linear_eq_lem_8298, ← core_arithmetic_eq_lem_24402, ← core_arithmetic_eq_lem_24402, X.prop_fld_2308]
private theorem matrix_linear_prop_lem_1172 (X : ConvexMeasureNs34 a) {u v φ ψ} (fr : MatrixLinearNs718 u v φ ψ) :
    FilteredRingGrading.ConvexMeasureShiftNs (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) ∧ ∀ z, FilteredRingGrading.WittSubspacePointsNs4 (X.F u) (X.H φ) z → FilteredRingGrading.WittSubspacePointsNs4 (X.F v) (X.H ψ) z →
      FilteredRingGrading.WittSubspacePointsNs4 (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) z := by
  have o₁ := X.matrix_linear_eq_zero_lem_88 fr.integrable_eq_fld_4 fr.val_fld_1588
  have o₂ := X.matrix_linear_eq_zero_lem_88 fr.integrable_eq_fld_2 fr.val_fld_186
  obtain ⟨k₁, k₂⟩ := (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_2146 fr.symm).2.2
  exact ⟨o₂.box o₁ k₁ k₂, fun z h₁ h₂ => o₂.core_arithmetic_prop_lem_1120 o₁ k₁ k₂ h₂ h₁⟩
theorem matrix_linear_ne_zero_lem_712 (X : ConvexMeasureNs34 a) : FilteredRingGrading.ConvexMeasureShiftNs X.V X.V' := (X.matrix_linear_prop_lem_1172 (zmod_ne_lem_68 zero_ne_one)).1
theorem matrix_linear_eq_zero_lem_1532 (X : ConvexMeasureNs34 a) {χ : PolynomialRingsNs232 p} (hχ : χ = 0 ∨ MatrixLinearNs2146 p χ) {S : M.Sub Unit}
    (h : ∀ v ψ, χ v = 0 → MatrixLinearNs2146 p ψ → ψ v ≠ 0 → FilteredRingGrading.ConvexMeasureShiftNs2 (X.F v) (X.H ψ) S) {v ψ} (core_arithmetic_eq_lem_15176 : χ v = 0)
    (hψ : MatrixLinearNs2146 p ψ) (h' : ψ v ≠ 0) : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (X.F v) = 0 ∧ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (X.H ψ) = 0 := by
  obtain ⟨N, hN⟩ := matrix_linear_eventually_of_zmod_lem hχ hψ h'
  have log_eventually_lem_8 : ∀ i, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (X.f (i + N)) = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (X.F v) ∧
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (X.h (i + N)) = -tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (X.F v) := fun i => by
    obtain ⟨hn, ψ', fin, n₁, n₂⟩ := hN (i + N) (Nat.le_add_left N i)
    have k₁ : _ + _ = _ := h v ψ' core_arithmetic_eq_lem_15176 fin n₁
    have k₂ : _ + _ = _ := h _ ψ' hn fin n₂
    have k₃ : _ + _ = _ := h _ _ hn (convex_measure_eq_lem_5268 (i + N)) (by simp)
    constructor <;> linarith
  have le := convex_measure_le_lem_2738 (ξ := FilteredRingGrading.propIndicator S) (fun n => (X.matrix_linear_eq_lem_12440 (addRightEmbedding N) n).1.le)
    fun i => ((convex_measure_eq_lem_500 _ _).trans (log_eventually_lem_8 i).1).ge
  have ge := convex_measure_le_lem_2738 (ξ := FilteredRingGrading.propIndicator S) (fun n => (X.matrix_linear_eq_lem_12440 (addRightEmbedding N) n).2.le)
    fun i => ((convex_measure_eq_lem_500 _ _).trans (log_eventually_lem_8 i).2).ge
  have k : _ + _ = _ := h v ψ core_arithmetic_eq_lem_15176 hψ h'
  constructor <;> linarith

theorem matrix_linear_eq_lem_6532 (X : ConvexMeasureNs34 a) {s t} (h : s ≠ t) : FilteredRingGrading.ConvexMeasureShiftNs (X.convex_measure_eq_lem_6218 s) (X.convex_measure_eq_lem_6218 t) := by
  have fr := submodule_eq_of_zmod_lem h
  obtain ⟨k₁, k₂⟩ := (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_2146 fr.symm).2.2
  have := (X.matrix_linear_eq_zero_lem_88 fr.integrable_eq_fld_2 fr.val_fld_186).symm.box (X.matrix_linear_eq_zero_lem_88 fr.integrable_eq_fld_4 fr.val_fld_1588) k₁.symm k₂.symm
  rw [convex_measure_eq_lem_5090 (X.H _)] at this
  exact this.smul _
private theorem ConvexMeasureNs92.matrix_linear_eq_lem_2098 (h : ConvexMeasureNs92 X Y) {u v φ ψ} (fr : MatrixLinearNs718 u v φ ψ) :
    tensorLiouvilleDef_126 (X.F u ⊞₂ X.H ψ) (Y.F u ⊞₂ Y.H ψ) = 2 * convex_measure_eq_lem_828 X Y ∧ tensorLiouvilleDef_126 (X.F u ⊞₂ X.H ψ) (Y.F v ⊞₂ Y.H φ) = -(2 * convex_measure_eq_lem_828 X Y) := by
  have h_card_subset_hyp_2 := X.matrix_linear_eq_zero_lem_88 fr.integrable_eq_fld_2 fr.val_fld_186
  have h_eq_hyp_6384 := Y.matrix_linear_eq_zero_lem_88 fr.integrable_eq_fld_4 fr.val_fld_1588
  have h_eq_hyp_2188 := Y.matrix_linear_eq_zero_lem_88 fr.integrable_eq_fld_2 fr.val_fld_186
  have h_eq_hyp_1740 := (h_card_subset_hyp_2.matrix_linear_eq_of_matrix_lem_4 (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_2146 fr.symm).2.2.1).symm
  obtain ⟨h_step_hyp_57792, h_step_hyp_25828, h_step_hyp_37004, h_step_hyp_21876⟩ := h.symm.matrix_linear_prop_lem_2146 fr.symm
  have t := h.mvpoly_poly_nat_deg_le_lem fr
  have t' := h.mvpoly_poly_nat_deg_le_lem fr.symm
  constructor
  · rw [ConvexMeasureNs1122.core_arithmetic_le_lem_5946 h_card_subset_hyp_2.symm h_eq_hyp_2188.symm h_eq_hyp_1740 (h_card_subset_hyp_2.matrix_linear_eq_of_matrix_lem_4 h_step_hyp_37004).symm (h_card_subset_hyp_2.matrix_linear_eq_of_matrix_lem_4 h_step_hyp_25828).symm
      (h_eq_hyp_2188.matrix_linear_eq_of_matrix_lem_4 (h.matrix_linear_prop_lem_2146 fr.symm).2.2.1).symm (h_eq_hyp_2188.matrix_linear_eq_of_matrix_lem_4 (Y.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_2146 fr.symm).2.2.1).symm
      (h_eq_hyp_2188.matrix_linear_eq_of_matrix_lem_4 (h.matrix_linear_prop_lem_2146 fr.symm).2.1).symm, t.coreArithmeticDef_2528, t.prop_fld_92, t'.prop_fld_2372, t'.HH]
    ring
  · rw [ConvexMeasureNs1122.core_arithmetic_le_lem_5946 h_card_subset_hyp_2.symm h_eq_hyp_6384.symm h_eq_hyp_1740 (h_card_subset_hyp_2.matrix_linear_eq_of_matrix_lem_4 h_step_hyp_57792).symm (h_card_subset_hyp_2.matrix_linear_eq_of_matrix_lem_4 h_step_hyp_21876).symm
      (h_eq_hyp_6384.matrix_linear_eq_of_matrix_lem_4 (h.matrix_linear_prop_lem_2146 fr).1).symm (h_eq_hyp_6384.matrix_linear_eq_of_matrix_lem_4 (Y.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_2146 fr).2.2.1).symm
      (h_eq_hyp_6384.matrix_linear_eq_of_matrix_lem_4 (h.matrix_linear_prop_lem_2146 fr).2.2.2).symm, t'.prop_fld_1496, t'.HF, t.IsDiffExistsPred6, t.prop_fld_984]
    ring
private theorem matrix_linear_eq_of_zmod_lem_102 (s : OnePoint (ZMod p)) : ∃ t, s ≠ t ∧ ∀ X : ConvexMeasureNs34 a,
    X.V = X.F (absZmodDef_34 s) ⊞₂ X.F (absZmodDef_34 t) ∧ X.V' = X.H (absZmodDef_42 t) ⊞₂ X.H (absZmodDef_42 s) := by
  have fr : MatrixLinearNs718 (e p 0) (e p 1) (IsZmodEventuallyPred p 0) (IsZmodEventuallyPred p 1) := zmod_ne_lem_68 zero_ne_one
  have fin : ∀ (c : ZMod p) (X : ConvexMeasureNs34 a), X.V = X.F (absZmodDef_34 c) ⊞₂ X.F (absZmodDef_34 OnePoint.infty) ∧
      X.V' = X.H (absZmodDef_42 OnePoint.infty) ⊞₂ X.H (absZmodDef_42 c) := fun c X =>
    ⟨X.matrix_linear_eq_of_lin_indep_submodule_lem_18 fr.mvpoly_poly_val_le_lem (submodule_zmod_eq_lem_8 c), X.matrix_linear_eq_of_lin_indep_submodule_lem_6 fr.integrable_eq_fld_4 fr.integrable_eq_fld_2 fr.indep' (submodule_zmod_eq_lem c)⟩
  induction s using OnePoint.rec with
  | infty => exact ⟨_, OnePoint.infty_ne_coe 0, fun X =>
      ⟨(fin 0 X).1.trans (convex_measure_eq_lem_5090 _ _), (fin 0 X).2.trans (convex_measure_eq_lem_5090 _ _)⟩⟩
  | coe c => exact ⟨_, OnePoint.coe_ne_infty c, fin c⟩
theorem ConvexMeasureNs92.matrix_linear_eq_lem_4708 (h : ConvexMeasureNs92 X Y) (s t) [Decidable (s = t)] :
    tensorLiouvilleDef_126 (X.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 t) = if s = t then convex_measure_eq_lem_828 X Y / 2 else -convex_measure_eq_lem_828 X Y / 2 := by
  rw [convex_measure_eq_lem_6218, convex_measure_eq_lem_6218, convex_measure_le_lem_1476]
  split_ifs with hst
  · obtain ⟨t', ht', -⟩ := matrix_linear_eq_of_zmod_lem_102 (a := a) s
    rw [← hst, (h.matrix_linear_eq_lem_2098 (submodule_eq_of_zmod_lem ht')).1]
    push_cast
    ring
  · rw [(h.matrix_linear_eq_lem_2098 (submodule_eq_of_zmod_lem hst)).2]
    push_cast
    ring
theorem ConvexMeasureNs92.matrix_linear_prop_lem_2008 (h : ConvexMeasureNs92 X Y) {s t} (hst : s ≠ t) :
    FilteredRingGrading.WittSubspacePointsNs4 (Y.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 t) (X.convex_measure_eq_lem_6218 s) ∧ FilteredRingGrading.WittSubspacePointsNs4 (Y.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 t) (X.convex_measure_eq_lem_6218 t) := by
  classical
  simp only [(Y.matrix_linear_eq_lem_6532 hst).polynomial_rings_iff_lem_330, h.matrix_linear_eq_lem_4708, hst, hst.symm, ↓reduceIte]
  constructor <;> ring
theorem ConvexMeasureNs92.matrix_linear_prop_lem_852 (h : ConvexMeasureNs92 X Y) (s) : FilteredRingGrading.WittSubspacePointsNs4 Y.V Y.V' (X.convex_measure_eq_lem_6218 s) ∧
    FilteredRingGrading.WittSubspacePointsNs4 Y.V Y.V' (X.F (absZmodDef_34 s)) ∧ FilteredRingGrading.WittSubspacePointsNs4 Y.V Y.V' (X.H (absZmodDef_42 s)) := by
  obtain ⟨t, hst, hV⟩ := matrix_linear_eq_of_zmod_lem_102 (a := a) s
  have fr := submodule_eq_of_zmod_lem hst
  have h_lt_hyp_1158 := (Y.matrix_linear_prop_lem_1172 fr).2 _ (h.matrix_linear_prop_lem_2146 fr).1 (h.matrix_linear_prop_lem_2146 fr.symm).2.2.1
  have polynomialRingsDef_150 := (Y.matrix_linear_prop_lem_1172 fr).2 _ (h.matrix_linear_prop_lem_2146 fr).2.2.2 (h.matrix_linear_prop_lem_2146 fr.symm).2.1
  rw [← (hV Y).1, ← (hV Y).2] at h_lt_hyp_1158 polynomialRingsDef_150
  exact ⟨Y.matrix_linear_ne_zero_lem_712.convex_measure_eq_lem_3316 (Y.matrix_linear_ne_zero_lem_712.convex_measure_eq_lem_6714 h_lt_hyp_1158 polynomialRingsDef_150) _, h_lt_hyp_1158, polynomialRingsDef_150⟩
private theorem matrix_linear_eq_lem_4162 (x : M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  rw [convex_measure_eq_lem_5054, convex_measure_mem_lem_142, add_halves, one_smul]
theorem matrix_linear_eq_lem_5148 (X : ConvexMeasureNs34 a) (s) : X.convex_measure_eq_lem_6218 s ⊞₂ (1 / 2 : ℝ≥0) • X.V = X.F (absZmodDef_34 s) ∧
    X.convex_measure_eq_lem_6218 s ⊞₂ (1 / 2 : ℝ≥0) • X.V' = X.H (absZmodDef_42 s) := by
  obtain ⟨t, hst, hV⟩ := matrix_linear_eq_of_zmod_lem_102 (a := a) s
  have fr := submodule_eq_of_zmod_lem hst
  have o₁ := X.matrix_linear_eq_zero_lem_88 fr.integrable_eq_fld_4 fr.val_fld_1588
  have o₂ := X.matrix_linear_eq_zero_lem_88 fr.integrable_eq_fld_2 fr.val_fld_186
  have k₁ := o₁.matrix_linear_eq_of_matrix_lem_4 (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_2146 fr).2.2.2
  have k₂ := (o₂.matrix_linear_eq_of_matrix_lem_4 (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_2146 fr.symm).2.2.1).symm
  constructor
  · rw [convex_measure_eq_lem_6218, ← convex_measure_eq_lem_5054, (hV X).1, ConvexMeasureNs1122.core_arithmetic_eq_lem_22466 o₂.symm k₂ k₂, matrix_linear_eq_lem_4162]
  · rw [convex_measure_eq_lem_6218, ← convex_measure_eq_lem_5054, (hV X).2, convex_measure_eq_lem_5090 (X.F _), convex_measure_eq_lem_5090 (X.H (absZmodDef_42 t)), ConvexMeasureNs1122.core_arithmetic_eq_lem_22466 o₁ k₁ k₁,
      matrix_linear_eq_lem_4162]
theorem Eqv.convex_measure_eq_lem_6218 (h : Eqv X Y) (s) : X.convex_measure_eq_lem_6218 s = Y.convex_measure_eq_lem_6218 s := by
  rw [ConvexMeasureNs34.convex_measure_eq_lem_6218, ConvexMeasureNs34.convex_measure_eq_lem_6218, h.F (matrix_linear_ne_zero_of_zmod_lem_20 s), h.H (matrix_linear_eq_of_zmod_lem_28 s)]
private theorem core_arithmetic_eq_lem_14476 (g : MatrixLinearNs2728 p) (t : ℝ≥0) (x : M.F) : a.convexMeasureDef_370 g (t • x) = t • a.convexMeasureDef_370 g x := convex_measure_eq_zero_lem_1064 _ _ t x
private theorem zmod_eq_lem_1178 (X : ConvexMeasureNs34 a) {m : ℕ} (hm : m ≠ 0) :
    a.convexMeasureDef_370 (primeDef_232 p 1 m) (X.convex_measure_eq_lem_6218 (0 : ZMod p)) = (1 / 2 : ℝ≥0) • (X.h m ⊞₂ X.f 0) ∧
      a.convexMeasureDef_370 (primeDef_232 p 1 m) (X.convex_measure_eq_lem_6218 OnePoint.infty) = (1 / 2 : ℝ≥0) • (X.f m ⊞₂ X.h 0) := by
  have zero : X.convex_measure_eq_lem_6218 (0 : ZMod p) = (1 / 2 : ℝ≥0) • (X.h 1 ⊞₂ X.f 0) := by
    change _ • (X.F (e p 0 + (0 : ZMod p) • e p 1) ⊞₂ X.H ((0 : ZMod p) • IsZmodEventuallyPred p 0 - IsZmodEventuallyPred p 1)) = _
    rw [convex_measure_eq_lem_5090, zero_smul, zero_smul, add_zero, zero_sub, ← neg_one_smul (ZMod p),
      X.convex_measure_ne_zero_lem_106 _ _ (neg_ne_zero.2 one_ne_zero)]
  have infty : X.convex_measure_eq_lem_6218 OnePoint.infty = (1 / 2 : ℝ≥0) • (X.f 1 ⊞₂ X.h 0) := rfl
  simp only [zero, infty, core_arithmetic_eq_lem_14476, core_arithmetic_eq_lem_24402, matrix_linear_eq_lem_11804, matrix_linear_eq_lem_8298, primeDef_232, matrix_linear_eq_lem_7648, zmod_eq_lem_754, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne zero_ne_one hm.symm, and_self]
theorem tendsto_zmod_eq_lem (X : ConvexMeasureNs34 a) (n : ℕ) :
    Tendsto (IsAbsPropPred60 fun l => a.convexMeasureDef_370 (primeDef_232 p 1 (l + n + 1)) (X.convex_measure_eq_lem_6218 (0 : ZMod p))) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.f 0)) ∧
    Tendsto (IsAbsPropPred60 fun l => a.convexMeasureDef_370 (primeDef_232 p 1 (l + n + 1)) (X.convex_measure_eq_lem_6218 OnePoint.infty)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.h 0)) := by
  have abs_le_lem_984 := fun l => (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_2146 (zmod_ne_lem_68 (l + n).succ_ne_zero.symm)).2.2
  have sums := X.matrix_linear_eq_lem_12440 (addRightEmbedding (n + 1))
  simp only [fun l => (X.zmod_eq_lem_1178 (l + n).succ_ne_zero).1, fun l => (X.zmod_eq_lem_1178 (l + n).succ_ne_zero).2]
  exact ⟨tendsto_eq_lem_604 X.matrix_linear_eq_lem_3368 (fun l => X.matrix_linear_eq_lem_3368.matrix_linear_eq_of_matrix_lem_4 (abs_le_lem_984 l).2) (fun k => (sums k).2) _,
    tendsto_eq_lem_604 X.matrix_linear_eq_lem_3368.symm (fun l => (X.matrix_linear_eq_lem_3368.matrix_linear_eq_of_matrix_lem_4 (abs_le_lem_984 l).1).symm) (fun k => (sums k).1) _⟩
end ConvexMeasureNs34

end PlacedTensorLiouville.MatrixLinearNs370
