module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart4
public import Proofs.MatrixLinear.MatrixLinearNs370ArtinGaloisStruct14Part2
import Proofs.MatrixLinear.MatrixLinearNs2060MatrixLinearEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs2060AbsEqZeroPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
import Proofs.CoreArithmetic.ConvexMeasureShiftNsWittSubspaceEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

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
def convex_measure_eq_lem_6218 (X : ConvexMeasureNs34 a) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (X.F (absZmodDef_34 s) ⊞₂ X.H
    (absZmodDef_42 s))
abbrev convex_measure_eq_lem_828 (X Y : ConvexMeasureNs34 a) : ℝ := tensorLiouvilleDef_126 (X.f 0) (Y.f 0)
def V (X : ConvexMeasureNs34 a) : M.F := X.f 0 ⊞₂ X.f 1
def V' (X : ConvexMeasureNs34 a) : M.F := X.h 0 ⊞₂ X.h 1
variable {X Y Z : ConvexMeasureNs34 a}

section CombinatoricsGraphNs704
open MatrixLinearNs2060
variable {u v : ArtinGaloisStruct14 p} {φ ψ : PolynomialRingsNs232 p}
private theorem matrix_linear_eq_lem_11804 (X : ConvexMeasureNs34 a) (g : MatrixLinearNs2728 p) (i : ℕ) : a.convexMeasureDef_370 g (X.f i) = X.F (g.1 (e p i)) :=
  X.prop_fld_178 g _ (matrix_linear_ne_zero_lem i)

private theorem matrix_linear_eq_lem_8298 (X : ConvexMeasureNs34 a) (g : MatrixLinearNs2728 p) (i : ℕ) : a.convexMeasureDef_370 g (X.h i) = X.H (IsAbsZmodEqPred2 g (IsZmodEventuallyPred p
    i)) :=
  X.prop_fld_2368 g _ (convex_measure_eq_lem_5268 i)

private structure ConvexMeasureNs1152 (a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M) (g : MatrixLinearNs2728 p) (u v : ArtinGaloisStruct14 p) (φ ψ : PolynomialRingsNs232 p) : Prop where
  f₀ : ∀ X : ConvexMeasureNs34 a, X.F u = a.convexMeasureDef_370 g (X.f 0)
  f₁ : ∀ X : ConvexMeasureNs34 a, X.F v = a.convexMeasureDef_370 g (X.f 1)
  h₀ : ∀ X : ConvexMeasureNs34 a, X.H φ = a.convexMeasureDef_370 g (X.h 0)
  h₁ : ∀ X : ConvexMeasureNs34 a, X.H ψ = a.convexMeasureDef_370 g (X.h 1)
private theorem polynomial_rings_exists_lem_268 (a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M) (h : MatrixLinearNs718 u v φ ψ) : ∃ g, ConvexMeasureNs1152 a g u v φ ψ := by
  have h₁ := inv_ne_zero h.val_fld_1588
  have h₂ := inv_ne_zero h.val_fld_186
  obtain ⟨g, matrixLinearDef_936, g1, h_step_hyp_38706, matrix_linear_exists_lem_712⟩ := MatrixLinearNs718.matrix_linear_eq_lem_2362 (u := u) (v := v) (φ := (φ u)⁻¹ • φ) (ψ := (ψ v)⁻¹ •
    ψ)
    ⟨h.integrable_eq_fld_4.smul h₁, h.integrable_eq_fld_2.smul h₂, by simp [h.val_fld_1588], by simp [h.val_fld_186], by simp [h.eq₁], by simp
      [h.eq₂]⟩
    (by simp [h.val_fld_1588]) (by simp [h.val_fld_186])
  exact ⟨g, ⟨fun X => by rw [matrix_linear_eq_lem_11804, matrixLinearDef_936], fun X => by rw [matrix_linear_eq_lem_11804, g1],
    fun X => by rw [matrix_linear_eq_lem_8298, h_step_hyp_38706, X.convex_measure_ne_zero_lem_106 _ _ h₁], fun X => by rw [matrix_linear_eq_lem_8298, matrix_linear_exists_lem_712, X.convex_measure_ne_zero_lem_106 _ _ h₂]⟩⟩

private theorem matrix_linear_eq_lem_2596 (g : MatrixLinearNs2728 p) (x y : M.F) : tensorLiouvilleDef_126 (a.convexMeasureDef_370 g x) (a.convexMeasureDef_370 g y) = tensorLiouvilleDef_126 x y :=
  convex_measure_eq_lem_2520 _ _ x y

private theorem matrix_linear_eq_lem_3596 (a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M) (hu : u ≠ 0) : ∃ g, ∀ X : ConvexMeasureNs34 a, X.F u = a.convexMeasureDef_370 g
    (X.f 0) := by
  obtain ⟨v, φ, ψ, fr⟩ := matrix_linear_exists_lem_878 hu
  obtain ⟨g, hg⟩ := polynomial_rings_exists_lem_268 a fr
  exact ⟨g, hg.f₀⟩

private theorem matrix_linear_eq_lem_10692 (a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M) (hφ : MatrixLinearNs2146 p φ) :
    ∃ g, ∀ X : ConvexMeasureNs34 a, X.H φ = a.convexMeasureDef_370 g (X.h 0) := by
  obtain ⟨u, v, ψ, fr⟩ := matrix_linear_exists_lem_1420 hφ
  obtain ⟨g, hg⟩ := polynomial_rings_exists_lem_268 a fr
  exact ⟨g, hg.h₀⟩

private theorem matrix_linear_eq_lem_13154 (a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M) (hφ : MatrixLinearNs2146 p φ) (h : φ u ≠ 0) :
    ∃ g, ∀ X : ConvexMeasureNs34 a, X.F u = a.convexMeasureDef_370 g (X.f 0) ∧ X.H φ = a.convexMeasureDef_370 g (X.h 0) := by
  obtain ⟨v, ψ, fr⟩ := matrix_linear_exists_lem_370 hφ h
  obtain ⟨g, hg⟩ := polynomial_rings_exists_lem_268 a fr
  exact ⟨g, fun X => ⟨hg.f₀ X, hg.h₀ X⟩⟩

end CombinatoricsGraphNs704
open MatrixLinearNs2060

theorem Eqv.F (h : Eqv X Y) {d} (hd : d ≠ 0) : X.F d = Y.F d := by
  obtain ⟨g, hg⟩ := matrix_linear_eq_lem_3596 a hd
  rw [hg X, hg Y, h.1]

theorem Eqv.H (h : Eqv X Y) {φ} (hφ : MatrixLinearNs2146 p φ) : X.H φ = Y.H φ := by
  obtain ⟨g, hg⟩ := matrix_linear_eq_lem_10692 a hφ
  rw [hg X, hg Y, h.2]

theorem matrix_linear_eq_zero_lem_88 (X : ConvexMeasureNs34 a) {d φ} (hφ : MatrixLinearNs2146 p φ) (h : φ d ≠ 0) : FilteredRingGrading.ConvexMeasureShiftNs (X.F d) (X.H φ) := by
  obtain ⟨g, hg⟩ := matrix_linear_eq_lem_13154 a hφ h
  rw [(hg X).1, (hg X).2]
  exact (convex_measure_eq_lem_2072 _ _).mpr X.matrix_linear_eq_lem_3368

theorem convex_measure_eq_zero_lem_364 (X : ConvexMeasureNs34 a) {d} (hd : d ≠ 0) : (X.F d).integrable_integral_eq_of_tendsto_lem = 0 := by
  obtain ⟨g, hg⟩ := matrix_linear_eq_lem_3596 a hd
  rw [hg X]
  exact (convex_measure_iff_lem_26 _ _ _).trans X.mean

theorem matrix_linear_eq_zero_lem_978 (X : ConvexMeasureNs34 a) {φ} (hφ : MatrixLinearNs2146 p φ) : (X.H φ).integrable_integral_eq_of_tendsto_lem = 0 := by
  obtain ⟨g, hg⟩ := matrix_linear_eq_lem_10692 a hφ
  rw [hg X]
  exact (convex_measure_iff_lem_26 _ _ _).trans (by rw [X.matrix_linear_eq_lem_3368.integrable_integral_eq_of_tendsto_lem, X.mean, neg_zero])

theorem matrix_linear_eq_lem_3124 (X : ConvexMeasureNs34 a) {d} (hd : d ≠ 0) : norm_integral_eq_of_measurable_lem (X.F d) = norm_integral_eq_of_measurable_lem (X.f 0) := by
  obtain ⟨g, hg⟩ := matrix_linear_eq_lem_3596 a hd
  rw [hg X]
  exact convex_measure_eq_lem_3402 _ _ _

theorem convex_measure_eq_lem_7316 (X : ConvexMeasureNs34 a) {φ} (hφ : MatrixLinearNs2146 p φ) : norm_integral_eq_of_measurable_lem (X.H φ) = norm_integral_eq_of_measurable_lem (X.f 0) := by
  obtain ⟨g, hg⟩ := matrix_linear_eq_lem_10692 a hφ
  rw [hg X]
  exact (convex_measure_eq_lem_3402 _ _ _).trans X.matrix_linear_eq_lem_3368.witt_subspace_eq_of_matrix_zmod_lem

private theorem matrix_linear_ne_zero_lem_732 (j : ℕ) : IsZmodEventuallyPred p j (e p j) ≠ 0 := (zmod_ne_lem_68 (Nat.succ_ne_self j).symm).val_fld_1588

private theorem matrix_linear_eq_zero_lem_1116 (X : ConvexMeasureNs34 a) (j : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (X.f j) (X.h j) := X.matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_5268 j)
    (matrix_linear_ne_zero_lem_732 j)

private theorem matrix_linear_eq_zero_lem_1640 (X : ConvexMeasureNs34 a) {i j : ℕ} (h : i ≠ j) :
    tensorLiouvilleDef_126 (X.F (e p i)) (X.F (e p j)) = 0 ∧ tensorLiouvilleDef_126 (X.H (IsZmodEventuallyPred p i)) (X.H (IsZmodEventuallyPred p j)) = 0 := by
  obtain ⟨g, hg⟩ := polynomial_rings_exists_lem_268 a (zmod_ne_lem_68 (p := p) h)
  rw [hg.f₀ X, hg.f₁ X, hg.h₀ X, hg.h₁ X, matrix_linear_eq_lem_2596, matrix_linear_eq_lem_2596]
  exact ⟨X.prop_fld_870, X.prop_fld_784⟩

private theorem matrix_linear_eq_zero_lem_590 (X : ConvexMeasureNs34 a) : tensorLiouvilleDef_126 (X.f 1) (X.h 0) = 0 := by
  obtain ⟨g, hg⟩ := polynomial_rings_exists_lem_268 a (zmod_ne_lem_68 one_ne_zero)
  rw [f, h, hg.f₀ X, hg.h₁ X, matrix_linear_eq_lem_2596]
  exact X.prop_fld_1788

theorem matrix_linear_eq_lem_12230 (X : ConvexMeasureNs34 a) : ConvexMeasureNs92 X X :=
  ⟨X.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640, X.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1652,
    (X.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 (by rw [convex_measure_eq_lem_500, X.prop_fld_870, matrix_linear_eq_zero_lem_590, add_zero]),
    (X.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 (by rw [convex_measure_eq_lem_500, X.prop_fld_1788, convex_measure_eq_lem_500, X.prop_fld_784, add_zero])⟩

private theorem ConvexMeasureNs92.matrix_linear_prop_lem_2146 (h : ConvexMeasureNs92 X Y) {u v φ ψ} (fr : MatrixLinearNs718 u v φ ψ) :
    FilteredRingGrading.WittSubspacePointsNs4 (Y.F u) (Y.H φ) (X.F u) ∧ FilteredRingGrading.WittSubspacePointsNs4 (Y.F u) (Y.H φ) (X.H φ) ∧
      FilteredRingGrading.WittSubspacePointsNs4 (Y.F u) (Y.H φ) (X.F v) ∧ FilteredRingGrading.WittSubspacePointsNs4 (Y.F u) (Y.H φ) (X.H ψ) := by
  obtain ⟨g, hg⟩ := polynomial_rings_exists_lem_268 a fr
  rw [hg.f₀ X, hg.f₀ Y, hg.h₀ X, hg.h₀ Y, hg.f₁ X, hg.h₁ X]
  exact ⟨(convex_measure_prop_lem_716 _ _).2 h.1, (convex_measure_prop_lem_716 _ _).2 h.2.1, (convex_measure_prop_lem_716 _ _).2 h.2.2.1, (convex_measure_prop_lem_716
    _ _).2 h.2.2.2⟩

theorem ConvexMeasureNs92.symm (h : ConvexMeasureNs92 X Y) : ConvexMeasureNs92 Y X := by
  have h' := h.matrix_linear_prop_lem_2146 (zmod_ne_lem_68 (p := p) (one_ne_zero (α := ℕ)))
  have k := convex_measure_prop_lem_638 X.matrix_linear_eq_lem_3368 Y.matrix_linear_eq_lem_3368 h.1 h.2.1
  have k' := convex_measure_prop_lem_638 X.matrix_linear_eq_lem_3368 (matrix_linear_eq_zero_lem_1116 Y 1) h'.2.2.1 h'.2.2.2
  exact ⟨k.1, k.2, k'.1, k'.2⟩

theorem ConvexMeasureNs92.congr {X' Y'} (h : ConvexMeasureNs92 X Y) (hX : Eqv X X') (hY : Eqv Y Y') : ConvexMeasureNs92 X' Y' := by
  have f1 : X'.f 1 = X.f 1 := (hX.F (matrix_linear_ne_zero_lem 1)).symm
  have h1 : X'.h 1 = X.h 1 := (hX.H (convex_measure_eq_lem_5268 1)).symm
  rw [ConvexMeasureNs92, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, ← hX.1, ← hX.2, ← hY.1, ← hY.2, f1, h1]
  exact h

theorem ConvexMeasureNs92.matrix_linear_prop_of_zmod_lem_18 (h : ConvexMeasureNs92 X Y) {d φ v} (hφ : MatrixLinearNs2146 p φ) (hd : φ d ≠ 0) (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) : FilteredRingGrading.WittSubspacePointsNs4 (Y.F d) (Y.H φ) (X.F v) := by
  rcases hf with hf | ⟨c, rfl⟩
  · obtain ⟨ψ, fr⟩ := matrix_linear_exists_lem_300 hφ hd core_arithmetic_eq_lem_15176 hf
    exact (h.matrix_linear_prop_lem_2146 fr).2.2.1
  · obtain ⟨w, ψ, fr⟩ := matrix_linear_exists_lem_370 hφ hd
    rw [X.convex_measure_eq_lem_2454 c d (by rintro rfl; exact core_arithmetic_eq_lem_15176 (zero_smul _ d))]
    exact (h.matrix_linear_prop_lem_2146 fr).1

theorem ConvexMeasureNs92.matrix_linear_prop_of_zmod_lem_30 (h : ConvexMeasureNs92 X Y) {d φ ψ} (hφ : MatrixLinearNs2146 p φ) (hd : φ d ≠ 0) (hψ : MatrixLinearNs2146 p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) : FilteredRingGrading.WittSubspacePointsNs4 (Y.F d) (Y.H φ) (X.H ψ) := by
  rcases hf with hf | ⟨c, rfl⟩
  · obtain ⟨v, fr⟩ := matrix_linear_exists_lem_848 hφ hd hψ hf
    exact (h.matrix_linear_prop_lem_2146 fr).2.2.2
  · obtain ⟨w, ψ, fr⟩ := matrix_linear_exists_lem_370 hφ hd
    rw [X.convex_measure_ne_zero_lem_106 c φ (by rintro rfl; exact hψ.1 (zero_smul _ φ))]
    exact (h.matrix_linear_prop_lem_2146 fr).2.1

theorem matrix_linear_eq_lem_12440 (X : ConvexMeasureNs34 a) (ι : ℕ ↪ ℕ) (n) :
    norm_integral_eq_of_measurable_lem (absDef_120 (fun i => X.f (ι i)) n) ^ 2 = norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 * n ∧
      norm_integral_eq_of_measurable_lem (absDef_120 (fun i => X.h (ι i)) n) ^ 2 = norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 * n := by
  have hi : ∀ {i k : ℕ}, i < k → ι k ≠ ι i := fun h => ι.injective.ne h.ne'
  exact ⟨core_arithmetic_eq_lem_20356 (x' := fun i => X.h (ι i)) (fun i => matrix_linear_eq_zero_lem_1116 X _) (fun i => X.matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_lem
    _))
      (fun i k hk => ⟨(matrix_linear_eq_zero_lem_1116 X _).matrix_linear_eq_of_matrix_lem_4 ((matrix_linear_eq_lem_12230 X).matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 _) (matrix_linear_ne_zero_lem_732 _) (matrix_linear_ne_zero_lem
        _)
        (.inl (zmod_ne_lem_68 (hi hk)).eq₁)), (matrix_linear_eq_zero_lem_1640 X (hi hk)).1⟩) n,
    core_arithmetic_eq_lem_20356 (x' := fun i => X.f (ι i)) (fun i => (matrix_linear_eq_zero_lem_1116 X _).symm) (fun i => X.convex_measure_eq_lem_7316
      (convex_measure_eq_lem_5268 _))
      (fun i k hk => ⟨(matrix_linear_eq_zero_lem_1116 X _).symm.matrix_linear_eq_of_matrix_lem_4 ((matrix_linear_eq_lem_12230 X).matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 _) (matrix_linear_ne_zero_lem_732 _)
        (convex_measure_eq_lem_5268 _) (.inl (zmod_ne_lem_68 (hi hk).symm).eq₁)).symm, (matrix_linear_eq_zero_lem_1640 X (hi hk)).2⟩) n⟩

private theorem matrix_linear_le_lem_2150 (X Y : ConvexMeasureNs34 a) : (tensorLiouvilleDef_126 (X.f 1) (Y.f 0) ≤ 0 ∧ tensorLiouvilleDef_126 (X.f 1) (Y.h 0) ≤ 0) ∧
    tensorLiouvilleDef_126 (X.h 1) (Y.f 0) ≤ 0 ∧ tensorLiouvilleDef_126 (X.h 1) (Y.h 0) ≤ 0 := by
  have mv := fun i : ℕ => polynomial_rings_exists_lem_268 a (zmod_ne_lem_68 (p := p) (j := matrixLinearDef_636 i) (Nat.succ_ne_zero i).symm)
  have b := matrix_linear_eq_lem_12440 X matrixLinearDef_636
  have go := fun (x : ℕ → M.F) ξ (hb : ∀ n : ℕ, norm_integral_eq_of_measurable_lem (absDef_120 x n) ^ 2 = norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 * n)
    (he : ∀ i, tensorLiouvilleDef_126 (x i) ξ = tensorLiouvilleDef_126 (x 0) ξ) => convex_measure_le_lem_2738 (fun n => (hb n).le) (fun i => (he
      i).ge)
  refine ⟨⟨go (X.f ∘ matrixLinearDef_636) _ (fun n => (b n).1) fun i => ?_, go (X.f ∘ matrixLinearDef_636) _ (fun n => (b n).1) fun
    i => ?_⟩,
    go (X.h ∘ matrixLinearDef_636) _ (fun n => (b n).2) fun i => ?_, go (X.h ∘ matrixLinearDef_636) _ (fun n => (b n).2) fun i =>
      ?_⟩ <;>
    obtain ⟨g, hg⟩ := mv i
  exacts [(congrArg₂ tensorLiouvilleDef_126 (hg.f₁ X) (hg.f₀ Y)).trans (matrix_linear_eq_lem_2596 g _ _),
    (congrArg₂ tensorLiouvilleDef_126 (hg.f₁ X) (hg.h₀ Y)).trans (matrix_linear_eq_lem_2596 g _ _),
    (congrArg₂ tensorLiouvilleDef_126 (hg.h₁ X) (hg.f₀ Y)).trans (matrix_linear_eq_lem_2596 g _ _),
    (congrArg₂ tensorLiouvilleDef_126 (hg.h₁ X) (hg.h₀ Y)).trans (matrix_linear_eq_lem_2596 g _ _)]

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
  obtain ⟨g, hg⟩ := polynomial_rings_exists_lem_268 a fr
  have linear_recurrence_eq_lem_486 := (X.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 h.symm.1
  have linear_recurrence_eq_lem_500 := (Y.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 h.1
  have linear_recurrence_eq_lem_320 := (Y.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 h.2.1
  have linear_recurrence_eq_lem_844 := (Y.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 h.2.2.1
  have linear_recurrence_eq_lem_372 := (Y.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 h.2.2.2
  have n := matrix_linear_le_lem_2150 X Y
  rw [convex_measure_eq_lem_500 (Y.f 0), convex_measure_eq_lem_500 (Y.f 0)] at linear_recurrence_eq_lem_486
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hg.f₀ X, hg.f₀ Y, hg.f₁ X, hg.h₀ X, hg.h₀ Y, hg.h₁ X, matrix_linear_eq_lem_2596, convex_measure_eq_lem_828] <;> linarith

theorem ConvexMeasureNs92.lin_indep_integral_zmod_eq_zero_lem_2 (h : ConvexMeasureNs92 X Y) {d} (hd : d ≠ 0) : tensorLiouvilleDef_126 (X.F d) (Y.F d) = convex_measure_eq_lem_828 X Y := by
  obtain ⟨v, φ, ψ, fr⟩ := matrix_linear_exists_lem_878 hd
  exact (h.mvpoly_poly_nat_deg_le_lem fr).coreArithmeticDef_2528

theorem ConvexMeasureNs92.lin_indep_integral_zmod_eq_zero_lem (h : ConvexMeasureNs92 X Y) {φ} (hφ : MatrixLinearNs2146 p φ) : tensorLiouvilleDef_126 (X.H φ) (Y.H φ) = convex_measure_eq_lem_828 X Y := by
  obtain ⟨u, v, ψ, fr⟩ := matrix_linear_exists_lem_1420 hφ
  exact (h.mvpoly_poly_nat_deg_le_lem fr).HH

theorem ConvexMeasureNs92.integral_eq_lem_466 (h : ConvexMeasureNs92 X Y) {d φ} (hφ : MatrixLinearNs2146 p φ) (hd : d ≠ 0) :
    tensorLiouvilleDef_126 (X.F d) (Y.H φ) = if φ d = 0 then 0 else -convex_measure_eq_lem_828 X Y := by
  split_ifs with h0
  · obtain ⟨u, ψ, fr⟩ := submodule_prime_zmod_exists_lem hφ hd h0
    exact (h.mvpoly_poly_nat_deg_le_lem fr).prop_fld_2372
  · obtain ⟨v, ψ, fr⟩ := matrix_linear_exists_lem_370 hφ h0
    exact (h.mvpoly_poly_nat_deg_le_lem fr).IsDiffExistsPred6

theorem ConvexMeasureNs92.matrix_linear_eq_zero_of_lin_indep_zmod_lem_2 (h : ConvexMeasureNs92 X Y) {u v} (huv : LinearIndependent (ZMod p) ![u, v]) :
    tensorLiouvilleDef_126 (X.F u) (Y.F v) = 0 := by
  obtain ⟨φ, ψ, fr, -⟩ := matrix_linear_exists_of_lin_indep_zmod_lem_2 huv
  exact (h.mvpoly_poly_nat_deg_le_lem fr.symm).prop_fld_1496

theorem ConvexMeasureNs92.matrix_linear_eq_zero_of_lin_indep_zmod_lem (h : ConvexMeasureNs92 X Y) {φ ψ} (hφ : MatrixLinearNs2146 p φ) (hψ : MatrixLinearNs2146 p ψ)
    (huv : LinearIndependent (ZMod p) ![φ, ψ]) : tensorLiouvilleDef_126 (X.H φ) (Y.H ψ) = 0 := by
  obtain ⟨u, v, fr, -⟩ := matrix_linear_exists_of_lin_indep_zmod_lem hφ hψ huv
  exact (h.mvpoly_poly_nat_deg_le_lem fr.symm).prop_fld_984

private theorem core_arithmetic_eq_lem_24402 (g : MatrixLinearNs2728 p) (x y : M.F) : a.convexMeasureDef_370 g (x ⊞₂ y) = a.convexMeasureDef_370 g x ⊞₂ a.convexMeasureDef_370 g y :=
  convex_measure_eq_lem_1150 _ _ x y

private theorem matrix_linear_eq_of_lin_indep_zmod_lem_8 (X : ConvexMeasureNs34 a) {u v : ArtinGaloisStruct14 p} (h : LinearIndependent (ZMod p) ![u, v]) :
    X.F (u + v) ⊞₂ X.F v = X.F u ⊞₂ X.F v := by
  obtain ⟨φ, ψ, fr, h₁, h₂⟩ := matrix_linear_exists_of_lin_indep_zmod_lem_2 h
  obtain ⟨g, rfl, rfl, -⟩ := fr.matrix_linear_eq_lem_2362 h₁ h₂
  rw [← map_add, ← X.prop_fld_178 g _ (by simpa [absZmodDef_34] using matrix_linear_ne_zero_of_zmod_lem_20 ((1 : ZMod p) : OnePoint (ZMod
    p))), ← matrix_linear_eq_lem_11804, ← matrix_linear_eq_lem_11804,
    ← core_arithmetic_eq_lem_24402, ← core_arithmetic_eq_lem_24402, X.convex_measure_eq_of_lin_indep_zmod_lem_2]

private theorem matrix_linear_eq_of_lin_indep_zmod_lem_14 (X : ConvexMeasureNs34 a) {φ ψ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hψ : MatrixLinearNs2146 p ψ)
    (h : LinearIndependent (ZMod p) ![φ, ψ]) : X.H (φ + ψ) ⊞₂ X.H ψ = X.H φ ⊞₂ X.H ψ := by
  obtain ⟨u, v, fr, h₁, h₂⟩ := matrix_linear_exists_of_lin_indep_zmod_lem hφ hψ h
  obtain ⟨g, -, -, rfl, rfl⟩ := fr.matrix_linear_eq_lem_2362 h₁ h₂
  rw [← LinearMap.add_comp, ← X.prop_fld_2368 g _ (by simpa [absZmodDef_42, add_comm] using
          (matrix_linear_eq_of_zmod_lem_28 ((-1 : ZMod p) : OnePoint           (ZMod p))).smul (neg_ne_zero.2 (one_ne_zero (α :=
      ZMod p)))),
    ← matrix_linear_eq_lem_8298, ← matrix_linear_eq_lem_8298, ← core_arithmetic_eq_lem_24402, ← core_arithmetic_eq_lem_24402, X.prop_fld_2308]

theorem matrix_linear_eq_of_lin_indep_submodule_lem_18 (X : ConvexMeasureNs34 a) {u v u' v'} (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.F u ⊞₂ X.F v = X.F u' ⊞₂ X.F v' :=
  matrix_linear_eq_of_lin_indep_submodule_lem_22 (P := ⊤) (B := fun u v => X.F u ⊞₂ X.F v) (fun _ _ => convex_measure_eq_lem_5090 _ _)
    (fun c u v hc => by simp only [X.convex_measure_eq_lem_2454 c u hc]) (fun _ _ _ _ h => X.matrix_linear_eq_of_lin_indep_zmod_lem_8 h) trivial trivial
      h hs

theorem matrix_linear_eq_of_lin_indep_submodule_lem_6 (X : ConvexMeasureNs34 a) {u v u' v'} (hu : MatrixLinearNs2146 p u) (core_arithmetic_eq_lem_15176 : MatrixLinearNs2146 p v)
    (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.H u ⊞₂ X.H v = X.H u' ⊞₂ X.H v' :=
  matrix_linear_eq_of_lin_indep_submodule_lem_22 (P := submoduleZmodPrimeDef p) (B := fun u v => X.H u ⊞₂ X.H v) (fun _ _ => convex_measure_eq_lem_5090 _ _)
    (fun c u v hc => by simp only [X.convex_measure_ne_zero_lem_106 c u hc])
    (fun _ hu _ core_arithmetic_eq_lem_15176 h => X.matrix_linear_eq_of_lin_indep_zmod_lem_14 ⟨fun h0 => h.ne_zero 0 (by simpa using h0), hu⟩
      ⟨fun h0 => h.ne_zero 1 (by simpa using h0), core_arithmetic_eq_lem_15176⟩ h) hu.2 core_arithmetic_eq_lem_15176.2 h hs

private theorem matrix_linear_prop_lem_1172 (X : ConvexMeasureNs34 a) {u v φ ψ} (fr : MatrixLinearNs718 u v φ ψ) :
    FilteredRingGrading.ConvexMeasureShiftNs (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) ∧ ∀ z, FilteredRingGrading.WittSubspacePointsNs4 (X.F u) (X.H φ) z → FilteredRingGrading.WittSubspacePointsNs4 (X.F
      v) (X.H ψ) z →
      FilteredRingGrading.WittSubspacePointsNs4 (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) z := by
  have k := (matrix_linear_eq_lem_12230 X).matrix_linear_prop_lem_2146 fr
  have o := X.matrix_linear_eq_zero_lem_88 fr.integrable_eq_fld_4 fr.val_fld_1588
  have o' := X.matrix_linear_eq_zero_lem_88 fr.integrable_eq_fld_2 fr.val_fld_186
  rw [convex_measure_eq_lem_5090 (X.F u), convex_measure_eq_lem_5090 (X.H φ)]
  exact ⟨o.box o' k.2.2.1 k.2.2.2, fun z hz hz' => o.core_arithmetic_prop_lem_1120 o' k.2.2.1 k.2.2.2 hz hz'⟩

theorem matrix_linear_ne_zero_lem_712 (X : ConvexMeasureNs34 a) : FilteredRingGrading.ConvexMeasureShiftNs X.V X.V' :=
  (matrix_linear_prop_lem_1172 X (zmod_ne_lem_68 zero_ne_one)).1

theorem matrix_linear_eq_zero_lem_1532 (X : ConvexMeasureNs34 a) {χ : PolynomialRingsNs232 p} (hχ : χ = 0 ∨ MatrixLinearNs2146 p χ) {S : M.Sub Unit}
    (h : ∀ v ψ, χ v = 0 → MatrixLinearNs2146 p ψ → ψ v ≠ 0 → FilteredRingGrading.ConvexMeasureShiftNs2 (X.F v) (X.H ψ) S) {v ψ} (core_arithmetic_eq_lem_15176 : χ v =
      0)
    (hψ : MatrixLinearNs2146 p ψ) (h' : ψ v ≠ 0) : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (X.F v) = 0 ∧ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (X.H ψ) = 0 :=
      by
  obtain ⟨N, hN⟩ := matrix_linear_eventually_of_zmod_lem hχ hψ h'
  have c : ∀ n ≥ N, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (X.F (e p n)) = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (X.F v) ∧
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (X.H (IsZmodEventuallyPred p n)) = -tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (X.F v) := by
    intro n hn
    obtain ⟨h_step_hyp_19392, ψ', hψ', hv', hn'⟩ := hN n hn
    have linear_recurrence_eq_lem_486 := h _ _ h_step_hyp_19392 hψ' hn'
    have linear_recurrence_eq_lem_500 := h _ _ core_arithmetic_eq_lem_15176 hψ' hv'
    have linear_recurrence_eq_lem_320 := h _ _ h_step_hyp_19392 (convex_measure_eq_lem_5268 n) (matrix_linear_ne_zero_lem_732 n)
    unfold FilteredRingGrading.ConvexMeasureShiftNs2 at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
    constructor <;> linarith
  let ι : ℕ ↪ ℕ := ⟨fun i => i + N, add_left_injective N⟩
  have b := matrix_linear_eq_lem_12440 X ι
  have l1 := convex_measure_le_lem_2738 (x := X.f ∘ ι) (ξ := FilteredRingGrading.propIndicator S) (t := tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (X.F v))
    (fun k => (b k).1.le) fun i => by rw [convex_measure_eq_lem_500 ((X.f ∘ ι) i)]; exact (c _ (Nat.le_add_left N
      i)).1.ge
  have sqrtNormIntegralDef := convex_measure_le_lem_2738 (x := X.h ∘ ι) (ξ := FilteredRingGrading.propIndicator S) (t := -tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (X.F v))
    (fun k => (b k).2.le) fun i => by rw [convex_measure_eq_lem_500 ((X.h ∘ ι) i)]; exact (c _ (Nat.le_add_left N
      i)).2.ge
  have k := h v ψ core_arithmetic_eq_lem_15176 hψ h'
  unfold FilteredRingGrading.ConvexMeasureShiftNs2 at k
  constructor <;> linarith

theorem matrix_linear_eq_lem_6532 (X : ConvexMeasureNs34 a) {s t} (h : s ≠ t) : FilteredRingGrading.ConvexMeasureShiftNs (X.convex_measure_eq_lem_6218 s) (X.convex_measure_eq_lem_6218 t) := by
  have fr := submodule_eq_of_zmod_lem h
  have k := (matrix_linear_eq_lem_12230 X).matrix_linear_prop_lem_2146 fr
  have o := (X.matrix_linear_eq_zero_lem_88 fr.integrable_eq_fld_4 fr.val_fld_1588).box (X.matrix_linear_eq_zero_lem_88 fr.integrable_eq_fld_2 fr.val_fld_186).symm k.2.2.2 k.2.2.1
  rw [convex_measure_eq_lem_5090 (X.H (absZmodDef_42 s))] at o
  exact o.smul _

private theorem ConvexMeasureNs92.matrix_linear_eq_lem_2098 (h : ConvexMeasureNs92 X Y) {u v φ ψ} (fr : MatrixLinearNs718 u v φ ψ) :
    tensorLiouvilleDef_126 (X.F u ⊞₂ X.H ψ) (Y.F u ⊞₂ Y.H ψ) = 2 * convex_measure_eq_lem_828 X Y ∧ tensorLiouvilleDef_126 (X.F u ⊞₂ X.H ψ) (Y.F v ⊞₂ Y.H φ) = -(2
      * convex_measure_eq_lem_828 X Y) := by
  have P : ∀ {x y z : M.F}, FilteredRingGrading.ConvexMeasureShiftNs x y → FilteredRingGrading.WittSubspacePointsNs4 y x z → ConvexMeasureNs1122 x y z := fun o k => o.matrix_linear_eq_of_matrix_lem_4 k.symm
  have h_card_subset_hyp_2 := (X.matrix_linear_eq_zero_lem_88 fr.integrable_eq_fld_2 fr.val_fld_186).symm
  have h_card_subset_hyp := (Y.matrix_linear_eq_zero_lem_88 fr.integrable_eq_fld_2 fr.val_fld_186).symm
  have h_eq_hyp_828 := (Y.matrix_linear_eq_zero_lem_88 fr.integrable_eq_fld_4 fr.val_fld_1588).symm
  have a1 := (matrix_linear_eq_lem_12230 X).matrix_linear_prop_lem_2146 fr.symm
  have a2 := h.symm.matrix_linear_prop_lem_2146 fr.symm
  have a3 := h.matrix_linear_prop_lem_2146 fr.symm
  have polynomial_rings_le_lem_1128 := (matrix_linear_eq_lem_12230 Y).matrix_linear_prop_lem_2146 fr.symm
  have mvpoly_poly_eq_lem_1986 := h.matrix_linear_prop_lem_2146 fr
  have polynomial_rings_eq_lem_4406 := (matrix_linear_eq_lem_12230 Y).matrix_linear_prop_lem_2146 fr
  have t := h.mvpoly_poly_nat_deg_le_lem fr
  have t' := h.mvpoly_poly_nat_deg_le_lem fr.symm
  rw [ConvexMeasureNs1122.core_arithmetic_le_lem_5946 h_card_subset_hyp_2 h_card_subset_hyp (P h_card_subset_hyp_2 a1.2.2.1) (P h_card_subset_hyp_2 a2.2.2.1) (P h_card_subset_hyp_2 a2.2.1) (P h_card_subset_hyp a3.2.2.1) (P h_card_subset_hyp
    polynomial_rings_le_lem_1128.2.2.1)
      (P h_card_subset_hyp a3.2.1),
    ConvexMeasureNs1122.core_arithmetic_le_lem_5946 h_card_subset_hyp_2 h_eq_hyp_828 (P h_card_subset_hyp_2 a1.2.2.1) (P h_card_subset_hyp_2 a2.1) (P h_card_subset_hyp_2 a2.2.2.2) (P h_eq_hyp_828 mvpoly_poly_eq_lem_1986.1) (P h_eq_hyp_828 polynomial_rings_eq_lem_4406.2.2.1)
      (P h_eq_hyp_828 mvpoly_poly_eq_lem_1986.2.2.2)]
  constructor <;> linarith [t.coreArithmeticDef_2528, t.prop_fld_92, t'.prop_fld_2372, t'.HH, t'.prop_fld_1496, t'.HF, t.IsDiffExistsPred6, t.prop_fld_984]

private theorem matrix_linear_eq_of_zmod_lem_102 (s : OnePoint (ZMod p)) : ∃ t, s ≠ t ∧ ∀ X : ConvexMeasureNs34 a,
    X.V = X.F (absZmodDef_34 s) ⊞₂ X.F (absZmodDef_34 t) ∧ X.V' = X.H (absZmodDef_42 t) ⊞₂ X.H (absZmodDef_42 s) := by
  have i := (zmod_ne_lem_68 (p := p) zero_ne_one).mvpoly_poly_val_le_lem
  have i' := (zmod_ne_lem_68 (p := p) zero_ne_one).indep'
  induction s using OnePoint.rec with
  | infty => exact ⟨(0 : ZMod p), OnePoint.infty_ne_coe 0, fun X =>
      ⟨X.matrix_linear_eq_of_lin_indep_submodule_lem_18 i ((submodule_zmod_eq_lem_8 0).trans (by rw [Set.pair_comm])),
        (X.matrix_linear_eq_of_lin_indep_submodule_lem_6 (convex_measure_eq_lem_5268 0) (convex_measure_eq_lem_5268 1) i' (submodule_zmod_eq_lem 0)).trans (convex_measure_eq_lem_5090 _ _)⟩⟩
  | coe c => exact ⟨OnePoint.infty, OnePoint.coe_ne_infty c, fun X =>
      ⟨X.matrix_linear_eq_of_lin_indep_submodule_lem_18 i (submodule_zmod_eq_lem_8 c), X.matrix_linear_eq_of_lin_indep_submodule_lem_6 (convex_measure_eq_lem_5268 0) (convex_measure_eq_lem_5268 1) i' (submodule_zmod_eq_lem c)⟩⟩

theorem ConvexMeasureNs92.matrix_linear_eq_lem_4708 (h : ConvexMeasureNs92 X Y) (s t) [Decidable (s = t)] :
    tensorLiouvilleDef_126 (X.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 t) = if s = t then convex_measure_eq_lem_828 X Y / 2 else -convex_measure_eq_lem_828 X Y / 2 := by
  rw [convex_measure_eq_lem_6218, convex_measure_eq_lem_6218, convex_measure_le_lem_1476]
  split_ifs with hst
  · subst hst
    obtain ⟨t', ht', -⟩ := matrix_linear_eq_of_zmod_lem_102 (a := a) s
    rw [(h.matrix_linear_eq_lem_2098 (submodule_eq_of_zmod_lem ht')).1]
    push_cast
    ring
  · rw [(h.matrix_linear_eq_lem_2098 (submodule_eq_of_zmod_lem hst)).2]
    push_cast
    ring

theorem ConvexMeasureNs92.matrix_linear_prop_lem_2008 (h : ConvexMeasureNs92 X Y) {s t} (hst : s ≠ t) :
    FilteredRingGrading.WittSubspacePointsNs4 (Y.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 t) (X.convex_measure_eq_lem_6218 s) ∧ FilteredRingGrading.WittSubspacePointsNs4 (Y.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 t) (X.convex_measure_eq_lem_6218 t) := by
  classical
  have o := Y.matrix_linear_eq_lem_6532 hst
  refine ⟨(o.polynomial_rings_iff_lem_330 _).2 ?_, (o.polynomial_rings_iff_lem_330 _).2 ?_⟩ <;> rw [h.matrix_linear_eq_lem_4708, h.matrix_linear_eq_lem_4708] <;>
    simp [hst, Ne.symm hst] <;> ring

theorem ConvexMeasureNs92.matrix_linear_prop_lem_852 (h : ConvexMeasureNs92 X Y) (s) : FilteredRingGrading.WittSubspacePointsNs4 Y.V Y.V' (X.convex_measure_eq_lem_6218 s) ∧
    FilteredRingGrading.WittSubspacePointsNs4 Y.V Y.V' (X.F (absZmodDef_34 s)) ∧ FilteredRingGrading.WittSubspacePointsNs4 Y.V Y.V' (X.H (absZmodDef_42 s)) := by
  obtain ⟨t, hst, hV⟩ := matrix_linear_eq_of_zmod_lem_102 (a := a) s
  have fr := submodule_eq_of_zmod_lem hst
  have k := h.matrix_linear_prop_lem_2146 fr
  have k' := h.matrix_linear_prop_lem_2146 fr.symm
  obtain ⟨o, ok⟩ := matrix_linear_prop_lem_1172 Y fr
  rw [(hV Y).1, (hV Y).2]
  have h_lt_hyp_1158 := ok _ k.1 k'.2.2.1
  have polynomialRingsDef_150 := ok _ k.2.2.2 k'.2.1
  exact ⟨o.convex_measure_eq_lem_3316 (o.convex_measure_eq_lem_6714 h_lt_hyp_1158 polynomialRingsDef_150) _, h_lt_hyp_1158, polynomialRingsDef_150⟩

private theorem matrix_linear_eq_lem_4162 (x : M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  have e := convex_measure_mem_lem_142 (1 : ℝ≥0) 1 x
  rw [one_smul] at e
  rw [e, smul_smul]
  norm_num

theorem matrix_linear_eq_lem_5148 (X : ConvexMeasureNs34 a) (s) : X.convex_measure_eq_lem_6218 s ⊞₂ (1 / 2 : ℝ≥0) • X.V = X.F (absZmodDef_34 s) ∧
    X.convex_measure_eq_lem_6218 s ⊞₂ (1 / 2 : ℝ≥0) • X.V' = X.H (absZmodDef_42 s) := by
  obtain ⟨t, hst, hV⟩ := matrix_linear_eq_of_zmod_lem_102 (a := a) s
  have fr := submodule_eq_of_zmod_lem hst
  have k := (matrix_linear_eq_lem_12230 X).matrix_linear_prop_lem_2146 fr
  have k' := (matrix_linear_eq_lem_12230 X).matrix_linear_prop_lem_2146 fr.symm
  have o := X.matrix_linear_eq_zero_lem_88 fr.integrable_eq_fld_4 fr.val_fld_1588
  have o' := (X.matrix_linear_eq_zero_lem_88 fr.integrable_eq_fld_2 fr.val_fld_186).symm
  rw [(hV X).1, (hV X).2, convex_measure_eq_lem_6218, ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054,
    ConvexMeasureNs1122.core_arithmetic_eq_lem_22466 o' (o'.matrix_linear_eq_of_matrix_lem_4 k'.2.2.1.symm) (o'.matrix_linear_eq_of_matrix_lem_4 k'.2.2.1.symm), convex_measure_eq_lem_5090 (X.F _) (X.H _),
    convex_measure_eq_lem_5090 (X.H (absZmodDef_42 t)), ConvexMeasureNs1122.core_arithmetic_eq_lem_22466 o (o.matrix_linear_eq_of_matrix_lem_4 k.2.2.2) (o.matrix_linear_eq_of_matrix_lem_4 k.2.2.2), matrix_linear_eq_lem_4162,
    matrix_linear_eq_lem_4162]
  exact ⟨rfl, rfl⟩

theorem Eqv.convex_measure_eq_lem_6218 (h : Eqv X Y) (s) : X.convex_measure_eq_lem_6218 s = Y.convex_measure_eq_lem_6218 s := by
  rw [ConvexMeasureNs34.convex_measure_eq_lem_6218, ConvexMeasureNs34.convex_measure_eq_lem_6218, h.F (matrix_linear_ne_zero_of_zmod_lem_20 s), h.H (matrix_linear_eq_of_zmod_lem_28 s)]

private theorem core_arithmetic_eq_lem_14476 (g : MatrixLinearNs2728 p) (t : ℝ≥0) (x : M.F) : a.convexMeasureDef_370 g (t • x) = t • a.convexMeasureDef_370 g x :=
  convex_measure_eq_zero_lem_1064 _ _ t x

private theorem zmod_eq_lem_1178 (X : ConvexMeasureNs34 a) (m : ℕ) :
    a.convexMeasureDef_370 (primeDef_232 p 1 (m + 1)) (X.convex_measure_eq_lem_6218 (0 : ZMod p)) = (1 / 2 : ℝ≥0) • (X.h (m + 1) ⊞₂ X.f 0) ∧
      a.convexMeasureDef_370 (primeDef_232 p 1 (m + 1)) (X.convex_measure_eq_lem_6218 OnePoint.infty) = (1 / 2 : ℝ≥0) • (X.f (m + 1) ⊞₂ X.h 0) :=
        by
  have s0 : (primeDef_232 p 1 (m + 1)).1 (e p 0) = e p 0 := by
    simp [primeDef_232, IsMatrixLinearEventuallyPred18, e, Equiv.swap_apply_of_ne_of_ne zero_ne_one (Nat.succ_ne_zero m).symm]
  have s1 : (primeDef_232 p 1 (m + 1)).1 (e p 1) = e p (m + 1) := by simp [primeDef_232, IsMatrixLinearEventuallyPred18, e]
  have t0 : IsAbsZmodEqPred2 (primeDef_232 p 1 (m + 1)) (IsZmodEventuallyPred p 0) = IsZmodEventuallyPred p 0 := by
    ext v
    simp [primeDef_232, IsMatrixLinearEventuallyPred18, IsZmodEventuallyPred, Finsupp.single_apply, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_of_ne_of_ne zero_ne_one (Nat.succ_ne_zero m).symm]
  have t1 : IsAbsZmodEqPred2 (primeDef_232 p 1 (m + 1)) (IsZmodEventuallyPred p 1) = IsZmodEventuallyPred p (m + 1) := by
    ext v
    simp [primeDef_232, IsMatrixLinearEventuallyPred18, IsZmodEventuallyPred, Finsupp.single_apply, Equiv.swap_apply_eq_iff]
  have v0 : X.F (absZmodDef_34 ((0 : ZMod p) : OnePoint (ZMod p))) = X.f 0 := by simp [absZmodDef_34]
  have linear_recurrence_eq_lem_96 : X.H (absZmodDef_42 ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
    rw [show absZmodDef_42 ((0 : ZMod p) : OnePoint (ZMod p)) = (-1 : ZMod p) • IsZmodEventuallyPred p 1 by simp [absZmodDef_42]]
    exact X.convex_measure_ne_zero_lem_106 _ _ (neg_ne_zero.mpr one_ne_zero)
  have IsIdealIffPred14 : X.F (absZmodDef_34 (OnePoint.infty : OnePoint (ZMod p))) = X.f 1 := rfl
  have artin_galois_mem_lem_526 : X.H (absZmodDef_42 (OnePoint.infty : OnePoint (ZMod p))) = X.h 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [convex_measure_eq_lem_6218, core_arithmetic_eq_lem_14476, core_arithmetic_eq_lem_24402, v0, linear_recurrence_eq_lem_96, matrix_linear_eq_lem_11804, matrix_linear_eq_lem_8298, s0, t1, convex_measure_eq_lem_5090]
  · rw [convex_measure_eq_lem_6218, core_arithmetic_eq_lem_14476, core_arithmetic_eq_lem_24402, IsIdealIffPred14, artin_galois_mem_lem_526, matrix_linear_eq_lem_11804, matrix_linear_eq_lem_8298, s1, t0]

theorem tendsto_zmod_eq_lem (X : ConvexMeasureNs34 a) (n : ℕ) :
    Tendsto (IsAbsPropPred60 fun l => a.convexMeasureDef_370 (primeDef_232 p 1 (l + n + 1)) (X.convex_measure_eq_lem_6218 (0 : ZMod p))) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.f 0)) ∧
    Tendsto (IsAbsPropPred60 fun l => a.convexMeasureDef_370 (primeDef_232 p 1 (l + n + 1)) (X.convex_measure_eq_lem_6218 OnePoint.infty)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.h 0)) := by
  let ι : ℕ ↪ ℕ := ⟨fun l => l + n + 1, fun i j h => by simpa using h⟩
  have coeff_ne_zero_of_val_lem : ∀ l, ι l ≠ 0 := fun l => Nat.succ_ne_zero _
  simp only [zmod_eq_lem_1178]
  have b := matrix_linear_eq_lem_12440 X ι
  exact ⟨tendsto_eq_lem_604 X.matrix_linear_eq_lem_3368 (fun i => X.matrix_linear_eq_lem_3368.matrix_linear_eq_of_matrix_lem_4 ((matrix_linear_eq_lem_12230 X).matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 0)
    (matrix_linear_ne_zero_lem_732 0)
      (convex_measure_eq_lem_5268 _) (.inl (zmod_ne_lem_68 (coeff_ne_zero_of_val_lem i)).eq₁))) (fun k => (b k).2) _,
    tendsto_eq_lem_604 X.matrix_linear_eq_lem_3368.symm (fun i => X.matrix_linear_eq_lem_3368.symm.matrix_linear_eq_of_matrix_lem_4 ((matrix_linear_eq_lem_12230 X).matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268
      0)
      (matrix_linear_ne_zero_lem_732 0) (matrix_linear_ne_zero_lem _) (.inl (zmod_ne_lem_68 (coeff_ne_zero_of_val_lem i).symm).eq₁)).symm) (fun k => (b k).1) _⟩

end ConvexMeasureNs34

end PlacedTensorLiouville.MatrixLinearNs370
