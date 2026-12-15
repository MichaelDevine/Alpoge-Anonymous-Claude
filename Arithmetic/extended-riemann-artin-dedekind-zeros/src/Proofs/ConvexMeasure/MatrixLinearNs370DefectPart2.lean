module

public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodZmod176Part2
public import Proofs.TensorLiouville.MatrixLinearNs370CoreArithmeticNs236Part2
import Proofs.MatrixLinear.ConvexMeasureNs1874ActionConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureHomNsHomConvexMeasureEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {a₂ : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
open ConvexMeasureNs34
def defect (x x' z : M.F) : ℝ := -(tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z x')
structure TensorLiouvilleUltraNs (X : ConvexMeasureNs34 a) (ε : ℝ) where
  H : ArtinGaloisStruct14 p → M.F
  prop_fld_2368 : ∀ (g : MatrixLinearNs2728 p) j, j ≠ 0 → a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) (H j) = H (g.1 j)
  convex_measure_ne_zero_lem_106 : ∀ (c : ZMod p) j, c ≠ 0 → H (c • j) = H j
  tail : ∀ A, dist (H (e p 0)) ((H (e p 0)).convex_measure_le_lem_8 A) ≤ dist X.convexMeasureDef_654 (X.convexMeasureDef_654.convex_measure_le_lem_8 A) + ε
  norm : |norm_integral_eq_of_measurable_lem (H (e p 0)) - norm_integral_eq_of_measurable_lem X.convexMeasureDef_654| ≤ ε
  mean : |(H (e p 0)).integrable_integral_eq_of_tendsto_lem| ≤ ε
  abs_le_lem_984 : ∀ i ≤ 2, defect (X.f i) (X.h i) (H (e p 0)) ≤ ε
  abs_le_fld : |tensorLiouvilleDef_126 (H (e p 0)) (X.f 0) + tensorLiouvilleDef_126 (H (e p 0)) (X.f 1) - (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2| ≤ ε
  CombinatoricsGraphNs350 : (p ^ 2 + p + 1) * (X.matrixLinearDef_20 - p * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2) ≤
    zmodDef_400 (fun s => H (absZmodDef_34 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 + ε
namespace TensorLiouvilleUltraNs
variable {X : ConvexMeasureNs34 a} {ε : ℝ} (Φ : TensorLiouvilleUltraNs X ε)
abbrev H₀ : M.F := Φ.H (e p 0)
def b : M.F := ArtinGaloisStruct2 fun n => Φ.H (e p n)
def matrixLinearDef_486 : M.F := Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.h 0
def sig : M.F := Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V'
def g : ℝ := tensorLiouvilleDef_126 Φ.H₀ (X.f 0) - (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 / 2
def ConvexMeasureNs1696 (G : ConvexMeasureNs34 a) (η : ℝ) : Prop := ∀ i ≤ 2, defect (G.f i) (G.h i) Φ.H₀ ≤ η
def MatrixLinearProductsNs (η : ℝ) (Z : M.F) : Prop :=
  X.IsMatrixLinearEqPred1266 0 Z → ∑ s, tensorLiouvilleDef_126 (X.F (absZmodDef_34 s)) Z - η * norm_integral_eq_of_measurable_lem Z ≤ tensorLiouvilleDef_126 Φ.H₀ Z
def ConvexMeasureNs106 (η : ℝ) (Y : ConvexMeasureNs34 a) : Prop :=
  X.IsMatrixLinearEqPred1266 0 (Y.f 0) → Y.matrixLinearDef_20 ≤ X.matrixLinearDef_20 + 2 * (p + 1) * tensorLiouvilleDef_126 Φ.H₀ (Y.f 0 ⊞₂ X.h 0) +
    2 * ((p + 1) * norm_integral_eq_of_measurable_lem (Y.f 0 ⊞₂ X.h 0)) ^ 2 + η * (1 + norm_integral_eq_of_measurable_lem (Y.f 0 ⊞₂ X.h 0)) ^ 2
def CoreArithmeticNs50 (η : ℝ) : Prop :=
  ∀ (N : ConvexMeasureNs826.{0} K) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app ι A) = ConvexMeasureNs826.matrixLinearDef_900 A) (n n' : N.F),
    FilteredRingGrading.ConvexMeasureShiftNs n n' →
    (∀ x, FilteredRingGrading.WittSubspacePointsNs4 n n' (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) x)) →
    ∑ s, tensorLiouvilleDef_126 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) (X.F (absZmodDef_34 s))) n - η * norm_integral_eq_of_measurable_lem n ≤
      tensorLiouvilleDef_126 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) Φ.H₀) n
theorem convex_measure_eq_lem_6174 : ConvexMeasureConeNs8 fun n => Φ.H (e p n) := fun i j =>
  ⟨a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 (primeDef_232 p i j)), convex_measure_eq_lem_5174 _ _, convex_measure_eq_zero_lem_1064 _ _, fun n =>
    (Φ.prop_fld_2368 _ _ (matrix_linear_ne_zero_lem n)).trans (congrArg Φ.H (matrix_linear_eq_lem_7648 _ _ n))⟩
theorem convex_measure_eq_lem_6812 (g : MatrixLinearNs2728 p) : a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) Φ.b = Φ.b := by
  refine Φ.convex_measure_eq_lem_6174.convex_measure_eq_lem_230 (convex_measure_eq_lem_5174 _ _) ?_
  filter_upwards [g.2] with n hn
  rw [Φ.prop_fld_2368 _ _ (matrix_linear_ne_zero_lem n), hn]
theorem convex_measure_exists_lem_472 (g : MatrixLinearNs2728 p) : a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) Φ.matrixLinearDef_486 = Φ.matrixLinearDef_486 := by
  have hl : a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) (X.h 0) = X.h 0 :=
    (X.prop_fld_2368 _ _ (convex_measure_eq_lem_5268 0)).trans (congrArg X.H (matrix_linear_eq_lem_11004 matrixLinearDef_636 g (by simp)))
  change ConvexMeasureNs826.matrix_linear_prop_lem_2170 _ _ (_ ⊞₂ _) = _
  rw [convex_measure_eq_lem_1150, convex_measure_eq_zero_lem_1064]
  exact congrArg₂ (· ⊞₂ ·) (Φ.convex_measure_eq_lem_6812 g) (congrArg _ hl)

variable [IsAlgClosed K] (hM : M.mass_2 = 1)
open ConvexMeasureHomNs
include hM in
theorem convex_measure_eq_lem_2872 (i : ConvexMeasureNs142 a a₂) :
    ∃ Φ' : TensorLiouvilleUltraNs (X.convexMeasureDef_358 i) ε, ∀ j, Φ'.H j = i.convexMeasureDef_370 (Φ.H j) := by
  refine ⟨⟨fun j => i.convexMeasureDef_370 (Φ.H j), fun g j hj => by rw [← i.convex_measure_eq_lem_6662, Φ.prop_fld_2368 g j hj],
    fun c j hc => congrArg i.convexMeasureDef_370 (Φ.convex_measure_ne_zero_lem_106 c j hc), fun A => ?_, ?_, ?_, fun k hk => ?_, ?_, ?_⟩,
    fun _ => rfl⟩
  · rw [convex_measure_eq_lem_2834, prime_zmod_eq_lem_6, prime_zmod_eq_lem_6]; exact Φ.tail A
  · rw [convex_measure_eq_lem_2834, convex_measure_eq_lem_1536, convex_measure_eq_lem_1536]; exact Φ.norm
  · rw [convex_measure_eq_lem_3898]; exact Φ.mean
  · simpa only [defect, ConvexMeasureNs34.f, ConvexMeasureNs34.h, convex_measure_eq_lem_7578, convex_measure_eq_lem_6004, convex_measure_eq_lem_1532] using Φ.abs_le_lem_984 k hk
  · simpa only [ConvexMeasureNs34.f, convex_measure_eq_lem_7578, convex_measure_eq_lem_1532, convex_measure_eq_lem_1536] using Φ.abs_le_fld
  · simpa only [zmod_eq_lem_676, ConvexMeasureNs34.f, ConvexMeasureNs34.h, convex_measure_eq_lem_7578, convex_measure_eq_lem_6004, convex_measure_eq_lem_1536, ← artin_galois_eq_zero_of_mvpoly_poly_lem_26, ← convex_measure_eq_lem_1314,
      convex_measure_eq_lem_2740] using Φ.CombinatoricsGraphNs350
def map (i : ConvexMeasureNs142 a a₂) : TensorLiouvilleUltraNs (X.convexMeasureDef_358 i) ε := (Φ.convex_measure_eq_lem_2872 hM i).choose
theorem convex_measure_eq_lem_110 (i : ConvexMeasureNs142 a a₂) (j) : (Φ.map hM i).H j = i.convexMeasureDef_370 (Φ.H j) :=
  (Φ.convex_measure_eq_lem_2872 hM i).choose_spec j
theorem convex_measure_eq_lem_902 (i : ConvexMeasureNs142 a a₂) : (Φ.map hM i).b = i.convexMeasureDef_370 Φ.b := by
  simp only [TensorLiouvilleUltraNs.b, convex_measure_eq_lem_110]
  exact (Φ.convex_measure_eq_lem_6174.tendsto_eq_lem_226 (convex_measure_eq_lem_4708 i)).symm
theorem convex_measure_eq_lem_6626 (i : ConvexMeasureNs142 a a₂) : (Φ.map hM i).matrixLinearDef_486 = i.convexMeasureDef_370 Φ.matrixLinearDef_486 := by
  rw [TensorLiouvilleUltraNs.matrixLinearDef_486, TensorLiouvilleUltraNs.matrixLinearDef_486, convex_measure_eq_lem_902, convex_measure_eq_lem_1314, artin_galois_eq_zero_of_mvpoly_poly_lem_26]; rfl
theorem convex_measure_eq_lem_454 (i : ConvexMeasureNs142 a a₂) : (Φ.map hM i).sig = i.convexMeasureDef_370 Φ.sig := by
  rw [TensorLiouvilleUltraNs.sig, TensorLiouvilleUltraNs.sig, TensorLiouvilleUltraNs.H₀, TensorLiouvilleUltraNs.H₀, convex_measure_eq_lem_110, convex_measure_eq_lem_658, convex_measure_eq_lem_1314, artin_galois_eq_zero_of_mvpoly_poly_lem_26]
theorem convex_measure_eq_lem_1980 (i : ConvexMeasureNs142 a a₂) {G η} (h : Φ.ConvexMeasureNs1696 G η) :
    (Φ.map hM i).ConvexMeasureNs1696 (G.convexMeasureDef_358 i) η := fun k hk => by
  simpa only [defect, TensorLiouvilleUltraNs.H₀, convex_measure_eq_lem_110, ConvexMeasureNs34.f, ConvexMeasureNs34.h, convex_measure_eq_lem_7578, convex_measure_eq_lem_6004, convex_measure_eq_lem_1532] using h k hk

end TensorLiouvilleUltraNs
def TensorLiouvilleUltraNs.CoreArithmeticNs3170 {X : ConvexMeasureNs34 a₂} (Φ : TensorLiouvilleUltraNs X 0) (i : ConvexMeasureNs142 a a₂) : Prop :=
  (∀ Z, Φ.MatrixLinearProductsNs 0 (i.convexMeasureDef_370 Z)) ∧ ∀ Y : ConvexMeasureNs34 a, Φ.ConvexMeasureNs106 0 (Y.convexMeasureDef_358 i)

end PlacedTensorLiouville.MatrixLinearNs370
