module

public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureNs1212
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart31
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2
public import Proofs.TensorLiouville.MatrixLinearNs370UltraPolynomialRingsLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart60
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart45
import Proofs.ConvexMeasure.MatrixLinearNs370CardZmodEqPart4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
open Classical in
def zmodZmodDef_176 (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) : M.F :=
  convexMeasureDef_844 p (Finset.univ.map (linear_recurrence_le_lem p)) (fun v => z (Function.invFun (linear_recurrence_le_lem p) v)) t
def zmodDef_400 (z : OnePoint (ZMod p) → M.F) : ℝ := norm_integral_eq_of_measurable_lem (zmodZmodDef_176 z OnePoint.infty)
namespace ConvexMeasureNs34
def star (X : ConvexMeasureNs34 a) (l : ℝ≥0) (t : OnePoint K) : M.F := zmodZmodDef_176 (fun s => l • X.convex_measure_eq_lem_6218 s) t
def S (X : ConvexMeasureNs34 a) : ℝ := norm_integral_eq_of_measurable_lem (X.star 1 OnePoint.infty)
def ConvexMeasureNs1760 (X : ConvexMeasureNs34 a) : Prop :=
  norm_integral_eq_of_measurable_lem (X.star 1 OnePoint.infty) = (p - 1) * norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 OnePoint.infty)
def convexMeasureDef_654 (X : ConvexMeasureNs34 a) : M.F := zmodZmodDef_176 (fun s => X.F (absZmodDef_34 s)) OnePoint.infty
def matrixLinearDef_20 (X : ConvexMeasureNs34 a) : ℝ := norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 ^ 2
def abelian_heights_eq_lem_3072 (X L : ConvexMeasureNs34 a) : ℝ :=
  dist (((p : ℝ≥0) + 1) • X.convex_measure_eq_lem_6218 OnePoint.infty) ((2 : ℝ≥0) • L.convex_measure_eq_lem_6218 OnePoint.infty)
structure ConvexMeasureNs2172 (X P : ConvexMeasureNs34 a) : Prop where
  compat : ConvexMeasureNs92 X P
  injDef_56 : P.ConvexMeasureNs1760
  eq : X.S = abelian_heights_eq_lem_3072 X P
end ConvexMeasureNs34

section CombinatoricsGraphNs822
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem zmod_mem_lem_34 (s : OnePoint (ZMod p)) : Function.invFun (linear_recurrence_le_lem (K := K) p) (linear_recurrence_le_lem p s) = s :=
    Function.leftInverse_invFun (linear_recurrence_le_lem p).injective s

theorem card_sum_zmod_mem_lem : (Finset.univ.map (linear_recurrence_le_lem (K := K) p)).card = p + 1 := by rw [Finset.card_map,
    Finset.card_univ, card_zmod_eq_lem_24]

theorem sum_mem_lem_564 {A : Type*} [AddCommMonoid A] (f : OnePoint (ZMod p) → A) :
    ∑ v ∈ Finset.univ.map (linear_recurrence_le_lem (K := K) p), f (Function.invFun (linear_recurrence_le_lem p) v) = ∑ s, f s := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun s _ => by rw [zmod_mem_lem_34]

private theorem card_le_lem_372 : 3 ≤ (Finset.univ.map (linear_recurrence_le_lem (K := K) p)).card := by
  have := (Fact.out : p.Prime).two_le
  rw [card_sum_zmod_mem_lem]; omega

private theorem card_eq_lem_16 : ((Finset.univ.map (linear_recurrence_le_lem (K := K) p)).card : ℝ) - 2 = p - 1 := by
  rw [card_sum_zmod_mem_lem]; push_cast; ring

private theorem convex_measure_eq_of_zmod_lem_346 {z : OnePoint (ZMod p) → M.F} (ho : ∀ s t, s ≠ t → FilteredRingGrading.ConvexMeasureShiftNs (z s) (z t))
    {n : ℝ}
    (hn : ∀ s, norm_integral_eq_of_measurable_lem (z s) = n) : ConvexMeasureNs1026 (Finset.univ.map (linear_recurrence_le_lem p)) (fun v => z (Function.invFun (linear_recurrence_le_lem
        p) v)) n := ⟨by simpa [zmod_mem_lem_34] using ho, by simpa [zmod_mem_lem_34] using hn⟩

private theorem ConvexMeasureNs34.convex_measure_eq_lem_1630 (X : ConvexMeasureNs34 a) : ConvexMeasureNs1026 (Finset.univ.map (linear_recurrence_le_lem p))
    (fun v => X.convex_measure_eq_lem_6218 (Function.invFun (linear_recurrence_le_lem p) v)) (norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 OnePoint.infty)) := convex_measure_eq_of_zmod_lem_346 (fun _
        _ h => X.matrix_linear_eq_lem_6532 h) fun s => X.convex_measure_eq_lem_2204 s OnePoint.infty

end CombinatoricsGraphNs822
theorem convex_measure_eq_of_zmod_lem_628 (z : OnePoint (ZMod p) → M.F) :
    zmodDef_400 z = norm_integral_eq_of_measurable_lem (submoduleDef p (Finset.univ.map (linear_recurrence_le_lem p)) fun v => z (Function.invFun (linear_recurrence_le_lem p) v)) := (convex_measure_ne_lem_92
        p _ _ OnePoint.infty).symm

theorem convex_measure_eq_of_zmod_lem (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) (h : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) =
    ConvexMeasureNs826.matrixLinearDef_900 A)
    (z : OnePoint (ZMod p) → M.F) : zmodDef_400 (fun s => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h (z s)) = zmodDef_400 z := by
  simp only [zmodDef_400, zmodZmodDef_176]
  rw [convex_measure_prop_lem_1358]
  set x := convexMeasureDef_844 p (Finset.univ.map (linear_recurrence_le_lem (K := K) p)) (fun v => z (Function.invFun (linear_recurrence_le_lem p) v))
      OnePoint.infty
  exact (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ x x).2

theorem convex_measure_eq_of_zmod_lem_442 (γ : GL (Fin 2) (ZMod p)) (z : OnePoint (ZMod p) → M.F) : zmodDef_400 (fun s => z (γ • s)) =
    zmodDef_400 z := by
  classical
  set h_zmod_eq_hyp_30 := (γ⁻¹).map (algebraMap (ZMod p) K) with h_mem_hyp_154
  have hr : ∀ s, linear_recurrence_le_lem (K := K) p (γ⁻¹ • s) = h_zmod_eq_hyp_30 • linear_recurrence_le_lem p s := fun s => OnePoint.map_smul _ γ⁻¹ s
  have hN : (Finset.univ.map (linear_recurrence_le_lem (K := K) p)).image (h_zmod_eq_hyp_30 • ·) = Finset.univ.map (linear_recurrence_le_lem p) := by
    rw [Finset.map_eq_image, Finset.image_image]
    have e : ((h_zmod_eq_hyp_30 • ·) ∘ linear_recurrence_le_lem (K := K) p) = linear_recurrence_le_lem p ∘ (γ⁻¹ • ·) := funext fun s => (hr s).symm
    rw [e, ← Finset.image_image, Finset.image_univ_of_surjective (MulAction.surjective γ⁻¹)]
  simp only [zmodDef_400, zmodZmodDef_176]
  symm
  rw [← convex_measure_eq_lem_5206 p _ (fun v => z (Function.invFun (linear_recurrence_le_lem p) v)) OnePoint.infty h_zmod_eq_hyp_30,
    convex_measure_le_lem_3820 p _ _ (h_zmod_eq_hyp_30 • OnePoint.infty) OnePoint.infty, hN]
  refine congrArg norm_integral_eq_of_measurable_lem (convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_)
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  have e : h_zmod_eq_hyp_30⁻¹ • linear_recurrence_le_lem (K := K) p s = linear_recurrence_le_lem p (γ • s) := by
    rw [h_mem_hyp_154, ← map_inv, inv_inv]; exact (OnePoint.map_smul _ γ s).symm
  simp only [e, zmod_mem_lem_34]

theorem convex_measure_eq_of_zmod_lem_550 (z : OnePoint (ZMod p) → M.F) : zmodDef_400 (fun s => (p : ℝ≥0) • z s) = p * zmodDef_400 z := by
  have h := convex_measure_eq_of_zmod_lem_584 (p := p) (z := fun v => z (Function.invFun (linear_recurrence_le_lem p) v)) (s := OnePoint.infty)
    (C := Finset.univ) (e := 1)
  simp only [pow_one] at h
  simp only [zmodDef_400, zmodZmodDef_176]
  rw [convex_measure_le_lem_3820 p _ _ OnePoint.infty (matrix_linear_exists_of_poly_lem p 1 OnePoint.infty), h, convex_measure_eq_lem_6884, NNReal.coe_natCast]

theorem ConvexMeasureNs34.convex_measure_iff_lem_252 (X : ConvexMeasureNs34 a) : X.S = zmodDef_400 X.convex_measure_eq_lem_6218 := by simp only [S, star, zmodDef_400, _root_.one_smul]

theorem ConvexMeasureNs34.zmod_iff_lem_60 (X : ConvexMeasureNs34 a) : X.ConvexMeasureNs1760 ↔ X.S = (p - 1) * norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218
    OnePoint.infty) := Iff.rfl

variable [IsAlgClosed K]
theorem convex_measure_le_of_zmod_lem_152 (hM : M.mass_2 = 1) (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (z : OnePoint (ZMod p) → M.F) :
    zmodDef_400 z ≤ zmodDef_400 fun s => d.convexMeasureDef_370 (z s) := convex_measure_le_lem_4202 p _ _ _ d _

theorem sum_le_of_zmod_lem_38 (hM : M.mass_2 = 1) (z z' : OnePoint (ZMod p) → M.F) :
    zmodDef_400 z ≤ zmodDef_400 z' + ∑ s, dist (z s) (z' s) := by
  set A := convexMeasureDef_844 p (Finset.univ.map (linear_recurrence_le_lem (K := K) p)) (fun v => z (Function.invFun (linear_recurrence_le_lem p) v))
      OnePoint.infty
  set B := convexMeasureDef_844 p (Finset.univ.map (linear_recurrence_le_lem (K := K) p)) (fun v => z' (Function.invFun (linear_recurrence_le_lem p) v))
      OnePoint.infty
  have t : norm_integral_eq_of_measurable_lem A ≤ norm_integral_eq_of_measurable_lem B + dist A B := (dist_triangle A B 0).trans_eq (add_comm _ _)
  have l := sum_eq_zero_lem_60 p (Finset.univ.map (linear_recurrence_le_lem (K := K) p)) (fun v => z (Function.invFun (linear_recurrence_le_lem p) v))
    (fun v => z' (Function.invFun (linear_recurrence_le_lem p) v)) OnePoint.infty
  rw [sum_mem_lem_564 (fun s => dist (z s) (z' s))] at l
  simp only [zmodDef_400, zmodZmodDef_176]
  linarith

theorem convex_measure_le_of_zmod_lem_10 (hM : M.mass_2 = 1) (z : OnePoint (ZMod p) → M.F) {n t : ℝ} (hn : ∀ s, norm_integral_eq_of_measurable_lem
    (z s) ^ 2 = n)
    (ht : ∀ s s', s ≠ s' → tensorLiouvilleDef_126 (z s) (z s') = t) : zmodDef_400 z ^ 2 ≤ (p ^ 2 + 1) * n + 2 * p * t :=
        convex_measure_le_of_card_lem_6 (z := fun v => z (Function.invFun (linear_recurrence_le_lem p) v)) card_sum_zmod_mem_lem
    (Fact.out : p.Prime).pos (by simpa [zmod_mem_lem_34] using hn) (by simpa [zmod_mem_lem_34] using ht) _

theorem convex_measure_eq_of_sum_zmod_lem_2 (hM : M.mass_2 = 1) (z : OnePoint (ZMod p) → M.F) {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs
    n n')
    (hk : ∀ s, FilteredRingGrading.WittSubspacePointsNs4 n n' (z s)) (h0 : ∑ s, tensorLiouvilleDef_126 (z s) n = 0) :
    zmodDef_400 (fun s => z s ⊞₂ n) ^ 2 = zmodDef_400 z ^ 2 + (p + 1) ^ 2 * norm_integral_eq_of_measurable_lem n ^ 2 := by
  have hk' : ∀ v ∈ Finset.univ.map (linear_recurrence_le_lem (K := K) p), FilteredRingGrading.WittSubspacePointsNs4 n n' (z (Function.invFun (linear_recurrence_le_lem p)
      v)) :=
    fun v _ => hk _
  have e := sum_mem_lem_820 p _ _ OnePoint.infty h hk' fun _ => 1
  simp only [one_smul, Finset.sum_const, nsmul_eq_mul, mul_one, card_sum_zmod_mem_lem] at e
  have i0 := sum_mem_lem_1262 h hk' OnePoint.infty
  rw [sum_mem_lem_564 (fun s => tensorLiouvilleDef_126 (z s) n), h0] at i0
  simp only [zmodDef_400, zmodZmodDef_176]
  rw [e, convex_measure_le_lem_3988, convex_measure_eq_lem_5064, i0, convex_measure_eq_lem_6884]
  push_cast
  ring

theorem convex_measure_eq_zero_of_zmod_lem_52 (hM : M.mass_2 = 1) (z : OnePoint (ZMod p) → M.F) (ho : ∀ s t, s ≠ t → FilteredRingGrading.ConvexMeasureShiftNs (z s)
    (z t)) {n : ℝ}
    (hn : ∀ s, norm_integral_eq_of_measurable_lem (z s) = n) (h : (p - 1) * n ≤ zmodDef_400 z) : zmodDef_400 (fun s => (2 / ((p : ℝ≥0) + 1)) • z s)
        = 0 := by
  rw [convex_measure_eq_of_zmod_lem_628]
  refine (convex_measure_eq_of_zmod_lem_346 ho hn).convex_measure_eq_zero_of_card_lem card_le_lem_372 (by rw [card_eq_lem_16, ← convex_measure_eq_of_zmod_lem_628]; exact h)
      ?_
  rw [card_sum_zmod_mem_lem]; push_cast; field_simp

namespace ConvexMeasureNs34
variable {X Y Z L : ConvexMeasureNs34 a} (hM : M.mass_2 = 1)
include hM
theorem convex_measure_eq_lem_116 (X : ConvexMeasureNs34 a) (l : ℝ≥0) (t) : X.star l t = (l • X).star 1 t := by simp only
    [star, convex_measure_eq_lem_6080, _root_.one_smul]

theorem convex_measure_eq_lem_1792 (X : ConvexMeasureNs34 a) (l : ℝ≥0) (t) : norm_integral_eq_of_measurable_lem (X.star l t) = (l • X).S := by
  rw [convex_measure_eq_lem_116 hM, S, star, star, zmodZmodDef_176, zmodZmodDef_176, convex_measure_le_lem_3820 p _ _ t OnePoint.infty]

theorem Eqv.star (h : Eqv X Y) (l t) : X.star l t = Y.star l t := by simp only [ConvexMeasureNs34.star, h.convex_measure_eq_lem_6218]

theorem Eqv.S (h : Eqv X Y) : X.S = Y.S := by rw [ConvexMeasureNs34.S, ConvexMeasureNs34.S, Eqv.star hM h]

theorem convex_measure_eq_lem_6098 (i : ConvexMeasureNs142 a b) (X : ConvexMeasureNs34 a) (l t) : (X.convexMeasureDef_358 i).star l t = i.convexMeasureDef_370 (X.star l t)
    := by
  simp only [star, zmodZmodDef_176, matrix_zmod_exists_lem_12, ConvexMeasureNs142.convexMeasureDef_370, ← convex_measure_eq_zero_lem_1064]
  rw [convex_measure_prop_lem_1358]

theorem convex_measure_eq_lem_312 (i : ConvexMeasureNs142 a b) (X : ConvexMeasureNs34 a) : (X.convexMeasureDef_358 i).S = X.S := by
  rw [S, S, convex_measure_eq_lem_6098 hM]
  exact convex_measure_eq_lem_3402 i.hom (i.matrixLinearDef_900 Unit) _

theorem convex_measure_eq_lem_2634 (X : ConvexMeasureNs34 a) : X.det_sum_exists_lem.S = X.S := by
  obtain ⟨γ, hγ⟩ := matrix_zmod_exists_lem_16 (K := K) (p := p)
  rw [convex_measure_iff_lem_252, convex_measure_iff_lem_252, show X.det_sum_exists_lem.convex_measure_eq_lem_6218 = fun s => X.convex_measure_eq_lem_6218 (γ • s) from funext (hγ X), convex_measure_eq_of_zmod_lem_442]

theorem convex_measure_eq_lem_3828 (X : ConvexMeasureNs34 a) (ι) : (X.tensor_liouville_le_lem_2 ι).S = X.S := by
  obtain ⟨g, hg⟩ := convex_measure_eq_lem_592 (a := a) ι
  rw [convex_measure_iff_lem_252, convex_measure_iff_lem_252, show (X.tensor_liouville_le_lem_2 ι).convex_measure_eq_lem_6218 = fun s => a.convexMeasureDef_370 g (X.convex_measure_eq_lem_6218 s) from funext (hg X)]
  exact convex_measure_eq_of_zmod_lem _ _ _

theorem convex_measure_le_lem_1436 {d : ConvexMeasureNs552 a b} {X' : ConvexMeasureNs34 b} (h : d.CoreArithmeticNs3616 X X') : X.S ≤ X'.S := by
  rw [convex_measure_iff_lem_252, convex_measure_iff_lem_252, show X'.convex_measure_eq_lem_6218 = fun s => d.convexMeasureDef_370 (X.convex_measure_eq_lem_6218 s) from funext h.convex_measure_eq_lem_6218]
  exact convex_measure_le_of_zmod_lem_152 hM d.toConvexMeasureNs2184 X.convex_measure_eq_lem_6218

theorem convex_measure_eq_lem_6568 (X : ConvexMeasureNs34 a) : X.matrixLinearDef_20 = (p + 1) ^ 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 / 2 + X.S ^ 2 := by
  have e : X.convexMeasureDef_654 = zmodZmodDef_176 (fun s => X.convex_measure_eq_lem_6218 s ⊞₂ (1 / 2 : ℝ≥0) • X.V) OnePoint.infty := by
    rw [convexMeasureDef_654]; congr 1; funext s; exact (X.matrix_linear_eq_lem_5148 s).1.symm
  have key := convex_measure_eq_of_sum_zmod_lem_2 hM X.convex_measure_eq_lem_6218 (X.matrix_linear_ne_zero_lem_712.smul (1 / 2))
    (fun s => X.matrix_linear_ne_zero_lem_712.convex_measure_eq_lem_2440 ((matrix_linear_eq_lem_12230 X).matrix_linear_prop_lem_852 s).1 (1 / 2))
    (Finset.sum_eq_zero fun s _ => X.convex_measure_eq_zero_lem_288 s)
  rw [matrixLinearDef_20, e]
  change zmodDef_400 _ ^ 2 = _
  rw [key, ← convex_measure_iff_lem_252, convex_measure_eq_lem_6884, mul_pow, convex_measure_eq_zero_lem_660]
  push_cast
  ring

theorem convex_measure_le_lem_3748 (X : ConvexMeasureNs34 a) : X.S ≤ (p - 1) * norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 OnePoint.infty) := by
  rw [convex_measure_iff_lem_252, convex_measure_eq_of_zmod_lem_628, ← card_eq_lem_16 (K := K)]
  exact X.convex_measure_eq_lem_1630.core_arithmetic_le_lem_5470 (by have := card_le_lem_372 (K := K) (p := p); omega)

theorem convex_measure_le_lem_1004 (X Y : ConvexMeasureNs34 a) : X.S ≤ Y.S + (p + 1) * dist (X.convex_measure_eq_lem_6218 OnePoint.infty) (Y.convex_measure_eq_lem_6218
    OnePoint.infty) := by
  rw [convex_measure_iff_lem_252, convex_measure_iff_lem_252]
  refine (sum_le_of_zmod_lem_38 hM X.convex_measure_eq_lem_6218 Y.convex_measure_eq_lem_6218).trans_eq ?_
  rw [Finset.sum_congr rfl fun s _ => convex_measure_eq_lem_4040 X Y s OnePoint.infty, Finset.sum_const,
      Finset.card_univ,
    card_zmod_eq_lem_24, nsmul_eq_mul]
  push_cast
  ring

theorem convex_measure_eq_lem_3706 (X : ConvexMeasureNs34 a) : ((p : ℝ≥0) • X).S = p * X.S := by
  rw [convex_measure_iff_lem_252, convex_measure_iff_lem_252, ← convex_measure_eq_of_zmod_lem_550, show ((p : ℝ≥0) • X).convex_measure_eq_lem_6218 = fun s => (p : ℝ≥0) • X.convex_measure_eq_lem_6218 s from funext
      (convex_measure_eq_lem_6080 _ X)]

omit [IsAlgClosed K] hM in
theorem convex_measure_eq_lem_4760 (h : ConvexMeasureNs92 X L) : abelian_heights_eq_lem_3072 X L ^ 2 =
    ((p + 1) ^ 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 - 4 * (p + 1) * convex_measure_eq_lem_828 X L + 4 * norm_integral_eq_of_measurable_lem (L.f 0) ^ 2) / 2 := by
  rw [abelian_heights_eq_lem_3072, abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, convex_measure_le_lem_1476, mul_pow, mul_pow, convex_measure_eq_lem_1862, convex_measure_eq_lem_1862,
    h.convex_measure_eq_zero_lem_296]
  push_cast
  ring

theorem ConvexMeasureNs1760.convex_measure_eq_zero_lem_560 (h : L.ConvexMeasureNs1760) : ((2 / ((p : ℝ≥0) + 1)) • L).S = 0 := by
  rw [convex_measure_iff_lem_252, show ((2 / ((p : ℝ≥0) + 1)) • L).convex_measure_eq_lem_6218 = fun s => (2 / ((p : ℝ≥0) + 1)) • L.convex_measure_eq_lem_6218 s from
    funext (convex_measure_eq_lem_6080 _ L)]
  exact convex_measure_eq_zero_of_zmod_lem_52 hM L.convex_measure_eq_lem_6218 (fun _ _ hst => L.matrix_linear_eq_lem_6532 hst) (fun s => L.convex_measure_eq_lem_2204 s OnePoint.infty)
    (by rw [← convex_measure_iff_lem_252]; exact h.ge)

theorem convex_measure_le_lem_3124 (X : ConvexMeasureNs34 a) (h : L.ConvexMeasureNs1760) : X.S ≤ abelian_heights_eq_lem_3072 X L := by
  have hc : ((p : ℝ≥0) + 1) * (2 / ((p : ℝ≥0) + 1)) = 2 := by field_simp
  refine (convex_measure_le_lem_1004 hM X ((2 / ((p : ℝ≥0) + 1)) • L)).trans_eq ?_
  rw [h.convex_measure_eq_zero_lem_560 hM, zero_add, abelian_heights_eq_lem_3072, convex_measure_eq_lem_6080]
  conv_rhs => rw [← hc, ← _root_.smul_smul, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  push_cast
  rfl

omit [IsAlgClosed K] hM in
private theorem ConvexMeasureNs1760.convex_measure_ne_zero_lem_152 (h : X.ConvexMeasureNs1760) : ∃ w : CurveReduction p M, ConvexMeasureNs1108 (Finset.univ.map
    (linear_recurrence_le_lem p))
    (fun v => X.convex_measure_eq_lem_6218 (Function.invFun (linear_recurrence_le_lem p) v)) (norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 OnePoint.infty)) w :=
        X.convex_measure_eq_lem_1630.convex_measure_ne_zero_lem_152 card_le_lem_372
    (by rw [card_eq_lem_16, ← convex_measure_eq_of_zmod_lem_628, ← convex_measure_iff_lem_252]; exact h.ge)

theorem convex_measure_le_lem_1846 (h : (p - 1) * norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 OnePoint.infty) ≤ X.S) : X.ConvexMeasureNs1760 :=
    le_antisymm (convex_measure_le_lem_3748 hM X) h

theorem card_zmod_eq_lem_22 (h : (p - 1) ^ 2 * norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 OnePoint.infty) ^ 2 ≤ X.S ^ 2) :
    X.ConvexMeasureNs1760 := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine convex_measure_le_lem_1846 hM ((pow_le_pow_iff_left₀ ?_ (show 0 ≤ X.S from convex_measure_eq_zero_lem_728 _) two_ne_zero).1
    (by rw [mul_pow]; exact h))
  exact mul_nonneg (by linarith) (convex_measure_eq_zero_lem_728 _)

open Classical in
theorem ConvexMeasureNs1760.primeCardDef (h : X.ConvexMeasureNs1760) (T : Finset (OnePoint (ZMod p))) (hT : T.card = 3) (s) :
    convexMeasureDef_844 p (T.map (linear_recurrence_le_lem p)) (fun v => X.convex_measure_eq_lem_6218 (Function.invFun (linear_recurrence_le_lem p) v)) (linear_recurrence_le_lem p s) = X.convex_measure_eq_lem_6218 s := by
  obtain ⟨w, hw⟩ := h.convex_measure_ne_zero_lem_152
  have hT' : T.map (linear_recurrence_le_lem p) ⊆ Finset.univ.map (linear_recurrence_le_lem (K := K) p) := Finset.map_subset_map.2
      (Finset.subset_univ _)
  have hc : (T.map (linear_recurrence_le_lem (K := K) p)).card = 3 := by rw [Finset.card_map, hT]
  rw [← convex_measure_eq_lem_6696, (hw.mono hT').card_eq_lem_322 (X.convex_measure_eq_lem_1630.mono hT') (by omega), hc]
  have h1 : ((3 - 2 : ℕ) : ℝ≥0) = 1 := by norm_num
  rw [h1, _root_.one_smul, hw.convex_measure_eq_lem_120 (Finset.mem_map_of_mem _ (Finset.mem_univ s)) (X.convex_measure_eq_lem_2204 _ _),
      zmod_mem_lem_34]

theorem ConvexMeasureNs1760.congr (h : X.ConvexMeasureNs1760) (e : Eqv X Y) : Y.ConvexMeasureNs1760 := by
  unfold ConvexMeasureNs1760 at *
  rwa [← Eqv.star hM e, ← e.convex_measure_eq_lem_6218]

theorem convex_measure_iff_lem_272 : ((p : ℝ≥0) • X).ConvexMeasureNs1760 ↔ X.ConvexMeasureNs1760 := by
  rw [zmod_iff_lem_60, zmod_iff_lem_60, convex_measure_eq_lem_3706 hM, convex_measure_eq_lem_6080, convex_measure_eq_lem_6884, NNReal.coe_natCast,
    show ((p : ℝ) - 1) * (p * norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 OnePoint.infty)) = p * ((p - 1) * norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218
        OnePoint.infty)) by ring,
    mul_right_inj' (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]

theorem ConvexMeasureNs1760.convex_measure_ne_zero_lem_150 (h : X.ConvexMeasureNs1760) (n : ℤ) : (((p : ℝ≥0) ^ n) • X).ConvexMeasureNs1760 := by
  have hp : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, ConvexMeasureNs34.convex_measure_eq_lem_98]; exact h
  | succ k ih =>
    rw [zpow_add_one₀ hp, mul_comm, ← ConvexMeasureNs34.convex_measure_eq_lem_70]
    exact (convex_measure_iff_lem_272 hM).2 ih
  | pred k ih =>
    refine (convex_measure_iff_lem_272 hM).1 ?_
    rw [ConvexMeasureNs34.convex_measure_eq_lem_70, zpow_sub_one₀ hp, mul_comm, mul_assoc, inv_mul_cancel₀ hp, mul_one]
    exact ih

theorem tendsto_abs_lt_lem (X : ConvexMeasureNs34 a) : ((0 : ℝ≥0) • X).ConvexMeasureNs1760 := by
  rw [zmod_iff_lem_60, convex_measure_iff_lem_252, show ((0 : ℝ≥0) • X).convex_measure_eq_lem_6218 = fun _ => 0 from
    funext fun s => by rw [convex_measure_eq_lem_6080, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]]
  simp only [zmodDef_400, zmodZmodDef_176, sum_eq_zero_lem_204, convex_measure_iff_lem_362, mul_zero]

theorem ConvexMeasureNs1760.convex_measure_prop_of_tendsto_lem_14 {X : ℕ → ConvexMeasureNs34 a} (h : ∀ n, (X n).ConvexMeasureNs1760)
    (hf : Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0))) (hh : Tendsto (fun n => (X n).h 0) atTop
        (𝓝 (Y.h 0))) :
    Y.ConvexMeasureNs1760 := by
  have hd : Tendsto (fun n => dist ((X n).convex_measure_eq_lem_6218 OnePoint.infty) (Y.convex_measure_eq_lem_6218 OnePoint.infty)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => convex_measure_le_lem_928 _ _ _) (by
      simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1
          hh)).div_const 2)
  have hS : Tendsto (fun n => (X n).S) atTop (𝓝 Y.S) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using hd.const_mul ((p : ℝ) + 1)))
    have a₂ := convex_measure_le_lem_1004 hM Y (X n)
    rw [dist_comm] at a₂
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [convex_measure_le_lem_1004 hM (X n) Y]
  exact tendsto_nhds_unique hS ((((tendsto_iff_dist_tendsto_zero.2 hd).dist
      tendsto_const_nhds).const_mul
    ((p : ℝ) - 1)).congr fun n => (h n).symm)

theorem ConvexMeasureNs1760.convex_measure_prop_lem_1110 {d : ConvexMeasureNs552 a b} {X' : ConvexMeasureNs34 b} (h : X.ConvexMeasureNs1760) (hd : d.CoreArithmeticNs3616 X X') :
    X'.ConvexMeasureNs1760 := by
  refine convex_measure_le_lem_1846 (d.toConvexMeasureNs2184.mass_2.trans hM) ?_
  rw [hd.convex_measure_eq_lem_6218, ConvexMeasureNs552.convexMeasureDef_370, ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_6048]
  exact h.ge.trans (convex_measure_le_lem_1436 hM hd)

theorem convex_measure_iff_lem_208 (i : ConvexMeasureNs142 a b) : (X.convexMeasureDef_358 i).ConvexMeasureNs1760 ↔ X.ConvexMeasureNs1760 := by
  rw [zmod_iff_lem_60, zmod_iff_lem_60, convex_measure_eq_lem_312 hM, matrix_zmod_exists_lem_12, ConvexMeasureNs142.convexMeasureDef_370, convex_measure_eq_lem_3402 i.hom (i.matrixLinearDef_900 Unit)]

theorem ConvexMeasureNs1760.det_sum_exists_lem (h : X.ConvexMeasureNs1760) : X.det_sum_exists_lem.ConvexMeasureNs1760 := by
  obtain ⟨γ, hγ⟩ := matrix_zmod_exists_lem_16 (K := K) (p := p)
  rw [zmod_iff_lem_60, convex_measure_eq_lem_2634 hM, hγ, X.convex_measure_eq_lem_2204 (γ • OnePoint.infty) OnePoint.infty]
  exact h

theorem ConvexMeasureNs1760.tensor_liouville_le_lem_2 (h : X.ConvexMeasureNs1760) (ι) : (X.tensor_liouville_le_lem_2 ι).ConvexMeasureNs1760 := by
  obtain ⟨g, hg⟩ := convex_measure_eq_lem_592 (a := a) ι
  rw [zmod_iff_lem_60, convex_measure_eq_lem_3828 hM, hg, ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_3402 (a.hom g) (a.matrixLinearDef_900 g Unit)]
  exact h

omit [IsAlgClosed K] hM [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem ConvexMeasureNs1172.convex_measure_eq_lem_1862 (h : ConvexMeasureNs1172 X Y Z) (h0 : ConvexMeasureNs34.convex_measure_eq_lem_828 X Y = 0) (s) :
    norm_integral_eq_of_measurable_lem (Z.convex_measure_eq_lem_6218 s) ^ 2 = norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 s) ^ 2 + norm_integral_eq_of_measurable_lem (Y.convex_measure_eq_lem_6218 s) ^ 2 := by
  rw [h.convex_measure_eq_lem_6218, convex_measure_le_lem_3988, h.1.convex_measure_eq_zero_lem_98 h0 s s]
  ring

theorem ConvexMeasureNs1760.core_arithmetic_prop_lem_8 (h : ConvexMeasureNs1172 X Y Z) (h0 : convex_measure_eq_lem_828 X Y = 0) (hX : X.ConvexMeasureNs1760) (hY : Y.ConvexMeasureNs1760) :
    Z.ConvexMeasureNs1760 := by
  obtain ⟨h_eq_hyp_9278, h_ideal_mem_hyp_12⟩ := hX.convex_measure_ne_zero_lem_152
  obtain ⟨h_step_hyp_28614, h_step_hyp_24250⟩ := hY.convex_measure_ne_zero_lem_152
  refine card_zmod_eq_lem_22 hM ?_
  rw [ConvexMeasureNs1172.convex_measure_eq_lem_1862 h h0, convex_measure_iff_lem_252, convex_measure_eq_of_zmod_lem_628, ← card_eq_lem_16 (K := K)]
  simpa only [h.convex_measure_eq_lem_6218] using
    h_ideal_mem_hyp_12.card_le_lem_852 h_step_hyp_24250 X.convex_measure_eq_lem_1630 Y.convex_measure_eq_lem_1630 card_le_lem_372 fun _ _ _ _ => h.1.convex_measure_eq_zero_lem_98 h0 _ _

theorem ConvexMeasureNs1760.poly_tot_deg_mem_of_mvpoly_lem (h : ConvexMeasureNs1172 X Y Z) (h0 : convex_measure_eq_lem_828 X Y = 0) (IsConvexMeasureExistsPred82 : Z.ConvexMeasureNs1760) : X.ConvexMeasureNs1760 := by
  have key := card_le_lem_1108 (p := p) (z := fun v => X.convex_measure_eq_lem_6218 (Function.invFun (linear_recurrence_le_lem p) v)) hM
      Y.convex_measure_eq_lem_1630
    (by have := card_le_lem_372 (K := K) (p := p); omega) (fun _ _ _ _ => h.1.convex_measure_eq_zero_lem_98 h0 _ _)
        OnePoint.infty
  simp only [← h.convex_measure_eq_lem_6218, card_eq_lem_16] at key
  change zmodDef_400 Z.convex_measure_eq_lem_6218 ^ 2 ≤ zmodDef_400 X.convex_measure_eq_lem_6218 ^ 2 + _ at key
  rw [← convex_measure_iff_lem_252, ← convex_measure_iff_lem_252, (zmod_iff_lem_60 Z).1 IsConvexMeasureExistsPred82, mul_pow, ConvexMeasureNs1172.convex_measure_eq_lem_1862 h h0] at key
  exact card_zmod_eq_lem_22 hM (by linarith)

theorem convex_measure_eq_lem_3484 (h : (p ^ 2 + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 ≤ X.matrixLinearDef_20) : X.ConvexMeasureNs1760 := by
  refine card_zmod_eq_lem_22 hM ?_
  rw [convex_measure_eq_lem_6568 hM] at h
  rw [convex_measure_eq_lem_1862]
  nlinarith

theorem ConvexMeasureNs2172.convex_measure_prop_lem_1110 {d : ConvexMeasureNs552 a b} {P : ConvexMeasureNs34 a} {X' P' : ConvexMeasureNs34 b} (h : ConvexMeasureNs2172 X P) (hX :
    d.CoreArithmeticNs3616 X X')
    (hP : d.CoreArithmeticNs3616 P P') : ConvexMeasureNs2172 X' P' := by
  have hP' := h.injDef_56.convex_measure_prop_lem_1110 hM hP
  refine ⟨(hX.convex_measure_eq_lem_100 hP h.compat).1, hP', le_antisymm (convex_measure_le_lem_3124 (d.toConvexMeasureNs2184.mass_2.trans hM) X' hP')
      ?_⟩
  have hg : abelian_heights_eq_lem_3072 X' P' ≤ abelian_heights_eq_lem_3072 X P := by
    rw [abelian_heights_eq_lem_3072, abelian_heights_eq_lem_3072, hX.convex_measure_eq_lem_6218, hP.convex_measure_eq_lem_6218, ConvexMeasureNs552.convexMeasureDef_370, ConvexMeasureNs552.convexMeasureDef_370, ← ConvexMeasureNs826.ConvexMeasureNs2184.core_arithmetic_eq_lem_14476, ←
        ConvexMeasureNs826.ConvexMeasureNs2184.core_arithmetic_eq_lem_14476]
    exact (d.toConvexMeasureNs2184.convex_measure_le_lem_844.dist_le_mul _ _).trans_eq (by rw [NNReal.coe_one, one_mul])
  exact hg.trans (h.eq.symm.trans_le (convex_measure_le_lem_1436 hM hX))

end ConvexMeasureNs34

end PlacedTensorLiouville.MatrixLinearNs370
