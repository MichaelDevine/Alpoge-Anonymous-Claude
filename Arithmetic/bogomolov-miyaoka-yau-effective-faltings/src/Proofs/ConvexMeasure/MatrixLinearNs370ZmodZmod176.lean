module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1212
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart9
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReduction
public import Proofs.TensorLiouville.MatrixLinearNs370UltraSumLe942
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart12
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart19
import Proofs.ConvexMeasure.MatrixLinearNs370CardZmodEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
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
theorem card_sum_zmod_mem_lem : (Finset.univ.map (linear_recurrence_le_lem (K := K) p)).card = p + 1 := by
  rw [Finset.card_map, Finset.card_univ, card_zmod_eq_lem_24]
theorem sum_mem_lem_564 {A : Type*} [AddCommMonoid A] (f : OnePoint (ZMod p) → A) :
    ∑ v ∈ Finset.univ.map (linear_recurrence_le_lem (K := K) p), f (Function.invFun (linear_recurrence_le_lem p) v) = ∑ s, f s := by
  simp only [Finset.sum_map, zmod_mem_lem_34]
private theorem card_le_lem_372 : 3 ≤ (Finset.univ.map (linear_recurrence_le_lem (K := K) p)).card := by
  have := (Fact.out : p.Prime).two_le
  rw [card_sum_zmod_mem_lem]; omega
private theorem card_eq_lem_16 : ((Finset.univ.map (linear_recurrence_le_lem (K := K) p)).card : ℝ) - 2 = p - 1 := by
  rw [card_sum_zmod_mem_lem]; push_cast; ring
private theorem convex_measure_eq_of_zmod_lem_346 {z : OnePoint (ZMod p) → M.F} (ho : ∀ s t, s ≠ t → FilteredRingGrading.ConvexMeasureShiftNs (z s) (z t)) {n : ℝ}
    (hn : ∀ s, norm_integral_eq_of_measurable_lem (z s) = n) : ConvexMeasureNs1026 (Finset.univ.map (linear_recurrence_le_lem p)) (fun v => z (Function.invFun (linear_recurrence_le_lem p) v)) n := by
  refine ⟨fun a ha b hb hab => ho _ _ ?_, fun _ _ => hn _⟩
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hb
  rw [zmod_mem_lem_34, zmod_mem_lem_34]
  exact fun e => hab (congrArg _ e)
private theorem ConvexMeasureNs34.convex_measure_eq_lem_1630 (X : ConvexMeasureNs34 a) : ConvexMeasureNs1026 (Finset.univ.map (linear_recurrence_le_lem p))
    (fun v => X.convex_measure_eq_lem_6218 (Function.invFun (linear_recurrence_le_lem p) v)) (norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 OnePoint.infty)) :=
  convex_measure_eq_of_zmod_lem_346 (fun _ _ h => X.matrix_linear_eq_lem_6532 h) fun s => X.convex_measure_eq_lem_2204 s _
end CombinatoricsGraphNs822
theorem convex_measure_eq_of_zmod_lem_628 (z : OnePoint (ZMod p) → M.F) :
    zmodDef_400 z = norm_integral_eq_of_measurable_lem (submoduleDef p (Finset.univ.map (linear_recurrence_le_lem p)) fun v => z (Function.invFun (linear_recurrence_le_lem p) v)) := (convex_measure_ne_lem_92 p _ _ _).symm
theorem convex_measure_eq_of_zmod_lem (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) (h : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
    (z : OnePoint (ZMod p) → M.F) : zmodDef_400 (fun s => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h (z s)) = zmodDef_400 z :=
  (congrArg norm_integral_eq_of_measurable_lem (convex_measure_prop_lem_1358 p _ _ _ φ h)).trans (convex_measure_eq_lem_3402 φ h _)
theorem convex_measure_eq_of_zmod_lem_442 (γ : GL (Fin 2) (ZMod p)) (z : OnePoint (ZMod p) → M.F) : zmodDef_400 (fun s => z (γ • s)) = zmodDef_400 z := by
  classical
  set γ' : GL (Fin 2) K := γ.map (algebraMap (ZMod p) K) with hγ
  have move : ∀ s, γ' • linear_recurrence_le_lem p s = linear_recurrence_le_lem p (γ • s) := fun s => (OnePoint.map_smul _ γ s).symm
  have nodes : (Finset.univ.map (linear_recurrence_le_lem p)).image (γ' • ·) = Finset.univ.map (linear_recurrence_le_lem (K := K) p) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and, exists_exists_eq_and, move]
    exact ⟨fun ⟨s, h⟩ => ⟨_, h⟩, fun ⟨s, h⟩ => ⟨γ⁻¹ • s, by rwa [smul_inv_smul]⟩⟩
  have h := convex_measure_eq_lem_5206 p (Finset.univ.map (linear_recurrence_le_lem p)) (fun v => z (γ • Function.invFun (linear_recurrence_le_lem p) v)) OnePoint.infty γ'
  rw [nodes, convex_measure_eq_zero_lem_892 p _ _ (fun v => z (Function.invFun (linear_recurrence_le_lem p) v)) _ fun v core_arithmetic_eq_lem_15176 => ?_] at h
  · exact (congrArg norm_integral_eq_of_measurable_lem h).symm.trans (convex_measure_le_lem_3820 p _ _ _ _)
  · obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    rw [inv_smul_eq_iff.2 ((move (γ⁻¹ • s)).trans (by rw [smul_inv_smul])).symm, zmod_mem_lem_34, zmod_mem_lem_34,
      smul_inv_smul]
theorem convex_measure_eq_of_zmod_lem_550 (z : OnePoint (ZMod p) → M.F) : zmodDef_400 (fun s => (p : ℝ≥0) • z s) = p * zmodDef_400 z := by
  have h := convex_measure_eq_of_zmod_lem_584 p (fun v : OnePoint K => z (Function.invFun (linear_recurrence_le_lem p) v)) OnePoint.infty Finset.univ 1
  rw [pow_one] at h
  exact (convex_measure_le_lem_3820 p _ _ _ _).trans ((congrArg norm_integral_eq_of_measurable_lem h).trans (convex_measure_eq_lem_6884 _ _))
theorem ConvexMeasureNs34.convex_measure_iff_lem_252 (X : ConvexMeasureNs34 a) : X.S = zmodDef_400 X.convex_measure_eq_lem_6218 := by simp only [S, star, _root_.one_smul, zmodDef_400]
theorem ConvexMeasureNs34.zmod_iff_lem_60 (X : ConvexMeasureNs34 a) : X.ConvexMeasureNs1760 ↔ X.S = (p - 1) * norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 OnePoint.infty) := Iff.rfl

variable [IsAlgClosed K]
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem convex_measure_le_of_zmod_lem_152 (hM : M.mass_2 = 1) (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (z : OnePoint (ZMod p) → M.F) :
    zmodDef_400 z ≤ zmodDef_400 fun s => d.convexMeasureDef_370 (z s) := convex_measure_le_lem_4202 p _ _ _ d _
theorem sum_le_of_zmod_lem_38 (hM : M.mass_2 = 1) (z z' : OnePoint (ZMod p) → M.F) :
    zmodDef_400 z ≤ zmodDef_400 z' + ∑ s, dist (z s) (z' s) := by
  have h := sum_eq_zero_lem_60 p (Finset.univ.map (linear_recurrence_le_lem p)) (fun v : OnePoint K => z (Function.invFun (linear_recurrence_le_lem p) v))
    (fun v => z' (Function.invFun (linear_recurrence_le_lem p) v)) OnePoint.infty
  rw [sum_mem_lem_564 fun s => dist (z s) (z' s)] at h
  exact (dist_triangle _ (zmodZmodDef_176 z' OnePoint.infty) 0).trans ((add_le_add_left h _).trans_eq (add_comm _ _))
theorem convex_measure_le_of_zmod_lem_10 (hM : M.mass_2 = 1) (z : OnePoint (ZMod p) → M.F) {n t : ℝ} (hn : ∀ s, norm_integral_eq_of_measurable_lem (z s) ^ 2 = n)
    (ht : ∀ s s', s ≠ s' → tensorLiouvilleDef_126 (z s) (z s') = t) : zmodDef_400 z ^ 2 ≤ (p ^ 2 + 1) * n + 2 * p * t := by
  refine convex_measure_le_of_card_lem_6 card_sum_zmod_mem_lem (Fact.out : p.Prime).pos (fun _ _ => hn _) (fun v core_arithmetic_eq_lem_15176 v' hv' h => ht _ _ ?_) _
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  obtain ⟨s', -, rfl⟩ := Finset.mem_map.1 hv'
  rw [zmod_mem_lem_34, zmod_mem_lem_34]
  exact fun e => h (congrArg _ e)
theorem convex_measure_eq_of_sum_zmod_lem_2 (hM : M.mass_2 = 1) (z : OnePoint (ZMod p) → M.F) {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n')
    (hk : ∀ s, FilteredRingGrading.WittSubspacePointsNs4 n n' (z s)) (h0 : ∑ s, tensorLiouvilleDef_126 (z s) n = 0) :
    zmodDef_400 (fun s => z s ⊞₂ n) ^ 2 = zmodDef_400 z ^ 2 + (p + 1) ^ 2 * norm_integral_eq_of_measurable_lem n ^ 2 := by
  have h₁ := sum_mem_lem_1980 (p := p) (N := Finset.univ.map (linear_recurrence_le_lem p))
    (z := fun v : OnePoint K => z (Function.invFun (linear_recurrence_le_lem p) v)) h (fun _ _ => hk _) (fun _ => 1) (fun _ => 0)
    OnePoint.infty
  rw [sum_mem_lem_564 fun s => tensorLiouvilleDef_126 (z s) n, h0] at h₁
  simpa [card_zmod_eq_lem_24, zmodDef_400, zmodZmodDef_176] using h₁
theorem convex_measure_eq_zero_of_zmod_lem_52 (hM : M.mass_2 = 1) (z : OnePoint (ZMod p) → M.F) (ho : ∀ s t, s ≠ t → FilteredRingGrading.ConvexMeasureShiftNs (z s) (z t)) {n : ℝ}
    (hn : ∀ s, norm_integral_eq_of_measurable_lem (z s) = n) (h : (p - 1) * n ≤ zmodDef_400 z) : zmodDef_400 (fun s => (2 / ((p : ℝ≥0) + 1)) • z s) = 0 := by
  rw [convex_measure_eq_of_zmod_lem_628] at h ⊢
  refine (convex_measure_eq_of_zmod_lem_346 ho hn).convex_measure_eq_zero_of_card_lem card_le_lem_372 (by rwa [card_eq_lem_16]) ?_
  rw [card_sum_zmod_mem_lem]
  push_cast
  field_simp
namespace ConvexMeasureNs34
variable {X Y Z L : ConvexMeasureNs34 a} (hM : M.mass_2 = 1)
include hM
theorem convex_measure_eq_lem_116 (X : ConvexMeasureNs34 a) (l : ℝ≥0) (t) : X.star l t = (l • X).star 1 t := by
  simp only [star, convex_measure_eq_lem_6080, _root_.one_smul]
theorem convex_measure_eq_lem_1792 (X : ConvexMeasureNs34 a) (l : ℝ≥0) (t) : norm_integral_eq_of_measurable_lem (X.star l t) = (l • X).S := by
  rw [convex_measure_eq_lem_116 hM]
  exact convex_measure_le_lem_3820 p _ _ _ _
theorem Eqv.star (h : Eqv X Y) (l t) : X.star l t = Y.star l t := by simp only [ConvexMeasureNs34.star, h.convex_measure_eq_lem_6218]
theorem Eqv.S (h : Eqv X Y) : X.S = Y.S := congrArg norm_integral_eq_of_measurable_lem (h.star hM 1 _)
theorem convex_measure_eq_lem_6098 (i : ConvexMeasureNs142 a b) (X : ConvexMeasureNs34 a) (l t) : (X.convexMeasureDef_358 i).star l t = i.convexMeasureDef_370 (X.star l t) := by
  simp only [star, zmodZmodDef_176, matrix_zmod_exists_lem_12, ConvexMeasureNs142.convexMeasureDef_370, ← convex_measure_eq_zero_lem_1064, convex_measure_prop_lem_1358]
theorem convex_measure_eq_lem_312 (i : ConvexMeasureNs142 a b) (X : ConvexMeasureNs34 a) : (X.convexMeasureDef_358 i).S = X.S :=
  (congrArg norm_integral_eq_of_measurable_lem (convex_measure_eq_lem_6098 hM i X 1 _)).trans (convex_measure_eq_lem_3402 _ _ _)
theorem convex_measure_eq_lem_2634 (X : ConvexMeasureNs34 a) : X.det_sum_exists_lem.S = X.S := by
  obtain ⟨γ, h⟩ := matrix_zmod_exists_lem_16 (K := K) (p := p)
  rw [convex_measure_iff_lem_252, convex_measure_iff_lem_252, funext (h X), convex_measure_eq_of_zmod_lem_442]
theorem convex_measure_eq_lem_3828 (X : ConvexMeasureNs34 a) (ι) : (X.tensor_liouville_le_lem_2 ι).S = X.S := by
  obtain ⟨g, h⟩ := convex_measure_eq_lem_592 (a := a) ι
  rw [convex_measure_iff_lem_252, convex_measure_iff_lem_252, funext (h X)]
  exact convex_measure_eq_of_zmod_lem _ _ _
theorem convex_measure_le_lem_1436 {d : ConvexMeasureNs552 a b} {X' : ConvexMeasureNs34 b} (h : d.CoreArithmeticNs3616 X X') : X.S ≤ X'.S := by
  rw [convex_measure_iff_lem_252, convex_measure_iff_lem_252, funext h.convex_measure_eq_lem_6218]
  exact convex_measure_le_of_zmod_lem_152 hM d.toConvexMeasureNs2184 _
theorem convex_measure_eq_lem_6568 (X : ConvexMeasureNs34 a) : X.matrixLinearDef_20 = (p + 1) ^ 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 / 2 + X.S ^ 2 := by
  have ho : FilteredRingGrading.ConvexMeasureShiftNs ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') := convex_measure_eq_zero_lem_706 X.matrix_linear_ne_zero_lem_712 _
  have h := convex_measure_eq_of_sum_zmod_lem_2 hM X.convex_measure_eq_lem_6218 ho (fun s => (convex_measure_iff_lem_44 ho).2
    (((convex_measure_iff_lem_44 X.matrix_linear_ne_zero_lem_712).1 (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_852 s).1).abs_eq_lem_10 _))
    (Finset.sum_eq_zero fun s _ => X.convex_measure_eq_zero_lem_288 s)
  simp only [(X.matrix_linear_eq_lem_5148 _).1] at h
  rw [convex_measure_eq_lem_6884, mul_pow, convex_measure_eq_zero_lem_660, ← convex_measure_iff_lem_252] at h
  refine h.trans ?_
  push_cast
  ring
theorem convex_measure_le_lem_3748 (X : ConvexMeasureNs34 a) : X.S ≤ (p - 1) * norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 OnePoint.infty) := by
  rw [convex_measure_iff_lem_252, convex_measure_eq_of_zmod_lem_628, ← card_eq_lem_16 (K := K)]
  exact X.convex_measure_eq_lem_1630.core_arithmetic_le_lem_5470 (Nat.le_of_succ_le card_le_lem_372)
theorem convex_measure_le_lem_1004 (X Y : ConvexMeasureNs34 a) : X.S ≤ Y.S + (p + 1) * dist (X.convex_measure_eq_lem_6218 OnePoint.infty) (Y.convex_measure_eq_lem_6218 OnePoint.infty) := by
  have h := sum_le_of_zmod_lem_38 hM X.convex_measure_eq_lem_6218 Y.convex_measure_eq_lem_6218
  rw [Finset.sum_congr rfl fun s _ => convex_measure_eq_lem_4040 X Y s OnePoint.infty, Finset.sum_const, Finset.card_univ, card_zmod_eq_lem_24,
    nsmul_eq_mul, Nat.cast_succ] at h
  rwa [convex_measure_iff_lem_252, convex_measure_iff_lem_252]
theorem convex_measure_eq_lem_3706 (X : ConvexMeasureNs34 a) : ((p : ℝ≥0) • X).S = p * X.S := by
  rw [convex_measure_iff_lem_252, convex_measure_iff_lem_252, funext (convex_measure_eq_lem_6080 _ X), convex_measure_eq_of_zmod_lem_550]
omit [IsAlgClosed K] hM in
theorem convex_measure_eq_lem_4760 (h : ConvexMeasureNs92 X L) : abelian_heights_eq_lem_3072 X L ^ 2 =
    ((p + 1) ^ 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 - 4 * (p + 1) * convex_measure_eq_lem_828 X L + 4 * norm_integral_eq_of_measurable_lem (L.f 0) ^ 2) / 2 := by
  rw [abelian_heights_eq_lem_3072, abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, convex_measure_le_lem_1476, mul_pow, mul_pow, convex_measure_eq_lem_1862, convex_measure_eq_lem_1862, h.convex_measure_eq_zero_lem_296]
  push_cast
  ring
theorem ConvexMeasureNs1760.convex_measure_eq_zero_lem_560 (h : L.ConvexMeasureNs1760) : ((2 / ((p : ℝ≥0) + 1)) • L).S = 0 := by
  rw [convex_measure_iff_lem_252, funext (convex_measure_eq_lem_6080 _ L)]
  exact convex_measure_eq_zero_of_zmod_lem_52 hM L.convex_measure_eq_lem_6218 (fun _ _ h => L.matrix_linear_eq_lem_6532 h) (fun s => L.convex_measure_eq_lem_2204 s _) (convex_measure_iff_lem_252 L ▸ (zmod_iff_lem_60 L).1 h).ge
theorem convex_measure_le_lem_3124 (X : ConvexMeasureNs34 a) (h : L.ConvexMeasureNs1760) : X.S ≤ abelian_heights_eq_lem_3072 X L := by
  have h₁ := convex_measure_le_lem_1004 hM X ((2 / ((p : ℝ≥0) + 1)) • L)
  have h₂ := CoreArithmeticNs3666.convex_measure_eq_zero_lem ((p : ℝ≥0) + 1) (X.convex_measure_eq_lem_6218 OnePoint.infty) ((2 / ((p : ℝ≥0) + 1)) • L.convex_measure_eq_lem_6218 OnePoint.infty)
  rw [← mul_smul, mul_div_cancel₀ _ (by positivity), NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h₂
  rwa [h.convex_measure_eq_zero_lem_560 hM, zero_add, convex_measure_eq_lem_6080, ← h₂] at h₁
omit [IsAlgClosed K] hM in
private theorem ConvexMeasureNs1760.convex_measure_ne_zero_lem_152 (h : X.ConvexMeasureNs1760) : ∃ w : CurveReduction p M, ConvexMeasureNs1108 (Finset.univ.map (linear_recurrence_le_lem p))
    (fun v => X.convex_measure_eq_lem_6218 (Function.invFun (linear_recurrence_le_lem p) v)) (norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 OnePoint.infty)) w :=
  X.convex_measure_eq_lem_1630.convex_measure_ne_zero_lem_152 card_le_lem_372 (by rw [card_eq_lem_16, ← convex_measure_eq_of_zmod_lem_628, ← convex_measure_iff_lem_252]; exact ((zmod_iff_lem_60 X).1 h).ge)
theorem convex_measure_le_lem_1846 (h : (p - 1) * norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 OnePoint.infty) ≤ X.S) : X.ConvexMeasureNs1760 := le_antisymm (convex_measure_le_lem_3748 hM X) h
theorem card_zmod_eq_lem_22 (h : (p - 1) ^ 2 * norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 OnePoint.infty) ^ 2 ≤ X.S ^ 2) : X.ConvexMeasureNs1760 :=
  convex_measure_le_lem_1846 hM (le_of_sq_le_sq (by rwa [mul_pow]) (convex_measure_eq_zero_lem_728 _))
open Classical in
theorem ConvexMeasureNs1760.primeCardDef (h : X.ConvexMeasureNs1760) (T : Finset (OnePoint (ZMod p))) (hT : T.card = 3) (s) :
    convexMeasureDef_844 p (T.map (linear_recurrence_le_lem p)) (fun v => X.convex_measure_eq_lem_6218 (Function.invFun (linear_recurrence_le_lem p) v)) (linear_recurrence_le_lem p s) = X.convex_measure_eq_lem_6218 s := by
  obtain ⟨w, hw⟩ := h.convex_measure_ne_zero_lem_152
  have sub : T.map (linear_recurrence_le_lem (K := K) p) ⊆ Finset.univ.map (linear_recurrence_le_lem p) := Finset.map_subset_map.2 T.subset_univ
  rw [← convex_measure_eq_lem_6696, (hw.mono sub).card_eq_lem_322 (X.convex_measure_eq_lem_1630.mono sub) (by simp [hT]), Finset.card_map, hT,
    show ((3 - 2 : ℕ) : ℝ≥0) = 1 by norm_num, _root_.one_smul,
    hw.convex_measure_eq_lem_120 (Finset.mem_map_of_mem _ (Finset.mem_univ s)) (X.convex_measure_eq_lem_2204 _ _), zmod_mem_lem_34]
theorem ConvexMeasureNs1760.congr (h : X.ConvexMeasureNs1760) (e : Eqv X Y) : Y.ConvexMeasureNs1760 := by
  rwa [zmod_iff_lem_60, ← e.S hM, ← e.convex_measure_eq_lem_6218]
theorem convex_measure_iff_lem_272 : ((p : ℝ≥0) • X).ConvexMeasureNs1760 ↔ X.ConvexMeasureNs1760 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [zmod_iff_lem_60, zmod_iff_lem_60, convex_measure_eq_lem_3706 hM, convex_measure_eq_lem_6080, convex_measure_eq_lem_6884, NNReal.coe_natCast, mul_left_comm,
    mul_right_inj' hp]
theorem ConvexMeasureNs1760.convex_measure_ne_zero_lem_150 (h : X.ConvexMeasureNs1760) (n : ℤ) : (((p : ℝ≥0) ^ n) • X).ConvexMeasureNs1760 := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have step : ∀ n : ℤ, (((p : ℝ≥0) ^ (n + 1)) • X).ConvexMeasureNs1760 ↔ (((p : ℝ≥0) ^ n) • X).ConvexMeasureNs1760 := fun n => by
    rw [zpow_add_one₀ hp, mul_comm, ← ConvexMeasureNs34.convex_measure_eq_lem_70, convex_measure_iff_lem_272 hM]
  induction n using Int.induction_on with
  | zero => rwa [zpow_zero, ConvexMeasureNs34.convex_measure_eq_lem_98]
  | succ n ih => exact (step n).2 ih
  | pred n ih => exact (step _).1 (by rwa [sub_add_cancel])
theorem tendsto_abs_lt_lem (X : ConvexMeasureNs34 a) : ((0 : ℝ≥0) • X).ConvexMeasureNs1760 := convex_measure_le_lem_1846 hM <| by
  rw [convex_measure_eq_lem_6080, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_iff_lem_362, mul_zero]
  exact convex_measure_eq_zero_lem_728 _
theorem ConvexMeasureNs1760.convex_measure_prop_of_tendsto_lem_14 {X : ℕ → ConvexMeasureNs34 a} (h : ∀ n, (X n).ConvexMeasureNs1760)
    (hf : Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0))) (hh : Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0))) :
    Y.ConvexMeasureNs1760 := by
  have lim : Tendsto (fun n => dist ((X n).convex_measure_eq_lem_6218 OnePoint.infty) (Y.convex_measure_eq_lem_6218 OnePoint.infty)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => convex_measure_le_lem_928 (X n) Y _) ?_
    simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1 hh)).div_const 2
  have h₁ := ((tendsto_iff_dist_tendsto_zero.2 lim).dist (tendsto_const_nhds (x := (0 : M.F)))).const_mul ((p : ℝ) - 1)
  have h₂ := (lim.const_mul ((p : ℝ) + 1)).const_add Y.S
  rw [mul_zero, add_zero] at h₂
  exact convex_measure_le_lem_1846 hM (le_of_tendsto_of_tendsto' h₁ h₂ fun n =>
    ((zmod_iff_lem_60 _).1 (h n)).ge.trans (convex_measure_le_lem_1004 hM (X n) Y))
theorem ConvexMeasureNs1760.convex_measure_prop_lem_1110 {d : ConvexMeasureNs552 a b} {X' : ConvexMeasureNs34 b} (h : X.ConvexMeasureNs1760) (hd : d.CoreArithmeticNs3616 X X') :
    X'.ConvexMeasureNs1760 := by
  have hN : N.mass_2 = 1 := (convex_measure_eq_lem_6134 d.toConvexMeasureNs2184).trans hM
  refine convex_measure_le_lem_1846 hN (le_trans ?_ (convex_measure_le_lem_1436 hM hd))
  rw [hd.convex_measure_eq_lem_6218, ConvexMeasureNs552.convexMeasureDef_370, convex_measure_eq_lem_2442, (zmod_iff_lem_60 X).1 h]
theorem convex_measure_iff_lem_208 (i : ConvexMeasureNs142 a b) : (X.convexMeasureDef_358 i).ConvexMeasureNs1760 ↔ X.ConvexMeasureNs1760 := by
  rw [zmod_iff_lem_60, zmod_iff_lem_60, convex_measure_eq_lem_312 hM, matrix_zmod_exists_lem_12, ConvexMeasureNs142.convexMeasureDef_370, convex_measure_eq_lem_3402]
theorem ConvexMeasureNs1760.det_sum_exists_lem (h : X.ConvexMeasureNs1760) : X.det_sum_exists_lem.ConvexMeasureNs1760 := by
  obtain ⟨γ, hγ⟩ := matrix_zmod_exists_lem_16 (K := K) (p := p)
  rwa [zmod_iff_lem_60, convex_measure_eq_lem_2634 hM, hγ, convex_measure_eq_lem_2204 X _ OnePoint.infty]
theorem ConvexMeasureNs1760.tensor_liouville_le_lem_2 (h : X.ConvexMeasureNs1760) (ι) : (X.tensor_liouville_le_lem_2 ι).ConvexMeasureNs1760 := by
  obtain ⟨g, hg⟩ := convex_measure_eq_lem_592 (a := a) ι
  rwa [zmod_iff_lem_60, convex_measure_eq_lem_3828 hM, hg, ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_3402]
omit [IsAlgClosed K] hM [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem ConvexMeasureNs1172.convex_measure_eq_lem_1862 (h : ConvexMeasureNs1172 X Y Z) (h0 : ConvexMeasureNs34.convex_measure_eq_lem_828 X Y = 0) (s) :
    norm_integral_eq_of_measurable_lem (Z.convex_measure_eq_lem_6218 s) ^ 2 = norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 s) ^ 2 + norm_integral_eq_of_measurable_lem (Y.convex_measure_eq_lem_6218 s) ^ 2 := by
  rw [h.convex_measure_eq_lem_6218, convex_measure_le_lem_3988, h.1.convex_measure_eq_zero_lem_98 h0, mul_zero, add_zero]
theorem ConvexMeasureNs1760.core_arithmetic_prop_lem_8 (h : ConvexMeasureNs1172 X Y Z) (h0 : convex_measure_eq_lem_828 X Y = 0) (hX : X.ConvexMeasureNs1760) (hY : Y.ConvexMeasureNs1760) :
    Z.ConvexMeasureNs1760 := by
  obtain ⟨w, hw⟩ := hX.convex_measure_ne_zero_lem_152
  obtain ⟨w', hw'⟩ := hY.convex_measure_ne_zero_lem_152
  refine card_zmod_eq_lem_22 hM ?_
  rw [h.convex_measure_eq_lem_1862 h0, convex_measure_iff_lem_252, funext h.convex_measure_eq_lem_6218, convex_measure_eq_of_zmod_lem_628, ← card_eq_lem_16 (K := K)]
  exact hw.card_le_lem_852 hw' X.convex_measure_eq_lem_1630 Y.convex_measure_eq_lem_1630 card_le_lem_372 fun _ _ _ _ => h.1.convex_measure_eq_zero_lem_98 h0 _ _
theorem ConvexMeasureNs1760.poly_tot_deg_mem_of_mvpoly_lem (h : ConvexMeasureNs1172 X Y Z) (h0 : convex_measure_eq_lem_828 X Y = 0) (IsConvexMeasureExistsPred82 : Z.ConvexMeasureNs1760) : X.ConvexMeasureNs1760 := by
  have h₁ : zmodDef_400 (fun s => X.convex_measure_eq_lem_6218 s ⊞₂ Y.convex_measure_eq_lem_6218 s) ^ 2 ≤ zmodDef_400 X.convex_measure_eq_lem_6218 ^ 2 + _ :=
    card_le_lem_1108 hM Y.convex_measure_eq_lem_1630 (Nat.le_of_succ_le card_le_lem_372) (fun _ _ _ _ => h.1.convex_measure_eq_zero_lem_98 h0 _ _) _
  rw [← funext h.convex_measure_eq_lem_6218, ← convex_measure_iff_lem_252, ← convex_measure_iff_lem_252, (zmod_iff_lem_60 Z).1 IsConvexMeasureExistsPred82, mul_pow, h.convex_measure_eq_lem_1862 h0, card_eq_lem_16] at h₁
  exact card_zmod_eq_lem_22 hM (by linarith)
theorem convex_measure_eq_lem_3484 (h : (p ^ 2 + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 ≤ X.matrixLinearDef_20) : X.ConvexMeasureNs1760 := by
  rw [convex_measure_eq_lem_6568 hM] at h
  refine card_zmod_eq_lem_22 hM ?_
  rw [convex_measure_eq_lem_1862]
  linarith
theorem ConvexMeasureNs2172.convex_measure_prop_lem_1110 {d : ConvexMeasureNs552 a b} {P : ConvexMeasureNs34 a} {X' P' : ConvexMeasureNs34 b} (h : ConvexMeasureNs2172 X P) (hX : d.CoreArithmeticNs3616 X X')
    (hP : d.CoreArithmeticNs3616 P P') : ConvexMeasureNs2172 X' P' := by
  have hN : N.mass_2 = 1 := (convex_measure_eq_lem_6134 d.toConvexMeasureNs2184).trans hM
  obtain ⟨hc, hip⟩ := hX.convex_measure_eq_lem_100 hP h.compat
  have hu := h.injDef_56.convex_measure_prop_lem_1110 hM hP
  have hg : abelian_heights_eq_lem_3072 X' P' = abelian_heights_eq_lem_3072 X P := (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <| by
    change abelian_heights_eq_lem_3072 X' P' ^ 2 = abelian_heights_eq_lem_3072 X P ^ 2
    rw [convex_measure_eq_lem_4760 hc, convex_measure_eq_lem_4760 h.compat, hip, hX.1, hP.1, ConvexMeasureNs552.convexMeasureDef_370, ConvexMeasureNs552.convexMeasureDef_370, convex_measure_eq_lem_2442, convex_measure_eq_lem_2442]
  exact ⟨hc, hu, le_antisymm (convex_measure_le_lem_3124 hN X' hu) (by rw [hg, ← h.eq]; exact convex_measure_le_lem_1436 hM hX)⟩
end ConvexMeasureNs34

end PlacedTensorLiouville.MatrixLinearNs370
