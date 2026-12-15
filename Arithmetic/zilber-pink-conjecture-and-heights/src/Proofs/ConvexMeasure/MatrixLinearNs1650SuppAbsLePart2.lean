module

public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasure860Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasure636Part2
import Proofs.MatrixLinear.MatrixLinearNs1650WittSubspaceLtPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}

namespace MatrixLinearNs850
open Classical in
def IsSuppAbsLePred (D : ℕ) : IsSubmoduleIffPred42 p m → List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p) → (TensorLiouvilleTellNs Ω)ˣ
  | _, [] => 1
  | v, l :: 𝔴 => if h : l.2 = 0 then IsSuppAbsLePred D v 𝔴 else
      ((X.convex_measure_le_lem_54 v).tor p D (Units.mk0 _ h))⁻¹ * (X.convex_measure_le_lem_54 (v + l.1)).tor p D (Units.mk0 _ h) *
        IsSuppAbsLePred D (v + l.1) 𝔴
open Classical in
def _root_.PlacedTensorLiouville.MatrixLinearNs1650.witt_subspace_eq_lem_40 (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : IsSubmoduleIffPred42 p m :=
  (𝔴.map fun l => if l.2 = 0 then 0 else l.1).sum

private theorem convex_measure_eq_lem_2546 (D : ℕ) (v : IsSubmoduleIffPred42 p m) {l : IsSubmoduleIffPred42 p m × AlgClosureLoc6 p} (h : l.2 = 0)
    (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    X.IsSuppAbsLePred D v (l :: 𝔴) = X.IsSuppAbsLePred D v 𝔴 := by
  rw [IsSuppAbsLePred]; exact dite_eq_left h
private theorem convex_measure_eq_lem_2522 (D : ℕ) (v : IsSubmoduleIffPred42 p m) {l : IsSubmoduleIffPred42 p m × AlgClosureLoc6 p} (h : l.2 ≠ 0)
    (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    X.IsSuppAbsLePred D v (l :: 𝔴) =
      ((X.convex_measure_le_lem_54 v).tor p D (Units.mk0 _ h))⁻¹ * (X.convex_measure_le_lem_54 (v + l.1)).tor p D (Units.mk0 _ h) *
      X.IsSuppAbsLePred D (v + l.1) 𝔴 := by
  rw [IsSuppAbsLePred]; exact dite_eq_right h
private theorem convex_measure_eq_lem_572 {l : IsSubmoduleIffPred42 p m × AlgClosureLoc6 p} (h : l.2 = 0) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    witt_subspace_eq_lem_40 (l :: 𝔴) = witt_subspace_eq_lem_40 𝔴 := by
  simp [witt_subspace_eq_lem_40, h]
private theorem convex_measure_eq_lem_1992 {l : IsSubmoduleIffPred42 p m × AlgClosureLoc6 p} (h : l.2 ≠ 0) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    witt_subspace_eq_lem_40 (l :: 𝔴) = l.1 + witt_subspace_eq_lem_40 𝔴 := by
  simp [witt_subspace_eq_lem_40, h]

private theorem convex_measure_eq_lem_4264 (D : ℕ) (v w : IsSubmoduleIffPred42 p m) {t : AlgClosureLoc6 p} (h : t ≠ 0) :
    X.a (convexMeasureDef_476 0 v) * X.artinGaloisDef_1432 0 w D t =
      convexMeasureDef_274 (((X.convex_measure_le_lem_54 v).tor p D (Units.mk0 _ h))⁻¹ * (X.convex_measure_le_lem_54 (v + w)).tor p D (Units.mk0 _ h)) *
        X.a (convexMeasureDef_476 0 (v + w)) := by
  have e := eq_mul_inv_of_mul_eq (X.matrix_linear_eq_lem_6324 (convexMeasureDef_476 0 v) (X.matrixLinearDef_216 0) D (Units.mk0 _ h)).symm
  have e' := eq_mul_inv_of_mul_eq (X.matrix_linear_eq_lem_6324 (convexMeasureDef_476 0 (v + w)) (X.matrixLinearDef_216 0) D (Units.mk0 _ h)).symm
  rw [matrix_linear_eq_lem_14046] at e e'
  rw [artinGaloisDef_1432, dite_eq_right h, map_mul, map_inv, map_inv, e, e', matrix_linear_eq_lem_618, map_mul]
  group

theorem convex_measure_eq_lem_7040 (D : ℕ) (v : IsSubmoduleIffPred42 p m) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    X.a (convexMeasureDef_476 0 v) • X.tensorPower D 𝔴 = convexMeasureDef_274 (X.IsSuppAbsLePred D v 𝔴) • (X.convex_measure_le_lem_54 (v + witt_subspace_eq_lem_40 𝔴)).up := by
  induction 𝔴 generalizing v with
  | nil => simp [tensorPower, convexMeasureDef_860, witt_subspace_eq_lem_40, IsSuppAbsLePred, submodule_eq_lem_426]
  | cons l 𝔴 ih =>
    have e : X.tensorPower D (l :: 𝔴) = X.artinGaloisDef_1432 0 l.1 D l.2 • X.tensorPower D 𝔴 := by
      simp only [tensorPower, convexMeasureDef_860, List.map_cons, List.prod_cons, mul_smul]
    rw [e]
    by_cases h : l.2 = 0
    · rw [X.convex_measure_eq_lem_2546 D v h, convex_measure_eq_lem_572 h, h, convex_measure_eq_lem_7370, one_smul, ih]
    · rw [X.convex_measure_eq_lem_2522 D v h, convex_measure_eq_lem_1992 h, ← mul_smul, X.convex_measure_eq_lem_4264 D v l.1 h, mul_smul, ih,
        ← mul_smul, ← map_mul, add_assoc]

private theorem matrix_linear_eq_lem_6816 (D : ℕ) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    X.tensorPower D 𝔴 = convexMeasureDef_274 (X.IsSuppAbsLePred D 0 𝔴) • (X.convex_measure_le_lem_54 (witt_subspace_eq_lem_40 𝔴)).up := by
  simpa [matrix_linear_eq_lem_3310] using X.convex_measure_eq_lem_7040 D 0 𝔴

private theorem convex_measure_prop_lem_1138 {𝒩 : Set (CoreArithmeticNs3798 p m)} {W : CoreArithmeticNs3798 p m} (hW : ∀ u ∈ W, coreArithmeticDef_62 (convexMeasureDef_40 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ) {𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) {v : IsSubmoduleIffPred42 p m}
    (core_arithmetic_eq_lem_15176 : v ∈ W) :
    X.MatrixLinearNs2312 𝒩 (X.IsSuppAbsLePred D v 𝔴).1 := by
  have tor : ∀ u ∈ W, ∀ t, X.MatrixLinearNs2312 𝒩 ((X.convex_measure_le_lem_54 u).tor p D t).1 := fun u hu t => by
    rw [ConvexMeasureCellNs8.convex_measure_eq_lem_6262]; exact MatrixLinearNs2312.polynomial_rings_eq_lem_74 (N := X.convex_measure_le_lem_54 u) (Over.zeta (hW u hu)) (Over.zeta hH) _
  induction 𝔴 generalizing v with
  | nil => rw [IsSuppAbsLePred]; exact MatrixLinearNs2312.mvpoly_poly_eq_lem
  | cons l 𝔴 ih =>
    have h' : ∀ l' ∈ 𝔴, l'.1 ∈ W := fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 = 0
    · rw [X.convex_measure_eq_lem_2546 D v hl]; exact ih h' core_arithmetic_eq_lem_15176
    · have hw : v + l.1 ∈ W := W.add_mem core_arithmetic_eq_lem_15176 (h l List.mem_cons_self)
      rw [X.convex_measure_eq_lem_2522 D v hl]
      exact ((tor v core_arithmetic_eq_lem_15176 _).core_arithmetic_eq_lem_90.mul (tor _ hw _)).mul (ih h' hw)

theorem convex_measure_prop_lem_78 {𝒩 : Set (CoreArithmeticNs3798 p m)} {W : CoreArithmeticNs3798 p m} (hW : ∀ u ∈ W, coreArithmeticDef_62 (convexMeasureDef_40 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ)
    {𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : X.Over 𝒩 (X.tensorPower D 𝔴) := by
  rw [matrix_linear_eq_lem_6816]
  refine Over.tensor_liouville_prop_lem_2 (X.convex_measure_prop_lem_1138 hW hH D h W.zero_mem)
    (Over.zeta (hW _ (list_sum_mem fun x hx => ?_)))
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [W.zero_mem, h l hl]

section ArtinGaloisNs846
variable {π : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m}

private theorem convex_measure_eq_zero_lem_1100 (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    witt_subspace_eq_lem_40 (𝔴.map fun l => (π l.1, l.2)) = π (witt_subspace_eq_lem_40 𝔴) := by
  simp only [witt_subspace_eq_lem_40, map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun l _ => by
    simp only [Function.comp_apply]; split_ifs <;> simp

private theorem convex_measure_eq_lem_6406 (hπ : MatrixLinearNs1538 π) (D : ℕ) (v : IsSubmoduleIffPred42 p m) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    (X.matrixLinearDef_1102 hπ).MatrixLinearNs2028 (X.IsSuppAbsLePred D v 𝔴) (X.IsSuppAbsLePred D (π v) (𝔴.map fun l => (π l.1, l.2))) := by
  induction 𝔴 generalizing v with
  | nil => rw [List.map_nil, IsSuppAbsLePred, IsSuppAbsLePred]; exact .mvpoly_poly_eq_lem
  | cons l 𝔴 ih =>
    rw [List.map_cons]
    by_cases hl : l.2 = 0
    · rw [X.convex_measure_eq_lem_2546 D v hl, X.convex_measure_eq_lem_2546 D (π v) (l := (π l.1, l.2)) hl]; exact ih v
    · rw [X.convex_measure_eq_lem_2522 D v hl, X.convex_measure_eq_lem_2522 D (π v) (l := (π l.1, l.2)) hl, ← map_add π v l.1]
      exact ((X.matrix_linear_prop_lem_1230 hπ v D _).core_arithmetic_eq_lem_90.mul (X.matrix_linear_prop_lem_1230 hπ (v + l.1) D _)).mul (ih (v + l.1))

private theorem convex_measure_eq_lem_1492 (hπ : MatrixLinearNs1538 π) (D : ℕ) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    (X.matrixLinearDef_1102 hπ).ConvexMeasureNs1876 (X.tensorPower D 𝔴) (X.tensorPower D (𝔴.map fun l => (π l.1, l.2))) := by
  have c := X.convex_measure_eq_lem_6406 hπ D 0 𝔴
  rw [map_zero] at c
  rw [matrix_linear_eq_lem_6816, matrix_linear_eq_lem_6816, convex_measure_eq_zero_lem_1100]
  exact .tensor_liouville_prop_lem_2 c.1 c.2 (X.matrix_linear_eq_lem_12526 hπ _)

private def core_arithmetic_le_lem_6 (z : List ((IsSubmoduleIffPred42 p m × (ι → AlgClosureLoc6 p)) × ℕ)) : List (ℕ × (ι → AlgClosureLoc6 p)) :=
  z.map fun q => (q.2, q.1.2)

private theorem convex_measure_prop_lem_1742 (hπ : MatrixLinearNs1538 π) {z : List ((IsSubmoduleIffPred42 p m × (ι → AlgClosureLoc6 p)) × ℕ)}
    (hz : ∀ q ∈ z, π (convexMeasureDef_40 q.2) = q.1.1.erase 0) (D : ℕ) (i : ι) :
    (X.matrixLinearDef_1102 hπ).ConvexMeasureNs1876 (X.IsPolynomialRingsExistsPred10 (IsPrimeNeZeroPred22 p m (core_arithmetic_le_lem_6 z)) D i) (X.IsPolynomialRingsExistsPred10 (z.map Prod.fst) D i) := by
  have e : ((IsPrimeNeZeroPred22 p m (core_arithmetic_le_lem_6 z)).at i).map (fun l => (π l.1, l.2)) =
      (ConvexMeasureNs874.at (z.map Prod.fst) i).map fun l => (l.1.erase 0, l.2) := by
    simp only [IsPrimeNeZeroPred22, core_arithmetic_le_lem_6, ConvexMeasureNs874.at, List.map_map]
    exact List.map_congr_left fun q hq => by simp [hz q hq]
  have c := X.convex_measure_eq_lem_1492 hπ D ((IsPrimeNeZeroPred22 p m (core_arithmetic_le_lem_6 z)).at i)
  rw [e, X.zmod_eq_lem_182] at c
  exact c
end ArtinGaloisNs846

private theorem convex_measure_ne_zero_lem_192 {z : List ((IsSubmoduleIffPred42 p m × (ι → AlgClosureLoc6 p)) × ℕ)} (h : ∀ q ∈ z, q.2 ≠ 0) :
    ∀ l ∈ core_arithmetic_le_lem_6 z, l.1 ≠ 0 := fun l hl => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact h q hq

theorem convex_measure_eq_lem_2050 {𝔴 h_step_hyp_61892 : ConvexMeasureNs874 p m ι} (h : 𝔴.Perm h_step_hyp_61892) : CoreArithmeticNs1194 p (X.IsPolynomialRingsExistsPred10 𝔴) (X.IsPolynomialRingsExistsPred10 h_step_hyp_61892) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := matrix_linear_ne_zero_of_zmod_lem_14 𝔴
  obtain ⟨z', h_eq_hyp_7932, rfl⟩ := matrix_linear_exists_lem_992 Prod.fst h z rfl
  have matrix_linear_eq_zero_lem_434 : ((core_arithmetic_le_lem_6 z).map Prod.fst).Nodup := by simpa [core_arithmetic_le_lem_6, Function.comp_def] using nd
  obtain ⟨c, hc⟩ := X.convex_measure_eq_lem_754 matrix_linear_eq_zero_lem_434 (convex_measure_ne_zero_lem_192 fun q hq => (hz q hq).1) (h_eq_hyp_7932.map _)
  have hz' : ∀ q ∈ z', π (convexMeasureDef_40 q.2) = q.1.1.erase 0 := fun q hq => (hz q (h_eq_hyp_7932.mem_iff.2 hq)).2
  exact ⟨c, hc.mono fun D hD i => ConvexMeasureCellNs8.convex_measure_eq_lem_3654 (X.convex_measure_prop_lem_1742 hπ (fun q hq => (hz q hq).2) D i)
    (X.convex_measure_prop_lem_1742 hπ hz' D i) (hD i)⟩

theorem convex_measure_eq_lem_4288 (𝔴 : ConvexMeasureNs874 p m ι) : ConvexMeasureCellNs4 (X.matrixLinearDef_216 0) p (X.IsPolynomialRingsExistsPred10 𝔴) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := matrix_linear_ne_zero_of_zmod_lem_14 𝔴
  have matrix_linear_eq_zero_lem_434 : ((core_arithmetic_le_lem_6 z).map Prod.fst).Nodup := by simpa [core_arithmetic_le_lem_6, Function.comp_def] using nd
  obtain ⟨c, hc⟩ := X.convex_measure_eq_lem_6592 matrix_linear_eq_zero_lem_434 (convex_measure_ne_zero_lem_192 fun q hq => (hz q hq).1)
  have cp := X.convex_measure_prop_lem_1742 hπ fun q hq => (hz q hq).2
  refine ⟨c, hc.mono fun D hD i f hf hper => ?_⟩
  have cf := X.matrix_linear_eq_lem_470 hπ 0 f
  rw [map_zero, X.matrix_linear_eq_lem_8248] at cf
  exact ConvexMeasureCellNs8.convex_measure_prop_lem_970 cf (cp D i) (cp D i) (hD i f hf hper)
end MatrixLinearNs850

end PlacedTensorLiouville.MatrixLinearNs1650
