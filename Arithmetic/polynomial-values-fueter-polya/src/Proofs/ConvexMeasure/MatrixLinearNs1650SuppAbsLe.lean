module

public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasure860
public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasure636
import Proofs.MatrixLinear.MatrixLinearNs1650WittSubspaceLt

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
      ((X.convex_measure_le_lem_54 v).tor p D (Units.mk0 _ h))⁻¹ * (X.convex_measure_le_lem_54 (v + l.1)).tor p D (Units.mk0 _ h) * IsSuppAbsLePred D (v + l.1) 𝔴
open Classical in
def _root_.PlacedTensorLiouville.MatrixLinearNs1650.witt_subspace_eq_lem_40 (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : IsSubmoduleIffPred42 p m := (𝔴.map fun l => if l.2 = 0 then 0 else l.1).sum

private theorem convex_measure_eq_lem_2546 (D : ℕ) (v : IsSubmoduleIffPred42 p m) {l : IsSubmoduleIffPred42 p m × AlgClosureLoc6 p} (h : l.2 = 0) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    X.IsSuppAbsLePred D v (l :: 𝔴) = X.IsSuppAbsLePred D v 𝔴 := dite_eq_left h
private theorem convex_measure_eq_lem_2522 (D : ℕ) (v : IsSubmoduleIffPred42 p m) {l : IsSubmoduleIffPred42 p m × AlgClosureLoc6 p} (h : l.2 ≠ 0) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    X.IsSuppAbsLePred D v (l :: 𝔴) = ((X.convex_measure_le_lem_54 v).tor p D (Units.mk0 _ h))⁻¹ * (X.convex_measure_le_lem_54 (v + l.1)).tor p D (Units.mk0 _ h) *
      X.IsSuppAbsLePred D (v + l.1) 𝔴 := dite_eq_right h
private theorem convex_measure_eq_lem_572 {l : IsSubmoduleIffPred42 p m × AlgClosureLoc6 p} (h : l.2 = 0) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    witt_subspace_eq_lem_40 (l :: 𝔴) = witt_subspace_eq_lem_40 𝔴 := by simp [witt_subspace_eq_lem_40, h]
private theorem convex_measure_eq_lem_1992 {l : IsSubmoduleIffPred42 p m × AlgClosureLoc6 p} (h : l.2 ≠ 0) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    witt_subspace_eq_lem_40 (l :: 𝔴) = l.1 + witt_subspace_eq_lem_40 𝔴 := by simp [witt_subspace_eq_lem_40, h]
private theorem convex_measure_eq_lem_3102 (D : ℕ) (l : IsSubmoduleIffPred42 p m × AlgClosureLoc6 p) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    X.tensorPower D (l :: 𝔴) = X.artinGaloisDef_1432 0 l.1 D l.2 • X.tensorPower D 𝔴 := by
  rw [tensorPower, tensorPower, ← mul_smul, convexMeasureDef_860, convexMeasureDef_860, List.map_cons, List.prod_cons]

private theorem convex_measure_eq_lem_4264 (D : ℕ) (v w : IsSubmoduleIffPred42 p m) {t : AlgClosureLoc6 p} (h : t ≠ 0) : X.a (convexMeasureDef_476 0 v) * X.artinGaloisDef_1432 0 w D t =
    convexMeasureDef_274 (((X.convex_measure_le_lem_54 v).tor p D (Units.mk0 _ h))⁻¹ * (X.convex_measure_le_lem_54 (v + w)).tor p D (Units.mk0 _ h)) * X.a (convexMeasureDef_476 0 (v + w)) := by
  rw [artinGaloisDef_1432, dite_eq_right h, ← map_inv ((X.matrixLinearDef_216 0).tor p D), ← mul_assoc, ← mul_assoc, X.matrix_linear_eq_lem_6324,
    mul_assoc _ (X.a (convexMeasureDef_476 0 v)), ← map_mul X.a, ← matrix_linear_eq_lem_618, mul_assoc, X.matrix_linear_eq_lem_6324, matrix_linear_eq_lem_14046, matrix_linear_eq_lem_14046, map_inv,
    map_mul convexMeasureDef_274, mul_assoc]

theorem convex_measure_eq_lem_7040 (D : ℕ) (v : IsSubmoduleIffPred42 p m) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    X.a (convexMeasureDef_476 0 v) • X.tensorPower D 𝔴 = convexMeasureDef_274 (X.IsSuppAbsLePred D v 𝔴) • (X.convex_measure_le_lem_54 (v + witt_subspace_eq_lem_40 𝔴)).up := by
  induction 𝔴 generalizing v with
  | nil =>
    change X.a (convexMeasureDef_476 0 v) • (1 : ConvexMeasureLatticeNs _) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) = convexMeasureDef_274 1 • (X.convex_measure_le_lem_54 (v + 0)).up
    rw [one_smul, map_one, one_smul, add_zero, submodule_eq_lem_426]
  | cons l 𝔴 ih =>
    rw [convex_measure_eq_lem_3102]
    by_cases h : l.2 = 0
    · rw [convex_measure_eq_lem_2546 X D v h, convex_measure_eq_lem_572 h, h, convex_measure_eq_lem_7370, one_smul, ih]
    · rw [convex_measure_eq_lem_2522 X D v h, convex_measure_eq_lem_1992 h, ← mul_smul, convex_measure_eq_lem_4264 X D v l.1 h, mul_smul, ih, ← mul_smul,
        ← map_mul, add_assoc]

private theorem matrix_linear_eq_lem_6816 (D : ℕ) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    X.tensorPower D 𝔴 = convexMeasureDef_274 (X.IsSuppAbsLePred D 0 𝔴) • (X.convex_measure_le_lem_54 (witt_subspace_eq_lem_40 𝔴)).up := by
  have h := X.convex_measure_eq_lem_7040 D 0 𝔴
  rwa [matrix_linear_eq_lem_3310, map_one, one_smul, zero_add] at h

private theorem matrix_linear_mem_lem_524 {W : CoreArithmeticNs3798 p m} {𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : witt_subspace_eq_lem_40 𝔴 ∈ W := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

private theorem convex_measure_prop_lem_1138 {𝒩 : Set (CoreArithmeticNs3798 p m)} {W : CoreArithmeticNs3798 p m} (hW : ∀ u ∈ W, coreArithmeticDef_62 (convexMeasureDef_40 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ) {𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) {v : IsSubmoduleIffPred42 p m} (core_arithmetic_eq_lem_15176 : v ∈ W) :
    X.MatrixLinearNs2312 𝒩 (X.IsSuppAbsLePred D v 𝔴).1 := by
  have tor : ∀ u ∈ W, ∀ t, X.MatrixLinearNs2312 𝒩 ((X.convex_measure_le_lem_54 u).tor p D t).1 := fun u hu t =>
    MatrixLinearNs2312.polynomial_rings_eq_lem_74 (N := X.convex_measure_le_lem_54 u) (Over.zeta (hW u hu)) (Over.zeta hH) _
  induction 𝔴 generalizing v with
  | nil => exact MatrixLinearNs2312.mvpoly_poly_eq_lem
  | cons l 𝔴 ih =>
    have ih := @ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    have hl := add_mem core_arithmetic_eq_lem_15176 (h l List.mem_cons_self)
    by_cases h0 : l.2 = 0
    · rw [convex_measure_eq_lem_2546 X D v h0]; exact ih core_arithmetic_eq_lem_15176
    · rw [convex_measure_eq_lem_2522 X D v h0]; exact ((tor v core_arithmetic_eq_lem_15176 _).core_arithmetic_eq_lem_90.mul (tor _ hl _)).mul (ih hl)

theorem convex_measure_prop_lem_78 {𝒩 : Set (CoreArithmeticNs3798 p m)} {W : CoreArithmeticNs3798 p m} (hW : ∀ u ∈ W, coreArithmeticDef_62 (convexMeasureDef_40 0 + u.erase 0) ∈ 𝒩) (hH : hyp 1 0 ∈ 𝒩) (D : ℕ)
    {𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : X.Over 𝒩 (X.tensorPower D 𝔴) := by
  rw [matrix_linear_eq_lem_6816]
  exact Over.tensor_liouville_prop_lem_2 (convex_measure_prop_lem_1138 X hW hH D h (zero_mem _)) (Over.zeta (hW _ (matrix_linear_mem_lem_524 h)))

section ArtinGaloisNs846
variable {π : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m}

private theorem convex_measure_eq_zero_lem_1100 (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : witt_subspace_eq_lem_40 (𝔴.map fun l => (π l.1, l.2)) = π (witt_subspace_eq_lem_40 𝔴) := by
  rw [witt_subspace_eq_lem_40, witt_subspace_eq_lem_40, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

private theorem convex_measure_eq_lem_6406 (hπ : MatrixLinearNs1538 π) (D : ℕ) (v : IsSubmoduleIffPred42 p m) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    (X.matrixLinearDef_1102 hπ).MatrixLinearNs2028 (X.IsSuppAbsLePred D v 𝔴) (X.IsSuppAbsLePred D (π v) (𝔴.map fun l => (π l.1, l.2))) := by
  induction 𝔴 generalizing v with
  | nil => exact .mvpoly_poly_eq_lem
  | cons l 𝔴 ih =>
    rw [List.map_cons]
    by_cases h : l.2 = 0
    · rw [convex_measure_eq_lem_2546 X D v h, convex_measure_eq_lem_2546 X D _ (l := (π l.1, l.2)) h]; exact ih v
    · rw [convex_measure_eq_lem_2522 X D v h, convex_measure_eq_lem_2522 X D _ (l := (π l.1, l.2)) h, ← map_add π]
      exact ((X.matrix_linear_prop_lem_1230 hπ v D _).core_arithmetic_eq_lem_90.mul (X.matrix_linear_prop_lem_1230 hπ _ D _)).mul (ih _)

private theorem convex_measure_eq_lem_1492 (hπ : MatrixLinearNs1538 π) (D : ℕ) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    (X.matrixLinearDef_1102 hπ).ConvexMeasureNs1876 (X.tensorPower D 𝔴) (X.tensorPower D (𝔴.map fun l => (π l.1, l.2))) := by
  have h := convex_measure_eq_lem_6406 X hπ D 0 𝔴
  rw [map_zero] at h
  rw [matrix_linear_eq_lem_6816, matrix_linear_eq_lem_6816, convex_measure_eq_zero_lem_1100]
  exact .tensor_liouville_prop_lem_2 h.1 h.2 (X.matrix_linear_eq_lem_12526 hπ _)

private def core_arithmetic_le_lem_6 (z : List ((IsSubmoduleIffPred42 p m × (ι → AlgClosureLoc6 p)) × ℕ)) : List (ℕ × (ι → AlgClosureLoc6 p)) := z.map fun q => (q.2, q.1.2)

private theorem convex_measure_prop_lem_1742 (hπ : MatrixLinearNs1538 π) {z : List ((IsSubmoduleIffPred42 p m × (ι → AlgClosureLoc6 p)) × ℕ)}
    (hz : ∀ q ∈ z, π (convexMeasureDef_40 q.2) = q.1.1.erase 0) (D : ℕ) (i : ι) :
    (X.matrixLinearDef_1102 hπ).ConvexMeasureNs1876 (X.IsPolynomialRingsExistsPred10 (IsPrimeNeZeroPred22 p m (core_arithmetic_le_lem_6 z)) D i) (X.IsPolynomialRingsExistsPred10 (z.map Prod.fst) D i) := by
  have e : ((IsPrimeNeZeroPred22 p m (core_arithmetic_le_lem_6 z)).at i).map (fun l => (π l.1, l.2)) =
      (ConvexMeasureNs874.at (z.map Prod.fst) i).map fun l => (l.1.erase 0, l.2) := by
    simp only [ConvexMeasureNs874.at, IsPrimeNeZeroPred22, core_arithmetic_le_lem_6, List.map_map]
    exact List.map_congr_left fun q hq => Prod.ext (hz q hq) rfl
  have h := convex_measure_eq_lem_1492 X hπ D ((IsPrimeNeZeroPred22 p m (core_arithmetic_le_lem_6 z)).at i)
  rwa [e, zmod_eq_lem_182] at h
end ArtinGaloisNs846

omit [Fact p.Prime] in
private theorem convex_measure_eq_lem_5254 {β : Type} (z : List ((IsSubmoduleIffPred42 p m × β) × ℕ)) :
    (z.map fun q => (q.2, q.1.2)).map Prod.fst = z.map Prod.snd := by
  rw [List.map_map]; rfl

private theorem convex_measure_ne_zero_lem_192 {z : List ((IsSubmoduleIffPred42 p m × (ι → AlgClosureLoc6 p)) × ℕ)} (h : ∀ q ∈ z, q.2 ≠ 0) : ∀ l ∈ core_arithmetic_le_lem_6 z, l.1 ≠ 0 := by
  intro l hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact h q hq

theorem convex_measure_eq_lem_2050 {𝔴 h_step_hyp_61892 : ConvexMeasureNs874 p m ι} (h : 𝔴.Perm h_step_hyp_61892) : CoreArithmeticNs1194 p (X.IsPolynomialRingsExistsPred10 𝔴) (X.IsPolynomialRingsExistsPred10 h_step_hyp_61892) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := matrix_linear_ne_zero_of_zmod_lem_14 𝔴
  obtain ⟨z', e, rfl⟩ := matrix_linear_exists_lem_992 Prod.fst h z rfl
  obtain ⟨c, hc⟩ := X.convex_measure_eq_lem_754 (𝔞 := core_arithmetic_le_lem_6 z) (h_step_hyp_23402 := core_arithmetic_le_lem_6 z') (convex_measure_eq_lem_5254 z ▸ nd) (convex_measure_ne_zero_lem_192 fun q hq => (hz q hq).1)
    (e.map _)
  exact ⟨c, hc.mono fun D hD i => ConvexMeasureCellNs8.convex_measure_eq_lem_3654 (convex_measure_prop_lem_1742 X hπ (fun q hq => (hz q hq).2) D i)
    (convex_measure_prop_lem_1742 X hπ (fun q hq => (hz q (e.mem_iff.2 hq)).2) D i) (hD i)⟩

theorem convex_measure_eq_lem_4288 (𝔴 : ConvexMeasureNs874 p m ι) : ConvexMeasureCellNs4 (X.matrixLinearDef_216 0) p (X.IsPolynomialRingsExistsPred10 𝔴) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := matrix_linear_ne_zero_of_zmod_lem_14 𝔴
  obtain ⟨c, hc⟩ := X.convex_measure_eq_lem_6592 (𝔞 := core_arithmetic_le_lem_6 z) (convex_measure_eq_lem_5254 z ▸ nd) (convex_measure_ne_zero_lem_192 fun q hq => (hz q hq).1)
  refine ⟨c, hc.mono fun D hD i f hf hp => ?_⟩
  have hφ := X.matrix_linear_eq_lem_470 hπ 0 f
  rw [map_zero, X.matrix_linear_eq_lem_8248] at hφ
  have hx := convex_measure_prop_lem_1742 X hπ (fun q hq => (hz q hq).2) D i
  exact ConvexMeasureCellNs8.convex_measure_prop_lem_970 hφ hx hx (hD i f hf hp)
end MatrixLinearNs850

end PlacedTensorLiouville.MatrixLinearNs1650
