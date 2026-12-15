module

public import Proofs.ConvexMeasure.MatrixLinearNs1650SuppAbsLe
public import Proofs.WittSubspace.MatrixLinearNs1650WittSubspace422
import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearNs2532

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}

abbrev MatrixLinearNs20 (p m : ℕ) [Fact p.Prime] (ι : Type) := (ι → AlgClosureLoc6 p) →₀ IsSubmoduleIffPred42 p m
def norm_ne_zero_of_deriv_inj_lem (𝔴 : ConvexMeasureNs874 p m ι) : MatrixLinearNs20 p m ι := (𝔴.map fun l => Finsupp.single l.2 l.1).sum
def absDef_16 (x : MatrixLinearNs20 p m ι) : ConvexMeasureNs874 p m ι := x.support.toList.map fun t => (x t, t)
def matrix_linear_le_lem_2338 (χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) (w : IsSubmoduleIffPred42 p m) : MatrixLinearNs20 p m ι := χ.coeff.mapRange (· • w) (zero_smul _ _)
theorem convex_measure_eq_lem_4766 (x : MatrixLinearNs20 p m ι) : norm_ne_zero_of_deriv_inj_lem (absDef_16 x) = x := by
  rw [norm_ne_zero_of_deriv_inj_lem, absDef_16, List.map_map]
  exact (Finset.sum_map_toList _ _).trans (Finsupp.sum_single x)
theorem convex_measure_eq_lem_3638 (𝔴 h_step_hyp_61892 : ConvexMeasureNs874 p m ι) : norm_ne_zero_of_deriv_inj_lem (𝔴 ++ h_step_hyp_61892) = norm_ne_zero_of_deriv_inj_lem 𝔴 + norm_ne_zero_of_deriv_inj_lem h_step_hyp_61892 := by simp [norm_ne_zero_of_deriv_inj_lem]
theorem convex_measure_eq_lem_1662 (χ χ' : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) (w : IsSubmoduleIffPred42 p m) : matrix_linear_le_lem_2338 (χ + χ') w = matrix_linear_le_lem_2338 χ w + matrix_linear_le_lem_2338 χ' w := by
  ext1 t
  simp [matrix_linear_le_lem_2338, add_smul]
theorem convex_measure_eq_zero_lem_688 (χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) (w : IsSubmoduleIffPred42 p m) : matrix_linear_le_lem_2338 (-χ) w = -matrix_linear_le_lem_2338 χ w := by
  ext1 t
  simp [matrix_linear_le_lem_2338]
theorem convex_measure_eq_zero_lem_678 (w : IsSubmoduleIffPred42 p m) : matrix_linear_le_lem_2338 (0 : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) w = 0 := by simp [matrix_linear_le_lem_2338]
theorem convex_measure_eq_lem_4696 (z : ℤ) (t : ι → AlgClosureLoc6 p) (w : IsSubmoduleIffPred42 p m) : matrix_linear_le_lem_2338 (z • matrix_linear_le_of_matrix_lem_2 t) w = Finsupp.single t (z • w) := by
  simp [matrix_linear_le_lem_2338, matrix_linear_le_of_matrix_lem_2]
theorem coeff_eq_lem_554 (l : IsSubmoduleIffPred42 p m × (ι → AlgClosureLoc6 p)) (𝔴 : ConvexMeasureNs874 p m ι) : norm_ne_zero_of_deriv_inj_lem (l :: 𝔴) = Finsupp.single l.2 l.1 + norm_ne_zero_of_deriv_inj_lem 𝔴 := by
  simp [norm_ne_zero_of_deriv_inj_lem]
theorem prime_coeff_eq_lem (χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) (w : IsSubmoduleIffPred42 p m) (t : ι → AlgClosureLoc6 p) : matrix_linear_le_lem_2338 χ w t = χ.coeff t • w := rfl
theorem convex_measure_eq_lem_4716 (s : ι → AlgClosureLoc6 p) (χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) (w : IsSubmoduleIffPred42 p m) :
    matrix_linear_le_lem_2338 (matrix_linear_le_of_matrix_lem_2 s * χ) w = (matrix_linear_le_lem_2338 χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [convex_measure_eq_zero_lem_678]
  | add χ χ' h h' => rw [mul_add, convex_measure_eq_lem_1662, convex_measure_eq_lem_1662, Finsupp.mapDomain_add, h, h']
  | single t z => simp [matrix_linear_le_lem_2338, matrix_linear_le_of_matrix_lem_2, MonoidAlgebra.single_mul_single]
theorem convex_measure_eq_lem_278 {x : MatrixLinearNs20 p m ι} {l : IsSubmoduleIffPred42 p m × (ι → AlgClosureLoc6 p)} (h : l ∈ absDef_16 x) : l.1 = x l.2 := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 h
  rfl
theorem convex_measure_eq_zero_lem_186 {a b : ℕ} (hab : a ≠ b) (χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) {y : MatrixLinearNs20 p m ι} (hy : ∀ t, y t a = 0)
    (t : ι → AlgClosureLoc6 p) : (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 b) + y : MatrixLinearNs20 p m ι) t a = 0 := by
  rw [Finsupp.add_apply, Finsupp.add_apply, hy, prime_coeff_eq_lem, Finsupp.smul_apply, Finsupp.single_eq_of_ne hab,
    _root_.smul_zero, add_zero]
private theorem convex_measure_eq_lem_7146 (s : ι → AlgClosureLoc6 p) (𝔴 : ConvexMeasureNs874 p m ι) :
    norm_ne_zero_of_deriv_inj_lem (𝔴.map fun l => (l.1, s * l.2)) = (norm_ne_zero_of_deriv_inj_lem 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [norm_ne_zero_of_deriv_inj_lem]
  | cons l 𝔴 ih => rw [List.map_cons, coeff_eq_lem_554, coeff_eq_lem_554, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
private def matrix_linear_le_lem_378 (a b : ℕ) : MatrixLinearNs20 p m ι →+ MatrixLinearNs20 p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (convexMeasureDef_40 b : IsSubmoduleIffPred42 p m)).toAddMonoidHom
private theorem convex_measure_eq_lem_7052 (a b : ℕ) (x : MatrixLinearNs20 p m ι) (t : ι → AlgClosureLoc6 p) : matrix_linear_le_lem_378 a b x t = x t a • convexMeasureDef_40 b := rfl
private theorem convex_measure_eq_lem_6254 (a b : ℕ) (s : ι → AlgClosureLoc6 p) (𝔴 : ConvexMeasureNs874 p m ι) :
    norm_ne_zero_of_deriv_inj_lem (𝔴.flatMap fun l => [l, (l.1 a • convexMeasureDef_40 b, s * l.2)]) = norm_ne_zero_of_deriv_inj_lem 𝔴 + (matrix_linear_le_lem_378 a b (norm_ne_zero_of_deriv_inj_lem 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [norm_ne_zero_of_deriv_inj_lem]
  | cons l 𝔴 ih =>
    have h : matrix_linear_le_lem_378 a b (Finsupp.single l.2 l.1 : MatrixLinearNs20 p m ι) = Finsupp.single l.2 (l.1 a • convexMeasureDef_40 b) :=
      Finsupp.mapRange_single (hf := map_zero _)
    rw [List.flatMap_cons, convex_measure_eq_lem_3638, ih, coeff_eq_lem_554, coeff_eq_lem_554, coeff_eq_lem_554, map_add, h, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, show norm_ne_zero_of_deriv_inj_lem ([] : ConvexMeasureNs874 p m ι) = 0 from rfl]
    abel

namespace MatrixLinearNs850
private theorem convex_measure_prop_lem_1098 (x : MatrixLinearNs20 p m ι) (t : ι → AlgClosureLoc6 p) :
    CoreArithmeticNs1194 p (X.IsPolynomialRingsExistsPred10 (absDef_16 x)) (X.IsPolynomialRingsExistsPred10 ((x t, t) :: absDef_16 (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · refine CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_
    rw [matrix_linear_eq_lem_3348, ht, abs_eq_lem_130, one_smul, Finsupp.erase_of_notMem_support (by simpa using ht)]
  · have h : absDef_16 (x.erase t) = (x.support.erase t).toList.map fun s => (x s, s) := by
      rw [absDef_16, Finsupp.support_erase]
      refine List.map_congr_left fun s hs => ?_
      rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hs))]
    rw [h, absDef_16]
    refine X.convex_measure_eq_lem_2050 (List.Perm.map (fun s => (x s, s)) (l₂ := t :: (x.support.erase t).toList) ?_)
    have h' := Finset.toList_insert (Finset.notMem_erase t x.support)
    rwa [Finset.insert_erase (Finsupp.mem_support_iff.2 ht)] at h'
private theorem abs_eq_lem_330 (𝔴 : ConvexMeasureNs874 p m ι) : CoreArithmeticNs1194 p (X.IsPolynomialRingsExistsPred10 𝔴) (X.IsPolynomialRingsExistsPred10 (absDef_16 (norm_ne_zero_of_deriv_inj_lem 𝔴))) := by
  induction 𝔴 with
  | nil => exact CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => by simp [norm_ne_zero_of_deriv_inj_lem, absDef_16]
  | cons l 𝔴 ih =>
    have h := (ih.trans (X.convex_measure_prop_lem_1098 (norm_ne_zero_of_deriv_inj_lem 𝔴) l.2)).smul fun D i => X.artinGaloisDef_1432 0 l.1 D (l.2 i)
    refine ((CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => X.matrix_linear_eq_lem_3348 l 𝔴 D i).trans h).trans
      ((CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_).trans (X.convex_measure_prop_lem_1098 (norm_ne_zero_of_deriv_inj_lem (l :: 𝔴)) l.2).symm)
    rw [coeff_eq_lem_554, matrix_linear_eq_lem_3348, matrix_linear_eq_lem_3348, Finsupp.erase_add, Finsupp.erase_single, zero_add, Finsupp.add_apply,
      Finsupp.single_eq_same, convex_measure_eq_lem_1756, mul_smul]
theorem convex_measure_eq_lem_7150 {𝔴 h_step_hyp_61892 : ConvexMeasureNs874 p m ι} (h : norm_ne_zero_of_deriv_inj_lem 𝔴 = norm_ne_zero_of_deriv_inj_lem h_step_hyp_61892) : CoreArithmeticNs1194 p (X.IsPolynomialRingsExistsPred10 𝔴) (X.IsPolynomialRingsExistsPred10 h_step_hyp_61892) :=
  (X.abs_eq_lem_330 𝔴).trans (h ▸ (X.abs_eq_lem_330 h_step_hyp_61892).symm)
def convexMeasureDef_464 (x : MatrixLinearNs20 p m ι) : ℕ → ι → ConvexMeasureLatticeNs (Ω.Sub Unit) := X.convexMeasureDef_320 (absDef_16 x)
def polynomialRingsDef_452 (x : MatrixLinearNs20 p m ι) : ℕ → ι → Ω.F := X.IsPolynomialRingsExistsPred10 (absDef_16 x)
theorem convex_measure_eq_lem_3110 (𝔴 : ConvexMeasureNs874 p m ι) : CoreArithmeticNs1194 p (X.IsPolynomialRingsExistsPred10 𝔴) (X.polynomialRingsDef_452 (norm_ne_zero_of_deriv_inj_lem 𝔴)) := X.convex_measure_eq_lem_7150 (convex_measure_eq_lem_4766 _).symm
theorem convex_measure_eq_lem_2916 (D : ℕ) (i : ι) : X.polynomialRingsDef_452 (0 : MatrixLinearNs20 p m ι) D i = X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) := by
  simp [polynomialRingsDef_452, absDef_16, prime_eq_lem_174]
theorem convex_measure_eq_lem_2802 (𝔴 : ConvexMeasureNs874 p m ι) (x : MatrixLinearNs20 p m ι) : CoreArithmeticNs1194 p (fun D i => X.convexMeasureDef_320 𝔴 D i • X.polynomialRingsDef_452 x D i) (X.polynomialRingsDef_452 (norm_ne_zero_of_deriv_inj_lem 𝔴 + x)) :=
  (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => (X.convex_measure_eq_lem_4454 𝔴 (absDef_16 x) D i).symm).trans (X.convex_measure_eq_lem_7150 (by rw [convex_measure_eq_lem_3638, convex_measure_eq_lem_4766, convex_measure_eq_lem_4766]))
theorem convex_measure_le_lem_1366 (x y : MatrixLinearNs20 p m ι) : CoreArithmeticNs1194 p (fun D i => X.convexMeasureDef_464 x D i • X.polynomialRingsDef_452 y D i) (X.polynomialRingsDef_452 (x + y)) := by
  simpa only [convex_measure_eq_lem_4766, convexMeasureDef_464] using X.convex_measure_eq_lem_2802 (absDef_16 x) y
theorem convex_measure_eq_lem_7442 (x : MatrixLinearNs20 p m ι) (D : ℕ) (i : ι) {N : CoreArithmeticNs3798 p m} (h : MatrixLinearNs1468 N) (hN : N ≤ hyp 1 0) :
    X.convexMeasureDef_464 x D i • X.ζ N = X.ζ N := by
  rw [convexMeasureDef_464]
  induction absDef_16 x with
  | nil => exact one_smul _ _
  | cons l 𝔴 ih => rw [matrix_linear_eq_lem_2954, mul_smul, ih, X.convex_measure_eq_lem_4584 0 _ D _ h hN]
theorem convex_measure_eq_lem_6464 (w : IsSubmoduleIffPred42 p m) : CoreArithmeticNs1194 p (X.polynomialRingsDef_452 (Finsupp.single (1 : ι → AlgClosureLoc6 p) w)) fun _ _ => (X.convex_measure_le_lem_54 w).up := by
  have h : norm_ne_zero_of_deriv_inj_lem [(w, (1 : ι → AlgClosureLoc6 p))] = Finsupp.single 1 w := by simp [norm_ne_zero_of_deriv_inj_lem]
  refine (h ▸ (X.convex_measure_eq_lem_3110 [(w, 1)]).symm).trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_)
  have h1 : Units.mk0 (1 : AlgClosureLoc6 p) one_ne_zero = 1 := Units.ext rfl
  rw [matrix_linear_eq_lem_3348, prime_eq_lem_174]
  change X.artinGaloisDef_1432 0 w D 1 • _ = _
  rw [artinGaloisDef_1432, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.matrix_linear_eq_lem_3236 _ (submodule_eq_zero_lem_52 _), submodule_eq_lem_302, matrix_linear_eq_lem_12624, Finsupp.single_eq_same, one_smul]
  rfl
theorem convex_measure_prop_lem_678 {𝒩 : Set (CoreArithmeticNs3798 p m)} {W : CoreArithmeticNs3798 p m} (hW : ∀ u ∈ W, coreArithmeticDef_62 (convexMeasureDef_40 0 + u.erase 0) ∈ 𝒩) (hH : hyp 1 0 ∈ 𝒩)
    {x : MatrixLinearNs20 p m ι} (h : ∀ t, x t ∈ W) (D : ℕ) (i : ι) : X.Over 𝒩 (X.polynomialRingsDef_452 x D i) := by
  refine X.convex_measure_prop_lem_78 hW hH D fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact convex_measure_eq_lem_278 hl' ▸ h l'.2

variable {a b : ℕ} (ha : a ≠ 0) (χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) {y : MatrixLinearNs20 p m ι} (hy : ∀ t, y t a = 0)
include ha hy
theorem convex_measure_eq_lem_5250 (r : ι → (AlgClosureLoc6 p)ˣ) : CoreArithmeticNs1194 p (fun D i => convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (r i)) • X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a) + y) D i)
    (X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 (matrix_linear_le_of_matrix_lem_2 (fun i => (r i : AlgClosureLoc6 p)) * χ) (convexMeasureDef_40 a) + y)) := by
  have c₁ : ∀ D i, MatrixLinearNs2532 (X.core_arithmetic_le_lem_114 (Finsupp.single 0 1 + Finsupp.single a 1)) (X.convexMeasureDef_464 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a)) D i) :=
    X.matrix_linear_prop_lem_858 fun x hx l _ hl => by
      obtain rfl : l = a := by
        by_contra h
        exact hl (by rw [convex_measure_eq_lem_278 hx, prime_coeff_eq_lem, Finsupp.smul_apply, Finsupp.single_eq_of_ne h, _root_.smul_zero])
      simp [ha, ha.symm]
  have c₂ : ∀ D i, MatrixLinearNs2532 (X.matrixLinearDef_216 a) (X.convexMeasureDef_464 y D i) := X.matrix_linear_prop_lem_858 fun x hx l _ hl => by
    have h : l ≠ a := fun h => hl (by rw [convex_measure_eq_lem_278 hx, h, hy])
    rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne ha.symm]
  have y₀ : ConvexMeasureCellNs4 (X.matrixLinearDef_216 0) p (X.polynomialRingsDef_452 y) := X.convex_measure_eq_lem_4288 _
  have h_step_hyp_408 : ConvexMeasureCellNs4 (X.matrixLinearDef_216 a) p (X.polynomialRingsDef_452 y) :=
    (ConvexMeasureCellNs4.convex_measure_le_lem_2492 fun _ _ => X.sum_mem_lem_1840 (submodule_eq_zero_lem_52 (convexMeasureDef_40 0)) (matrix_linear_eq_lem_5218 _ 0)).matrix_linear_eq_lem_7018 c₂
  have fix : ∀ D i, convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (r i)) • X.polynomialRingsDef_452 y D i = X.polynomialRingsDef_452 y D i := fun D i => by
    rw [polynomialRingsDef_452, matrix_linear_eq_lem_11054, ← mul_smul, ← convexMeasureDef_464, ← (c₂ D i).matrix_linear_eq_lem_7898, mul_smul, matrixLinearDef_216, matrix_linear_eq_lem_12674]
  have q₀ := (X.convex_measure_eq_lem_4288 (absDef_16 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a) + y))).convex_measure_eq_lem_564 (X.convex_measure_le_lem_1366 _ y).symm
  have h_eq_hyp_2960 := matrix_linear_eq_lem_4122 ((matrix_linear_eq_lem_4122 y₀ h_step_hyp_408).matrix_linear_eq_lem_7018 c₁) (matrix_linear_eq_lem_7660 q₀)
  rw [add_neg_cancel_comm] at h_eq_hyp_2960
  have s₁ := ((matrix_linear_eq_lem_13180 q₀ h_eq_hyp_2960 r).smul fun D i => convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (r i))⁻¹).symm
  have s₂ := (matrix_linear_eq_lem_13180 y₀ h_step_hyp_408 r).smul fun D i => convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (r i))⁻¹ * X.convexMeasureDef_464 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a)) D i
  have s₃ := X.convex_measure_eq_lem_2802 ((absDef_16 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a))).map fun x => (x.1, (fun i => (r i : AlgClosureLoc6 p)) * x.2)) y
  rw [convex_measure_eq_lem_7146, convex_measure_eq_lem_4766, ← convex_measure_eq_lem_4716] at s₃
  refine ((X.convex_measure_le_lem_1366 _ y).symm.smul _).trans (((CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_).trans s₁).trans
    (((CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_).trans s₂).trans ((CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_).trans s₃)))
  · rw [map_mul, mul_smul, map_inv]
    exact (inv_smul_smul _ _).symm
  · rw [mul_smul, ← mul_smul _ (X.convexMeasureDef_464 _ D i), ← (c₁ D i).matrix_linear_eq_lem_7898, mul_smul]
  · rw [map_mul, mul_smul (convexMeasureDef_274 _) (convexMeasureDef_274 _), ← X.matrix_linear_eq_lem_840, mul_smul _ (convexMeasureDef_274 _)]
    exact congrArg _ (congrArg _ (fix D i))
theorem convex_measure_eq_lem_2244 (hb : b ≠ 0) (hab : a ≠ b) (s : ι → AlgClosureLoc6 p) :
    CoreArithmeticNs1194 p (fun D i => X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (s i) • X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a) + y) D i)
      (X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a) + (matrix_linear_le_lem_2338 (matrix_linear_le_of_matrix_lem_2 s * χ) (convexMeasureDef_40 b) + y))) := by
  classical
  let r : ι → (AlgClosureLoc6 p)ˣ := fun i => if h : s i = 0 then 1 else Units.mk0 _ h
  let ε : ι → AlgClosureLoc6 p := fun i => if s i = 0 then 0 else 1
  let g : ι → ConvexMeasureLatticeNs (Ω.Sub Unit) := fun i => if s i = 0 then 1 else X.a (convexMeasureDef_476 a (convexMeasureDef_40 b))
  have hs : matrix_linear_le_of_matrix_lem_2 ε * matrix_linear_le_of_matrix_lem_2 (fun i => (r i : AlgClosureLoc6 p)) = matrix_linear_le_of_matrix_lem_2 s := by
    rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, MonoidAlgebra.single_mul_single, one_mul, matrix_linear_le_of_matrix_lem_2]
    congr 1
    funext i
    by_cases h : s i = 0 <;> simp [ε, r, h]
  have hγ : ∀ D i, X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (s i) =
      (convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (r i)))⁻¹ * g i * convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (r i)) := fun D i => by
    by_cases h : s i = 0 <;> simp [artinGaloisDef_1432, r, g, h]
  have hy' := convex_measure_eq_zero_lem_186 hab (matrix_linear_le_of_matrix_lem_2 s * χ) hy
  set χ' := matrix_linear_le_of_matrix_lem_2 (fun i => (r i : AlgClosureLoc6 p)) * χ with hχ'
  have hc : matrix_linear_le_lem_378 a b (matrix_linear_le_lem_2338 χ' (convexMeasureDef_40 a) + y) = matrix_linear_le_lem_2338 χ' (convexMeasureDef_40 b) := by
    ext1 t
    rw [convex_measure_eq_lem_7052, Finsupp.add_apply, Finsupp.add_apply, hy, add_zero, prime_coeff_eq_lem, prime_coeff_eq_lem, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_assoc, one_smul]
  have s₁ := (X.convex_measure_eq_lem_5250 ha χ hy r).smul fun _ i => g i
  have s₂ := X.convex_measure_eq_lem_3110 ((absDef_16 (matrix_linear_le_lem_2338 χ' (convexMeasureDef_40 a) + y)).flatMap fun l => [l, (l.1 a • convexMeasureDef_40 b, ε * l.2)])
  rw [convex_measure_eq_lem_6254, convex_measure_eq_lem_4766, hc, ← convex_measure_eq_lem_4716, hχ', ← mul_assoc, hs, add_assoc, add_comm y] at s₂
  have s₃ := (s₁.trans ((CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => X.matrix_linear_eq_zero_lem_1160 ha hb hab s _ D i).trans s₂)).trans (X.convex_measure_eq_lem_5250 ha χ hy' r).symm
  refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_).trans ((s₃.smul fun D i => (convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (r i)))⁻¹).trans
    (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => inv_smul_smul _ _))
  rw [hγ, mul_smul, mul_smul]
theorem convex_measure_eq_lem_5814 (hb : b ≠ 0) (hab : a ≠ b) (s : ι → AlgClosureLoc6 p) :
    CoreArithmeticNs1194 p (fun D i => (X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (s i))⁻¹ • X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a) + y) D i)
      (X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a) + (matrix_linear_le_lem_2338 (-(matrix_linear_le_of_matrix_lem_2 s * χ)) (convexMeasureDef_40 b) + y))) := by
  have hy' := convex_measure_eq_zero_lem_186 hab (-(matrix_linear_le_of_matrix_lem_2 s * χ)) hy
  have h := X.convex_measure_eq_lem_2244 ha χ hy' hb hab s
  rw [convex_measure_eq_zero_lem_688, add_neg_cancel_left, ← convex_measure_eq_zero_lem_688] at h
  exact (h.smul fun D i => (X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (s i))⁻¹).symm.trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => inv_smul_smul _ _)
end MatrixLinearNs850

end PlacedTensorLiouville.MatrixLinearNs1650
