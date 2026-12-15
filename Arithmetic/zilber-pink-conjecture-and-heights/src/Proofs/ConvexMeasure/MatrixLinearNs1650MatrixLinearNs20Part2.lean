module

public import Proofs.ConvexMeasure.MatrixLinearNs1650SuppAbsLePart2
public import Proofs.WittSubspace.MatrixLinearNs1650WittSubspace422Part2
import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearNs2532Part2
import Proofs.MatrixLinear.MatrixLinearNs1650WittSubspaceLtPart2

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
  simp only [norm_ne_zero_of_deriv_inj_lem, absDef_16, List.map_map, Function.comp_def, Finset.sum_map_toList]
  exact Finsupp.sum_single x
theorem convex_measure_eq_lem_3638 (𝔴 h_step_hyp_61892 : ConvexMeasureNs874 p m ι) : norm_ne_zero_of_deriv_inj_lem (𝔴 ++ h_step_hyp_61892) = norm_ne_zero_of_deriv_inj_lem 𝔴 + norm_ne_zero_of_deriv_inj_lem h_step_hyp_61892 := by simp [norm_ne_zero_of_deriv_inj_lem]
theorem convex_measure_eq_lem_1662 (χ χ' : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) (w : IsSubmoduleIffPred42 p m) : matrix_linear_le_lem_2338 (χ + χ') w = matrix_linear_le_lem_2338 χ w + matrix_linear_le_lem_2338 χ' w := by
  ext; simp [matrix_linear_le_lem_2338, add_smul]
theorem convex_measure_eq_zero_lem_688 (χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) (w : IsSubmoduleIffPred42 p m) : matrix_linear_le_lem_2338 (-χ) w = -matrix_linear_le_lem_2338 χ w := by
  ext; simp [matrix_linear_le_lem_2338, neg_smul]
theorem convex_measure_eq_zero_lem_678 (w : IsSubmoduleIffPred42 p m) : matrix_linear_le_lem_2338 (0 : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) w = 0 := by simp [matrix_linear_le_lem_2338]
theorem convex_measure_eq_lem_4696 (z : ℤ) (t : ι → AlgClosureLoc6 p) (w : IsSubmoduleIffPred42 p m) :
    matrix_linear_le_lem_2338 (z • matrix_linear_le_of_matrix_lem_2 t) w = Finsupp.single t (z • w) := by
  ext u; by_cases h : t = u <;> simp [matrix_linear_le_lem_2338, matrix_linear_le_of_matrix_lem_2, Finsupp.single_apply, h]
theorem coeff_eq_lem_554 (l : IsSubmoduleIffPred42 p m × (ι → AlgClosureLoc6 p)) (𝔴 : ConvexMeasureNs874 p m ι) :
    norm_ne_zero_of_deriv_inj_lem (l :: 𝔴) = Finsupp.single l.2 l.1 + norm_ne_zero_of_deriv_inj_lem 𝔴 := by simp [norm_ne_zero_of_deriv_inj_lem]
theorem prime_coeff_eq_lem (χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) (w : IsSubmoduleIffPred42 p m) (t : ι → AlgClosureLoc6 p) :
    matrix_linear_le_lem_2338 χ w t = χ.coeff t • w := rfl
theorem convex_measure_eq_lem_4716 (s : ι → AlgClosureLoc6 p) (χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) (w : IsSubmoduleIffPred42 p m) :
    matrix_linear_le_lem_2338 (matrix_linear_le_of_matrix_lem_2 s * χ) w = (matrix_linear_le_lem_2338 χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [matrix_linear_le_lem_2338]
  | add f g hf hg => rw [mul_add, convex_measure_eq_lem_1662, convex_measure_eq_lem_1662, hf, hg, Finsupp.mapDomain_add]
  | single c z => simp [matrix_linear_le_lem_2338, matrix_linear_le_of_matrix_lem_2, MonoidAlgebra.single_mul_single, Finsupp.mapDomain_single]
theorem convex_measure_eq_lem_278 {x : MatrixLinearNs20 p m ι} {l : IsSubmoduleIffPred42 p m × (ι → AlgClosureLoc6 p)} (h : l ∈ absDef_16 x) : l.1 = x l.2 := by
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 h
  rfl
theorem convex_measure_eq_zero_lem_186 {a b : ℕ} (hab : a ≠ b) (χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) {y : MatrixLinearNs20 p m ι}
    (hy : ∀ t, y t a = 0)
        (t : ι → AlgClosureLoc6 p) : (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 b) + y : MatrixLinearNs20 p m ι) t a = 0 := by
  simp [prime_coeff_eq_lem, hy, Finsupp.single_eq_of_ne hab]
private theorem convex_measure_eq_lem_7146 (s : ι → AlgClosureLoc6 p) (𝔴 : ConvexMeasureNs874 p m ι) :
    norm_ne_zero_of_deriv_inj_lem (𝔴.map fun l => (l.1, s * l.2)) = (norm_ne_zero_of_deriv_inj_lem 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [norm_ne_zero_of_deriv_inj_lem]
  | cons l 𝔴 ih =>
    rw [List.map_cons, coeff_eq_lem_554, coeff_eq_lem_554, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
private def matrix_linear_le_lem_378 (a b : ℕ) : MatrixLinearNs20 p m ι →+ MatrixLinearNs20 p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (convexMeasureDef_40 b : IsSubmoduleIffPred42 p m)).toAddMonoidHom
private theorem convex_measure_eq_lem_7052 (a b : ℕ) (x : MatrixLinearNs20 p m ι) (t : ι → AlgClosureLoc6 p) :
    matrix_linear_le_lem_378 a b x t = x t a • convexMeasureDef_40 b := rfl
private theorem convex_measure_eq_lem_6254 (a b : ℕ) (s : ι → AlgClosureLoc6 p) (𝔴 : ConvexMeasureNs874 p m ι) :
    norm_ne_zero_of_deriv_inj_lem (𝔴.flatMap fun l => [l, (l.1 a • convexMeasureDef_40 b, s * l.2)]) =
      norm_ne_zero_of_deriv_inj_lem 𝔴 + (matrix_linear_le_lem_378 a b (norm_ne_zero_of_deriv_inj_lem 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [norm_ne_zero_of_deriv_inj_lem]
  | cons l 𝔴 ih =>
    rw [List.flatMap_cons, convex_measure_eq_lem_3638, ih, coeff_eq_lem_554, coeff_eq_lem_554, coeff_eq_lem_554, map_add, Finsupp.mapDomain_add]
    simp [norm_ne_zero_of_deriv_inj_lem, matrix_linear_le_lem_378, Finsupp.mapDomain_single]
    abel

namespace MatrixLinearNs850
private theorem convex_measure_prop_lem_1098 (x : MatrixLinearNs20 p m ι) (t : ι → AlgClosureLoc6 p) :
    CoreArithmeticNs1194 p (X.IsPolynomialRingsExistsPred10 (absDef_16 x)) (X.IsPolynomialRingsExistsPred10 ((x t, t) :: absDef_16 (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · exact CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => by
      rw [matrix_linear_eq_lem_3348, ht, abs_eq_lem_130, one_smul, Finsupp.erase_of_notMem_support (by simp [ht])]
  have e : absDef_16 (x.erase t) = (x.support.erase t).toList.map fun u => (x u, u) := by
    rw [absDef_16, Finsupp.support_erase]
    exact List.map_congr_left fun u hu =>
      by rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hu))]
  refine X.convex_measure_eq_lem_2050 ?_
  rw [e, absDef_16]
  conv_lhs => rw [← Finset.insert_erase (Finsupp.mem_support_iff.2 ht)]
  exact (Finset.toList_insert (Finset.notMem_erase t _)).map _
def convexMeasureDef_464 (x : MatrixLinearNs20 p m ι) : ℕ → ι → ConvexMeasureLatticeNs (Ω.Sub Unit) := X.convexMeasureDef_320 (absDef_16 x)
def polynomialRingsDef_452 (x : MatrixLinearNs20 p m ι) : ℕ → ι → Ω.F := X.IsPolynomialRingsExistsPred10 (absDef_16 x)
theorem convex_measure_eq_lem_3110 (𝔴 : ConvexMeasureNs874 p m ι) : CoreArithmeticNs1194 p (X.IsPolynomialRingsExistsPred10 𝔴) (X.polynomialRingsDef_452 (norm_ne_zero_of_deriv_inj_lem 𝔴)) := by
  induction 𝔴 with
  | nil => exact CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => by simp [polynomialRingsDef_452, norm_ne_zero_of_deriv_inj_lem, absDef_16]
  | cons l 𝔴 ih =>
    obtain ⟨w, t⟩ := l
    simp only [coeff_eq_lem_554]
    refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => X.matrix_linear_eq_lem_3348 _ _ D i).trans <|
      (ih.smul fun D i => X.artinGaloisDef_1432 0 w D (t i)).trans <|
      ((X.convex_measure_prop_lem_1098 _ t).smul fun D i => X.artinGaloisDef_1432 0 w D (t i)).trans <|
      (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_).trans (X.convex_measure_prop_lem_1098 _ t).symm
    simp [matrix_linear_eq_lem_3348, ← mul_smul, ← convex_measure_eq_lem_1756, Finsupp.erase_add]
theorem convex_measure_eq_lem_2916 (D : ℕ) (i : ι) : X.polynomialRingsDef_452 (0 : MatrixLinearNs20 p m ι) D i = X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) := by
  simp [polynomialRingsDef_452, absDef_16, prime_eq_lem_174]
theorem convex_measure_eq_lem_2802 (𝔴 : ConvexMeasureNs874 p m ι) (x : MatrixLinearNs20 p m ι) :
    CoreArithmeticNs1194 p (fun D i => X.convexMeasureDef_320 𝔴 D i • X.polynomialRingsDef_452 x D i) (X.polynomialRingsDef_452 (norm_ne_zero_of_deriv_inj_lem 𝔴 + x)) := by
  have h := X.convex_measure_eq_lem_3110 (𝔴 ++ absDef_16 x)
  rw [convex_measure_eq_lem_3638, convex_measure_eq_lem_4766] at h
  exact (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => (X.convex_measure_eq_lem_4454 𝔴 (absDef_16 x) D i).symm).trans h
theorem convex_measure_le_lem_1366 (x y : MatrixLinearNs20 p m ι) : CoreArithmeticNs1194 p (fun D i => X.convexMeasureDef_464 x D i • X.polynomialRingsDef_452 y D i) (X.polynomialRingsDef_452 (x + y)) := by
  have h := X.convex_measure_eq_lem_2802 (absDef_16 x) y
  rw [convex_measure_eq_lem_4766] at h
  exact h
theorem convex_measure_eq_lem_7442 (x : MatrixLinearNs20 p m ι) (D : ℕ) (i : ι) {N : CoreArithmeticNs3798 p m} (h : MatrixLinearNs1468 N) (hN : N ≤ hyp 1 0) :
    X.convexMeasureDef_464 x D i • X.ζ N = X.ζ N := by
  simp only [convexMeasureDef_464, convexMeasureDef_320, convexMeasureDef_860]
  generalize (absDef_16 x).at i = w
  induction w with
  | nil => exact one_smul _ _
  | cons l w ih => rw [List.map_cons, List.prod_cons, mul_smul, ih, X.convex_measure_eq_lem_4584 0 _ D _ h hN]
theorem convex_measure_eq_lem_6464 (w : IsSubmoduleIffPred42 p m) :
    CoreArithmeticNs1194 p (X.polynomialRingsDef_452 (Finsupp.single (1 : ι → AlgClosureLoc6 p) w)) fun _ _ => (X.convex_measure_le_lem_54 w).up := by
  have h := (X.convex_measure_eq_lem_3110 [(w, (1 : ι → AlgClosureLoc6 p))]).symm
  rw [show norm_ne_zero_of_deriv_inj_lem [(w, (1 : ι → AlgClosureLoc6 p))] = Finsupp.single 1 w by simp [norm_ne_zero_of_deriv_inj_lem]] at h
  refine h.trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_)
  simp [matrix_linear_eq_lem_3348, prime_eq_lem_174, artinGaloisDef_1432, submodule_eq_lem_426]
theorem convex_measure_prop_lem_678 {𝒩 : Set (CoreArithmeticNs3798 p m)} {W : CoreArithmeticNs3798 p m} (hW : ∀ u ∈ W, coreArithmeticDef_62 (convexMeasureDef_40 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩)
       {x : MatrixLinearNs20 p m ι} (h : ∀ t, x t ∈ W) (D : ℕ) (i : ι) : X.Over 𝒩 (X.polynomialRingsDef_452 x D i) := by
  show X.Over 𝒩 (X.tensorPower D ((absDef_16 x).at i))
  refine X.convex_measure_prop_lem_78 hW hH D fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  rw [convex_measure_eq_lem_278 hl']
  exact h _

variable {a b : ℕ} (ha : a ≠ 0) (χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) {y : MatrixLinearNs20 p m ι} (hy : ∀ t, y t a = 0)
include ha hy
theorem convex_measure_eq_lem_5250 (r : ι → (AlgClosureLoc6 p)ˣ) :
    CoreArithmeticNs1194 p (fun D i => convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (r i)) • X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a) + y) D i)
    (X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 (matrix_linear_le_of_matrix_lem_2 (fun i => (r i : AlgClosureLoc6 p)) * χ) (convexMeasureDef_40 a) + y)) := by
  have c₁ : ∀ D i, MatrixLinearNs2532 (X.core_arithmetic_le_lem_114 (Finsupp.single 0 1 + Finsupp.single a 1)) (X.convexMeasureDef_464 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a)) D i) :=
    X.matrix_linear_prop_lem_858 fun z hz l hl h => by
      rw [convex_measure_eq_lem_278 hz, prime_coeff_eq_lem] at h
      obtain rfl : l = a := by
        by_contra e
        exact h (by simp [Finsupp.single_eq_of_ne e])
      simp [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne ha.symm]
  have c₂ : ∀ D i, MatrixLinearNs2532 (X.core_arithmetic_le_lem_114 (Finsupp.single a 1)) (X.convexMeasureDef_464 y D i) :=
    X.matrix_linear_prop_lem_858 fun z hz l hl h => by
      rw [convex_measure_eq_lem_278 hz] at h
      rw [Finsupp.single_eq_of_ne fun (e : l = a) => h (e ▸ hy _), Finsupp.single_eq_of_ne ha.symm]
  have h_step_hyp_18096 : ConvexMeasureCellNs4 (X.matrixLinearDef_216 0) p (X.polynomialRingsDef_452 y) := X.convex_measure_eq_lem_4288 _
  have hay : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 (Finsupp.single a 1)) p (X.polynomialRingsDef_452 y) :=
    (ConvexMeasureCellNs4.convex_measure_le_lem_2492 (y := fun _ _ => X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))) fun _ _ =>
      X.sum_mem_lem_1840 (submodule_eq_zero_lem_52 _) (matrix_linear_eq_lem_5218 _ 0)).matrix_linear_eq_lem_7018 c₂
  have h0q : ConvexMeasureCellNs4 (X.matrixLinearDef_216 0) p fun D i => X.convexMeasureDef_464 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a)) D i • X.polynomialRingsDef_452 y D i :=
    funext₂ (X.convex_measure_eq_lem_4454 (absDef_16 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a))) (absDef_16 y)) ▸ X.convex_measure_eq_lem_4288 _
  have haq : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 (Finsupp.single a 1)) p fun D i => X.convexMeasureDef_464 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a)) D i • X.polynomialRingsDef_452 y D i := by
    have := X.matrix_linear_eq_lem_4122 ((X.matrix_linear_eq_lem_4122 h_step_hyp_18096 hay).matrix_linear_eq_lem_7018 c₁) (X.matrix_linear_eq_lem_7660 h0q)
    rwa [add_neg_cancel_comm] at this
  have hfix : ∀ D i, convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (Finsupp.single a 1)).tor p D (r i)) • X.polynomialRingsDef_452 y D i = X.polynomialRingsDef_452 y D i :=
    fun D i => by
      show _ • (X.convexMeasureDef_464 y D i • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))) = X.convexMeasureDef_464 y D i • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))
      rw [← mul_smul, ← (c₂ D i).matrix_linear_eq_lem_7898, mul_smul]
      exact congrArg (X.convexMeasureDef_464 y D i • ·) (X.matrix_linear_eq_lem_12674 _ 0 D _)
  refine ((X.convex_measure_le_lem_1366 _ y).symm.smul fun D i => convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (r i))).trans ?_
  refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_).trans
    (((X.matrix_linear_eq_lem_13180 h0q haq r).smul fun D i =>
      (convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (Finsupp.single 0 1)).tor p D (r i)))⁻¹).symm.trans ?_)
  · simp [mul_smul, matrixLinearDef_216]
  refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_).trans
    (((X.matrix_linear_eq_lem_13180 h_step_hyp_18096 hay r).smul fun D i =>
      (convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (Finsupp.single 0 1)).tor p D (r i)))⁻¹ * X.convexMeasureDef_464 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a)) D i).trans ?_)
  · rw [← mul_smul (convexMeasureDef_274 _) (X.convexMeasureDef_464 _ D i), ← (c₁ D i).matrix_linear_eq_lem_7898]
    simp only [mul_smul]
  refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_).trans ((X.convex_measure_eq_lem_2802 ((absDef_16 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a))).map fun l =>
    (l.1, (fun i => (r i : AlgClosureLoc6 p)) * l.2)) y).trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_))
  · simp only [map_mul, mul_smul, hfix]
    rw [← X.matrix_linear_eq_lem_840, map_inv, mul_smul, mul_smul]
    rfl
  · rw [convex_measure_eq_lem_7146, convex_measure_eq_lem_4766, convex_measure_eq_lem_4716]
theorem convex_measure_eq_lem_2244 (hb : b ≠ 0) (hab : a ≠ b) (s : ι → AlgClosureLoc6 p) :
    CoreArithmeticNs1194 p (fun D i => X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (s i) • X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a) + y) D i)
      (X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a) + (matrix_linear_le_lem_2338 (matrix_linear_le_of_matrix_lem_2 s * χ) (convexMeasureDef_40 b) + y))) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ι → (AlgClosureLoc6 p)ˣ, ∀ i, s i ≠ 0 → (r i : AlgClosureLoc6 p) = s i :=
    ⟨fun i => if h : s i = 0 then 1 else Units.mk0 (s i) h, fun i h => by simp [h]⟩
  have hs : (fun i => if s i = 0 then (0 : AlgClosureLoc6 p) else 1) * (fun i => (r i : AlgClosureLoc6 p)) = s :=
    funext fun i => by by_cases h : s i = 0 <;> simp [h, hr]
  have h_eq_hyp_1168 : matrix_linear_le_lem_378 a b (matrix_linear_le_lem_2338 (matrix_linear_le_of_matrix_lem_2 (fun i => (r i : AlgClosureLoc6 p)) * χ) (convexMeasureDef_40 a) + y) =
      matrix_linear_le_lem_2338 (matrix_linear_le_of_matrix_lem_2 (fun i => (r i : AlgClosureLoc6 p)) * χ) (convexMeasureDef_40 b) := by
    ext t : 1
    simp [convex_measure_eq_lem_7052, prime_coeff_eq_lem, hy]
  let S := fun D i => convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (r i))
  refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_).trans <|
    ((X.convex_measure_eq_lem_5250 ha χ hy r).smul fun D i =>
      (S D i)⁻¹ * if s i = 0 then 1 else X.a (convexMeasureDef_476 a (convexMeasureDef_40 b))).trans <|
    (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => (mul_smul _ _ _).trans
      (congrArg ((S D i)⁻¹ • ·) (X.matrix_linear_eq_zero_lem_1160 ha hb hab s _ D i))).trans <|
    ((X.convex_measure_eq_lem_3110 _).smul fun D i => (S D i)⁻¹).trans <|
    (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_).trans <|
    ((X.convex_measure_eq_lem_5250 ha χ (convex_measure_eq_zero_lem_186 hab (matrix_linear_le_of_matrix_lem_2 s * χ) hy) r).symm.smul fun D i => (S D i)⁻¹).trans <|
    CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => inv_smul_smul _ _
  · unfold artinGaloisDef_1432
    split_ifs with h
    · simp [S]
    · simp [S, mul_smul, show Units.mk0 (s i) h = r i from Units.ext (hr i h).symm]
  · rw [convex_measure_eq_lem_6254, convex_measure_eq_lem_4766, h_eq_hyp_1168, ← convex_measure_eq_lem_4716, ← mul_assoc, ← matrix_det_prod_eq_lem_48, hs, add_comm (matrix_linear_le_lem_2338 _ (convexMeasureDef_40 b)),
      add_assoc]
theorem convex_measure_eq_lem_5814 (hb : b ≠ 0) (hab : a ≠ b) (s : ι → AlgClosureLoc6 p) :
    CoreArithmeticNs1194 p (fun D i => (X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (s i))⁻¹ • X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a) + y) D i)
      (X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a) + (matrix_linear_le_lem_2338 (-(matrix_linear_le_of_matrix_lem_2 s * χ)) (convexMeasureDef_40 b) + y))) := by
  have h := X.convex_measure_eq_lem_2244 ha χ (convex_measure_eq_zero_lem_186 hab (-(matrix_linear_le_of_matrix_lem_2 s * χ)) hy) hb hab s
  refine ((h.trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => by rw [convex_measure_eq_zero_lem_688, add_neg_cancel_left])).smul fun D i =>
    (X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (s i))⁻¹).symm.trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => inv_smul_smul _ _)
end MatrixLinearNs850

end PlacedTensorLiouville.MatrixLinearNs1650
