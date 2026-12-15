module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs2748
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSpecPart2
import Proofs.TensorLiouville.CoreArithmeticNs1600ConvexMeasureExistsPart2

@[expose] public section

open Finset

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552.TensorLiouvilleNs6
variable {g m : ℕ}

theorem euclid_sqrt_abs_le_lem_2 (a b : EuclideanPlaneR2) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_abs (a 0 - b 0), sq_abs (a 1 - b 1),
    mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

theorem abs_le_lem_710 (s : ConvexMeasureIncNs g) (i : Fin 2) : |coreArithmeticDef_2716 s i| ≤ 2 := CoreArithmeticNs1600.abs_le_lem_710 s i

theorem abs_le_lem_2288 (e : ConvexMeasureIndexNs2 g) (i : Fin 2) : |coreArithmeticDef_466 e i| ≤ 2 :=
  CoreArithmeticNs1600.abs_le_lem_2288 e i

theorem abs_eq_lem_1406 (s : ConvexMeasureIncNs g) (l : CoreArithmeticNs2748) :
    |coreArithmeticDef_2716 s 0 - coreArithmeticDef_466 (coreArithmeticDef_1676 s l) 0| + |coreArithmeticDef_2716 s 1 - coreArithmeticDef_466 (coreArithmeticDef_1676 s l) 1| = 1 / g := by
  obtain ⟨i, b⟩ := l
  rw [CoreArithmeticNs1600.tensor_liouville_lt_lem_38 s i, CoreArithmeticNs1600.tensor_liouville_eq_lem_88, CoreArithmeticNs1600.abs_eq_lem_134]
  cases b <;> simp [CoreArithmeticNs1600.tensor_liouville_eq_lem_472, CoreArithmeticNs1600.tensor_liouville_lt_lem_34]

theorem abs_le_lem_1898 (p : CoreArithmeticNs2422 m) (i : Fin 2) : |coreArithmeticDef_968 p i| ≤ 2 := by
  show |(p i : ℝ) / m - 2| ≤ 2
  have h : (p i : ℝ) ≤ 4 * m := by exact_mod_cast Nat.lt_succ_iff.1 (p i).2
  have h4 : (p i : ℝ) / m ≤ 4 := div_le_of_le_mul₀ (by positivity) (by norm_num) h
  exact abs_le.2 ⟨by linarith [show 0 ≤ (p i : ℝ) / m by positivity], by linarith⟩

theorem tensor_liouville_eq_lem_850 (hm : 0 < m) (a b : Bool) :
    coreArithmeticDef_968 (IsMatrixCoeffMatrixEqZeroPred m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext i; fin_cases i <;> cases a <;> cases b <;> simp [coreArithmeticDef_968, IsMatrixCoeffMatrixEqZeroPred, hm'] <;> norm_num

def polynomial_rings_prop_lem_22 (m : ℕ) : CoreArithmeticNs2422 m := fun _ => ⟨2 * m, by omega⟩

theorem tensor_liouville_eq_zero_lem_18 (hm : 0 < m) {d : CoreArithmeticNs2422 m → CoreArithmeticNs2422 m → ℝ} (hd : IsCoreArithmeticNePred d) (p : CoreArithmeticNs2422 m) :
    d (polynomial_rings_prop_lem_22 m) p ≤ 4 := by
  refine (hd _ _ fun a b h => ?_).trans ((euclid_sqrt_abs_le_lem_2 _ _).trans ?_)
  · have h0 := congrFun (Prod.ext_iff.1 h).1 0
    cases a <;> simp [polynomial_rings_prop_lem_22, IsMatrixCoeffMatrixEqZeroPred, Fin.ext_iff] at h0 <;> omega
  · have hm' : (m : ℝ) ≠ 0 := by positivity
    have h0 : ∀ i, coreArithmeticDef_968 (polynomial_rings_prop_lem_22 m) i = 0 := fun i => by
      show (((2 * m : ℕ) : ℝ)) / m - 2 = 0
      field_simp; push_cast; ring
    rw [h0, h0, zero_sub, zero_sub, abs_neg, abs_neg]
    linarith [abs_le_lem_1898 p 0, abs_le_lem_1898 p 1]

private theorem tensor_liouville_eq_lem_666 (hm : 0 < m) {a b a' b' : Bool} (h : IsMatrixCoeffMatrixEqZeroPred m a b = IsMatrixCoeffMatrixEqZeroPred m a' b') :
    a = a' ∧ b = b' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [IsMatrixCoeffMatrixEqZeroPred, Fin.ext_iff] at h0 h1 ⊢ <;> omega

private theorem tensor_liouville_le_lem_26 (hm : 0 < m) {d : CoreArithmeticNs2422 m → CoreArithmeticNs2422 m → ℝ} (hd : IsCoreArithmeticNePred d)
    {a b a' b' : Bool} (h : a = a' ∨ b = b') : d (IsMatrixCoeffMatrixEqZeroPred m a b) (IsMatrixCoeffMatrixEqZeroPred m a' b') ≤ 4 := by
  refine (hd _ _ fun c e h' => ?_).trans ((euclid_sqrt_abs_le_lem_2 _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    obtain ⟨rfl, rfl⟩ := tensor_liouville_eq_lem_666 hm h1
    obtain ⟨rfl, rfl⟩ := tensor_liouville_eq_lem_666 hm h2
    cases a <;> cases b <;> simp at h
  · rw [tensor_liouville_eq_lem_850 hm, tensor_liouville_eq_lem_850 hm]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h <;> norm_num

theorem tensor_liouville_le_lem_60 (hm : 0 < m) (F : LogPlacedTensorCost (CoreArithmeticNs2422 m)) (hd : IsCoreArithmeticNePred F.d) :
    coreArithmeticDef_1420 F.d ≤ 8 * √2 := by
  have q := F.convexMeasureDef_116 (IsMatrixCoeffMatrixEqZeroPred m true true) (IsMatrixCoeffMatrixEqZeroPred m true false) (IsMatrixCoeffMatrixEqZeroPred m false false)
    (IsMatrixCoeffMatrixEqZeroPred m false true)
  have sq : ∀ {a b a' b' : Bool}, (a = a' ∨ b = b') →
      F.d (IsMatrixCoeffMatrixEqZeroPred m a b) (IsMatrixCoeffMatrixEqZeroPred m a' b') ^ 2 ≤ 4 ^ 2 := fun h =>
    pow_le_pow_left₀ (F.tensor_liouville_eq_zero_lem_14 _ _) (tensor_liouville_le_lem_26 hm hd h) 2
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  unfold coreArithmeticDef_1420
  nlinarith [sq (a := true) (b := true) (a' := true) (b' := false) (Or.inl rfl),
    sq (a := true) (b := false) (a' := false) (b' := false) (Or.inr rfl),
    sq (a := false) (b := false) (a' := false) (b' := true) (Or.inl rfl),
    sq (a := false) (b := true) (a' := true) (b' := true) (Or.inr rfl),
    sq_nonneg (F.d (IsMatrixCoeffMatrixEqZeroPred m true true) (IsMatrixCoeffMatrixEqZeroPred m false false)
      - F.d (IsMatrixCoeffMatrixEqZeroPred m true false) (IsMatrixCoeffMatrixEqZeroPred m false true))]

end CoreArithmeticNs552.TensorLiouvilleNs6

end PlacedTensorLiouville
