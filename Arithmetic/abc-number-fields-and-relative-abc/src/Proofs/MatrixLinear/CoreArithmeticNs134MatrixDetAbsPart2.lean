import Proofs.CoreArithmetic.CoreArithmeticNs134PrimeNeZeroPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2226CoreArithmeticNs606Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2226MatrixLinearNs1594Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEq
import Proofs.MatrixLinear.PlacedTensorLiouvilleRingCoeffLe176

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace MatrixLinearNs2770

theorem matrix_det_abs_le_lem_10 (N : ℤ) : (CoreArithmeticNs1622.coreArithmeticDef_22 N).det = 1 := by
  simp [CoreArithmeticNs1622.coreArithmeticDef_22, Matrix.det_fin_two_of]

theorem inj_abs_le_lem_4 {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) :
    matrixMatrixDef_2 (CoreArithmeticNs1622.coreArithmeticDef_22 N) ≤ H := by
  unfold matrixMatrixDef_2
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [CoreArithmeticNs1622.coreArithmeticDef_22]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)

theorem matrix_linear_ne_of_inj_lem {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective N) :
    Pairwise fun v w => matrixMatrixDef_262 F (CoreArithmeticNs1622.coreArithmeticDef_22 (N v)) 0 0 * matrixMatrixDef_262 F
        (CoreArithmeticNs1622.coreArithmeticDef_22 (N w)) 0 1 ≠
      matrixMatrixDef_262 F (CoreArithmeticNs1622.coreArithmeticDef_22 (N v)) 0 1 * matrixMatrixDef_262 F (CoreArithmeticNs1622.coreArithmeticDef_22 (N w)) 0 0 := by
  intro v w hvw h
  simp [CoreArithmeticNs1622.coreArithmeticDef_22, matrixMatrixDef_262] at h
  exact hvw (hN h).symm

end MatrixLinearNs2770

open MatrixLinearNs2770 in
theorem matrix_linear_eq_lem_1638 : MatrixLinearNs2770 := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => matrixMatrixDef_262 A.F (CoreArithmeticNs1622.coreArithmeticDef_22 (N v))
                  det := fun v => by rw [← Int.cast_det, matrix_det_abs_le_lem_10, Int.cast_one]; exact one_ne_zero
                  IsMatrixLePred24 := matrix_linear_ne_of_inj_lem hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  submoduleZmodDef_2 := fun v => CoreArithmeticNs1622.coreArithmeticDef_22 (N v)
                  cast := fun _ => rfl
                  one := fun v => matrix_det_abs_le_lem_10 (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => inj_abs_le_lem_4 (hle v) hH }
           submoduleZmodDef_2 := fun _ => rfl
           convexMeasureDef_462 := fun _ => rfl
           range := fun _ => rfl
           convex_measure_eq_lem_4866 := rfl
           inj := hN
           le := hle }⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134

end

end

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace ConvexMeasureNs1180

theorem sum_iff_lem_80 {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ =
    (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl

theorem sum_mem_lem_1376 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) {p : A.F × A.F} (hp : E.MatrixLinearNs2764 p) (a : ℝ) :
    A.deg_ne_lem ((E.convex_measure_eq_lem_120 p).step a) = ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248),
      (Set.Ioc ((E.PolynomialRingsNs1248 : ℝ) - j - 1) (E.PolynomialRingsNs1248 - j)).indicator
        (fun _ => A.deg_ne_lem ((E.polynomialRingsDef_1168 (j + 1)).map (matrixDef_770 p (j + 1)))) a := by
  rw [E.matrix_linear_eq_lem_7882 hp]
  simp only [Set.indicator_apply, sum_iff_lem_80]
  have hidx : E.IsArtinGaloisLtPred2 a = ((E.PolynomialRingsNs1248 : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.IsArtinGaloisLtPred2 a = e at hidx ⊢
  by_cases h1 : (E.PolynomialRingsNs1248 : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 (E.polynomialRingsDef_1168 0) ⊥,
        CoreArithmeticNs170.Sub.matrix_eq_lem_58,
      A.matrix_linear_eq_zero_lem_1686]
  by_cases h2 : ⌈a⌉ ≤ -(E.PolynomialRingsNs1248 : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega),
        E.sum_eq_lem_690 hp (by omega), A.matrix_log_prime_eq_zero_lem]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega),
        ite_eq_left (by omega)]

end ConvexMeasureNs1180

open ConvexMeasureNs1180 in
theorem convex_measure_eq_lem_3268 : ConvexMeasureNs1180 := by
  intro A k E p hp
  rw [ConvexMeasureReductionNs.D, funext (sum_mem_lem_1376 A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

theorem core_arithmetic_eq_lem_7266 : IsCoreArithmeticEqZeroPred8 := by
  intro A S
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) =
      A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.convex_measure_eq_lem_4092 ⊥ ⊥ (CoreArithmeticNs170.ConvexMeasureNs104.bot _) (CoreArithmeticNs170.ConvexMeasureNs104.bot _), CoreArithmeticNs170.Sub.abs_eq_zero_lem_34]
  have h_step_hyp_4030 : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (CoreArithmeticNs170.ConvexMeasureNs104.bot _), CoreArithmeticNs170.Sub.matrix_eq_lem_58]
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026 Polynomial

namespace CoreArithmeticNs2224

variable {K : Type} [Field K]

def wittSubspaceDef_200 (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp

theorem matrix_eq_lem_3002 (e : ℕ) : matrixDef_274 K (wittSubspaceDef_200 e).symm * matrixDef_274 K
    (wittSubspaceDef_200 e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, matrixDef_274, Matrix.one_apply, eq_comm]

theorem matrix_eq_lem_2650 (e : ℕ) : matrixDef_274 K (wittSubspaceDef_200 e) * matrixDef_274 K
    (wittSubspaceDef_200 e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, matrixDef_274, Matrix.one_apply, eq_comm]

theorem core_arithmetic_eq_lem_11344 (e : ℕ) :
    matrixMatrixDef_262 K (matrixDef_212 Unit (Fin e)) * matrixDef_274 K (wittSubspaceDef_200 e) = matrixDef_770 ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, matrixDef_212, matrixDef_274, wittSubspaceDef_200, matrixDef_770, matrixMatrixDef_262]

theorem core_arithmetic_eq_lem_1238 (e : ℕ) :
    matrixDef_274 K (wittSubspaceDef_200 e).symm * matrixMatrixDef_262 K (matrixDef_774 Unit (Fin e)) = matrixDef_328 (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, matrixDef_774, matrixDef_274, wittSubspaceDef_200, matrixDef_328, matrixMatrixDef_262, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

theorem coeff_eq_lem_358 (a : K) (n : ℕ) (i j : Fin n) :
    matrixDef_736 (matrixDef_488 a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [matrixDef_736, matrixMatrixDef_274, matrixDef_488]

theorem core_arithmetic_eq_lem_4642 (a : K) (n : ℕ) :
    matrixDef_736 (matrixDef_488 a) n * matrixDef_736 (matrixDef_488 (-a)) n = 1 := by
  rw [← polynomial_rings_eq_of_matrix_lem_104, ← matrix_det_coeff_ne_zero_lem n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixDef_488]

theorem core_arithmetic_eq_lem_21394 (a : K) (n : ℕ) :
    matrixDef_736 (matrixDef_488 (-a)) n * matrixDef_736 (matrixDef_488 a) n = 1 := by
  simpa using core_arithmetic_eq_lem_4642 (-a) n

theorem core_arithmetic_eq_of_matrix_lem_860 (a : K) (e : ℕ) :
    matrixDef_736 (matrixDef_488 a) (e + 1) * matrixDef_328 (1 : K) 0 e = matrixDef_328 1 a e * matrixDef_736 (matrixDef_488 a) e := by
  ext i j
  have IsPolyCoeffNatDegLePred6 : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (matrixDef_736 (matrixDef_488 a) (e + 1) * matrixDef_328 (1 : K) 0 e) i j =
      ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [coeff_eq_lem_358, matrixDef_328]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [matrixDef_328, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) IsPolyCoeffNatDegLePred6, Finset.mul_sum,
                finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_eq_lem_358, matrix_coeff_eq_lem_4, matrixCoeffDef_6, mul_left_comm, coeff_C_mul, mul_comm]
  simp

end CoreArithmeticNs2224

open CoreArithmeticNs2224

theorem core_arithmetic_eq_lem_15352 : CoreArithmeticNs2224 := by
  intro A k E s hs e
  have hσ : ∀ n, matrixLinearDef_18 (matrixDef_736 (matrixDef_488 s) n) = matrixDef_736 (matrixDef_488 (s : A.F)) n := by
    intro n
    rw [matrixLinearDef_18, polynomial_rings_eq_of_matrix_lem_174]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixDef_488]
  have h_step_hyp_40842 : ∀ n, A.B.toConvexMeasureNs210.ConvexMeasureNs104 (E.polynomialRingsDef_1168 n) :=
      fun n => (E.matrix_linear_prop_lem_1748 (fun v => (E.fin v).2) n n).2
  have h_step_hyp_51926 : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (coreArithmeticDef_2670 E s (e + 1)) := CoreArithmeticNs170.ConvexMeasureNs104.map _ (h_step_hyp_40842 _)
  have h_step_hyp_44418 : A.B.toConvexMeasureNs210.ConvexMeasureNs104 ((coreArithmeticDef_2670 E s (e + 1)).map (matrixDef_274 A.F (wittSubspaceDef_200 e))) :=
    CoreArithmeticNs170.ConvexMeasureNs104.map _ h_step_hyp_51926
  have h_eq_hyp_4572 := A.dg.cut _ h_step_hyp_44418
  have core_arithmetic_eq_of_has_deriv_lem_2 := A.dg.reindex (wittSubspaceDef_200 e) _ h_step_hyp_51926
  have h_eq_hyp_2368 : 0 ≤ A.B.tau_2 (matrixDef_212 Unit (Fin e))
      ((coreArithmeticDef_2670 E s (e + 1)).map (matrixDef_274 A.F (wittSubspaceDef_200 e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h_step_hyp_49114 : ((coreArithmeticDef_2670 E s (e + 1)).map (matrixDef_274 A.F (wittSubspaceDef_200 e))).map
      (matrixMatrixDef_262 A.F (matrixDef_212 Unit (Fin e))) =
      (E.polynomialRingsDef_1168 (e + 1)).map (matrixDef_770 ((s : A.F), 1) (e + 1)) := by
    rw [coreArithmeticDef_2670, hσ, CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_eq_lem_46, core_arithmetic_eq_lem_11344, polynomial_rings_eq_of_matrix_lem_176]
    simp [matrixDef_488]
  have hoff : E.MatrixLinearNs2764 (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : ((coreArithmeticDef_2670 E s (e + 1)).map (matrixDef_274 A.F (wittSubspaceDef_200 e))).tensorLiouvilleDef_10
      (matrixMatrixDef_262 A.F (matrixDef_774 Unit (Fin e))) =
      coreArithmeticDef_2670 E s e := by
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (matrix_eq_lem_2650 e) (matrix_eq_lem_3002 e), CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
      core_arithmetic_eq_lem_1238, coreArithmeticDef_2670, coreArithmeticDef_2670, hσ, hσ,
      CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (core_arithmetic_eq_lem_4642 _ _) (core_arithmetic_eq_lem_21394 _ _),
      CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (core_arithmetic_eq_lem_4642 _ _) (core_arithmetic_eq_lem_21394 _ _),
      CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, core_arithmetic_eq_of_matrix_lem_860, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, ConvexMeasureNs2026.Data2.det_eq_lem_368 _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [core_arithmetic_eq_of_has_deriv_lem_2, h_step_hyp_49114, matrix_linear_exists_of_mvpoly_poly_lem_80, hcard] at h_eq_hyp_4572
  unfold ConvexMeasureReductionNs.deg_ne_lem
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace CombinatoricsGraphNs706

variable {F : Type} [Field F] [NumberField F]

theorem matrix_inj_lt_lem_4 {R : Type} [CommRing R] (s : R) : matrixDef_488 s * matrixDef_488 (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixDef_488, Matrix.mul_apply, Fin.sum_univ_two]

theorem inj_prop_lem_108 {R : Type} [CommRing R] (s : R) (e : ℕ) :
    Function.Injective (matrixDef_736 (matrixDef_488 s) e).mulVec := by
  have h : matrixDef_736 (matrixDef_488 (-s)) e * matrixDef_736 (matrixDef_488 s) e = 1 := by
    rw [← polynomial_rings_eq_of_matrix_lem_104, matrix_inj_lt_lem_4, matrix_det_coeff_ne_zero_lem]
  intro v w hvw
  have := congrArg (matrixDef_736 (matrixDef_488 (-s)) e).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this

theorem combinatorics_graph_le_lem_2412 (s : 𝓞 F) (p n q : ℕ) :
    house (((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F)) : F) ≤ n * house (s : F) ^ p := by
  have : ((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F) : F) = (n : F) * (s : F) ^ p := by
    push_cast
    ring
  rw [this, house_nat_mul]
  gcongr
  exact (house_pow _ _).le

theorem log_le_lem_880 (s : 𝓞 F) (e : ℕ) (k i : Fin e) :
    logHeightFinrankDef_2 (matrixDef_736 (matrixDef_488 s) e k i) ≤ e * (Real.log 2 + logHeightFinrankDef_2 s) := by
  set m : ℝ := max 1 (house (s : F)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have h_step_hyp_1538 : matrixDef_736 (matrixDef_488 s) e k i =
      s ^ ((i : ℕ) - k) * ((i : ℕ).choose k : 𝓞 F) * 1 ^ (e - 1 - i) :=
    CoreArithmeticNs1568.matrix_linear_eq_lem_1254 s 1 k i
  have hch : ((i : ℕ).choose k : ℝ) ≤ 2 ^ e := by
    have h1 := Nat.choose_le_two_pow (i : ℕ) k
    have h2 : 2 ^ (i : ℕ) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) i.2.le
    exact_mod_cast h1.trans h2
  have deriv_coeff_nat_deg_le_lem_6 : house (s : F) ^ ((i : ℕ) - k) ≤ m ^ e :=
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hm1 (by omega))
  have hB : 1 ≤ 2 ^ e * m ^ e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ hm1)
  have hle : max 1 (house ((matrixDef_736 (matrixDef_488 s) e k i : 𝓞 F) : F)) ≤ 2 ^ e * m ^ e := by
    refine max_le hB ?_
    rw [h_step_hyp_1538]
    refine (combinatorics_graph_le_lem_2412 s _ _ _).trans ?_
    exact mul_le_mul hch deriv_coeff_nat_deg_le_lem_6 (pow_nonneg (house_nonneg _) _) (by positivity)
  have diff_on_diff_exists_lem_8 := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at diff_on_diff_exists_lem_8
  unfold logHeightFinrankDef_2
  rw [← hm]
  linarith

end CombinatoricsGraphNs706

theorem combinatorics_graph_eq_lem_3928 : CombinatoricsGraphNs706 := by
  intro A s e S hS
  have h := A.dg.matrix_inj_fld (matrixDef_736 (matrixDef_488 s) e) S (e * (Real.log 2 + logHeightFinrankDef_2 s)) hS
    (CombinatoricsGraphNs706.inj_prop_lem_108 s e) (CombinatoricsGraphNs706.log_le_lem_880 s e)
  rwa [Fintype.card_fin] at h

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs3968

theorem matrix_eq_lem_2630 (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    matrixMatrixDef_262 K (matrixDef_212 ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [matrixDef_212, Matrix.one_apply, eq_comm]

theorem log_abs_le_lem_126 (m : ℕ) : m * Real.log 2 ≤ coreArithmeticDef_2634 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [coreArithmeticDef_2634]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith

end CoreArithmeticNs3968

open CoreArithmeticNs3968 in
theorem core_arithmetic_eq_lem_12810 : CoreArithmeticNs3968 := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := CoreArithmeticFieldNs48.matrix_linear_prop_lem_2 (matrixMatrixDef_262 A.F t) Λ
  have hX : A.B.toConvexMeasureNs210.ConvexMeasureNs104 X :=
    CoreArithmeticNs170.ConvexMeasureNs104.inf (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 (CoreArithmeticNs170.ConvexMeasureNs104.top ι) hΛ) (CoreArithmeticNs170.ConvexMeasureNs104.comap _ (CoreArithmeticNs170.ConvexMeasureNs104.bot κ))
  have cut := A.dg.cut X hX
  have mvpoly_poly_coeff_eq_lem_106 : X.map (matrixMatrixDef_262 A.F (matrixDef_212 ι κ)) = Λ.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) := by
    rw [matrix_eq_lem_2630]; exact CoreArithmeticFieldNs48.core_arithmetic_eq_lem_18762 _ _
  have hbot : A.dg.deg (X.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (matrixDef_774 ι κ)) : A.M.Sub κ) ≤ 0 :=
    A.dg.nonpos _ (CoreArithmeticNs170.ConvexMeasureNs104.comap _ hX)
  have h_eq_hyp_2368 : 0 ≤ A.B.tau_2 (matrixDef_212 ι κ) X :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have ideal_iff_lem_88 := log_abs_le_lem_126 (Fintype.card ι + Fintype.card κ)
  rw [mvpoly_poly_coeff_eq_lem_106, Fintype.card_sum] at cut
  push_cast at ideal_iff_lem_88 cut
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226

end

end
