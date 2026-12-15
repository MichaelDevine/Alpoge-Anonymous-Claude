module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleWittSubspace454
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart38

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs2276
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
open CoreArithmeticNs3666 (tensorLiouvilleDef_126 convex_measure_eq_lem_500)
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

theorem log_card_le_of_matrix_lem_6 {S : A.M.Sub ι} {V : A.M.Sub ι'} (hS : A.ConvexMeasureNs104 S) (hV : A.ConvexMeasureNs104 V) (t : Matrix κ ι ℚ)
    {g : Matrix ι ι' ℚ} (hg : IsAbsMatrixLePred g 1) (h : (V.map g : A.M.Sub ι) ≤ S) {x : ℚ} (hx : 1 ≤ |x|) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S V) (fromCols t (x • (t * g))) ≤ d.matrixDef_868 S t + ConvexMeasureNs826.matrixLinearDef_900 V * Real.log |(x : ℝ)| +
      4 * coreArithmeticDef_2634 (2 * Fintype.card ι + Fintype.card ι') := by
  classical
  have le : V.map (t * g) ≤ S.map t := (CoreArithmeticNs170.Sub.matrix_eq_lem_46 t g V).ge.trans (matrix_le_lem_6 t h)
  have add := prod_eq_lem_2 d hS (convex_measure_eq_lem_7706 hS hV) (t := t) (t' := fromCols t (t * g)) (g := fromCols 1 g) one_pos
    (by rintro k (i | i); exacts [matrix_abs_lt_lem_80 k i, hg k i])
    (by rw [matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem]; exact sup_le le_rfl h)
    (by rw [mul_fromCols, Matrix.mul_one, sub_self, matrix_abs_lt_lem]; exact le_top)
    (by rw [matrix_eq_lem_624, sup_eq_left.2 le])
  have raise := matrix_linear_eq_of_mvpoly_poly_lem_4 d hS hV le hx
  have := mono_abs_le_lem_30 (show Fintype.card ι + Fintype.card ι' ≤ 2 * Fintype.card ι + Fintype.card ι' by omega)
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, ← add_assoc, ← two_mul] at add
  linarith

theorem matrix_linear_eq_of_matrix_lem_82 (e : ι ≃ ι') {S : A.M.Sub ι} (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι' ℚ) :
    d.matrixDef_868 (combinatoricsGraphDef_24 e S) t = d.matrixDef_868 S (t.submatrix id e) := by
  rw [← d.matrix_linear_eq_of_matrix_lem_244 e (Equiv.refl κ) hS]
  congr 1
  ext k i
  simp

def matrixLinearDef_1076 (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv := by rintro (i | i) <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

abbrev tower (U : ℕ → A.M.Sub Unit) (n : ℕ) : A.M.Sub (Fin (n + 1)) := ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun i => U i
def row (r : ℕ → ℚ) (n : ℕ) : Matrix Unit (Fin (n + 1)) ℚ := fun _ i => r i

variable {U : ℕ → A.M.Sub Unit} {r : ℕ → ℚ} {x : ℚ}

theorem log_abs_eq_lem_30 (hU : A.ConvexMeasureNs104 (U 0)) (hr : r 0 ≠ 0) :
    d.matrixDef_868 (tower U 0) (row r 0) = ConvexMeasureNs826.matrixLinearDef_900 (U 0) * Real.log |(r 0 : ℝ)| := by
  have e₁ : tower U 0 = combinatoricsGraphDef_24 (Equiv.ofUnique Unit (Fin 1)) (U 0) := submodule_iff_lem_212 fun y => by
    rw [matrix_linear_iff_lem_502, matrix_linear_iff_lem_1054, Fin.forall_fin_one]; rfl
  have e₂ : (row r 0).submatrix id (Equiv.ofUnique Unit (Fin 1)) = r 0 • 1 := by
    ext k i; simp [row]
  rw [e₁, matrix_linear_eq_of_matrix_lem_82 d _ hU, e₂, d.matrix_linear_eq_of_matrix_lem_562 hU _ hr, d.matrix_eq_zero_lem_36 hU, CoreArithmeticNs170.Sub.matrix_eq_lem, zero_add]

theorem log_abs_le_lem_72 (hU : ∀ i, A.ConvexMeasureNs104 (U i)) (anti : Antitone U) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.matrixDef_868 (tower U (n + 1)) (row r (n + 1)) ≤ d.matrixDef_868 (tower U n) (row r n) +
      ConvexMeasureNs826.matrixLinearDef_900 (U (n + 1)) * Real.log |(x : ℝ)| + 4 * coreArithmeticDef_2634 (2 * (n + 1) + 1) := by
  let g : Matrix (Fin (n + 1)) Unit ℚ := Matrix.of fun i _ => if i = Fin.last n then 1 else 0
  have hT : A.ConvexMeasureNs104 (tower U n) := matrix_linear_prop_lem_1896 fun _ => hU _
  have e₁ : tower U (n + 1) = combinatoricsGraphDef_24 (matrixLinearDef_1076 (n + 1)) (matrix_linear_prop_lem_1388 (tower U n) (U (n + 1))) := submodule_iff_lem_212 fun y => by
    rw [matrix_linear_iff_lem_502, matrix_linear_iff_lem_1054, matrix_linear_iff_lem_678, matrix_linear_iff_lem_502, Fin.forall_fin_succ']; rfl
  have e₂ : (row r (n + 1)).submatrix id (matrixLinearDef_1076 (n + 1)) = fromCols (row r n) (x • (row r n * g)) := by
    ext k (i | i) <;> simp [row, matrixLinearDef_1076, g, mul_apply, hr]
  have hg : IsAbsMatrixLePred g 1 := fun k i => by simp only [g, of_apply]; split_ifs <;> simp
  have le : (U (n + 1)).map g ≤ tower U n := by
    rintro _ ⟨u, hu, rfl⟩
    refine matrix_linear_iff_lem_502.2 fun j => ?_
    by_cases h : j = Fin.last n
    · have : (fun _ : Unit => arithmeticAction A.M.W g u j) = u := by ext; simp [matrix_sum_iff_lem_12, g, h]
      rw [this, h]
      exact anti n.le_succ hu
    · have : (fun _ : Unit => arithmeticAction A.M.W g u j) = 0 := by ext; simp [matrix_sum_iff_lem_12, g, h]
      rw [this]
      exact (U j).1.zero_mem
  have := log_card_le_of_matrix_lem_6 d hT (hU (n + 1)) (row r n) hg le hx
  rwa [Fintype.card_fin, Fintype.card_unit, ← e₂, ← matrix_linear_eq_of_matrix_lem_82 d _ (convex_measure_eq_lem_7706 hT (hU _)), ← e₁] at this

theorem log_abs_sum_le_lem (hU : ∀ i, A.ConvexMeasureNs104 (U i)) (anti : Antitone U) (hr₀ : r 0 ≠ 0) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.matrixDef_868 (tower U n) (row r n) ≤ ConvexMeasureNs826.matrixLinearDef_900 (U 0) * Real.log |(r 0 : ℝ)| +
      (∑ i ∈ Finset.range n, ConvexMeasureNs826.matrixLinearDef_900 (U (i + 1))) * Real.log |(x : ℝ)| + n * (4 * coreArithmeticDef_2634 (2 * n + 1)) := by
  induction n with
  | zero => simp [log_abs_eq_lem_30 d (hU 0) hr₀]
  | succ n ih =>
    have step := log_abs_le_lem_72 d hU anti hr hx n
    have mono := mul_le_mul_of_nonneg_left (mono_abs_le_lem_30 (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)) n.cast_nonneg
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

theorem sum_mem_lem_1156 {z : A.M.F} {R : ℕ} (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) :
    ∑ i ∈ Finset.range (2 * R), ConvexMeasureNs826.matrixLinearDef_900 (z.step (((i + 1 : ℕ) : ℝ) - R)) = R + z.integrable_integral_eq_of_tendsto_lem := by
  have high : ∀ a > (R : ℝ), z.step a = ⊥ := fun a ha => by
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [hz.1 a, ← le_bot_iff, ← hz.2.2]
    exact z.anti (by exact_mod_cast this)
  have card_le_lem_910 := FilteredRingGrading.integral_eq_lem_346 R.cast_nonneg hz.2.1 high (FilteredRingGrading.const 1)
  have convexMeasureDef_460 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * R)
    (a := fun k => (k : ℝ) - R) (f := fun a => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (z.step a)) (FilteredRingGrading.const 1))
    fun k _ => FilteredRingGrading.integrable_eq_lem_222 _ _ _ _
  have abs_exists_lem_108 : ∀ k : ℕ, ∫ a in ((k : ℝ) - R)..((k + 1 : ℕ) - R), tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (z.step a)) (FilteredRingGrading.const 1) =
      ConvexMeasureNs826.matrixLinearDef_900 (z.step (((k + 1 : ℕ) : ℝ) - R)) := fun k => by
    rw [intervalIntegral.integral_of_le (by push_cast; linarith),
      setIntegral_congr_fun (g := fun _ => ConvexMeasureNs826.matrixLinearDef_900 (z.step (((k + 1 : ℕ) : ℝ) - R))) measurableSet_Ioc]
    · simp
    · intro a ha
      have : ⌈a⌉ = (k + 1 : ℕ) - R := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      simp only [convex_measure_eq_lem_500 _ (FilteredRingGrading.const 1), FilteredRingGrading.convex_measure_eq_lem_1096, FilteredRingGrading.convex_measure_eq_lem_3758, one_mul]
      rw [hz.1 a, this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ConvexMeasureNs826.convex_measure_eq_lem_1920]
  have mass : mass_2 (A.M.Sub Unit) = 1 := A.mass
  simp only [abs_exists_lem_108] at convexMeasureDef_460
  rw [convex_measure_eq_lem_500, FilteredRingGrading.convex_measure_eq_lem_1096, FilteredRingGrading.card_sum_eq_lem_40, mass] at card_le_lem_910
  rw [convexMeasureDef_460, Nat.cast_zero, zero_sub, Nat.cast_mul, Nat.cast_two, two_mul, add_sub_cancel_right]
  linarith

theorem log_abs_le_lem_158 (R : ℕ) : (2 * R : ℕ) * (4 * coreArithmeticDef_2634 (2 * (2 * R) + 1)) ≤ 160 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have h₃ : coreArithmeticDef_2634 (2 * (2 * R) + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    have : ((2 * (2 * R) + 1 : ℕ) : ℝ) = 4 * R + 1 := by push_cast; ring
    rw [coreArithmeticDef_2634, this]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

theorem log_abs_le_lem_44 {z : A.M.F} {R : ℕ} (hfin : A.ConvexMeasureReductionNs2 z) (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) (hx : 1 ≤ |x|) :
    d.matrixDef_868 (matrixDef_310 z R) (matrixDef_836 x R) ≤ z.integrable_integral_eq_of_tendsto_lem * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) := by
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have := log_abs_sum_le_lem d (U := fun i => z.step ((i : ℝ) - R)) (r := fun i => x ^ ((i : ℤ) - R))
    (fun _ => hfin.2 _) (fun i j h => z.anti (sub_le_sub_right (Nat.cast_le.2 h) _)) (zpow_ne_zero _ hx₀)
    (fun i => by rw [Nat.cast_succ, add_sub_right_comm, zpow_add_one₀ hx₀, mul_comm]) hx (2 * R)
  have mass : ConvexMeasureNs826.matrixLinearDef_900 (⊤ : A.M.Sub Unit) = 1 := A.mass
  have matrix_linear_le_lem_536 := log_abs_le_lem_158 R
  simp only [Nat.cast_zero, zero_sub, hz.2.1, mass, sum_mem_lem_1156 hz, Rat.cast_zpow, abs_zpow, Real.log_zpow,
    Int.cast_neg, Int.cast_natCast] at this
  change d.matrixDef_868 (matrixDef_310 z R) (matrixDef_836 x R) ≤ _ at this
  linarith

theorem convex_measure_eq_lem_366 {z : A.M.F} {R : ℕ} (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) (hx : x ≠ 0) :
    ((matrixDef_310 z R).map (matrixDef_836 x R) : A.M.Sub Unit) = ⊤ := by
  refine top_le_iff.1 fun y _ => ⟨Pi.single 0 (x ^ (R : ℤ) • y ()), matrix_linear_iff_lem_502.2 fun j => ?_, ?_⟩
  · by_cases h : j = 0
    · simp only [h, Fin.val_zero, Nat.cast_zero, zero_sub, hz.2.1]
      exact submodule_iff_lem_4 _
    · rw [Pi.single_eq_of_ne h]
      exact Submodule.zero_mem _
  · ext k
    rw [matrix_sum_iff_lem_12, Finset.sum_eq_single 0 (fun j _ h => by rw [Pi.single_eq_of_ne h, smul_zero]) (by simp)]
    simp [matrixDef_836, smul_smul, hx]

end CoreArithmeticNs2276
end PlacedTensorLiouville
