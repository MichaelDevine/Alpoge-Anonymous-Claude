module

public import Proofs.ConvexMeasure.PlacedTensorLiouvillePermMatrixLinearIff
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExists

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

theorem tendsto_exp_le_lem (u : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) : IsExpLePred34 u (-φ) ≤ 1 := by
  unfold IsExpLePred34
  split_ifs with h
  · simp [le_antisymm (neg_nonneg.1 h) hφ]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_ceil_iff.2 (Real.exp_pos _))

theorem ConvexMeasureNs1342.tendsto_abs_eventually_lem (σ : ConvexMeasureNs1342) (c : ℝ) : Tendsto (fun J => c / σ.u J) σ.𝒰 (𝓝 0) :=
  σ.tendsto_eq_lem_376.const_div_atTop c

theorem ConvexMeasureNs1342.tendsto_eq_of_abs_lem_2 (σ : ConvexMeasureNs1342) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a)) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine hg.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (σ.tendsto_abs_eventually_lem c))
  filter_upwards [h, σ.tendsto_log_eventually_lem_2] with J matrix_eq_zero_lem_168 pos
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos pos, abs_sub_comm]
  gcongr

theorem ConvexMeasureNs1342.tendsto_log_eq_lem_18 (σ : ConvexMeasureNs1342) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (IsExpLePred34 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine σ.tendsto_eq_of_abs_lem_2 (g := fun J => ϑ * σ.u J) (tendsto_const_nhds.congr' ?_)
    (σ.tendsto_log_eventually_lem_2.mono fun J matrix_eq_zero_lem_168 => log_abs_le_lem_88 matrix_eq_zero_lem_168.le ϑ)
  filter_upwards [σ.tendsto_log_eventually_lem_2] with J matrix_eq_zero_lem_168 using (mul_div_cancel_right₀ _ matrix_eq_zero_lem_168.ne').symm

namespace ConvexMeasureNs644
open MatrixLinearNs110
variable {A : MatrixLinearNs110} {σ : ConvexMeasureNs1342}

theorem matrix_log_abs_le_lem_2 (d : ConvexMeasureNs62 A) {S : A.M.Sub Unit} (hS : A.ConvexMeasureNs104 S) {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.matrixDef_868 (matrix_linear_prop_lem_1388 S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - ConvexMeasureNs826.matrixLinearDef_900 S) * Real.log n| ≤ 3 * coreArithmeticDef_2634 3 := by
  have unit : IsUnit n := h₀.ne'.isUnit
  have convex_measure_eq_lem_7024 : ∀ {U : A.M.Sub Unit}, A.ConvexMeasureNs104 U → d.matrixDef_868 U (n • (1 : Matrix Unit Unit ℚ)) = ConvexMeasureNs826.matrixLinearDef_900 U * Real.log n :=
    fun hU => by rw [d.matrix_linear_eq_of_matrix_lem_562 hU _ h₀.ne', d.matrix_eq_zero_lem_36 hU, CoreArithmeticNs170.Sub.matrix_eq_lem, zero_add, ← Rat.cast_abs, abs_of_pos h₀]
  have swap : d.matrixDef_868 (matrix_linear_prop_lem_1388 S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.matrixDef_868 (matrix_linear_prop_lem_1388 (⊤ : A.M.Sub Unit) S) (Matrix.fromCols (n • (1 : Matrix Unit Unit ℚ)) ((1 : ℚ) • 1)) :=
    convex_measure_eq_of_matrix_lem_10 d (Equiv.sumComm _ _) (convex_measure_eq_lem_7706 convex_measure_eq_lem_3958 hS) (fun _ => and_comm) (by rintro _ (_ | _) <;> simp)
  have key := d.log_card_abs_le_lem_12 (t := n • (1 : Matrix Unit Unit ℚ)) convex_measure_eq_lem_3958
    (by rw [CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 unit, CoreArithmeticNs170.Sub.matrix_eq_lem]) hS one_pos
    (fun _ _ => by
      simpa [abs_of_pos (show (0 : ℝ) < n by exact_mod_cast h₀)] using (show (n : ℝ) ≤ 1 by exact_mod_cast h₁))
  rw [ConvexMeasureNs62.matrixDef_590, top_inf_eq, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1384 unit, CoreArithmeticNs170.Sub.matrix_eq_lem_2506, convex_measure_eq_lem_7024 hS, convex_measure_eq_lem_7024 convex_measure_eq_lem_3958,
    ← swap] at key
  have mass : ConvexMeasureNs826.matrixLinearDef_900 (⊤ : A.M.Sub Unit) = 1 := A.mass
  refine (congrArg abs ?_).trans_le key
  simp only [mass, Rat.cast_one, Real.log_one]
  ring

theorem convex_measure_le_lem_6 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.ConvexMeasureNs104 (S J)) (h' : ∀ J, A.ConvexMeasureNs104 (S' J))
    (le : ∀ J, S J ≤ S' J) : (core_arithmetic_prop_lem_12 S h : ConvexMeasureNs644 A σ) ≤ core_arithmetic_prop_lem_12 S' h' :=
  convex_measure_iff_lem_150.2 ⟨fun _ => IsCoreArithmeticExistsPred526 ℚ id, matrix_lt_lem_74 _, .of_forall fun J x hx => by
    rw [matrix_linear_eq_lem_7196]
    exact ⟨le J hx, rfl⟩⟩

theorem tendsto_le_lem_38 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.ConvexMeasureNs104 (S J)) : (core_arithmetic_prop_lem_12 S h : ConvexMeasureNs644 A σ) ≤ o :=
  convex_measure_le_lem_6 h _ fun _ => le_top

theorem tendsto_eq_lem_470 (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => ConvexMeasureNs826.matrixLinearDef_900 (S J)) σ.𝒰 (𝓝 (tendstoDef_26 σ.𝒰 fun J => ConvexMeasureNs826.matrixLinearDef_900 (S J))) :=
  tendsto_eq_lem_214 σ.𝒰 (C := 1) (.of_forall fun J => by
    rw [abs_of_nonneg (ConvexMeasureNs826.matrix_le_lem_220 _), ← A.mass]
    exact ConvexMeasureNs826.core_arithmetic_le_lem_1328 le_top)

variable {d : ConvexMeasureNs62 A} (R : (matrix_linear_ne_zero_lem_22 d σ).Real)

theorem convex_measure_le_lem_3084 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.ConvexMeasureNs104 (S J)) : R.U (core_arithmetic_prop_lem_12 S h) ≤ R.C.o.pow Unit := by
  rw [Closed2.matrix_mem_lem_262, ← R.prop_fld_522]
  exact R.mono (tendsto_le_lem_38 h)

theorem convex_measure_eq_lem_7088 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.ConvexMeasureNs104 (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.coeffAbsSumDef (R.U (core_arithmetic_prop_lem_12 S h)) φ = φ * tendstoDef_26 σ.𝒰 fun J => ConvexMeasureNs826.matrixLinearDef_900 (S J) := by
  have lim := σ.tendsto_eq_of_abs_lem_2 (a := (1 - tendstoDef_26 σ.𝒰 fun J => ConvexMeasureNs826.matrixLinearDef_900 (S J)) * -φ) ?_
    (.of_forall fun J => matrix_log_abs_le_lem_2 d (h J) (log_abs_le_lem_204 (σ.u J) (-φ)) (tendsto_exp_le_lem _ hφ))
  · have convex_measure_eq_lem_7024 := tendsto_nhds_unique (matrix_tendsto_eq_lem_6 R φ (w := h) (r := card_eventually_lem σ) (n := matrix_exp_eventually_lem_4 σ)) lim
    have h_eq_hyp_7246 := R.C.matrix_mem_lem_52 Unit
    rw [Closed2.coeffAbsSumDef, ← CoreArithmeticNs3730.matrix_linear_eq_lem_12718, Closed2.convex_measure_eq_lem_4124 (R.C.prop_fld_1992 φ _ (R.mem _))
      (Closed2.tendsto_mem_lem_8 φ h_eq_hyp_7246) le_sup_right, Closed2.card_eq_lem_554 φ h_eq_hyp_7246, ConvexMeasureNs1682.convex_measure_eq_zero_lem_570]
    refine (congrArg (· - _) convex_measure_eq_lem_7024).trans ?_
    simp only [Fintype.card_unit, Nat.cast_one]
    ring
  · simpa only [mul_div_assoc] using (tendsto_const_nhds.sub (tendsto_eq_lem_470 S)).mul (σ.tendsto_log_eq_lem_18 (-φ))

theorem convex_measure_eq_lem_4472 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.ConvexMeasureNs104 (S J)) :
    R.C.artinGaloisDef_56 (R.U (core_arithmetic_prop_lem_12 S h)) = tendstoDef_26 σ.𝒰 fun J => ConvexMeasureNs826.matrixLinearDef_900 (S J) :=
  (convex_measure_eq_lem_7088 R h zero_le_one).trans (one_mul _)

theorem tendsto_eq_lem_108 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.ConvexMeasureNs104 (S J)) : R.C.ConvexMeasureNs26 (R.U (core_arithmetic_prop_lem_12 S h)) :=
  (Closed2.convex_measure_iff_lem_190 (R.mem _) (convex_measure_le_lem_3084 R h)).2 fun φ hφ => by rw [convex_measure_eq_lem_7088 R h hφ, convex_measure_eq_lem_4472]

theorem convex_measure_eq_of_tendsto_lem_20 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.ConvexMeasureNs104 (S J)) (h' : ∀ J, A.ConvexMeasureNs104 (S' J))
    (e : Tendsto (fun J => ConvexMeasureNs2062.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (core_arithmetic_prop_lem_12 (fun J => S J ⊓ S' J) fun J => convex_measure_eq_lem_690 (h J) (h' J)) = R.U (core_arithmetic_prop_lem_12 S h) := by
  refine (tendsto_eq_lem_108 R _).abs_le_lem_12 (tendsto_eq_lem_108 R h) (R.mono (convex_measure_le_lem_6 _ _ fun _ => inf_le_left)) ?_
  rw [convex_measure_eq_lem_4472, convex_measure_eq_lem_4472]
  exact (sub_eq_zero.1 (tendsto_nhds_unique ((tendsto_eq_lem_470 S).sub (tendsto_eq_lem_470 fun J => S J ⊓ S' J)) e)).le

end ConvexMeasureNs644
end PlacedTensorLiouville
