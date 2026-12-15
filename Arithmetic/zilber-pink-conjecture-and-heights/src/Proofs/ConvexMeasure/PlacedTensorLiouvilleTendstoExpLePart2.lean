module

public import Proofs.ConvexMeasure.PlacedTensorLiouvillePermMatrixLinearIffPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart6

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
  tendsto_const_nhds.div_atTop σ.tendsto_eq_lem_376
theorem ConvexMeasureNs1342.tendsto_eq_of_abs_lem_2 (σ : ConvexMeasureNs1342) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a))
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine ConvexMeasureNs328.tendsto_eq_lem_518 (fun ε hε => ?_) (fun ε hε => ?_) hg <;>
  filter_upwards [h, ConvexMeasureNs328.tensor_liouville_eventually_lem_6 σ c hε] with J h h' <;> linarith [abs_le.1 h]
theorem ConvexMeasureNs1342.tendsto_log_eq_lem_18 (σ : ConvexMeasureNs1342) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (IsExpLePred34 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) :=
  ConvexMeasureNs328.tendsto_log_eq_lem_10 σ ϑ
namespace ConvexMeasureNs644
open MatrixLinearNs110
variable {A : MatrixLinearNs110} {σ : ConvexMeasureNs1342}

theorem matrix_log_abs_le_lem_2 (d : ConvexMeasureNs62 A) {S : A.M.Sub Unit} (hS : A.ConvexMeasureNs104 S)
    {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.matrixDef_868 (matrix_linear_prop_lem_1388 S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - ConvexMeasureNs826.matrixLinearDef_900 S) * Real.log n| ≤ 3 * coreArithmeticDef_2634 3 := by
  have hn := h₀.ne'
  have hnR : (0 : ℝ) < n := by exact_mod_cast h₀
  have key := d.log_card_abs_le_lem_12 (S₀ := (⊤ : A.M.Sub Unit)) (t := 1) convex_measure_eq_lem_3958 (CoreArithmeticNs170.Sub.matrix_eq_lem _) hS
    (inv_pos.2 h₀) fun _ _ => by simpa using (one_le_inv₀ hnR).2 (by exact_mod_cast h₁)
  rw [ConvexMeasureNs62.matrixDef_590, CoreArithmeticNs170.Sub.matrix_eq_lem_2506, top_inf_eq, d.matrix_eq_zero_lem_36 hS, d.matrix_eq_zero_lem_36 convex_measure_eq_lem_3958] at key
  have matrix_linear_eq_lem_2540 : d.matrixDef_868 (matrix_linear_prop_lem_1388 S ⊤) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.matrixDef_868 (matrix_linear_prop_lem_1388 ⊤ S) (n • Matrix.fromCols (1 : Matrix Unit Unit ℚ) (n⁻¹ • 1)) :=
    convex_measure_eq_of_matrix_lem_10 d (Equiv.sumComm Unit Unit) (convex_measure_eq_lem_7706 convex_measure_eq_lem_3958 hS) (fun _ => and_comm)
      (by rintro _ (_ | _) <;> simp [hn])
  have IsAbsExistsPred156 :
      (matrix_linear_prop_lem_1388 (⊤ : A.M.Sub Unit) S).map (Matrix.fromCols (1 : Matrix Unit Unit ℚ) (n⁻¹ • 1)) = ⊤ :=
    top_le_iff.1 fun y _ => ⟨Sum.elim y 0, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678.2 ⟨trivial, S.1.zero_mem⟩, by
      funext k; cases k; simp [matrix_sum_iff_lem_12, Fintype.sum_sum_type]⟩
  rw [matrix_linear_eq_lem_2540, d.matrix_linear_eq_of_matrix_lem_562 (convex_measure_eq_lem_7706 convex_measure_eq_lem_3958 hS) _ hn, IsAbsExistsPred156, ConvexMeasureNs826.card_eq_lem_38, A.mass, abs_of_pos hnR]
  simp only [Fintype.card_unit, Nat.cast_one, mul_one, Nat.reduceAdd, Real.log_inv,
    Rat.cast_inv] at key ⊢
  convert key using 2
  ring
theorem convex_measure_le_lem_6 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.ConvexMeasureNs104 (S J)) (h' : ∀ J, A.ConvexMeasureNs104 (S' J))
    (le : ∀ J, S J ≤ S' J) : (core_arithmetic_prop_lem_12 S h : ConvexMeasureNs644 A σ) ≤ core_arithmetic_prop_lem_12 S' h' :=
  convex_measure_iff_lem_150.2 ⟨fun _ => 1, convex_measure_eq_of_matrix_abs_lem fun J k i => by cases k; cases i; simp,
    .of_forall fun J x hx => ⟨by rw [core_arithmetic_eq_lem_248]; exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (le J) hx, by simp [core_arithmetic_eq_lem_248]⟩⟩
theorem tendsto_le_lem_38 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.ConvexMeasureNs104 (S J)) : (core_arithmetic_prop_lem_12 S h : ConvexMeasureNs644 A σ) ≤ o :=
  convex_measure_le_lem_6 h (fun _ => convex_measure_eq_lem_3958) fun _ => le_top
theorem tendsto_eq_lem_470 (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => ConvexMeasureNs826.matrixLinearDef_900 (S J)) σ.𝒰 (𝓝 (tendstoDef_26 σ.𝒰 fun J => ConvexMeasureNs826.matrixLinearDef_900 (S J))) := by
  refine tendsto_eq_lem_214 σ.𝒰 (C := 1) (.of_forall fun J => abs_le.2 ⟨?_, ?_⟩)
  · exact neg_one_lt_zero.le.trans ENNReal.toReal_nonneg
  · exact (ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone le_top).trans (by rw [ConvexMeasureNs826.card_eq_lem_38, A.mass, mul_one]; simp)
variable {d : ConvexMeasureNs62 A} (R : (matrix_linear_ne_zero_lem_22 d σ).Real)

theorem convex_measure_le_lem_3084 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.ConvexMeasureNs104 (S J)) :
    R.U (core_arithmetic_prop_lem_12 S h) ≤ R.C.o.pow Unit := by
  rw [Closed2.matrix_mem_lem_262]
  exact (R.mono (tendsto_le_lem_38 h)).trans R.prop_fld_522.le
theorem convex_measure_eq_lem_7088 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.ConvexMeasureNs104 (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.coeffAbsSumDef (R.U (core_arithmetic_prop_lem_12 S h)) φ = φ * tendstoDef_26 σ.𝒰 fun J => ConvexMeasureNs826.matrixLinearDef_900 (S J) := by
  have v := tendsto_nhds_unique (matrix_tendsto_eq_lem_6 R φ (S := S) (t := fun _ => 1) (w := h)
    (r := card_eventually_lem σ) (n := matrix_exp_eventually_lem_4 σ)) (σ.tendsto_eq_of_abs_lem_2
      (((tendsto_const_nhds.sub (tendsto_eq_lem_470 S)).mul (σ.tendsto_log_eq_lem_18 (-φ))).congr fun J =>
        (mul_div_assoc _ _ _).symm)
      (.of_forall fun J => matrix_log_abs_le_lem_2 d (h J) (log_abs_le_lem_204 _ _) (tendsto_exp_le_lem _ hφ)))
  rw [Closed2.coeffAbsSumDef, ← R.C.matrix_linear_eq_lem_12718, Closed2.convex_measure_eq_lem_4124 (R.C.prop_fld_1992 φ _ (R.mem _))
    (Closed2.tendsto_mem_lem_8 φ (R.C.matrix_mem_lem_52 Unit)) le_sup_right, Closed2.card_eq_lem_554 φ (R.C.matrix_mem_lem_52 Unit),
    R.C.toConvexMeasureNs1682.convex_measure_eq_zero_lem_570 Unit]
  erw [v]
  simp only [Fintype.card_unit, Nat.cast_one]
  ring
theorem convex_measure_eq_lem_4472 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.ConvexMeasureNs104 (S J)) :
    R.C.artinGaloisDef_56 (R.U (core_arithmetic_prop_lem_12 S h)) = tendstoDef_26 σ.𝒰 fun J => ConvexMeasureNs826.matrixLinearDef_900 (S J) :=
  (convex_measure_eq_lem_7088 R h zero_le_one).trans (one_mul _)
theorem tendsto_eq_lem_108 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.ConvexMeasureNs104 (S J)) : R.C.ConvexMeasureNs26 (R.U (core_arithmetic_prop_lem_12 S h)) :=
  (Closed2.convex_measure_iff_lem_190 (R.mem _) (convex_measure_le_lem_3084 R h)).2 fun φ hφ => by rw [convex_measure_eq_lem_7088 R h hφ, convex_measure_eq_lem_4472 R h]
theorem convex_measure_eq_of_tendsto_lem_20 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.ConvexMeasureNs104 (S J)) (h' : ∀ J, A.ConvexMeasureNs104 (S' J))
    (e : Tendsto (fun J => ConvexMeasureNs2062.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (core_arithmetic_prop_lem_12 (fun J => S J ⊓ S' J) fun J => convex_measure_eq_lem_690 (h J) (h' J)) = R.U (core_arithmetic_prop_lem_12 S h) := by
  refine (tendsto_eq_lem_108 R _).abs_le_lem_12 (tendsto_eq_lem_108 R h) (R.mono (convex_measure_le_lem_6 _ h fun J => inf_le_left))
    (le_of_eq ?_)
  rw [convex_measure_eq_lem_4472 R h, convex_measure_eq_lem_4472 R]
  exact sub_eq_zero.1 (tendsto_nhds_unique ((tendsto_eq_lem_470 S).sub (tendsto_eq_lem_470 fun J => S J ⊓ S' J)) e)
end ConvexMeasureNs644
end PlacedTensorLiouville
