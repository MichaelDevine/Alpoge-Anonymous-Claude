module
public import Proofs.ConvexMeasure.MatrixLinearNs370CalculusSubmoduleAbsExistsPart2

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs318
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (G : CoreArithmeticNs506 M) {f g : M.toCoreArithmeticNs170.matrixLinearDef_1282}

theorem core_arithmetic_eq_lem_23022 (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.sum_mem_lem_186 fun a => G.convex_measure_eq_lem_644 fun b => h a b

theorem core_arithmetic_eq_zero_lem_406 (h : ∀ d, f * G.π d * g = 0) : f * g = 0 := by
  refine convex_measure_eq_zero_of_tendsto_lem_4 G.tendsto_sum_mem_lem_16 (.of_forall fun s => ?_)
  rw [show f * g = f * (1 - ∑ i ∈ s, G.π i) * g by simp [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, h]]
  exact (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).1.trans (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).2

theorem supp_sum_mem_lem_2 (s : Finset ℤ) (h : ∀ c ∉ s, f * G.π c * g = 0) : f * g = ∑ c ∈ s, f * G.π c * g := by
  rw [← sub_eq_zero, show f * g - ∑ c ∈ s, f * G.π c * g = f * (1 - ∑ c ∈ s, G.π c) * g by
    simp [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]]
  refine core_arithmetic_eq_zero_lem_406 G fun d => ?_
  by_cases hd : d ∈ s
  · simp [mul_assoc f, sub_mul, G.sum_mem_lem_552 hd]
  · simpa [sub_mul, Finset.sum_mul, Finset.sum_eq_zero fun c hc => G.matrix_linear_eq_zero_lem_1342 c d fun e => hd (e ▸ hc), mul_assoc]
      using h d hd

theorem core_arithmetic_eq_zero_lem_186 (c : ℤ) (h : ∀ d ≠ c, f * G.π d * g = 0) : f * g = f * G.π c * g :=
  (supp_sum_mem_lem_2 G {c} fun d hd => h d (Finset.notMem_singleton.1 hd)).trans (Finset.sum_singleton _ _)

theorem core_arithmetic_eq_zero_lem_762 {s : Set ℤ} (h : IsSubmoduleAbsExistsPred2 f ≤ IsSubmoduleAbsExistsPred2 (G.card_abs_prod_le_lem s)) {a : ℤ} (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (convex_measure_iff_lem_86 (G.convex_measure_eq_lem_302 s)).1 h, ← mul_assoc, CoreArithmeticNs506.card_abs_prod_le_lem, CoreArithmeticNs506.convex_measure_eq_lem_3544]
  simp [ha]

theorem core_arithmetic_eq_zero_lem_714 {c a : ℤ} (h : IsSubmoduleAbsExistsPred2 f ≤ G.core_arithmetic_le_lem_36 c) (ha : c ≤ a) : G.π a * f = 0 :=
  core_arithmetic_eq_zero_lem_762 G (h.trans (G.convex_measure_eq_lem_46 c).le) (by simpa using ha)

theorem core_arithmetic_eq_zero_lem_66 {c a : ℤ} (h : IsSubmoduleAbsExistsPred2 f ≤ G.suppSumProdDef c) (ha : a < c) : G.π a * f = 0 :=
  core_arithmetic_eq_zero_lem_762 G (h.trans (G.convex_measure_eq_lem_3070 c).le) (by simpa using ha)

theorem core_arithmetic_eq_lem_2984 (φ ψ : ℤ → K) (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (a b : ℤ) :
    G.π a * (G.polynomial_rings_eq_lem_74 φ * f * G.polynomial_rings_eq_lem_74 ψ) * G.π b = (φ a * ψ b) • (G.π a * f * G.π b) := by
  simp only [← mul_assoc, G.convex_measure_eq_lem_3544, smul_mul_assoc]
  rw [mul_assoc _ (G.polynomial_rings_eq_lem_74 ψ), G.convex_measure_eq_lem_7614, mul_smul_comm, smul_smul]

theorem convex_measure_eq_lem_4634 (φ : ℤ → K) (j : ℤ) : Stab (G.polynomial_rings_eq_lem_74 φ) (G.suppSumProdDef j) := by
  refine G.convex_measure_iff_lem_206 (fun i => ?_) φ
  show (G.suppSumProdDef j).matrixLinearDef_58 (G.π i) ≤ G.suppSumProdDef j
  rw [G.convex_measure_lt_lem_160]
  refine iSup₂_le fun l hl => ?_
  rw [G.sum_mem_lem_870]
  split_ifs
  exacts [G.convex_measure_le_lem_3404 (by omega), (convex_measure_iff_lem_114.2 rfl).trans_le bot_le]

theorem core_arithmetic_eq_lem_8542 (i : ℤ) : G.matrixLinearDef_60.core_arithmetic_le_lem_36 i = G.suppSumProdDef (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.convex_measure_le_lem_3404 (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [CoreArithmeticNs506.matrixLinearDef_60]))
theorem core_arithmetic_eq_lem_17190 (i : ℤ) : G.matrixLinearDef_60.π (-i - 1) = G.π i :=
  show G.π (-(-i - 1) - 1) = G.π i from congrArg G.π (by omega)
theorem core_arithmetic_eq_lem_13198 (φ : ℤ → K) : G.matrixLinearDef_60.polynomial_rings_eq_lem_74 φ = G.polynomial_rings_eq_lem_74 fun i => φ (-i - 1) := G.matrixLinearDef_60.convex_measure_eq_lem_644 fun i => by
  simp [CoreArithmeticNs506.convex_measure_eq_lem_7614, CoreArithmeticNs506.matrixLinearDef_60]

theorem core_arithmetic_eq_lem_19036 (i : ℤ) : ConvexMeasureNs826.matrixLinearDef_900 (G.suppSumProdDef i) - ConvexMeasureNs826.matrixLinearDef_900 (G.suppSumProdDef (i + 1)) = ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (G.π i)) := by
  rw [G.convex_measure_eq_lem_3070, G.convex_measure_eq_lem_3070, convex_measure_eq_lem_6448, convex_measure_eq_lem_6448, convex_measure_eq_lem_6448, eq_add_of_sub_eq (G.convex_measure_mem_lem_306 i),
    ConvexMeasureNs826.convex_measure_eq_lem_5170 (G.idem i) (G.convex_measure_eq_lem_302 (Set.Ici (i + 1))) (by simp [CoreArithmeticNs506.card_abs_prod_le_lem, CoreArithmeticNs506.convex_measure_eq_lem_3544])
      (by simp [CoreArithmeticNs506.supp_mem_lem_88])]
  ring

theorem core_arithmetic_eq_lem_19906 {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.core_arithmetic_le_lem_36 i)) :
    ∃ G' : CoreArithmeticNs506 M, (∀ i, G'.suppSumProdDef i = P i) ∧ ∀ i, G'.core_arithmetic_le_lem_36 i = G.core_arithmetic_le_lem_36 i := by
  have h_step_hyp_14110 : ∀ i, ConvexMeasureNs826.matrixLinearDef_900 (P i) = ConvexMeasureNs826.matrixLinearDef_900 (G.suppSumProdDef i) := fun i => by
    linarith [ConvexMeasureNs826.tendsto_eventually_lem_20 (c i), ConvexMeasureNs826.tendsto_eventually_lem_20 (G.convex_measure_prop_lem_14 i)]
  have small : ∀ H : CoreArithmeticNs506 M, Tendsto (fun i => ConvexMeasureNs826.matrixLinearDef_900 (H.suppSumProdDef i)) atTop (𝓝 0) := fun H => by
    simpa only [H.integrable_eq_lem_238, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_zero_lem_754] using CoreArithmeticExtendNs4.tendsto_eq_lem_404 H.mono_eq_lem_60
  refine CoreArithmeticNs506.convex_measure_eq_of_mono_lem_28 anti G.mono_le_lem_4 c ?_ ?_ (by simpa only [h_step_hyp_14110, core_arithmetic_eq_lem_19036 G] using G.sq)
  · refine top_le_iff.1 (ConvexMeasureNs826.core_arithmetic_le_of_tendsto_lem_6 (small G.matrixLinearDef_60) (.of_forall fun i => ?_))
    rw [CoreArithmeticNs506.sum_le_lem_582, ← (c (-i)).sup_eq_top]
    exact sup_le_sup_right (le_iSup P (-i)) _
  · exact CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (ge_of_tendsto (small G)
      (.of_forall fun i => (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (iInf_le P i)).trans (h_step_hyp_14110 i).le))

section Pair
variable {G} {G' : CoreArithmeticNs506 M} (h : ∀ i, G'.core_arithmetic_le_lem_36 i = G.core_arithmetic_le_lem_36 i)
include h

theorem core_arithmetic_eq_zero_lem_724 {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 :=
  core_arithmetic_eq_zero_lem_714 G ((G'.convex_measure_le_lem_3292 hab).trans (h a).le) le_rfl

private theorem core_arithmetic_eq_zero_lem_352 {i c : ℤ} (hic : i < c) : G'.π c * G.π i = 0 :=
  core_arithmetic_eq_zero_lem_714 G' ((G.convex_measure_le_lem_3292 (lt_add_one i)).trans (h (i + 1)).ge) (by omega)

theorem abs_eq_lem_632 (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  refine (core_arithmetic_eq_zero_lem_186 G' (f := G.π i) (g := G.π i) i fun d hd => ?_).symm.trans (G.idem i)
  rcases lt_or_gt_of_ne hd with hd | hd
  · simp [core_arithmetic_eq_zero_lem_724 h hd]
  · simp [mul_assoc, core_arithmetic_eq_zero_lem_352 h hd]

variable {u w : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hu : ∀ i, u * G.π i = G'.π i * G.π i)
include hu

theorem core_arithmetic_eq_lem_2978 (hw : ∀ i, w * G'.π i = G.π i * G'.π i) : w * u = 1 :=
  G.convex_measure_eq_lem_644 fun i => by rw [one_mul, mul_assoc, hu, ← mul_assoc, hw, abs_eq_lem_632 h]

theorem core_arithmetic_eq_zero_lem_984 (i : ℤ) : (G.suppSumProdDef i).matrixLinearDef_58 u = G'.suppSumProdDef i := by
  obtain ⟨w, hw⟩ := G'.sum_eq_zero_lem_4 G.π
  have h_step_hyp_7124 := ConvexMeasureNs826.tendsto_eventually_lem_20 (G'.convex_measure_prop_lem_14 i)
  rw [h i] at h_step_hyp_7124
  refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 ?_ ?_
  · rw [G.convex_measure_lt_lem_160]
    exact iSup₂_le fun l hl => by rw [hu]; exact (convex_measure_le_lem_3014 _ _).trans (G'.convex_measure_le_lem_3404 hl)
  · calc ConvexMeasureNs826.matrixLinearDef_900 (G'.suppSumProdDef i) = ConvexMeasureNs826.matrixLinearDef_900 (((G.suppSumProdDef i).matrixLinearDef_58 u).matrixLinearDef_58 w) := by
          rw [← CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128, core_arithmetic_eq_lem_2978 h hu hw, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11784]
          linarith [ConvexMeasureNs826.tendsto_eventually_lem_20 (G.convex_measure_prop_lem_14 i)]
      _ ≤ _ := ConvexMeasureNs826.core_arithmetic_le_lem_484 _ _

theorem core_arithmetic_eq_zero_lem_908 {a b : ℤ} (hab : b < a) : G.π a * u * G.π b = 0 := by
  rw [mul_assoc, hu, ← mul_assoc, core_arithmetic_eq_zero_lem_724 h hab, zero_mul]
theorem core_arithmetic_eq_zero_lem_136 (a : ℤ) : G.π a * u * G.π a = G.π a := by
  rw [mul_assoc, hu, ← mul_assoc, abs_eq_lem_632 h]

omit hu in
theorem core_arithmetic_eq_zero_lem_492 (hw : ∀ i, w * G'.π i = G.π i * G'.π i) {a b : ℤ} (hab : b < a) :
    G.π a * w * G.π b = 0 := by
  refine core_arithmetic_eq_zero_lem_406 G' fun d => ?_
  rcases le_or_gt d b with hd | hd
  · simp [mul_assoc (G.π a), hw, ← mul_assoc, G.matrix_linear_eq_zero_lem_1342 a d (by omega)]
  · simp [mul_assoc, core_arithmetic_eq_zero_lem_352 h hd]
end Pair

end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs318
