module

public import Proofs.ConvexMeasure.MatrixLinearNs370CalculusSubmoduleAbsExists

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs318
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (G : CoreArithmeticNs506 M) {f g : M.toCoreArithmeticNs170.matrixLinearDef_1282}

theorem core_arithmetic_eq_lem_23022 (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.sum_mem_lem_186 fun a => G.convex_measure_eq_lem_644 (h a)

theorem supp_sum_mem_lem_2 (s : Finset ℤ) (h : ∀ c ∉ s, f * G.π c * g = 0) : f * g = ∑ c ∈ s, f * G.π c * g := by
  refine sub_eq_zero.1 (convex_measure_eq_zero_of_tendsto_lem_4 G.tendsto_sum_mem_lem_16 ((eventually_ge_atTop s).mono fun t ht => ?_))
  rw [Finset.sum_subset ht fun c _ => h c, ← Finset.sum_mul, ← Finset.mul_sum, ← sub_mul, ← mul_one_sub]
  exact (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).1.trans (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).2

theorem core_arithmetic_eq_zero_lem_186 (c : ℤ) (h : ∀ d ≠ c, f * G.π d * g = 0) : f * g = f * G.π c * g := by
  rw [supp_sum_mem_lem_2 G {c} fun d hd => h d (Finset.notMem_singleton.1 hd), Finset.sum_singleton]

theorem core_arithmetic_eq_zero_lem_406 (h : ∀ d, f * G.π d * g = 0) : f * g = 0 := supp_sum_mem_lem_2 G ∅ fun d _ => h d

theorem core_arithmetic_eq_zero_lem_762 {s : Set ℤ} (h : IsSubmoduleAbsExistsPred2 f ≤ IsSubmoduleAbsExistsPred2 (G.card_abs_prod_le_lem s)) {a : ℤ} (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (convex_measure_iff_lem_86 (G.convex_measure_eq_lem_302 s)).1 h, ← mul_assoc, CoreArithmeticNs506.card_abs_prod_le_lem, G.convex_measure_eq_lem_3544, Set.indicator_of_notMem ha, zero_smul,
    zero_mul]

theorem core_arithmetic_eq_zero_lem_714 {c a : ℤ} (h : IsSubmoduleAbsExistsPred2 f ≤ G.core_arithmetic_le_lem_36 c) (ha : c ≤ a) : G.π a * f = 0 :=
  core_arithmetic_eq_zero_lem_762 G (h.trans (G.convex_measure_eq_lem_46 c).le) (by simpa using ha)

theorem core_arithmetic_eq_zero_lem_66 {c a : ℤ} (h : IsSubmoduleAbsExistsPred2 f ≤ G.suppSumProdDef c) (ha : a < c) : G.π a * f = 0 :=
  core_arithmetic_eq_zero_lem_762 G (h.trans (G.convex_measure_eq_lem_3070 c).le) (by simpa using ha)

theorem core_arithmetic_eq_lem_2984 (φ ψ : ℤ → K) (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (a b : ℤ) :
    G.π a * (G.polynomial_rings_eq_lem_74 φ * f * G.polynomial_rings_eq_lem_74 ψ) * G.π b = (φ a * ψ b) • (G.π a * f * G.π b) := by
  calc G.π a * (G.polynomial_rings_eq_lem_74 φ * f * G.polynomial_rings_eq_lem_74 ψ) * G.π b = G.π a * G.polynomial_rings_eq_lem_74 φ * f * (G.polynomial_rings_eq_lem_74 ψ * G.π b) := by noncomm_ring
    _ = _ := by rw [G.convex_measure_eq_lem_3544, G.convex_measure_eq_lem_7614, smul_mul_assoc, smul_mul_smul_comm]

theorem convex_measure_eq_lem_4634 (φ : ℤ → K) (j : ℤ) : Stab (G.polynomial_rings_eq_lem_74 φ) (G.suppSumProdDef j) :=
  (G.convex_measure_lt_lem_160 _ j).trans_le (iSup₂_le fun l hl => by
    rw [G.convex_measure_eq_lem_7614]
    exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1816 _ _ _).trans (G.convex_measure_le_lem_3404 hl))

theorem core_arithmetic_eq_lem_8542 (i : ℤ) : G.matrixLinearDef_60.core_arithmetic_le_lem_36 i = G.suppSumProdDef (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.convex_measure_le_lem_3404 (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [CoreArithmeticNs506.matrixLinearDef_60]))

theorem core_arithmetic_eq_lem_17190 (i : ℤ) : G.matrixLinearDef_60.π (-i - 1) = G.π i := by simp [CoreArithmeticNs506.matrixLinearDef_60]

theorem core_arithmetic_eq_lem_13198 (φ : ℤ → K) : G.matrixLinearDef_60.polynomial_rings_eq_lem_74 φ = G.polynomial_rings_eq_lem_74 fun i => φ (-i - 1) := G.convex_measure_eq_lem_644 fun i => by
  rw [G.convex_measure_eq_lem_7614, ← core_arithmetic_eq_lem_17190, G.matrixLinearDef_60.convex_measure_eq_lem_7614]

theorem core_arithmetic_eq_lem_19036 (i : ℤ) : ConvexMeasureNs826.matrixLinearDef_900 (G.suppSumProdDef i) - ConvexMeasureNs826.matrixLinearDef_900 (G.suppSumProdDef (i + 1)) = ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (G.π i)) := by
  have := ConvexMeasureNs826.convex_measure_eq_lem_5170 (G.idem i) (G.convex_measure_eq_lem_302 (Set.Ici (i + 1)))
    (core_arithmetic_eq_zero_lem_762 G le_rfl (by simp)) (by rw [G.supp_mem_lem_88, ite_eq_right (by simp)])
  rw [← eq_add_of_sub_eq (G.convex_measure_mem_lem_306 i)] at this
  rw [G.convex_measure_eq_lem_3070, G.convex_measure_eq_lem_3070, convex_measure_eq_lem_6448, convex_measure_eq_lem_6448, convex_measure_eq_lem_6448, this, add_sub_cancel_right]

theorem core_arithmetic_eq_lem_19906 {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.core_arithmetic_le_lem_36 i)) :
    ∃ G' : CoreArithmeticNs506 M, (∀ i, G'.suppSumProdDef i = P i) ∧ ∀ i, G'.core_arithmetic_le_lem_36 i = G.core_arithmetic_le_lem_36 i := by
  have h_step_hyp_14110 : ∀ i, ConvexMeasureNs826.matrixLinearDef_900 (P i) = ConvexMeasureNs826.matrixLinearDef_900 (G.suppSumProdDef i) := fun i => by
    linarith [ConvexMeasureNs826.tendsto_eventually_lem_20 (c i), ConvexMeasureNs826.tendsto_eventually_lem_20 (G.convex_measure_prop_lem_14 i)]
  refine CoreArithmeticNs506.convex_measure_eq_of_mono_lem_28 anti G.mono_le_lem_4 c ?_ ?_ (by simpa only [h_step_hyp_14110, core_arithmetic_eq_lem_19036] using G.sq)
  · have lim := CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 (a := fun i => G.suppSumProdDef (-i)) fun i j h => G.mono_eq_lem_60 (neg_le_neg h)
    rw [neg_surjective.iSup_comp G.suppSumProdDef, G.convex_measure_eq_lem_5078] at lim
    exact ConvexMeasureNs826.core_arithmetic_le_lem_3452 le_top
      (le_of_tendsto' lim fun i => (h_step_hyp_14110 (-i)).ge.trans (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (le_iSup P (-i))))
  · have lim := CoreArithmeticExtendNs4.tendsto_eq_lem_404 G.mono_eq_lem_60
    rw [G.integrable_eq_lem_238, CoreArithmeticExtendNs4.val_bot] at lim
    exact CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (ge_of_tendsto' lim fun i => (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (iInf_le P i)).trans (h_step_hyp_14110 i).le)

section Pair
variable {G} {G' : CoreArithmeticNs506 M} (h : ∀ i, G'.core_arithmetic_le_lem_36 i = G.core_arithmetic_le_lem_36 i)
include h

theorem core_arithmetic_eq_zero_lem_724 {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 :=
  core_arithmetic_eq_zero_lem_714 G ((G'.convex_measure_le_lem_3292 hab).trans (h a).le) le_rfl

theorem abs_eq_lem_632 (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  rw [← core_arithmetic_eq_zero_lem_186 G' i fun d hd => ?_, G.idem]
  rcases lt_or_gt_of_ne hd with hd | hd
  · rw [core_arithmetic_eq_zero_lem_724 h hd, zero_mul]
  · rw [mul_assoc, core_arithmetic_eq_zero_lem_724 (fun i => (h i).symm) hd, mul_zero]

variable {u w : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hu : ∀ i, u * G.π i = G'.π i * G.π i)
include hu

theorem core_arithmetic_eq_lem_2978 (hw : ∀ i, w * G'.π i = G.π i * G'.π i) : w * u = 1 := G.convex_measure_eq_lem_644 fun i => by
  rw [mul_assoc, hu, ← mul_assoc, hw, abs_eq_lem_632 h, one_mul]

theorem core_arithmetic_eq_zero_lem_984 (i : ℤ) : (G.suppSumProdDef i).matrixLinearDef_58 u = G'.suppSumProdDef i := by
  rw [G.convex_measure_lt_lem_160]
  refine iSup_congr fun l => iSup_congr fun _ => le_antisymm (hu l ▸ convex_measure_le_lem_3014 _ _) ?_
  rw [hu]
  exact (congrArg IsSubmoduleAbsExistsPred2 (abs_eq_lem_632 (fun i => (h i).symm) l)).ge.trans (convex_measure_le_lem_3014 _ _)

theorem core_arithmetic_eq_zero_lem_908 {a b : ℤ} (hab : b < a) : G.π a * u * G.π b = 0 := by
  rw [mul_assoc, hu, ← mul_assoc, core_arithmetic_eq_zero_lem_724 h hab, zero_mul]

theorem core_arithmetic_eq_zero_lem_136 (a : ℤ) : G.π a * u * G.π a = G.π a := by rw [mul_assoc, hu, ← mul_assoc, abs_eq_lem_632 h]

omit hu in
theorem core_arithmetic_eq_zero_lem_492 (hw : ∀ i, w * G'.π i = G.π i * G'.π i) {a b : ℤ} (hab : b < a) :
    G.π a * w * G.π b = 0 := core_arithmetic_eq_zero_lem_406 G' fun d => by
  rw [mul_assoc _ w, hw, ← mul_assoc]
  rcases eq_or_ne a d with rfl | hd
  · rw [mul_assoc, core_arithmetic_eq_zero_lem_724 (fun i => (h i).symm) hab, mul_zero]
  · rw [G.matrix_linear_eq_zero_lem_1342 a d hd, zero_mul, zero_mul]
end Pair

end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs318
