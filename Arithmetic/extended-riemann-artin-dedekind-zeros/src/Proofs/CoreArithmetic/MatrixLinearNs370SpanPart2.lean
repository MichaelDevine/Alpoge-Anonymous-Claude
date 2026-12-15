module

public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

inductive Span (S : M.F → M.F → Prop) : M.F → M.F → Prop
  | gen {x y} : S x y → Span S x y
  | zero : Span S 0 0
  | smul (c : ℝ≥0) {x y} : Span S x y → Span S (c • x) (c • y)
  | box {x y x' y'} : Span S x y → Span S x' y' → Span S (x ⊞₂ x') (y ⊞₂ y')

structure CoreArithmeticNs3794 (Ξ h_step_hyp_16826 : M.F) (ℬ : Set M.F) (S : M.F → M.F → Prop) : Prop where
  matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826
  flat : CoreArithmeticNs488 ℬ
  polynomial_rings_prop_lem_2038 : ∀ y ∈ ℬ, FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y
  mem : ∀ x y, S x y → y ∈ ℬ
  sum_ne_zero_of_abs_lem : ∀ x y, S x y → MatrixLinearExpansionNs Ξ x y
  ge : ∀ x y x' y', S x y → S x' y' → tensorLiouvilleDef_126 y y' ≤ tensorLiouvilleDef_126 x x'

variable {Ξ h_step_hyp_16826 : M.F} {ℬ : Set M.F} {S : M.F → M.F → Prop} {x y x' y' : M.F}

theorem Span.core_arithmetic_prop_lem_1546 {σ : Type} {s : Finset σ} {u v : σ → M.F} (h : ∀ i ∈ s, Span S (u i) (v i)) :
    Span S (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) := by
  replace h : ∀ i ∈ s.toList, Span S (u i) (v i) := fun i hi => h i (Finset.mem_toList.1 hi)
  unfold MatrixLinearNs370.core_arithmetic_prop_lem_1546
  revert h
  induction s.toList with
  | nil => exact fun _ => .zero
  | cons a l ih => exact fun h => .box (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
theorem Span.abs_mem_lem_404 {𝒦 : Set M.F} (h_step_hyp_13302 : ConvexMeasureConeNs22 𝒦) (hS : ∀ x y, S x y → x ∈ 𝒦) (h : Span S x y) :
    x ∈ 𝒦 := by
  induction h with
  | gen hs => exact hS _ _ hs
  | zero => exact h_step_hyp_13302.zero
  | smul c _ ih => exact h_step_hyp_13302.smul c _ ih
  | box _ _ ih ih' => exact h_step_hyp_13302.box _ ih _ ih'
namespace CoreArithmeticNs3794
variable (G : CoreArithmeticNs3794 Ξ h_step_hyp_16826 ℬ S)
include G

theorem abs_le_lem_318 (h : Span S x y) : y ∈ ℬ := by
  induction h with
  | gen hs => exact G.mem _ _ hs
  | zero => exact G.flat.zero
  | smul c _ ih => exact G.flat.smul c _ ih
  | box _ _ ih ih' => exact G.flat.box _ ih _ ih'
private theorem core_arithmetic_le_lem_5496 {u v : M.F} (core_arithmetic_eq_lem_15176 : v ∈ ℬ) (huv : ∀ x y, S x y → tensorLiouvilleDef_126 v y ≤ tensorLiouvilleDef_126 u x)
    (h : Span S x y) : tensorLiouvilleDef_126 v y ≤ tensorLiouvilleDef_126 u x := by
  induction h with
  | gen hs => exact huv _ _ hs
  | zero => simp
  | smul c _ ih =>
    rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064]
    gcongr
  | box ha hb ih ih' =>
    rw [G.flat.add _ (G.abs_le_lem_318 ha) _ (G.abs_le_lem_318 hb) _ core_arithmetic_eq_lem_15176]
    exact (add_le_add ih ih').trans (convex_measure_le_lem_3684 _ _ _)
theorem core_arithmetic_le_lem_2976 (h : Span S x y) (h' : Span S x' y') : tensorLiouvilleDef_126 y y' ≤ tensorLiouvilleDef_126 x x' := by
  refine G.core_arithmetic_le_lem_5496 (G.abs_le_lem_318 h) (fun a b hab => ?_) h'
  rw [convex_measure_eq_lem_500 y, convex_measure_eq_lem_500 x]
  exact G.core_arithmetic_le_lem_5496 (G.mem _ _ hab) (fun c d hcd => G.ge a b c d hab hcd) h
theorem abs_eq_lem_1380 (h : Span S x y) : MatrixLinearExpansionNs Ξ x y := by
  induction h with
  | gen hs => exact G.sum_ne_zero_of_abs_lem _ _ hs
  | zero => exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ _
  | smul c _ ih => exact ih.smul c
  | box ha hb ih ih' =>
    exact (convex_measure_le_lem_3902 G.matrix_linear_eq_lem_3368 (G.polynomial_rings_prop_lem_2038 _ (G.abs_le_lem_318 ha)) (G.polynomial_rings_prop_lem_2038 _ (G.abs_le_lem_318 hb)) ih ih').2
      (G.core_arithmetic_le_lem_2976 ha hb)
theorem core_arithmetic_eq_lem_8956 (h : Span S x y) (h' : Span S x' y') : tensorLiouvilleDef_126 x x' = tensorLiouvilleDef_126 y y' :=
  le_antisymm (convex_measure_le_lem_3902 G.matrix_linear_eq_lem_3368 (G.polynomial_rings_prop_lem_2038 _ (G.abs_le_lem_318 h)) (G.polynomial_rings_prop_lem_2038 _ (G.abs_le_lem_318 h'))
    (G.abs_eq_lem_1380 h) (G.abs_eq_lem_1380 h')).1 (G.core_arithmetic_le_lem_2976 h h')
theorem abs_exists_lem_28 (h : Span S x y) (h' : Span S x' y) : x = x' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, G.core_arithmetic_eq_lem_8956 h h, G.core_arithmetic_eq_lem_8956 h' h', G.core_arithmetic_eq_lem_8956 h h']
  ring
theorem abs_exists_lem_122 : CoreArithmeticNs488 {x | ∃ y, Span S x y} where
  zero := ⟨0, .zero⟩
  smul c _ := fun ⟨_, h⟩ => ⟨_, h.smul c⟩
  box _ := fun ⟨_, h⟩ _ ⟨_, h'⟩ => ⟨_, h.box h'⟩
  add _ := fun ⟨_, h⟩ _ ⟨_, h'⟩ _ ⟨_, hz⟩ => by
    rw [G.core_arithmetic_eq_lem_8956 hz (h.box h'), G.core_arithmetic_eq_lem_8956 hz h, G.core_arithmetic_eq_lem_8956 hz h',
      G.flat.add _ (G.abs_le_lem_318 h) _ (G.abs_le_lem_318 h') _ (G.abs_le_lem_318 hz)]
end CoreArithmeticNs3794

end PlacedTensorLiouville.MatrixLinearNs370
