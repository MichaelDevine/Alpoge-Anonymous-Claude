module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleTensorLiouvilleEq

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace MatrixLinearNs110
open MatrixLinearNs2678
variable {A : MatrixLinearNs110} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

variable (A) in
def MatrixLinearNs1334 (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (U : ν → A.M.Sub Unit) (a₀ : ν → ℝ), (∀ j, U j ∈ A.IsAbsExistsPred4) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
      A.ConvexMeasureNs16 (matrix_linear_prop_lem_1388 S S') (Sum.elim 0 a') (matrix_linear_prop_lem_1388 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) S') (Sum.elim a₀ a') (A.sumDef_354 U a₀ - B)

namespace MatrixLinearNs1334
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {B B' : ℝ}

theorem matrix_linear_eq_lem_192 {U : A.M.Sub Unit} (hU : U ∈ A.IsAbsExistsPred4) : A.MatrixLinearNs1334 U (A.sumDef_354 (fun _ : Unit => U) 0) := by
  refine ⟨Unit, inferInstance, fun _ => U, 0, fun _ => hU, fun S' a' => ?_⟩
  rw [matrix_linear_eq_lem_11104, sub_self]
  exact ConvexMeasureNs16.tensor_liouville_eq_of_matrix_lem (Equiv.refl _) matrix_linear_eq_lem_1576 fun _ => rfl

theorem empty [IsEmpty ι] (S : A.M.Sub ι) : A.MatrixLinearNs1334 S 0 := by
  refine ⟨ι, inferInstance, isEmptyElim, 0, isEmptyElim, fun S' a' => ?_⟩
  rw [core_arithmetic_eq_zero_lem_354, sub_self, matrix_linear_eq_lem_11300 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem _) S]
  exact ConvexMeasureNs16.tensor_liouville_eq_of_matrix_lem (Equiv.refl _) matrix_linear_eq_lem_1576 fun _ => rfl

theorem core_arithmetic_prop_lem_1454 (h : A.MatrixLinearNs1334 S B) (hT : ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
    A.ConvexMeasureNs16 (matrix_linear_prop_lem_1388 T S') (Sum.elim 0 a') (matrix_linear_prop_lem_1388 S S') (Sum.elim 0 a') 0) : A.MatrixLinearNs1334 T B := by
  obtain ⟨ν, _, U, a₀, hU, h⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' => ((hT S' a').trans (h S' a')).mono (by simp)⟩

theorem combinatoricsGraphDef_24 (h : A.MatrixLinearNs1334 S B) (e : ι ≃ κ) : A.MatrixLinearNs1334 (combinatoricsGraphDef_24 e S) B :=
  h.core_arithmetic_prop_lem_1454 fun _ _ => ConvexMeasureNs16.left e.symm (matrix_linear_eq_lem_11524 rfl) fun _ => rfl

theorem flat {Q : A.M.Sub (ι ⊕ κ)} (h : A.MatrixLinearNs1334 Q B) : A.MatrixLinearNs1334 (flat Q) B := h.core_arithmetic_prop_lem_1454 fun _ _ => ConvexMeasureNs16.flat Q

theorem core_arithmetic_eq_lem_20108 {Q : A.M.Sub (ι ⊕ κ)} (h : A.MatrixLinearNs1334 Q B) : A.MatrixLinearNs1334 (core_arithmetic_eq_lem_20108 Q) B := h.core_arithmetic_prop_lem_1454 fun _ _ => ConvexMeasureNs16.core_arithmetic_eq_lem_20108 Q

theorem matrix_linear_prop_lem_1388 (h : A.MatrixLinearNs1334 S B) (h' : A.MatrixLinearNs1334 T B') : A.MatrixLinearNs1334 (matrix_linear_prop_lem_1388 S T) (B + B') := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨ν', _, U', a', hU', h'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim a' a, Sum.forall.2 ⟨hU', hU⟩, fun V c => ?_⟩
  rw [matrix_linear_eq_lem_8098, core_arithmetic_eq_lem_1212, ← Sum.elim_zero_zero]
  refine ((((ConvexMeasureNs16.convex_measure_eq_lem_18.trans (h _ _)).trans ConvexMeasureNs16.swap).trans (h' _ _)).trans ConvexMeasureNs16.core_arithmetic_prop_lem_2858).mono ?_
  linarith

theorem card_eq_lem_300 (h : A.MatrixLinearNs1334 S B) (n : ℕ) : A.MatrixLinearNs1334 (card_eq_lem_300 n S) (n * B) := by
  induction n with
  | zero => simpa using empty (MatrixLinearNs110.card_eq_lem_300 0 S)
  | succ n ih =>
    rw [← matrix_linear_eq_lem_9776, Nat.cast_succ, add_mul, one_mul, add_comm _ B]
    exact (h.matrix_linear_prop_lem_1388 ih).combinatoricsGraphDef_24 _

theorem IsAbsExistsPred156 (h : A.MatrixLinearNs1334 S B) {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) : ∃ B', A.MatrixLinearNs1334 (IsAbsExistsPred156 g S) B' := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : κ × ι => Real.log |(g p.1 p.2 : ℝ)|
  let U' : ν ⊕ κ → A.M.Sub Unit := Sum.elim U fun _ => ⊥
  let a' : ν ⊕ κ → ℝ := Sum.elim (fun j => a j + r) 0
  let d : ℝ := -matrixLogPrimeDef g - r * ConvexMeasureNs826.matrixLinearDef_900 S + (A.sumDef_354 U a - B) + r * ConvexMeasureNs826.matrixLinearDef_900 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)
  refine ⟨A.sumDef_354 U' a' - d, ν ⊕ κ, inferInstance, U', a', Sum.forall.2 ⟨hU, fun _ => A.convex_measure_mem_lem_250⟩,
    fun V c => ?_⟩
  have gate : A.ConvexMeasureNs16 (MatrixLinearNs110.matrix_linear_prop_lem_1388 (MatrixLinearNs110.IsAbsExistsPred156 g S) V) (Sum.elim 0 c) (MatrixLinearNs110.matrix_linear_prop_lem_1388 S (MatrixLinearNs110.matrix_linear_prop_lem_1388 ⊥ V))
      (Sum.elim (fun _ => r) (Sum.elim 0 c)) (-matrixLogPrimeDef g + 0) :=
    (ConvexMeasureNs16.core_arithmetic_prop_of_matrix_log_lem hg fun k i _ => by simpa using hr (k, i)).trans ConvexMeasureNs16.convex_measure_eq_lem_18
  have down : A.ConvexMeasureNs16 (MatrixLinearNs110.matrix_linear_prop_lem_1388 S (MatrixLinearNs110.matrix_linear_prop_lem_1388 (⊥ : A.M.Sub κ) V)) (Sum.elim (fun _ => r) (Sum.elim 0 c)) _
      (Sum.elim 0 (Sum.elim (fun _ => -r) fun j => c j - r)) _ :=
    ConvexMeasureNs16.shift (-r) (by rintro (i | i | i) <;> simp [sub_eq_add_neg])
  have up : A.ConvexMeasureNs16 (MatrixLinearNs110.matrix_linear_prop_lem_1388 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) (MatrixLinearNs110.matrix_linear_prop_lem_1388 (⊥ : A.M.Sub κ) V))
      (Sum.elim a (Sum.elim (fun _ => -r) fun j => c j - r)) _ (Sum.elim (fun j => a j + r) (Sum.elim 0 c)) _ :=
    ConvexMeasureNs16.shift r (by rintro (i | i | i) <;> simp)
  rw [matrix_linear_eq_lem_8098, matrix_linear_eq_lem_10586]
  refine ((((gate.trans down).trans (h _ _)).trans up).trans ConvexMeasureNs16.core_arithmetic_prop_lem_2858).mono (le_of_eq ?_)
  simp only [d, ConvexMeasureNs826.convex_measure_eq_lem_204]
  ring

theorem bound (h : A.MatrixLinearNs1334 S B) {V : μ → A.M.Sub Unit} (hV : ∀ j, V j ∈ A.IsAbsExistsPred4) {c : μ → ℝ} {X y}
    (hc : A.ConvexMeasureNs846 (ι ⊕ μ) (MatrixLinearNs110.matrix_linear_prop_lem_1388 S (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal + y - A.sumDef_354 V c ≤ B := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := h _ _ X y hc
  rw [← matrix_linear_eq_lem_8098] at hc'
  obtain ⟨hX', hle⟩ := hc'.log_card_le_lem_12 (Sum.forall.2 ⟨hU, hV⟩)
  rw [core_arithmetic_eq_lem_1212] at hle
  have := ENNReal.toReal_mono hX' hX
  exact ⟨ne_top_of_le_ne_top hX' hX, by linarith⟩

theorem core_arithmetic_ne_lem_22 {Q : A.M.Sub (ι ⊕ κ)} (h : A.MatrixLinearNs1334 Q B) : A.logPrimeSumDef_10 (matrixDef_212 ι κ) Q ≠ ∞ := by
  obtain ⟨X', h'⟩ := ConvexMeasureNs846.matrix_log_inj_exists_lem (MatrixLinearNs110.flat Q) 0
  obtain ⟨X, h₀⟩ := ConvexMeasureNs846.matrix_log_inj_exists_lem (MatrixLinearNs110.core_arithmetic_eq_lem_20108 Q) 0
  obtain ⟨X'', hX, hc⟩ := h'.core_arithmetic_exists_lem_4 h₀
  rw [Sum.elim_zero_zero] at hc
  have hc' := hc.tensor_liouville_eq_of_matrix_lem (T := MatrixLinearNs110.matrix_linear_prop_lem_1388 Q (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (isEmptyElim : Empty → A.M.Sub Unit)))
    (b := Sum.elim 0 0) (Equiv.sumEmpty _ Empty).symm (matrix_linear_eq_lem_11524 matrix_linear_eq_lem_10230) (by rintro (i | i) <;> rfl)
  exact ne_top_of_le_ne_top (h.bound isEmptyElim hc').1 ((le_add_self.trans le_self_add).trans hX)

end MatrixLinearNs1334

theorem core_arithmetic_exists_lem_58 {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) : ∃ B, A.MatrixLinearNs1334 S B := by
  refine convex_measure_prop_of_matrix_lem_42 (P := fun ι _ S => ∃ B, A.MatrixLinearNs1334 S B) ?_ ?_ ?_ ?_ ?_ h
  · exact fun U hU => ⟨_, MatrixLinearNs1334.matrix_linear_eq_lem_192 hU⟩
  · rintro ι κ _ _ S S' - - ⟨B, h⟩ ⟨B', h'⟩
    exact ⟨_, h.matrix_linear_prop_lem_1388 h'⟩
  · rintro ι κ _ _ e S - ⟨B, h⟩
    exact ⟨_, h.combinatoricsGraphDef_24 e⟩
  · rintro ι κ _ _ g S - hg ⟨B, h⟩
    exact h.IsAbsExistsPred156 hg
  · rintro ι κ _ _ S - ⟨B, h⟩
    exact ⟨⟨_, h.flat⟩, _, h.core_arithmetic_eq_lem_20108⟩

theorem matrix_le_lem_12 [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.logPrimeSumDef_10 t S ≤ A.logPrimeSumDef_10 (matrixDef_212 κ ι) (IsAbsExistsPred156 (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S) := by
  refine ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  have split : Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) *
      Matrix.fromRows t (1 : Matrix ι ι ℤ) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  have := witt_subspace_le_of_matrix_lem_42 ℓ (matrixDef_212 κ ι) (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S
  rwa [matrix_eq_lem_266, witt_subspace_eq_zero_of_matrix_lem_4 ℓ split, add_zero] at this

end MatrixLinearNs110
end PlacedTensorLiouville
