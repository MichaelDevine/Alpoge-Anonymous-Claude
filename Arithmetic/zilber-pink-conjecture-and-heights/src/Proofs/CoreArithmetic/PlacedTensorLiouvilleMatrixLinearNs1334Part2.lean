module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleTensorLiouvilleEqPart2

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
      A.ConvexMeasureNs16 (matrix_linear_prop_lem_1388 S S') (Sum.elim 0 a') (matrix_linear_prop_lem_1388 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) S') (Sum.elim a₀ a')
        (A.sumDef_354 U a₀ - B)

namespace MatrixLinearNs1334
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {B B' : ℝ}

theorem matrix_linear_eq_lem_192 {U : A.M.Sub Unit} (hU : U ∈ A.IsAbsExistsPred4) :
    A.MatrixLinearNs1334 U (A.sumDef_354 (fun _ : Unit => U) 0) :=
  ⟨Unit, inferInstance, fun _ => U, 0, fun _ => hU, fun _ _ => by
    rw [sub_self, MatrixLinearNs2678.matrix_linear_eq_lem_11104]
    exact ConvexMeasureNs16.tensor_liouville_eq_of_matrix_lem (Equiv.refl _) MatrixLinearNs2678.matrix_linear_eq_lem_1576 fun _ => rfl⟩

theorem empty [IsEmpty ι] (S : A.M.Sub ι) : A.MatrixLinearNs1334 S 0 :=
  ⟨ι, inferInstance, fun _ => ⊥, 0, fun _ => A.convex_measure_mem_lem_250, fun _ _ => by
    rw [core_arithmetic_eq_zero_lem_354, sub_zero, MatrixLinearNs2678.matrix_linear_eq_lem_11300 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem _) S]
    exact ConvexMeasureNs16.tensor_liouville_eq_of_matrix_lem (Equiv.refl _) MatrixLinearNs2678.matrix_linear_eq_lem_1576 fun _ => rfl⟩

theorem core_arithmetic_prop_lem_1454 (h : A.MatrixLinearNs1334 S B) (hT : ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
    A.ConvexMeasureNs16 (matrix_linear_prop_lem_1388 T S') (Sum.elim 0 a') (matrix_linear_prop_lem_1388 S S') (Sum.elim 0 a') 0) : A.MatrixLinearNs1334 T B := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' =>
    ((hT S' a').trans (hL S' a')).mono (zero_add _).ge⟩

theorem combinatoricsGraphDef_24 (h : A.MatrixLinearNs1334 S B) (e : ι ≃ κ) : A.MatrixLinearNs1334 (combinatoricsGraphDef_24 e S) B :=
  h.core_arithmetic_prop_lem_1454 fun _ _ => ConvexMeasureNs16.left e.symm (MatrixLinearNs2678.matrix_linear_eq_lem_11524 rfl) fun _ => rfl

theorem flat {Q : A.M.Sub (ι ⊕ κ)} (h : A.MatrixLinearNs1334 Q B) : A.MatrixLinearNs1334 (flat Q) B :=
  h.core_arithmetic_prop_lem_1454 fun _ _ => ConvexMeasureNs16.flat Q

theorem core_arithmetic_eq_lem_20108 {Q : A.M.Sub (ι ⊕ κ)} (h : A.MatrixLinearNs1334 Q B) : A.MatrixLinearNs1334 (core_arithmetic_eq_lem_20108 Q) B :=
  h.core_arithmetic_prop_lem_1454 fun _ _ => ConvexMeasureNs16.core_arithmetic_eq_lem_20108 Q

theorem matrix_linear_prop_lem_1388 (h : A.MatrixLinearNs1334 S B) (h' : A.MatrixLinearNs1334 T B') : A.MatrixLinearNs1334 (matrix_linear_prop_lem_1388 S T) (B + B') := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨ν', _, U', h_ne_zero_hyp_1068, hU', hL'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim h_ne_zero_hyp_1068 a₀, ?_, fun S' a' => ?_⟩
  · rintro (j | j)
    exacts [hU' j, hU j]
  · rw [MatrixLinearNs2678.matrix_linear_eq_lem_8098, core_arithmetic_eq_lem_1212, ← Sum.elim_zero_zero]
    refine ((((ConvexMeasureNs16.convex_measure_eq_lem_18.trans (hL _ _)).trans ConvexMeasureNs16.swap).trans (hL' _ _)).trans
      ConvexMeasureNs16.core_arithmetic_prop_lem_2858).mono ?_
    linarith

theorem card_eq_lem_300 (h : A.MatrixLinearNs1334 S B) (n : ℕ) : A.MatrixLinearNs1334 (card_eq_lem_300 n S) (n * B) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact empty _
  | succ n ih =>
    rw [← MatrixLinearNs2678.matrix_linear_eq_lem_9776, Nat.cast_succ, add_one_mul, add_comm (_ * B)]
    exact (h.matrix_linear_prop_lem_1388 ih).combinatoricsGraphDef_24 _

theorem IsAbsExistsPred156 (h : A.MatrixLinearNs1334 S B) {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ B', A.MatrixLinearNs1334 (IsAbsExistsPred156 g S) B' := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : κ × ι => Real.log |(g p.1 p.2 : ℝ)|
  refine ⟨A.sumDef_354 (Sum.elim U fun _ : κ => ⊥) (Sum.elim (fun j => a₀ j + r) 0) -
      (-matrixLogPrimeDef g - r * ConvexMeasureNs826.matrixLinearDef_900 S + (A.sumDef_354 U a₀ - B) + r * ConvexMeasureNs826.matrixLinearDef_900 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)),
    ν ⊕ κ, inferInstance, Sum.elim U fun _ => ⊥, Sum.elim (fun j => a₀ j + r) 0, ?_,
    fun S' a' => ?_⟩
  · rintro (j | j)
    exacts [hU j, A.convex_measure_mem_lem_250]
  rw [sub_sub_cancel, MatrixLinearNs2678.matrix_linear_eq_lem_8098, MatrixLinearNs2678.matrix_linear_eq_lem_10586]
  refine ((((((ConvexMeasureNs16.core_arithmetic_prop_of_matrix_log_lem (a := fun _ => r) hg fun k i _ => by simpa using hr (k, i)).trans
    ConvexMeasureNs16.convex_measure_eq_lem_18).trans
    (ConvexMeasureNs16.shift (-r) (a' := Sum.elim 0 (Sum.elim (fun _ => -r) fun m => a' m - r)) ?_)).trans
    (hL _ _)).trans (ConvexMeasureNs16.shift r ?_)).trans ConvexMeasureNs16.core_arithmetic_prop_lem_2858).mono (le_of_eq ?_)
  iterate 2 rintro (_ | _ | _) <;> simp [sub_eq_add_neg]
  simp only [ConvexMeasureNs826.convex_measure_eq_lem_204]
  ring

theorem bound (h : A.MatrixLinearNs1334 S B) {V : μ → A.M.Sub Unit} (hV : ∀ j, V j ∈ A.IsAbsExistsPred4) {c : μ → ℝ} {X y}
    (hc : A.ConvexMeasureNs846 (ι ⊕ μ) (MatrixLinearNs110.matrix_linear_prop_lem_1388 S (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal + y - A.sumDef_354 V c ≤ B := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := hL (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem V) c X y hc
  rw [← MatrixLinearNs2678.matrix_linear_eq_lem_8098] at hc'
  obtain ⟨coeff_ne_zero_of_val_lem, hle⟩ := hc'.log_card_le_lem_12 (by rintro (j | j); exacts [hU j, hV j])
  rw [core_arithmetic_eq_lem_1212] at hle
  have := ENNReal.toReal_mono coeff_ne_zero_of_val_lem hX
  exact ⟨ne_top_of_le_ne_top coeff_ne_zero_of_val_lem hX, by linarith⟩

theorem core_arithmetic_ne_lem_22 {Q : A.M.Sub (ι ⊕ κ)} (h : A.MatrixLinearNs1334 Q B) : A.logPrimeSumDef_10 (matrixDef_212 ι κ) Q ≠ ∞ := by
  obtain ⟨X₁, h₁⟩ := ConvexMeasureNs846.matrix_log_inj_exists_lem (MatrixLinearNs110.flat Q) 0
  obtain ⟨X₂, h₂⟩ := ConvexMeasureNs846.matrix_log_inj_exists_lem (MatrixLinearNs110.core_arithmetic_eq_lem_20108 Q) 0
  obtain ⟨X, hX, hQ⟩ := h₁.core_arithmetic_exists_lem_4 h₂
  rw [Sum.elim_zero_zero] at hQ
  have hc := hQ.tensor_liouville_eq_of_matrix_lem (Equiv.sumEmpty (ι ⊕ κ) Empty).symm
    (MatrixLinearNs2678.matrix_linear_eq_lem_11524 (MatrixLinearNs2678.matrix_linear_eq_lem_10230 (S := Q) (T := ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun _ : Empty => ⊥)))
    (b := Sum.elim 0 0) (by rintro (i | i) <;> rfl)
  exact ne_top_of_le_ne_top (h.bound (fun j : Empty => j.elim) hc).1
    ((le_add_self.trans le_self_add).trans hX)

end MatrixLinearNs1334

theorem core_arithmetic_exists_lem_58 {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) : ∃ B, A.MatrixLinearNs1334 S B :=
  convex_measure_prop_of_matrix_lem_42 (P := fun _ _ S => ∃ B, A.MatrixLinearNs1334 S B) (fun _ hU => ⟨_, MatrixLinearNs1334.matrix_linear_eq_lem_192 hU⟩)
    (fun _ _ _ _ ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.matrix_linear_prop_lem_1388 h'⟩) (fun e _ _ ⟨B, h⟩ => ⟨B, h.combinatoricsGraphDef_24 e⟩)
    (fun _ _ _ hg ⟨_, h⟩ => h.IsAbsExistsPred156 hg) (fun _ _ ⟨B, h⟩ => ⟨⟨B, h.flat⟩, ⟨B, h.core_arithmetic_eq_lem_20108⟩⟩) h

theorem matrix_le_lem_12 [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.logPrimeSumDef_10 t S ≤ A.logPrimeSumDef_10 (matrixDef_212 κ ι) (IsAbsExistsPred156 (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S) := by
  have hs : Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) *
      Matrix.fromRows t (1 : Matrix ι ι ℤ) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  gcongr
  have := A.witt_subspace_le_of_matrix_lem_42 ℓ (matrixDef_212 κ ι) (Matrix.fromRows t 1) S
  rwa [MatrixLinearNs2678.matrix_eq_lem_266, A.witt_subspace_eq_zero_of_matrix_lem_4 ℓ hs, add_zero] at this

end MatrixLinearNs110
end PlacedTensorLiouville
