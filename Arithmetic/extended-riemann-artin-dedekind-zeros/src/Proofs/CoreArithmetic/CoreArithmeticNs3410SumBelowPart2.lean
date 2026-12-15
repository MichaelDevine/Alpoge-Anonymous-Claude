module

public import Proofs.CoreArithmetic.CoreArithmeticNs3410ConvexMeasure1378Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3410

variable {ρ κ ρ' κ' : Type} {I : Finset matrixDef_658} {E : Finset ℝ} {J : MatrixStruct66 matrixDef_658} {W : ℝ}

def Below [Fintype ρ] [Fintype κ] (J : MatrixStruct66 matrixDef_658) (W : ℝ) (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (r : ℝ) : Prop :=
  ∀ sh w, IsSumLePred8 J s sh → MatrixStruct68 s.v sh w → r + matrixDef_120 s.v w ≤ W * J s

section sum
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'}
  {sh : κ ⊕ κ' → ℝ}
  {w : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℝ}

private theorem core_arithmetic_eq_lem_20072 (h : MatrixStruct68 (s.core_arithmetic_prop_lem_8 s').v sh w) :
    MatrixStruct68 s.v (fun i => sh (.inl i)) w.toBlocks₁₁ ∧
      MatrixStruct68 s'.v (fun i => sh (.inr i)) w.toBlocks₂₂ ∧
      matrixDef_120 (s.core_arithmetic_prop_lem_8 s').v w = matrixDef_120 s.v w.toBlocks₁₁ + matrixDef_120 s'.v w.toBlocks₂₂ := by
  have h₁ : ∀ j i, w (.inl j) (.inr i) = 0 := fun _ _ => h.supp _ _ rfl
  have h₂ : ∀ j i, w (.inr j) (.inl i) = 0 := fun _ _ => h.supp _ _ rfl
  refine ⟨⟨fun _ _ => h.nonneg _ _, fun j i => h.supp (.inl j) (.inl i), fun j => ?_, fun i => ?_⟩,
    ⟨fun _ _ => h.nonneg _ _, fun j i => h.supp (.inr j) (.inr i), fun j => ?_, fun i => ?_⟩, ?_⟩
  · simpa [Fintype.sum_sum_type, h₁, Matrix.toBlocks₁₁] using h.row (.inl j)
  · simpa [Fintype.sum_sum_type, h₂, Matrix.toBlocks₁₁] using h.col (.inl i)
  · simpa [Fintype.sum_sum_type, h₂, Matrix.toBlocks₂₂] using h.row (.inr j)
  · simpa [Fintype.sum_sum_type, h₁, Matrix.toBlocks₂₂] using h.col (.inr i)
  · simp [matrixDef_120, Fintype.sum_sum_type, h₁, h₂, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, Matrix.toBlocks₁₁,
      Matrix.toBlocks₂₂, Real.negMulLog_zero]

variable [DecidableEq ρ] [DecidableEq ρ'] (matrix_linear_le_lem_250 : IsTensorLiouvilleEqPred54 I E J) (hs : s.CoreArithmeticModelNs (Local2 I E))
  (hs' : s'.CoreArithmeticModelNs (Local2 I E))
include matrix_linear_le_lem_250 hs hs'

theorem core_arithmetic_eq_lem_15598 (h : IsSumLePred8 J (s.core_arithmetic_prop_lem_8 s') sh) : IsSumLePred8 J s fun i => sh (.inl i) := by
  intro β
  have := h (Sum.elim β s'.β)
  rw [matrix_linear_le_lem_250 s s' hs hs', show (s.core_arithmetic_prop_lem_8 s').convexMeasureDef_232 (Sum.elim β s'.β) = (s.convexMeasureDef_232 β).core_arithmetic_prop_lem_8 s' from rfl,
    matrix_linear_le_lem_250 (s.convexMeasureDef_232 β) s' hs hs'] at this
  simp [Fintype.sum_sum_type, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem] at this
  beta_reduce
  linarith

theorem core_arithmetic_eq_lem_25792 (h : IsSumLePred8 J (s.core_arithmetic_prop_lem_8 s') sh) : IsSumLePred8 J s' fun i => sh (.inr i) := by
  intro β
  have := h (Sum.elim s.β β)
  rw [matrix_linear_le_lem_250 s s' hs hs', show (s.core_arithmetic_prop_lem_8 s').convexMeasureDef_232 (Sum.elim s.β β) = s.core_arithmetic_prop_lem_8 (s'.convexMeasureDef_232 β) from rfl,
    matrix_linear_le_lem_250 s (s'.convexMeasureDef_232 β) hs hs'] at this
  simp [Fintype.sum_sum_type, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem] at this
  beta_reduce
  linarith

theorem Below.core_arithmetic_prop_lem_8 {r r' : ℝ} (h : Below J W s r) (h' : Below J W s' r') :
    Below J W (s.core_arithmetic_prop_lem_8 s') (r + r') := by
  intro sh w h_coeff_eq_hyp_48 hw
  obtain ⟨h₁, h₂, hc⟩ := core_arithmetic_eq_lem_20072 hw
  have := h _ _ (core_arithmetic_eq_lem_15598 matrix_linear_le_lem_250 hs hs' h_coeff_eq_hyp_48) h₁
  have := h' _ _ (core_arithmetic_eq_lem_25792 matrix_linear_le_lem_250 hs hs' h_coeff_eq_hyp_48) h₂
  rw [hc, matrix_linear_le_lem_250 s s' hs hs', mul_add]
  linarith

end sum

theorem matrix_eq_zero_lem_280 [Fintype ρ] [DecidableEq ρ] {sh : ρ → ℝ} {w : Matrix ρ ρ ℝ}
    (h : MatrixStruct68 (1 : Matrix ρ ρ ℤ) sh w) : matrixDef_120 (1 : Matrix ρ ρ ℤ) w = 0 := by
  have hoff : ∀ j i, j ≠ i → w j i = 0 := fun j i hji => h.supp j i (Matrix.one_apply_ne hji)
  have hdiag : ∀ j, w j j = 1 := fun j =>
    (sum_eq_single j (fun i _ hi => hoff j i (Ne.symm hi)) (absurd (mem_univ j))).symm.trans
      (h.row j)
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  rcases eq_or_ne j i with rfl | hji
  · simp [hdiag, Real.negMulLog_one]
  · simp [hoff j i hji, Real.negMulLog_zero]

theorem sum_prop_lem_102 [Fintype ρ] [DecidableEq ρ] (hdiag : SumStruct120 I E J) {x : ρ → ConvexMeasureNs406 matrixDef_658}
    (hx : ∀ j, Local2 I E (x j)) (β : ρ → ℝ) : Below J W (WittSubspaceNs1120.prod_eq_lem_8 x β) (W * ∑ j, β j) := by
  intro sh w _ hw
  have h0 : matrixDef_120 (WittSubspaceNs1120.prod_eq_lem_8 x β).v w = 0 := matrix_eq_zero_lem_280 hw
  simp [h0, hdiag x β hx]

theorem log_sum_iff_lem {P : Finset ℕ} {Δ : ℕ → MatrixStruct66 matrixDef_658} : LogSumStruct8 I E J P Δ ↔
    ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 matrixDef_658 ρ κ),
      s.CoreArithmeticModelNs (Local2 I E) →
      ∀ r, Below J (∑ ℓ ∈ P, Real.log ℓ) s r → r ≤ ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := by
  have key : ∀ {ρ κ : Type} (s : WittSubspaceNs1120 matrixDef_658 ρ κ), ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) =
      (∑ ℓ ∈ P, Real.log ℓ) * J s - ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := fun _ => by
    simp only [mul_sub, sum_sub_distrib, sum_mul]
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨sh, w, h_coeff_eq_hyp_48, hw, hc⟩ := h s hs ε hε
    have := hr sh w h_coeff_eq_hyp_48 hw
    rw [key] at hc
    linarith
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra coeff_ne_zero_of_val_lem
    push_neg at coeff_ne_zero_of_val_lem
    have := h s hs (∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s + ε) fun sh w h_coeff_eq_hyp_48 hw => by
      have := coeff_ne_zero_of_val_lem sh w h_coeff_eq_hyp_48 hw
      rw [key] at this
      linarith
    linarith

def coreArithmeticDef_2460 (matrix_linear_le_lem_250 : IsTensorLiouvilleEqPred54 I E J) (hdiag : SumStruct120 I E J) (W : ℝ) :
    AddSubmonoid (ArtinGaloisNs950 I E × ℝ) where
  carrier := {x | ∃ a : CoreArithmeticStruct446 I E, x.1 = IsSubmoduleIffPred a.valid ∧ Below J W a.s x.2}
  zero_mem' := ⟨⟨core_arithmetic_eq_lem_10162⟩, rfl, by
    simpa [witt_subspace_exists_lem_2] using sum_prop_lem_102 (W := W) hdiag (x := Empty.elim) (fun j => j.elim) Empty.elim⟩
  add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨convex_measure_prop_lem_1378 a.valid b.valid⟩, by rw [Prod.fst_add, ha, hb, core_arithmetic_eq_lem_828],
      h.core_arithmetic_prop_lem_8 matrix_linear_le_lem_250 a.valid b.valid h'⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3410
