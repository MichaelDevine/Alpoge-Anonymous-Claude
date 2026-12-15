module

public import Proofs.CoreArithmetic.CoreArithmeticNs3410ConvexMeasure1378

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3410

variable {ρ κ ρ' κ' : Type} {I : Finset matrixDef_658} {E : Finset ℝ} {J : MatrixStruct66 matrixDef_658} {W : ℝ}

def Below [Fintype ρ] [Fintype κ] (J : MatrixStruct66 matrixDef_658) (W : ℝ) (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (r : ℝ) : Prop :=
  ∀ sh w, IsSumLePred8 J s sh → MatrixStruct68 s.v sh w → r + matrixDef_120 s.v w ≤ W * J s

section sum
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} {sh : κ ⊕ κ' → ℝ}
  {w : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℝ}

theorem core_arithmetic_eq_lem_23832 (h : MatrixStruct68 (s.core_arithmetic_prop_lem_8 s').v sh w) : MatrixStruct68 s.v (fun i => sh (.inl i)) w.toBlocks₁₁ where
  nonneg j i := h.nonneg _ _
  supp j i core_arithmetic_eq_lem_15176 := h.supp (.inl j) (.inl i) core_arithmetic_eq_lem_15176
  row j := by
    have := h.row (.inl j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inl j) (.inr i) rfl, add_zero] at this
  col i := by
    have := h.col (.inl i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inr j) (.inl i) rfl, add_zero] at this

theorem core_arithmetic_eq_lem_12328 (h : MatrixStruct68 (s.core_arithmetic_prop_lem_8 s').v sh w) : MatrixStruct68 s'.v (fun i => sh (.inr i)) w.toBlocks₂₂ where
  nonneg j i := h.nonneg _ _
  supp j i core_arithmetic_eq_lem_15176 := h.supp (.inr j) (.inr i) core_arithmetic_eq_lem_15176
  row j := by
    have := h.row (.inr j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inr j) (.inl i) rfl, zero_add] at this
  col i := by
    have := h.col (.inr i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inl j) (.inr i) rfl, zero_add] at this

theorem core_arithmetic_eq_lem_8076 (h : MatrixStruct68 (s.core_arithmetic_prop_lem_8 s').v sh w) :
    matrixDef_120 (s.core_arithmetic_prop_lem_8 s').v w = matrixDef_120 s.v w.toBlocks₁₁ + matrixDef_120 s'.v w.toBlocks₂₂ := by
  have h₁ : ∀ j i, w (.inl j) (.inr i) = 0 := fun j i => h.supp _ _ rfl
  have h₂ : ∀ j i, w (.inr j) (.inl i) = 0 := fun j i => h.supp _ _ rfl
  simp only [matrixDef_120, Fintype.sum_sum_type, h₁, h₂, zero_mul, Real.negMulLog_zero, add_zero, sum_const_zero,
    zero_add]
  rfl

variable [DecidableEq ρ] [DecidableEq ρ'] (matrix_linear_le_lem_250 : IsTensorLiouvilleEqPred54 I E J) (hs : s.CoreArithmeticModelNs (Local2 I E))
  (hs' : s'.CoreArithmeticModelNs (Local2 I E))
include matrix_linear_le_lem_250 hs hs'

theorem core_arithmetic_eq_lem_15598 (h : IsSumLePred8 J (s.core_arithmetic_prop_lem_8 s') sh) : IsSumLePred8 J s fun i => sh (.inl i) := fun β => by
  have h₁ := h (Sum.elim β s'.β)
  have h₂ : J ((s.core_arithmetic_prop_lem_8 s').convexMeasureDef_232 (Sum.elim β s'.β)) = J (s.convexMeasureDef_232 β) + J s' := matrix_linear_le_lem_250 (s.convexMeasureDef_232 β) s' hs hs'
  have h₃ : J (s.core_arithmetic_prop_lem_8 s') = J s + J s' := matrix_linear_le_lem_250 s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith

theorem core_arithmetic_eq_lem_25792 (h : IsSumLePred8 J (s.core_arithmetic_prop_lem_8 s') sh) : IsSumLePred8 J s' fun i => sh (.inr i) := fun β => by
  have h₁ := h (Sum.elim s.β β)
  have h₂ : J ((s.core_arithmetic_prop_lem_8 s').convexMeasureDef_232 (Sum.elim s.β β)) = J s + J (s'.convexMeasureDef_232 β) := matrix_linear_le_lem_250 s (s'.convexMeasureDef_232 β) hs hs'
  have h₃ : J (s.core_arithmetic_prop_lem_8 s') = J s + J s' := matrix_linear_le_lem_250 s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith

theorem Below.core_arithmetic_prop_lem_8 {r r' : ℝ} (h : Below J W s r) (h' : Below J W s' r') : Below J W (s.core_arithmetic_prop_lem_8 s') (r + r') := by
  intro sh w h_coeff_eq_hyp_48 hw
  have h₁ := h _ _ (core_arithmetic_eq_lem_15598 matrix_linear_le_lem_250 hs hs' h_coeff_eq_hyp_48) (core_arithmetic_eq_lem_23832 hw)
  have h₂ := h' _ _ (core_arithmetic_eq_lem_25792 matrix_linear_le_lem_250 hs hs' h_coeff_eq_hyp_48) (core_arithmetic_eq_lem_12328 hw)
  rw [core_arithmetic_eq_lem_8076 hw, matrix_linear_le_lem_250 s s' hs hs']
  linarith

end sum

theorem matrix_eq_zero_lem_280 [Fintype ρ] [DecidableEq ρ] {sh : ρ → ℝ} {w : Matrix ρ ρ ℝ}
    (h : MatrixStruct68 (1 : Matrix ρ ρ ℤ) sh w) : matrixDef_120 (1 : Matrix ρ ρ ℤ) w = 0 := by
  have off : ∀ j i, i ≠ j → w j i = 0 := fun j i coeff_ne_zero_of_val_lem => h.supp j i (Matrix.one_apply_ne coeff_ne_zero_of_val_lem.symm)
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    have := h.row i
    rw [sum_eq_single i (fun i' _ coeff_ne_zero_of_val_lem => off i i' coeff_ne_zero_of_val_lem) (by simp)] at this
    simp [this]
  · simp [off j i hij]

theorem sum_prop_lem_102 [Fintype ρ] [DecidableEq ρ] (hdiag : SumStruct120 I E J) {x : ρ → ConvexMeasureNs406 matrixDef_658}
    (hx : ∀ j, Local2 I E (x j)) (β : ρ → ℝ) : Below J W (WittSubspaceNs1120.prod_eq_lem_8 x β) (W * ∑ j, β j) := fun sh w _ hw => by
  have : matrixDef_120 (WittSubspaceNs1120.prod_eq_lem_8 x β).v w = 0 := matrix_eq_zero_lem_280 hw
  rw [this, hdiag x β hx, add_zero]

theorem log_sum_iff_lem {P : Finset ℕ} {Δ : ℕ → MatrixStruct66 matrixDef_658} : LogSumStruct8 I E J P Δ ↔
    ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 matrixDef_658 ρ κ), s.CoreArithmeticModelNs (Local2 I E) →
      ∀ r, Below J (∑ ℓ ∈ P, Real.log ℓ) s r → r ≤ ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := by
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨sh, w, h_coeff_eq_hyp_48, hw, hle⟩ := h s hs ε hε
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hle
    linarith [hr sh w h_coeff_eq_hyp_48 hw]
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra coeff_ne_zero_of_val_lem
    have := h s hs (∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s + ε) fun sh w h_coeff_eq_hyp_48 hw => by
      have hlt := not_le.1 fun hle => coeff_ne_zero_of_val_lem ⟨sh, w, h_coeff_eq_hyp_48, hw, hle⟩
      simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hlt
      linarith
    linarith

def coreArithmeticDef_2460 (matrix_linear_le_lem_250 : IsTensorLiouvilleEqPred54 I E J) (hdiag : SumStruct120 I E J) (W : ℝ) : AddSubmonoid (ArtinGaloisNs950 I E × ℝ) where
  carrier := {x | ∃ a : CoreArithmeticStruct446 I E, x.1 = IsSubmoduleIffPred a.valid ∧ Below J W a.s x.2}
  zero_mem' := ⟨⟨core_arithmetic_eq_lem_10162⟩, rfl, by
    simpa [witt_subspace_exists_lem_2] using sum_prop_lem_102 (W := W) hdiag (x := Empty.elim) (fun j => j.elim) Empty.elim⟩
  add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨convex_measure_prop_lem_1378 a.valid b.valid⟩, by rw [Prod.fst_add, ha, hb, core_arithmetic_eq_lem_828], h.core_arithmetic_prop_lem_8 matrix_linear_le_lem_250 a.valid b.valid h'⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3410
