module
public import Proofs.CoreArithmetic.ConvexMeasureNs62DetMatrix4
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic576
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart2
public import Proofs.CoreArithmetic.CorollariesMatrixCardZmod
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart30
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart17
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart21

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime] {τ : ℍ}

omit [Fact p.Prime] in
private lemma polynomial_rings_eq_of_zmod_lem_2 (hj : discrMatrixDef τ ≠ 0) (hj' : discrMatrixDef τ ≠ 1728)
    {u v : Fin 2 → ZMod p} (h : absZmodDef_24 0 p u τ = absZmodDef_24 0 p v τ) :
    zmodZmodDef_50 p u τ = zmodZmodDef_50 p v τ := by
  have hL := core_arithmetic_ne_zero_lem_430 τ
  have hD0 : abelianHeightsDef_74 τ ≠ 0 := by
    intro h0
    apply hj
    rw [← hL, zmodDef_170, h0, div_zero]
  have h_ne_zero_hyp_1670 : abelianHeightsDef_246 τ ≠ 0 := by
    intro h0
    apply hj
    rw [← hL, zmodDef_170, h0]
    simp
  have h_ne_zero_hyp_2024 : abelianHeightsDef_328 τ ≠ 0 := by
    intro h0
    apply hj'
    have e : abelianHeightsDef_74 τ = abelianHeightsDef_246 τ ^ 3 / 1728 := by
      rw [abelianHeightsDef_74, h0]
      ring
    rw [← hL, zmodDef_170, e, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero 3 h_ne_zero_hyp_1670)]
  simp only [absZmodDef_24] at h
  have hc : abelianHeightsDef_246 τ * abelianHeightsDef_328 τ / abelianHeightsDef_74 τ ≠ 0 :=
    div_ne_zero (mul_ne_zero h_ne_zero_hyp_1670 h_ne_zero_hyp_2024) hD0
  refine mul_left_cancel₀ hc ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact h

theorem combinatorics_graph_eq_of_zmod_lem_116 (hj : discrMatrixDef τ ≠ 0) (hj' : discrMatrixDef τ ≠ 1728) {u v : Fin 2 → ZMod p}
    (hu : u ≠ 0) (core_arithmetic_eq_lem_15176 : v ≠ 0) (h : absZmodDef_24 0 p u τ = absZmodDef_24 0 p v τ) : u = v ∨ u = -v := by
  have hX := polynomial_rings_eq_of_zmod_lem_2 hj hj' h
  by_contra coeff_ne_zero_of_val_lem
  rw [not_or] at coeff_ne_zero_of_val_lem
  exact ((core_arithmetic_eq_lem_23338 (matrix_linear_eq_lem_8756 core_arithmetic_eq_lem_788)
    core_arithmetic_eq_lem_5572) p u v hu core_arithmetic_eq_lem_15176 coeff_ne_zero_of_val_lem.1 coeff_ne_zero_of_val_lem.2).1 τ hX

theorem zmod_eq_of_matrix_det_lem_12 (hp : 7 ≤ p) (hj : discrMatrixDef τ ≠ 0) (hj' : discrMatrixDef τ ≠ 1728)
    {M M' : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (h : ∀ v, v ≠ 0 → absZmodDef_24 0 p (M *ᵥ v) τ = absZmodDef_24 0 p (M' *ᵥ v) τ) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ M = ε • M' := by
  have hcard : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  have matrix_linear_exists_lem_288 : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
      M *ᵥ a = U *ᵥ (M' *ᵥ a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    have h_lt_hyp_1186 : M *ᵥ a ≠ 0 := fun h0 => hM (Matrix.exists_mulVec_eq_zero_iff.1 ⟨a, ha, h0⟩)
    have h_ne_zero_hyp_1742 : M' *ᵥ a ≠ 0 := fun h0 => hM' (Matrix.exists_mulVec_eq_zero_iff.1 ⟨a, ha, h0⟩)
    rcases combinatorics_graph_eq_of_zmod_lem_116 hj hj' h_lt_hyp_1186 h_ne_zero_hyp_1742 (h a ha) with e | e
    · exact ⟨1, by simp, by rw [e, one_mulVec]⟩
    · exact ⟨-1, by simp, by rw [e, neg_mulVec, one_mulVec]⟩
  obtain ⟨U, hU, hMU⟩ := matrix_card_zmod_eq_lem p _ M M' hp hcard matrix_linear_exists_lem_288
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, Or.inl rfl, by rw [hMU, one_mul, one_smul]⟩
  · rw [Finset.mem_singleton] at hU
    subst hU
    exact ⟨-1, Or.inr rfl, by rw [hMU, neg_one_mul, neg_one_smul]⟩

end Corollaries.ConvexMeasureNs62
