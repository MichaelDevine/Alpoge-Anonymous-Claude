module
public import Proofs.WittSubspace.PolynomialRingsNs106System

@[expose] public section

noncomputable section
namespace Arithmetic2.V.PolynomialRingsNs106
open WittSubspaceNs424 AbcStatement NumberField Height MvPolynomial Module System

theorem discr_abs_le_lem_22 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero (K := F))
  exact_mod_cast h

theorem abelian_heights_eq_lem_170 : IsWittSubspaceExistsPred120 := by
  intro polynomial_rings_iff_lem_290 card_le_lem_860 frames matrixDef_584 euler S lead hl ε hε
  obtain ⟨k, M, hcov⟩ := polynomial_rings_iff_lem_290 S lead hl
  choose G hG using fun j => frames S lead (M j) ε hε
  choose MatrixLinearNs730 hCf using hG
  obtain ⟨e, H, hH, h_step_hyp_47216, matrix_linear_exists_lem_288⟩ := hcov G
  obtain ⟨c, hc⟩ := card_le_lem_860 S lead hl
  refine ⟨e, fun d => ∑ j, |MatrixLinearNs730 j d| + |c| * d, ?_⟩
  intro F _ _ x v hyp hn
  by_cases hx : aeval (x ∘ Sum.inl) H = 0
  · exact Or.inl ⟨H, hH, h_step_hyp_47216, hx⟩
  right
  obtain ⟨j, z, h_step_hyp_24340, h_step_hyp_31988, hzx⟩ := matrix_linear_exists_lem_288 F x v hyp hn hx
  obtain ⟨a, b, ha, hb, matrix_linear_eq_lem_8968⟩ := hc F x v hyp hn
  have hfr := hCf j (finrank ℚ F) F rfl x v z hyp hn h_step_hyp_24340 h_step_hyp_31988 hzx a b ha hb
  have zmodDef_48 : ∀ (y : (M j).P.K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => dif_pos h
  have matrix_linear_le_lem_796 : z.val 1 = 1 := by
    rw [zmodDef_48 1 z.A.one_mem]
    exact map_one z.φ
  have hy : logHeight (fun i => z.val ((M j).P.x i)) ≤ ∑ b, logHeightDef S.β x b := by
    refine matrixDef_584 (S.σ ⊕ S.ν) S.B F S.β x (M j).P.M _ ?_ ?_ ?_
    · simp only [(M j).P.x_zero, matrix_linear_le_lem_796]
    · intro i
      rcases (M j).polynomial_rings_eq_lem_5546 i with h | ⟨l, h⟩
      · left
        simp only [h, matrix_linear_le_lem_796]
      · right
        obtain ⟨hl', hφ⟩ := hzx l
        exact ⟨l, by simp only [h, zmodDef_48 _ hl', hφ]⟩
    · intro l hxl
      by_cases hs : ∃ s, S.β (.inl s) = S.β l
      · obtain ⟨s, hs⟩ := hs
        exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
      · push_neg at hs
        exact absurd (euler S F x v hyp l hs) hxl
  have hL := discr_abs_le_lem_22 F
  have h1 : MatrixLinearNs730 j (finrank ℚ F) ≤ ∑ i, |MatrixLinearNs730 i (finrank ℚ F)| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (MatrixLinearNs730 i (finrank ℚ F)))
      (Finset.mem_univ j))
  have h2 : c * (finrank ℚ F : ℝ) ≤ |c| * (finrank ℚ F : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg _)
  have h3 : 0 ≤ |c| * (finrank ℚ F : ℝ) := mul_nonneg (abs_nonneg c) (Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have h5 := mul_nonneg h3 hL
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left hy hε.le
  simp only [rhs]
  nlinarith

end Arithmetic2.V.PolynomialRingsNs106
