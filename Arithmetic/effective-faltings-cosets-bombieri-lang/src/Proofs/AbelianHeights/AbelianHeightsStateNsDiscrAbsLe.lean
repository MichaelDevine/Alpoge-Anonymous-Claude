import Proofs.WittSubspace.AbelianHeightsStateNsLogHeightSubmodule

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs
open WittSubspaceNs424 AbcStatement NumberField Height MvPolynomial Module V V.PolynomialRingsNs106 System

private theorem discr_abs_le_lem_6 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero (K := F))
  exact_mod_cast h

theorem abelian_heights_eq_lem_476 : IsWittSubspaceEqPred986 := by
  intro polynomial_rings_iff_lem_290 card_le_lem_860 matrixDef_584 euler 𝒟 a b frames S Λ ε hε lead hl
  obtain ⟨k, M, hcov⟩ := polynomial_rings_iff_lem_290 S lead hl
  choose G hG using fun j => frames S lead (M j) ε hε
  choose MatrixLinearNs730 hCf using hG
  obtain ⟨e, H, hH, h_step_hyp_47216, matrix_linear_exists_lem_288⟩ := hcov G
  obtain ⟨c, hc⟩ := card_le_lem_860 S Λ lead hl
  classical
  refine ⟨e, fun d => if hd : d ∈ 𝒟 then ∑ j, |MatrixLinearNs730 j d hd| + |c| * d else 0, ?_⟩
  intro F _ _ x v IsPolyCoeffNatDegLePred6 hΛ hyp hn
  by_cases hx : aeval (x ∘ Sum.inl) H = 0
  · exact Or.inl ⟨H, hH, h_step_hyp_47216, hx⟩
  right
  obtain ⟨j, z, h_step_hyp_24340, h_step_hyp_31988, hzx⟩ := matrix_linear_exists_lem_288 F x v hyp hn hx
  obtain ⟨α, γ, hα, hγ, matrix_linear_eq_lem_8968⟩ := hc F x v hΛ hyp hn
  have hfr := hCf j (finrank ℚ F) IsPolyCoeffNatDegLePred6 F rfl x v z hyp hn h_step_hyp_24340 h_step_hyp_31988 hzx α γ hα hγ
  have zmodDef_48 : ∀ (y : (M j).P.K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => dite_eq_left h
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
      · push Not at hs
        exact absurd (euler S F x v hyp l hs) hxl
  have hL := discr_abs_le_lem_6 F
  have hbL : 1 ≤ 1 + (b : ℝ) * Real.log |(discr F : ℝ)| := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hL
    linarith
  have h1 : MatrixLinearNs730 j (finrank ℚ F) IsPolyCoeffNatDegLePred6 ≤ ∑ i, |MatrixLinearNs730 i (finrank ℚ F) IsPolyCoeffNatDegLePred6| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (MatrixLinearNs730 i (finrank ℚ F) IsPolyCoeffNatDegLePred6))
      (Finset.mem_univ j))
  have h2 : c * (finrank ℚ F : ℝ) ≤ |c| * (finrank ℚ F : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg _)
  have h3 : 0 ≤ |c| * (finrank ℚ F : ℝ) := mul_nonneg (abs_nonneg c) (Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + b * Real.log |(discr F : ℝ)|)
  have h5 : |c| * (finrank ℚ F : ℝ) ≤ |c| * (finrank ℚ F : ℝ) * (1 + b * Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right h3 hbL
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left hy hε.le
  beta_reduce at hfr ⊢
  rw [dite_eq_left IsPolyCoeffNatDegLePred6]
  nlinarith

end Arithmetic2.AbelianHeightsStateNs
