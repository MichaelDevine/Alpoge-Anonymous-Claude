import Proofs.NumberField.NumberFieldPlaceMvpoly35

noncomputable section
namespace aux_sym_5167.AuxNs409
open AuxNs2565 aux_sym_4157 NumberField Height MvPolynomial Module V V.AuxNs417 System

private theorem log_le_lem_237 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero (K := F))
  exact_mod_cast h

theorem aux_lem_5039 : auxDef_8704 := by
  intro aux_sym_5928 aux_sym_7738 aux_sym_6661 euler 𝒟 a b frames S Λ ε hε lead hl
  obtain ⟨k, M, hcov⟩ := aux_sym_5928 S lead hl
  choose G hG using fun j => frames S lead (M j) ε hε
  choose aux_sym_2554 hCf using hG
  obtain ⟨e, H, hH, h_step_41736, aux_sym_2202⟩ := hcov G
  obtain ⟨c, hc⟩ := aux_sym_7738 S Λ lead hl
  classical
  refine ⟨e, fun d => if hd : d ∈ 𝒟 then ∑ j, |aux_sym_2554 j d hd| + |c| * d else 0, ?_⟩
  intro F _ _ x v aux_sym_8921 hΛ hyp hn
  by_cases hx : aeval (x ∘ Sum.inl) H = 0
  · exact Or.inl ⟨H, hH, h_step_41736, hx⟩
  right
  obtain ⟨j, z, h_step_21571, h_step_28206, hzx⟩ := aux_sym_2202 F x v hyp hn hx
  obtain ⟨α, γ, hα, hγ, aux_sym_7039⟩ := hc F x v hΛ hyp hn
  have hfr := hCf j (finrank ℚ F) aux_sym_8921 F rfl x v z hyp hn h_step_21571 h_step_28206 hzx α γ hα hγ
  have aux_sym_1515 : ∀ (y : (M j).P.K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => dite_eq_left h
  have aux_sym_3753 : z.val 1 = 1 := by
    rw [aux_sym_1515 1 z.A.one_mem]
    exact map_one z.φ
  have hy : logHeight (fun i => z.val ((M j).P.x i)) ≤ ∑ b, numberFieldDef_113 S.β x b := by
    refine aux_sym_6661 (S.σ ⊕ S.ν) S.B F S.β x (M j).P.M _ ?_ ?_ ?_
    · simp only [(M j).P.x_zero, aux_sym_3753]
    · intro i
      rcases (M j).aux_sym_8284 i with h | ⟨l, h⟩
      · left
        simp only [h, aux_sym_3753]
      · right
        obtain ⟨hl', hφ⟩ := hzx l
        exact ⟨l, by simp only [h, aux_sym_1515 _ hl', hφ]⟩
    · intro l hxl
      by_cases hs : ∃ s, S.β (.inl s) = S.β l
      · obtain ⟨s, hs⟩ := hs
        exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
      · push Not at hs
        exact absurd (euler S F x v hyp l hs) hxl
  have hL := log_le_lem_237 F
  have hbL : 1 ≤ 1 + (b : ℝ) * Real.log |(discr F : ℝ)| := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hL
    linarith
  have h1 : aux_sym_2554 j (finrank ℚ F) aux_sym_8921 ≤ ∑ i, |aux_sym_2554 i (finrank ℚ F) aux_sym_8921| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (aux_sym_2554 i (finrank ℚ F) aux_sym_8921))
      (Finset.mem_univ j))
  have h2 : c * (finrank ℚ F : ℝ) ≤ |c| * (finrank ℚ F : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg _)
  have h3 : 0 ≤ |c| * (finrank ℚ F : ℝ) := mul_nonneg (abs_nonneg c) (Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + b * Real.log |(discr F : ℝ)|)
  have h5 : |c| * (finrank ℚ F : ℝ) ≤ |c| * (finrank ℚ F : ℝ) * (1 + b * Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right h3 hbL
  have aux_sym_10106 := mul_le_mul_of_nonneg_left hy hε.le
  beta_reduce at hfr ⊢
  rw [dite_eq_left aux_sym_8921]
  nlinarith

end aux_sym_5167.AuxNs409
