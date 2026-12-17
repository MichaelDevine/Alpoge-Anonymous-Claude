module
public import Proofs.NumberField.NumberFieldPlaceMvpoly6

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs417
open AuxNs2565 aux_sym_4157 NumberField Height MvPolynomial Module System

theorem log_le_lem_384 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero (K := F))
  exact_mod_cast h

theorem aux_lem_2078 : auxDef_5559 := by
  intro aux_sym_5928 aux_sym_7738 frames aux_sym_6661 euler S lead hl ε hε
  obtain ⟨k, M, hcov⟩ := aux_sym_5928 S lead hl
  choose G hG using fun j => frames S lead (M j) ε hε
  choose aux_sym_2554 hCf using hG
  obtain ⟨e, H, hH, h_step_41736, aux_sym_2202⟩ := hcov G
  obtain ⟨c, hc⟩ := aux_sym_7738 S lead hl
  refine ⟨e, fun d => ∑ j, |aux_sym_2554 j d| + |c| * d, ?_⟩
  intro F _ _ x v hyp hn
  by_cases hx : aeval (x ∘ Sum.inl) H = 0
  · exact Or.inl ⟨H, hH, h_step_41736, hx⟩
  right
  obtain ⟨j, z, h_step_21571, h_step_28206, hzx⟩ := aux_sym_2202 F x v hyp hn hx
  obtain ⟨a, b, ha, hb, aux_sym_7039⟩ := hc F x v hyp hn
  have hfr := hCf j (finrank ℚ F) F rfl x v z hyp hn h_step_21571 h_step_28206 hzx a b ha hb
  have aux_sym_1515 : ∀ (y : (M j).P.K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => dif_pos h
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
      · push_neg at hs
        exact absurd (euler S F x v hyp l hs) hxl
  have hL := log_le_lem_384 F
  have h1 : aux_sym_2554 j (finrank ℚ F) ≤ ∑ i, |aux_sym_2554 i (finrank ℚ F)| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (aux_sym_2554 i (finrank ℚ F)))
      (Finset.mem_univ j))
  have h2 : c * (finrank ℚ F : ℝ) ≤ |c| * (finrank ℚ F : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg _)
  have h3 : 0 ≤ |c| * (finrank ℚ F : ℝ) := mul_nonneg (abs_nonneg c) (Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have h5 := mul_nonneg h3 hL
  have aux_sym_10106 := mul_le_mul_of_nonneg_left hy hε.le
  simp only [rhs]
  nlinarith

end aux_sym_5167.V.AuxNs417
