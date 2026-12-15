module
public import Proofs.WittSubspace.CoreArithmeticNs174MvpolyPolyPred184

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CoreArithmeticNs174
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField Module AbcStatement Height
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

theorem abelian_heights_eq_lem_2780 : IsPrimeEqPred60 := by
  intro h_eq_hyp_862 h_step_hyp_56570 h_step_hyp_56968 h_step_hyp_13276 γ Φ B _ _ _ s 𝓜 I hs h_step_hyp_908 h_step_hyp_51684 δ hδ C
  obtain ⟨D, c₀, h_step_hyp_3686⟩ := h_eq_hyp_862 γ Φ B s 𝓜 hs
  obtain ⟨l, hl⟩ : ∃ l : ℕ, ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ :=
    ⟨⌈(((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2) / δ⌉₊, by rw [← div_le_iff₀ hδ]; exact Nat.le_ceil _⟩
  obtain ⟨n, W, k, hn, h_step_hyp_5132⟩ := h_step_hyp_3686 l
  obtain ⟨e, he⟩ := h_step_hyp_56570 γ Φ B s 𝓜 I h_step_hyp_908 h_step_hyp_51684 n k hn C
  refine ⟨e, fun d _ r hr => ?_⟩
  obtain ⟨ρ', h_le_hyp_10960, h_step_hyp_60498⟩ := he {κ | κ.MatrixLinearNs106 l c₀ W (W * d + 1)} l D (max k (W * d + 1)) d
    (2 * Fintype.card Φ * d * max C 0 + 1) (h_step_hyp_56968 Φ B s l c₀ W (W * d + 1)) (h_step_hyp_5132 (W * d + 1) I h_step_hyp_908) r hr
  have h_ne_zero_hyp_1938 : (0 : ℝ) < ((W * d + 1 : ℕ) : ℝ) := by positivity
  refine ⟨min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)), lt_min h_le_hyp_10960 (by positivity), ?_⟩
  intro F _ _ hd J c t ϑ v h_step_hyp_53560 h_step_hyp_34274 hc val_fld_2606 core_arithmetic_eq_lem_15176 h_discr_eq_hyp_4 hW h_step_hyp_4898 a b h_step_hyp_6654
  have h_step_hyp_20774 : IsUnit (abelianHeightsDef_36 c t 𝓜.dl) := isUnit_iff_ne_zero.2 h_discr_eq_hyp_4
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (h_step_hyp_908 F c t ϑ v h_step_hyp_34274 h_step_hyp_20774 hW h_step_hyp_4898).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', h_eq_hyp_2228⟩ :=
    h_step_hyp_13276 γ Φ B s 𝓜 l D c₀ W (W * d + 1) (Nat.succ_pos _) F v a b hInv
  rw [hd] at h_eq_hyp_2228
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have hm0 : 0 < min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) := lt_min h_le_hyp_10960 (by positivity)
  have h_le_hyp_14552 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) ≤ 1 / ((W * d + 1 : ℕ) : ℝ) := min_le_right _ _
  have hA1 : 1 / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one h_ne_zero_hyp_1938]; exact_mod_cast Nat.succ_pos _
  have h_card_le_hyp_190 : 1 ≤ min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J := by linarith
  have matrix_eq_zero_lem_168 : 1 ≤ J := by
    by_contra h
    have h := not_le.mp h
    nlinarith [mul_pos hm0 (sub_pos.2 h)]
  have h_le_hyp_1782 : ∀ f, logHeight₁ (v f) ≤ d * max C 0 * J := by
    intro f
    have h := core_arithmetic_eq_lem_15176 f
    simp only [AbcStatement.ht, hd] at h
    have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := by linarith
    rw [div_le_iff₀ core_arithmetic_exists_lem_828] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg (by linarith : (0 : ℝ) ≤ J) core_arithmetic_exists_lem_828.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * d * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * max C 0 * J := Finset.sum_le_sum fun f _ => h_le_hyp_1782 f
      _ = Fintype.card Φ * d * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_step_hyp_61424 : (0 : ℝ) ≤ Fintype.card Φ * d * max C 0 * J := by
    have := le_max_right C 0; positivity
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) := by positivity
  have polynomial_rings_eq_lem_774 : (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one h_ne_zero_hyp_1938]; push_cast; linarith
  have val_fld_5822 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) ≤
      3 * (Fintype.card Φ * d * max C 0 * J) := by
    have e1 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) := by ring
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_right hH polynomial_rings_eq_lem_1442]
  have val_fld_6406 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    have h_nat_deg_eq_hyp : (0 : ℝ) ≤ W * d := by positivity
    have h1 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤
        W * d * (min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J) := mul_le_mul_of_nonneg_left h_step_hyp_53560 h_nat_deg_eq_hyp
    have h2 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J ≤ 1 / ((W * d + 1 : ℕ) : ℝ) * J :=
      mul_le_mul_of_nonneg_right h_le_hyp_14552 (by linarith)
    have h3 : (W : ℝ) * d * (1 / ((W * d + 1 : ℕ) : ℝ) * J) =
        (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) * J := by ring
    nlinarith [mul_le_mul_of_nonneg_left h2 h_nat_deg_eq_hyp, mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_774 (by linarith : (0 : ℝ) ≤ J)]
  have h_le_hyp_3272 : (0 : ℝ) ≤ d * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left h_step_hyp_6654 (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl h_le_hyp_3272
  have val_fld_3972 := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine h_step_hyp_60498 F hd J c t ϑ v u a' b' (h_step_hyp_53560.trans ?_) h_step_hyp_34274 (fun g => (hc g).trans ?_) val_fld_2606 core_arithmetic_eq_lem_15176 ?_ h_discr_eq_hyp_4 hW h_step_hyp_4898
    (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · intro j
    refine (hu j).trans ?_
    linarith
  · have hsplit : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ) +
        (1 + Real.log |(discr F : ℝ)|)) = (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) +
        (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) := by ring
    rw [hsplit] at h_eq_hyp_2228
    have h_le_hyp_3798 : J ≤ d * J := by nlinarith
    linarith

end Arithmetic2.V.CoreArithmeticNs174
