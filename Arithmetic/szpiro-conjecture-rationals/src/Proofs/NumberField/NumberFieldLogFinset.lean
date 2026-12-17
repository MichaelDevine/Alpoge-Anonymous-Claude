module
public import Proofs.WittVector.WittNumberFieldPlace6

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_286
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 NumberField Module aux_sym_4157 Height
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)

theorem aux_lem_28702 : auxDef_6676 := by
  intro h_step_5138 h_step_50069 h_step_50425 h_step_11711 γ Φ B _ _ _ s 𝓜 I hs h_step_752 h_step_45770 δ hδ C
  obtain ⟨D, c₀, h_step_3241⟩ := h_step_5138 γ Φ B s 𝓜 hs
  obtain ⟨l, hl⟩ : ∃ l : ℕ, ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ :=
    ⟨⌈(((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2) / δ⌉₊, by rw [← div_le_iff₀ hδ]; exact Nat.le_ceil _⟩
  obtain ⟨n, W, k, hn, h_step_4517⟩ := h_step_3241 l
  obtain ⟨e, he⟩ := h_step_50069 γ Φ B s 𝓜 I h_step_752 h_step_45770 n k hn C
  refine ⟨e, fun d _ r hr => ?_⟩
  obtain ⟨ρ', h_step_39170, h_step_53541⟩ := he {κ | κ.AuxNs331 l c₀ W (W * d + 1)} l D (max k (W * d + 1)) d
    (2 * Fintype.card Φ * d * max C 0 + 1) (h_step_50425 Φ B s l c₀ W (W * d + 1)) (h_step_4517 (W * d + 1) I h_step_752) r hr
  have h_step_51935 : (0 : ℝ) < ((W * d + 1 : ℕ) : ℝ) := by positivity
  refine ⟨min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)), lt_min h_step_39170 (by positivity), ?_⟩
  intro F _ _ hd J c t ϑ v h_step_47409 h_step_30207 hc aux_sym_4395 aux_sym_6589 h_step_44293 hW h_step_4305 a b h_step_5812
  have h_step_18378 : IsUnit (aux_sym_636 c t 𝓜.dl) := isUnit_iff_ne_zero.2 h_step_44293
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (h_step_752 F c t ϑ v h_step_30207 h_step_18378 hW h_step_4305).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', h_step_12883⟩ :=
    h_step_11711 γ Φ B s 𝓜 l D c₀ W (W * d + 1) (Nat.succ_pos _) F v a b hInv
  rw [hd] at h_step_12883
  have aux_sym_1538 : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have hm0 : 0 < min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) := lt_min h_step_39170 (by positivity)
  have h_step_52638 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) ≤ 1 / ((W * d + 1 : ℕ) : ℝ) := min_le_right _ _
  have hA1 : 1 / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one h_step_51935]; exact_mod_cast Nat.succ_pos _
  have h_step_24254 : 1 ≤ min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J := by linarith
  have aux_sym_5952 : 1 ≤ J := by
    by_contra h
    have h := not_le.mp h
    nlinarith [mul_pos hm0 (sub_pos.2 h)]
  have h_step_6656 : ∀ f, logHeight₁ (v f) ≤ d * max C 0 * J := by
    intro f
    have h := aux_sym_6589 f
    simp only [aux_sym_4157.ht, hd] at h
    have aux_sym_6653 : (0 : ℝ) < d := by linarith
    rw [div_le_iff₀ aux_sym_6653] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg (by linarith : (0 : ℝ) ≤ J) aux_sym_6653.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * d * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * max C 0 * J := Finset.sum_le_sum fun f _ => h_step_6656 f
      _ = Fintype.card Φ * d * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_step_54353 : (0 : ℝ) ≤ Fintype.card Φ * d * max C 0 * J := by
    have := le_max_right C 0; positivity
  have aux_sym_2439 : (0 : ℝ) ≤ (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) := by positivity
  have aux_sym_1386 : (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one h_step_51935]; push_cast; linarith
  have aux_sym_9572 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) ≤
      3 * (Fintype.card Φ * d * max C 0 * J) := by
    have e1 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) := by ring
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_right hH aux_sym_2439]
  have aux_sym_10464 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    have h_step_2235 : (0 : ℝ) ≤ W * d := by positivity
    have h1 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤
        W * d * (min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J) := mul_le_mul_of_nonneg_left h_step_47409 h_step_2235
    have h2 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J ≤ 1 / ((W * d + 1 : ℕ) : ℝ) * J :=
      mul_le_mul_of_nonneg_right h_step_52638 (by linarith)
    have h3 : (W : ℝ) * d * (1 / ((W * d + 1 : ℕ) : ℝ) * J) =
        (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) * J := by ring
    nlinarith [mul_le_mul_of_nonneg_left h2 h_step_2235, mul_le_mul_of_nonneg_right aux_sym_1386 (by linarith : (0 : ℝ) ≤ J)]
  have h_step_11957 : (0 : ℝ) ≤ d * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left h_step_5812 (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl h_step_11957
  have aux_sym_6639 := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine h_step_53541 F hd J c t ϑ v u a' b' (h_step_47409.trans ?_) h_step_30207 (fun g => (hc g).trans ?_) aux_sym_4395 aux_sym_6589 ?_ h_step_44293 hW h_step_4305
    (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · intro j
    refine (hu j).trans ?_
    linarith
  · have hsplit : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ) +
        (1 + Real.log |(discr F : ℝ)|)) = (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) +
        (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) := by ring
    rw [hsplit] at h_step_12883
    have h_step_13806 : J ≤ d * J := by nlinarith
    linarith

end aux_sym_5167.V.aux_sym_286
