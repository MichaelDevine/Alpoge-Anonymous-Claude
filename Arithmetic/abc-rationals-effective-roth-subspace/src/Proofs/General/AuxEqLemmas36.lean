import Proofs.NumberField.NumberFieldPlaceMatrixDefs4

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380

theorem aux_eq_lem_2439 (N q d t u j : ℕ) :
    auxDef_1114 N q d t u (j + 1) = 4 * (auxDef_985 N q d t u (j + 1) + auxDef_12147 N q d t) + 2 + auxDef_8862 N q d t u := rfl

theorem aux_eq_lem_9150 (N q d t u j : ℕ) :
    auxDef_985 N q d t u (j + 2) = auxDef_985 N q d t u (j + 1) + auxDef_12147 N q d t + (d - 1) * auxDef_1114 N q d t u
            (j + 1) := rfl

theorem aux_eq_lem_16364 (N q d t u : ℕ) (hd : 1 ≤ d) :
    (auxDef_8862 N q d t u : ℝ) = 2 * N * ((u : ℝ) + 1) * ((d : ℝ) * (aux_sym_8498 N q d t * ((2 * aux_sym_5748 N q d t +
      1 / (2 * aux_sym_1682 N q d t)) * aux_sym_1682 N q d t + 2 * aux_sym_5748 N q d t) + auxDef_12147 N q d t * N)) := by
  have he : 0 < aux_sym_1682 N q d t := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have aux_sym_7719 : (aux_sym_1682 N q d t : ℝ) ≠ 0 := by positivity
  simp only [auxDef_8862]; push_cast; field_simp; ring

theorem aux_eq_lem_6469 (N q d t u j : ℕ) (h' : ℝ) :
    aux_sym_4089 N q d t u h' (j + 1) = (d : ℝ) * (aux_sym_8498 N q d t * ((2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_1682 N q d t)) *
      aux_sym_1682 N q d t + 2 * aux_sym_5748 N q d t) + auxDef_12147 N q d t * N) + (1 + 1 / (4 * d)) * h' * auxDef_985 N q d t u
          (j + 2) :=
  rfl

theorem aux_le_lem_6574 (d T A e κ N : ℕ) :
    (0 : ℝ) ≤ (d : ℝ) * (T * ((2 * A + 1 / (2 * e)) * e + 2 * A) + κ * N) := by
  positivity

theorem aux_le_lem_432 (N q d t u : ℕ) : (u + 1) * N ≤ aux_sym_825 N q d t u := by
  unfold aux_sym_825
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 8))
  rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)

theorem aux_le_lem_4452 {d N u h' X γ E κ G K : ℝ} (hd : 1 ≤ d) (h_step_29846 : 0 ≤ γ) (h_step_4308 : 0 ≤ E + κ)
    (hG : G = 4 * (E + κ) + 2 + 2 * N * (u + 1) * γ) (h_step_3933 : 1 ≤ N * (u + 1) * h') (h_step_29070 : 1 / K ≤ h')
    (aux_sym_8602 : 0 < h') (hX : (d - 1 / 4) * h' ≤ X) :
    γ + (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) + 1 / K ≤ G * X := by
  have h_step_41509 : 0 ≤ G := by rw [hG]; nlinarith
  have hw : (1 + 1 / (4 * d)) * (d - 1) = d - 1 / 4 - 1 / 2 - 1 / (4 * d) := by
    field_simp; ring
  have hc : 1 + 1 / (4 * d) ≤ 2 := by
    have : 1 / (4 * d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have e1 : (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) =
      (1 + 1 / (4 * d)) * (h' * (E + κ)) + (d - 1 / 4 - 1 / 2 - 1 / (4 * d)) * (h' * G) := by
    rw [← hw]; ring
  have e2 : h' * G = 4 * (h' * (E + κ)) + 2 * h' + 2 * (N * (u + 1) * h') * γ := by rw [hG]; ring
  have aux_sym_7858 : γ ≤ (N * (u + 1) * h') * γ := le_mul_of_one_le_left h_step_29846 h_step_3933
  have aux_sym_755 : (1 + 1 / (4 * d)) * (h' * (E + κ)) ≤ 2 * (h' * (E + κ)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have aux_sym_6595 : 0 ≤ 1 / (4 * d) * (h' * G) := by
    have : 0 ≤ h' * G := by positivity
    positivity
  have aux_sym_8197 : G * ((d - 1 / 4) * h') ≤ G * X := mul_le_mul_of_nonneg_left hX h_step_41509
  rw [e1]
  nlinarith [e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197, h_step_29070]

theorem aux_lem_15484 : auxDef_6126 := by
  intro N q d t u h' x J hN hd aux_sym_5952 hh _ hx j hj1 _
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hP : (0 : ℝ) < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have aux_sym_8602 : 0 < h' := by nlinarith
  have h_step_3933 : 1 ≤ (N : ℝ) * ((u : ℝ) + 1) * h' := by nlinarith
  have hK : ((u : ℝ) + 1) * N ≤ aux_sym_825 N q d t u := by exact_mod_cast aux_le_lem_432 N q d t u
  have h_step_19372 : (0 : ℝ) < aux_sym_825 N q d t u := by nlinarith
  have h_step_29070 : 1 / (aux_sym_825 N q d t u : ℝ) ≤ h' := by
    rw [div_le_iff₀ h_step_19372]; nlinarith [mul_le_mul_of_nonneg_left hK aux_sym_8602.le]
  have hxJ : ((d : ℝ) - 1 / 4) * h' ≤ x / J := by rw [le_div_iff₀ aux_sym_5952]; exact hx
  have h_step_52888 : (auxDef_985 N q d t u (j + 2) : ℝ) =
      auxDef_985 N q d t u (j + 1) + auxDef_12147 N q d t + ((d : ℝ) - 1) * auxDef_1114 N q d t u (j + 1) := by
    rw [aux_eq_lem_9150]; push_cast [Nat.cast_sub hd]; ring
  have h_step_44704 : (auxDef_1114 N q d t u (j + 1) : ℝ) =
      4 * ((auxDef_985 N q d t u (j + 1) : ℝ) + auxDef_12147 N q d t) + 2 + auxDef_8862 N q d t u := by
    rw [aux_eq_lem_2439]; push_cast; ring
  rw [aux_eq_lem_16364 N q d t u hd] at h_step_44704
  refine ⟨?_, ?_⟩
  · rw [aux_eq_lem_6469]
    exact add_nonneg (aux_le_lem_6574 _ _ _ _ _ _)
        (mul_nonneg (mul_nonneg (by positivity) aux_sym_8602.le) (Nat.cast_nonneg _))
  · rw [aux_eq_lem_6469, h_step_52888]
    exact aux_le_lem_4452 hd' (aux_le_lem_6574 _ _ _ _ _ _)
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (h_step_44704.trans (by ring)) h_step_3933 h_step_29070 aux_sym_8602 hxJ

end aux_sym_4781.AuxNs4098.AuxNs2724
