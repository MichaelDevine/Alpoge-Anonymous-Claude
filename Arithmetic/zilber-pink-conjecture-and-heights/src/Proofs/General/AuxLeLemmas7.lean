import Proofs.WittVector.WittNumberFieldPlace4

namespace aux_sym_5167.D

theorem aux_le_lem_8764 (c1 aux_sym_10146 aux_sym_4544 : ℕ → ℕ → ℕ → ℕ) (a N d J₀ Q : ℕ) :
    J₀ + 1 ≤ auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) ∧
    Q ≤ auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) ∧
    c1 a N d * Q ≤ auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) ∧
    c1 a N d + 1 ≤ auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) ∧
    (aux_sym_10146 a N d + aux_sym_4544 a N d) * (c1 a N d + 1) ≤ auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) ∧
    2 * (2 * aux_decl_457 a N + 1) * c1 a N d ≤ auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) := by
  unfold auxDef_4765
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc J₀ + 1 ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc Q ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d * Q ≤ (c1 a N d + 1) * (J₀ + Q + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (c1 a N d + 1) * 1 * 1 * (J₀ + Q + 1) := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d + 1 = (c1 a N d + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc (aux_sym_10146 a N d + aux_sym_4544 a N d) * (c1 a N d + 1) ≤ (aux_sym_10146 a N d + aux_sym_4544 a N d + 1) * (c1 a N d + 1) :=
          Nat.mul_le_mul (by omega) le_rfl
      _ = (c1 a N d + 1) * (aux_sym_10146 a N d + aux_sym_4544 a N d + 1) * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc 2 * (2 * aux_decl_457 a N + 1) * c1 a N d ≤ (c1 a N d + 1) * (4 * aux_decl_457 a N + 4) := by nlinarith
      _ = (c1 a N d + 1) * 1 * (4 * aux_decl_457 a N + 4) * 1 := by ring
      _ ≤ _ := by gcongr <;> omega

theorem aux_le_lem_5715 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    2 * (10 * max a d) ≤ d * aux_sym_825 a N d ∧ 1 + 4 * d * (a * N ^ 2 + 1) ≤ 10 * max a d * aux_sym_825 a N d := by
  unfold aux_sym_825 aux_sym_1615
  have hu : a * N ^ 2 ≤ a ^ 2 * N ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow two_ne_zero a) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hau : a ≤ a * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hP : 100 * (a * N ^ 2) + 5 ≤ aux_decl_457 a N + 100 * a ^ 2 * N ^ 4 + 5 := by nlinarith
  have hmax : max a d ≤ a + d := max_le (by omega) (by omega)
  have h_step_21920 : 1 ≤ max a d := le_trans ha (le_max_left a d)
  have hda : d ≤ a * d := Nat.le_mul_of_pos_left d ha
  constructor
  · calc 2 * (10 * max a d) ≤ 2 * (d + 1) * (100 * a + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (aux_decl_457 a N + 100 * a ^ 2 * N ^ 4 + 5) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ d * (2 * (d + 1) * (aux_decl_457 a N + 100 * a ^ 2 * N ^ 4 + 5)) := Nat.le_mul_of_pos_left _ hd
  · calc 1 + 4 * d * (a * N ^ 2 + 1) ≤ 2 * (d + 1) * (100 * (a * N ^ 2) + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (aux_decl_457 a N + 100 * a ^ 2 * N ^ 4 + 5) := Nat.mul_le_mul_left _ hP
      _ ≤ 10 * max a d * (2 * (d + 1) * (aux_decl_457 a N + 100 * a ^ 2 * N ^ 4 + 5)) :=
          Nat.le_mul_of_pos_left _ (by omega)

theorem aux_lem_18021 (c1 aux_sym_10146 aux_sym_4544 : ℕ → ℕ → ℕ → ℕ) : auxDef_11619 c1 aux_sym_10146 aux_sym_4544 := by
  intro a N d J₀ Q ha hN hd X h lx lE hX h_step_34892 hlo aux_sym_10764 h_step_3645
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150⟩ := aux_le_lem_8764 c1 aux_sym_10146 aux_sym_4544 a N d J₀ Q
  obtain ⟨s1, s2⟩ := aux_le_lem_5715 ha hN hd
  have h_step_54353 : (0 : ℝ) ≤ X := by linarith
  have below : ∀ u : ℕ, u ≤ auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) → (u : ℝ) * X < h := fun u hu =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) h_step_54353) h_step_34892
  have e1 := below _ aux_sym_5336
  have e2 := below _ aux_sym_5555
  have aux_sym_7858 := below _ aux_sym_3657
  have aux_sym_755 := below _ aux_sym_9236
  have aux_sym_6595 := below _ aux_sym_4183
  have aux_sym_8197 := below _ aux_sym_7150
  push_cast at e1 e2 aux_sym_7858 aux_sym_755 aux_sym_6595 aux_sym_8197
  have aux_sym_10627 : 10 * a ≤ 10 * max a d := by have := le_max_left a d; omega
  have h_step_23904 : 10 * d ≤ 10 * max a d := by have := le_max_right a d; omega
  have h_step_17142 : 0 < aux_sym_825 a N d := by unfold aux_sym_825 aux_sym_1615; positivity
  have r1 : (2 : ℝ) * ((10 * max a d : ℕ) : ℝ) ≤ (d : ℝ) * (aux_sym_825 a N d : ℝ) := by exact_mod_cast s1
  have r2 : (1 : ℝ) + 4 * d * (a * N ^ 2 + 1) ≤ ((10 * max a d : ℕ) : ℝ) * (aux_sym_825 a N d : ℝ) := by
    exact_mod_cast s2
  have h_step_48268 : (10 : ℝ) * a ≤ ((10 * max a d : ℕ) : ℝ) := by exact_mod_cast aux_sym_10627
  have h_step_26084 : (10 : ℝ) * d ≤ ((10 * max a d : ℕ) : ℝ) := by exact_mod_cast h_step_23904
  have aux_sym_5026 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have aux_sym_3555 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have aux_sym_6142 : (0 : ℝ) < (aux_sym_825 a N d : ℝ) := by exact_mod_cast h_step_17142
  have hn1 : ((aux_decl_457 a N + 1 : ℕ) : ℝ) = (aux_decl_457 a N : ℝ) + 1 := by push_cast; ring
  rw [hn1]
  set m : ℝ := ((10 * max a d : ℕ) : ℝ)
  set c : ℝ := (c1 a N d : ℝ)
  set k : ℝ := (aux_sym_825 a N d : ℝ)
  set n : ℝ := (aux_decl_457 a N : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have aux_sym_1930 : 0 ≤ n := Nat.cast_nonneg _
  have h_step_1168 : 0 ≤ c * X := mul_nonneg hc0 h_step_54353
  have h_step_31711 : c * X + X < h := by linarith
  have aux_sym_8602 : 0 < h := by linarith
  have h_step_25548 : 10 ≤ m := by linarith
  have aux_sym_5952 : 0 < m * h := mul_pos (by linarith) aux_sym_8602
  have h_step_20972 : 10 * h ≤ m * h := mul_le_mul_of_nonneg_right h_step_25548 aux_sym_8602.le
  have h2h : h + c * X ≤ 2 * h := by linarith
  refine ⟨aux_sym_5952, ?_, ?_, ?_, div_nonneg (by linarith) aux_sym_5952.le, div_mul_cancel₀ _ aux_sym_5952.ne', ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)
    linarith
  · linarith
  · linarith
  · rw [div_le_iff₀ aux_sym_5952]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ aux_sym_5952]
    have := mul_le_mul_of_nonneg_right h2h (by linarith : (0 : ℝ) ≤ a)
    have := mul_le_mul_of_nonneg_right h_step_48268 aux_sym_8602.le
    linarith
  · have := mul_le_mul_of_nonneg_left h2h (by linarith : (0 : ℝ) ≤ d)
    have := mul_le_mul_of_nonneg_right h_step_26084 aux_sym_8602.le
    linarith
  · have g1 : (n + 1) * (d * (h - c * X)) ≤ (n + 1) * lx := mul_le_mul_of_nonneg_left hlo (by linarith)
    have g2 : (d : ℝ) * (2 * (2 * n + 1) * c * X) ≤ d * h := mul_le_mul_of_nonneg_left aux_sym_8197.le (by linarith)
    have key : d * h / 2 ≤ (n + 1) * lx - d * n * (h + c * X) := by linarith
    have aux_sym_4295 : 1 / k ≤ ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
      rw [div_le_div_iff₀ aux_sym_6142 aux_sym_5952]
      have := mul_le_mul_of_nonneg_right key aux_sym_6142.le
      have := mul_le_mul_of_nonneg_right r1 aux_sym_8602.le
      linarith
    calc (d : ℝ) * n * ((h + c * X) / (m * h)) + 1 / k
        ≤ d * n * ((h + c * X) / (m * h)) + ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by linarith
      _ = (n + 1) * (lx / (m * h)) := by ring
  · have f1 : ((aux_sym_10146 a N d : ℝ) + aux_sym_4544 a N d) * (1 + c * X) ≤ ((aux_sym_10146 a N d : ℝ) + aux_sym_4544 a N d) * ((c + 1) * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f2 : (2 * d * (a * N ^ 2 + 1) : ℝ) * (h + c * X) ≤ (2 * d * (a * N ^ 2 + 1) : ℝ) * (2 * h) :=
      mul_le_mul_of_nonneg_left h2h (by positivity)
    have aux_sym_2616 := mul_le_mul_of_nonneg_right r2 aux_sym_8602.le
    linarith

end aux_sym_5167.D
