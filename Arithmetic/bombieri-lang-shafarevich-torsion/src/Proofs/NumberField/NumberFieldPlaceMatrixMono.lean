import Proofs.NumberField.NumberFieldPlaceMvpoly46

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108
open aux_sym_4157 (ht)

namespace AuxNs6795

theorem aux_mono_lem_145 : Monotone (aux_sym_6031 0) := fun a b h => by
  unfold aux_sym_6031
  exact Nat.pow_le_pow_left (by omega) _

theorem aux_le_lem_7640 (b : ℕ) : b ≤ aux_sym_6031 0 b := by
  unfold aux_sym_6031
  exact le_trans (by omega) (Nat.le_self_pow (by norm_num) (0 + b + 2))

theorem aux_le_lem_5421 {i j : ℕ} (b : ℕ) (h : i ≤ j) : (aux_sym_6031 0)^[i] b ≤ (aux_sym_6031 0)^[j] b :=
  Monotone.monotone_iterate_of_le_map aux_mono_lem_145 (aux_le_lem_7640 b) h

theorem aux_le_lem_3625 (g : ℕ) : (g + 1) ^ 3 ≤ aux_sym_6031 0 g := by
  unfold aux_sym_6031
  calc (g + 1) ^ 3 ≤ (0 + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (0 + g + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem aux_le_lem_6827 (g : ℕ) : aux_sym_217 0 1 ((g + 1) ^ 3) ≤ (aux_sym_6031 0)^[10] g := by
  unfold aux_sym_217
  rw [show (9 : ℕ) ^ 1 = 9 by norm_num, Function.iterate_succ_apply]
  exact aux_mono_lem_145.iterate 9 (aux_le_lem_3625 g)

theorem aux_le_lem_7891 (X : ℕ) : X * (X * (X * (X + 1) + 1) + 2) ≤ aux_sym_6031 0 X := by
  unfold aux_sym_6031
  calc X * (X * (X * (X + 1) + 1) + 2) ≤ (0 + X + 2) ^ 4 := by ring_nf; nlinarith [Nat.zero_le X]
    _ ≤ (0 + X + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem aux_le_lem_4047 {k N g : ℕ} (hk : k ≤ g) (hN : N ≤ g) :
    k * (N * (aux_sym_217 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2) ≤ aux_sym_217 0 2 g := by
  set X := (aux_sym_6031 0)^[10] g with hX
  have h_step_40088 : g ≤ X := aux_le_lem_5421 (i := 0) g (Nat.zero_le 10)
  have h₁ : aux_sym_217 0 1 ((g + 1) ^ 3) ≤ X := aux_le_lem_6827 g
  calc k * (N * (aux_sym_217 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2)
      ≤ X * (X * (X * (X + 1) + 1) + 2) := by gcongr <;> omega
    _ ≤ aux_sym_6031 0 X := aux_le_lem_7891 X
    _ = (aux_sym_6031 0)^[11] g := (Function.iterate_succ_apply' _ _ _).symm
    _ ≤ aux_sym_217 0 2 g := aux_le_lem_5421 g (by norm_num)

theorem le_of_place_lem_19 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (t : 𝓞 F) :
    w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t

theorem exp_le_of_number_field_place_lem_2 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (t : 𝓞 F) : w (t : F) ≤ Real.exp (aux_sym_349.aux_sym_2211 t) := by
  unfold aux_sym_349.aux_sym_2211
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← InfinitePlace.norm_embedding_eq]
  exact le_trans (norm_embedding_le_house _ _) (le_max_right _ _)

theorem aux_le_lem_9477 {F : Type} [Field F] [NumberField F] (a b : F) : ht (a / b) ≤ ht a + ht b := by
  unfold aux_sym_4157.ht
  rw [← add_div, div_eq_mul_inv a b]
  gcongr
  exact le_trans (Height.logHeight₁_mul_le _ _) (by rw [Height.logHeight₁_inv])

theorem le_of_number_field_lem_18 (F : Type) [Field F] [NumberField F] : 0 ≤ aux_sym_7889 F := by
  unfold aux_sym_7889
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hR : 0 ≤ numberFieldFinrankLogDef_102 F := by
    unfold numberFieldFinrankLogDef_102
    exact div_nonneg (Real.log_nonneg hD) (by positivity)
  linarith [Real.log_nonneg hd]

theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a := by
  unfold aux_sym_4157.ht
  exact div_nonneg (Height.zero_le_logHeight₁ a) (Nat.cast_nonneg _)

end AuxNs6795

open AuxNs6795 in
theorem aux_lem_16124 : AuxNs6795 := by
  intro _ h_step_3041 h_step_20468 F _ _ k s r g 𝓛 c x V A J hk hs h_step_5822 hsr _ hV aux_sym_5952 h_step_41736
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  apply h_step_41736
  have aux_sym_10693 : (k : ℝ) * (((s + r : ℕ) : ℝ) * ((aux_sym_217 0 1 ((g + 1) ^ 3) : ℕ) * ((s + r : ℕ) + 1) + 1)
      + 2) ≤ (aux_sym_217 0 2 g : ℕ) := by exact_mod_cast aux_le_lem_4047 h_step_5822 hsr
  have h_step_51548 : 0 < ((aux_sym_217 0 2 g : ℕ) : ℝ) := by
    have h₁ : 0 < aux_sym_6031 0 g := by unfold aux_sym_6031; positivity
    exact_mod_cast lt_of_lt_of_le h₁ (aux_le_lem_5421 (i := 1) g (by norm_num : 1 ≤ 9 ^ 2))
  set G : ℝ := ((aux_sym_217 0 2 g : ℕ) : ℝ) with h_step_15761
  set G₁ : ℝ := ((aux_sym_217 0 1 ((g + 1) ^ 3) : ℕ) : ℝ) with h_step_52391
  set N : ℝ := ((s + r : ℕ) : ℝ) with h_step_50861
  have hG₁ : 0 ≤ G₁ := Nat.cast_nonneg _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  clear_value G G₁ N
  have hfe := le_of_number_field_lem_18 F
  have h_step_15177 : 1 ≤ aux_decl_136 c := by
    unfold aux_decl_136
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => aux_sym_6339 (c k)]
  rw [mul_add] at aux_sym_5952
  have h_step_50699 : G * aux_decl_136 c ≤ J := by nlinarith
  have h_step_2825 : G * aux_sym_7889 F ≤ J := by nlinarith
  have h_step_35628 : 0 ≤ J := by nlinarith
  have hS : G * ∑ l, ht (x l) ≤ N * J := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (x l) ≤ ∑ _l : Fin s ⊕ Fin r, J := Finset.sum_le_sum fun l _ => (hcon l).le
      _ = N * J := by simp [h_step_50861]
  let i₀ : Fin s := ⟨0, hs⟩
  have hVl : ∀ l, ht (V i₀ l) ≤ G₁ * (aux_decl_136 c + ∑ l, ht (x l)) := by
    intro l
    have h := h_step_20468 ((g + 1) ^ 3) F (𝓛.γ ⊕ (Fin s ⊕ Fin r)) (Sum.elim c x) (V i₀ l) (hV i₀ l)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [← h_step_52391] at h
    calc ht (V i₀ l) ≤ _ := h
      _ = G₁ * (aux_decl_136 c + ∑ l, ht (x l)) := by unfold aux_decl_136; ring
  have aux_sym_4173 : ∀ l, G * ht (V i₀ l / x l) ≤ (G₁ * (N + 1) + 1) * J := by
    intro l
    have h₁ := aux_le_lem_9477 (V i₀ l) (x l)
    have h₂ := hVl l
    have h₃ := (hcon l).le
    calc G * ht (V i₀ l / x l) ≤ G * (G₁ * (aux_decl_136 c + ∑ l, ht (x l)) + ht (x l)) := by
          gcongr; linarith
      _ = G₁ * (G * aux_decl_136 c + G * ∑ l, ht (x l)) + G * ht (x l) := by ring
      _ ≤ G₁ * (J + N * J) + J := by gcongr
      _ = (G₁ * (N + 1) + 1) * J := by ring
  have hsum : G * ∑ l, ht (V i₀ l / x l) ≤ N * ((G₁ * (N + 1) + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (V i₀ l / x l) ≤ ∑ _l : Fin s ⊕ Fin r, (G₁ * (N + 1) + 1) * J :=
          Finset.sum_le_sum fun l _ => aux_sym_4173 l
      _ = N * ((G₁ * (N + 1) + 1) * J) := by simp [h_step_50861]
  have hB : (k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * aux_sym_7889 F) ≤ J := by
    have h_step_16681 : G * (∑ l, ht (V i₀ l / x l) + 2 * aux_sym_7889 F) ≤
        (N * (G₁ * (N + 1) + 1) + 2) * J := by
      calc G * (∑ l, ht (V i₀ l / x l) + 2 * aux_sym_7889 F)
          = G * ∑ l, ht (V i₀ l / x l) + 2 * (G * aux_sym_7889 F) := by ring
        _ ≤ N * ((G₁ * (N + 1) + 1) * J) + 2 * J := by gcongr
        _ = (N * (G₁ * (N + 1) + 1) + 2) * J := by ring
    have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    refine le_of_mul_le_mul_left ?_ h_step_51548
    calc G * ((k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * aux_sym_7889 F))
        = k * (G * (∑ l, ht (V i₀ l / x l) + 2 * aux_sym_7889 F)) := by ring
      _ ≤ k * ((N * (G₁ * (N + 1) + 1) + 2) * J) := by gcongr
      _ = (k * (N * (G₁ * (N + 1) + 1) + 2)) * J := by ring
      _ ≤ G * J := by gcongr
  have h_step_23733 : ∑ l, ht (V i₀ l / x l) + 2 * aux_sym_7889 F ≤ J / k := by
    rw [le_div_iff₀ (by exact_mod_cast hk), mul_comm]
    exact hB
  obtain ⟨m, y, hm0, -, hy⟩ := h_step_3041 F (Fin s ⊕ Fin r) Finset.univ fun l => V i₀ l / x l
  have h_step_40667 : ∀ l, Matrix.vecMul (Pi.single i₀ (m : F)) V l / x l = (y l : F) := by
    intro l
    rw [Matrix.single_vecMul, (hy l (Finset.mem_univ _)).1]
    simp [Matrix.row, mul_div_assoc]
  refine ⟨Pi.single i₀ (m : F), ?_, ?_, ?_⟩
  · intro h
    apply hm0
    have h' := congr_fun h i₀
    simpa using h'
  · intro w
    refine ⟨0, by simp, fun l => ?_⟩
    rw [h_step_40667, zero_mul, sub_zero]
    exact le_of_place_lem_19 w _
  · intro w l
    rw [h_step_40667]
    exact le_trans (exp_le_of_number_field_place_lem_2 w _)
      (Real.exp_le_exp.mpr (le_trans (hy l (Finset.mem_univ _)).2 h_step_23733))

end aux_sym_5167.AuxNs1036
