import Proofs.NumberField.NumberFieldPlaceMvpoly144

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108
open aux_sym_4157 (ht)

private theorem aux_le_lem_3525 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_le_lem_8258 {F : Type} [Field F] [NumberField F] (x y : F) :
    ht (x / y) ≤ ht x + ht y := by
  unfold aux_sym_4157.ht
  rw [← add_div, div_eq_mul_inv x y]
  gcongr
  calc Height.logHeight₁ (x * y⁻¹) ≤ Height.logHeight₁ x + Height.logHeight₁ y⁻¹ :=
        Height.logHeight₁_mul_le _ _
    _ = Height.logHeight₁ x + Height.logHeight₁ y := by rw [Height.logHeight₁_inv]

private theorem aux_le_lem_6563 (F : Type) [Field F] [NumberField F] : 1 ≤ aux_sym_7889 F := by
  unfold aux_sym_7889 numberFieldFinrankLogDef_102
  have h1 : 0 ≤ Real.log (finrank ℚ F) :=
    Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have h2 : 0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  linarith

private theorem aux_le_lem_1643 (hF : auxDef_8382) (g : ℕ) : ∃ N : ℕ, g ≤ N ∧
    aux_sym_217 0 1 ((g + 1) ^ 3) ≤ N ∧ ∀ x, x ≤ (N + 2) ^ 14 → x ≤ aux_sym_217 0 2 g := by
  obtain ⟨h_step_19720, -, h_step_53332⟩ := hF 0
  obtain ⟨hmono, aux_sym_5406, -, -⟩ := h_step_53332 (aux_sym_6031 0) h_step_19720
  have h1 : (g + 1) ^ 3 ≤ (aux_sym_6031 0)^[0 + 1] g :=
    aux_sym_5406 0 g (g + 1) 3 (by simp only [Function.iterate_zero, id_eq]; omega) (by norm_num)
  refine ⟨(aux_sym_6031 0)^[10] g, hmono 0 10 g g (by norm_num) le_rfl, ?_, ?_⟩
  · calc aux_sym_217 0 1 ((g + 1) ^ 3) = (aux_sym_6031 0)^[9] ((g + 1) ^ 3) := rfl
      _ ≤ (aux_sym_6031 0)^[9] ((aux_sym_6031 0)^[1] g) := hmono 9 9 _ _ le_rfl h1
      _ = (aux_sym_6031 0)^[10] g := (Function.iterate_add_apply _ 9 1 g).symm
  · intro x hx
    have h2 := aux_sym_5406 10 g ((aux_sym_6031 0)^[10] g + 2) 14 (by omega) (by norm_num)
    calc x ≤ _ := hx
      _ ≤ (aux_sym_6031 0)^[11] g := h2
      _ ≤ (aux_sym_6031 0)^[81] g := hmono 11 81 g g (by norm_num) le_rfl
      _ = aux_sym_217 0 2 g := rfl

private theorem aux_le_lem_5524 (N : ℕ) :
    (N * N + 1 + N + 3) * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N) ≤
      (N + 2) ^ 14 := by
  have hm : 2 ≤ N + 2 := by omega
  calc (N * N + 1 + N + 3) * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N)
      ≤ ((N + 2) * (N + 2)) * ((2 * ((N + 2) * (N + 2) * (N + 2) * (N + 2))) * 10 *
          (N + 2) * (N + 2)) := by
        gcongr ?_ * ((?_ * 10) * ?_ * ?_)
        · nlinarith
        · have ha : N * N * (N + 1) * (N + 1) ≤ (N + 2) * (N + 2) * (N + 2) * (N + 2) := by
            gcongr <;> omega
          have hb : 2 + N ^ 2 ≤ (N + 2) * (N + 2) * (N + 2) * (N + 2) := by
            have : 2 + N ^ 2 ≤ (N + 2) * (N + 2) := by nlinarith
            calc 2 + N ^ 2 ≤ (N + 2) * (N + 2) * 1 * 1 := by simpa using this
              _ ≤ _ := by gcongr <;> omega
          omega
        · omega
        · omega
    _ = 20 * (N + 2) ^ 8 := by ring
    _ ≤ 64 * (N + 2) ^ 8 := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ (N + 2) ^ 6 * (N + 2) ^ 8 := by
        apply Nat.mul_le_mul_right
        calc 64 = 2 ^ 6 := by norm_num
          _ ≤ (N + 2) ^ 6 := Nat.pow_le_pow_left hm 6
    _ = (N + 2) ^ 14 := by ring

section Data
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : aux_sym_3910 F s r)

private theorem aux_eq_lem_9690 : d.aux_sym_3781 s = d.y := by
  rw [aux_sym_3910.aux_sym_3781]
  simp

private theorem aux_le_lem_7472 {j : ℕ} (hj : j < s) :
    d.aux_sym_3781 j + 12 * (d.K + 1) ≤ 2 * (j + 3) * (d.aux_sym_3781 (j + 1) + 12 * (d.K + 1)) := by
  have hn : ¬ s ≤ j := by omega
  conv_lhs => rw [aux_sym_3910.aux_sym_3781]
  simp only [hn, ↓reduceIte]
  nlinarith [Nat.zero_le (j * d.K), Nat.zero_le (d.aux_sym_3781 (j + 1))]

private theorem aux_le_lem_1185 (n : ℕ) : ∀ j, s - j = n → j ≤ s →
    (j + 2).factorial * (d.aux_sym_3781 j + 12 * (d.K + 1)) ≤
      2 ^ n * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
  induction n with
  | zero =>
    intro j hn hj
    obtain rfl : j = s := by omega
    rw [aux_eq_lem_9690]
    simp
  | succ n ih =>
    intro j hn hj
    have hjs : j < s := by omega
    have h := ih (j + 1) (by omega) (by omega)
    calc (j + 2).factorial * (d.aux_sym_3781 j + 12 * (d.K + 1))
        ≤ (j + 2).factorial * (2 * (j + 3) * (d.aux_sym_3781 (j + 1) + 12 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ (aux_le_lem_7472 d hjs)
      _ = 2 * ((j + 1 + 2).factorial * (d.aux_sym_3781 (j + 1) + 12 * (d.K + 1))) := by
          rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.factorial_succ (j + 2)]
          ring
      _ ≤ 2 * (2 ^ n * (s + 2).factorial * (d.y + 12 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ h
      _ = 2 ^ (n + 1) * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by ring

private theorem aux_le_lem_2147 {k : ℕ} (hk : 0 < k)
    (hT : 20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T)
    (j : ℕ) : d.aux_sym_3781 j ≤ d.T := by
  have key : d.aux_sym_3781 j ≤ 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
    rcases le_or_gt s j with h | h
    · rw [aux_sym_3910.aux_sym_3781]
      simp only [h, ↓reduceIte]
      exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by positivity))
    · have h1 := aux_le_lem_1185 d (s - j) j rfl h.le
      calc d.aux_sym_3781 j ≤ (j + 2).factorial * (d.aux_sym_3781 j + 12 * (d.K + 1)) :=
            le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
        _ ≤ 2 ^ (s - j) * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := h1
        _ ≤ 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)))
  calc d.aux_sym_3781 j ≤ _ := key
    _ ≤ 20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) :=
        Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ d.T := hT

private theorem aux_le_lem_592 : d.J / (10 * d.K * d.T) ≤ d.logDef_37 := by
  unfold aux_sym_3910.logDef_37 aux_sym_3910.aux_sym_226
  calc d.J / (10 * d.K * d.T) = Real.log (Real.exp (d.J / (10 * d.K * d.T))) :=
        (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _)

private theorem aux_le_lem_2212 {x : ℝ} {C : ℕ} (hK : 0 < d.K) (hT : 0 < d.T) (aux_sym_5952 : 0 < d.J)
    (hx : x ≤ C * d.J) : ⌈x / d.logDef_37⌉₊ ≤ C * 10 * d.K * d.T := by
  have hK' : (0 : ℝ) < d.K := by exact_mod_cast hK
  have hT' : (0 : ℝ) < d.T := by exact_mod_cast hT
  have hq : 0 < d.J / (10 * d.K * d.T) := by positivity
  have hs := aux_le_lem_592 d
  have hpos : 0 < d.logDef_37 := lt_of_lt_of_le hq hs
  rw [Nat.ceil_le, div_le_iff₀ hpos]
  push_cast
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  calc x ≤ C * d.J := hx
    _ = C * 10 * d.K * d.T * (d.J / (10 * d.K * d.T)) := by field_simp
    _ ≤ C * 10 * d.K * d.T * d.logDef_37 := by gcongr

private theorem aux_lem_23 {B : ℕ} (hK : 0 < d.K) (hT : 0 < d.T) (aux_sym_5952 : 1 ≤ d.J)
    (hsr : s + r ≤ d.K) (hL : ∀ a, d.L a ≤ B * d.J) (j : ℕ) (k : Fin (s + r)) :
    d.size j k ≤ (B + d.K ^ 2) * 10 * d.K * d.T := by
  have h_step_35628 : (0 : ℝ) < d.J := by linarith
  have hB : (0 : ℝ) ≤ B * d.J := by positivity
  have aux_sym_5417 : (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (d.K : ℝ) ^ 2 * d.J := by
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h3 : (((s + r) ^ 2 : ℕ) : ℝ) ≤ (d.K : ℝ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left hsr 2
    have h0 : (0 : ℝ) ≤ ((s + r) ^ 2 : ℕ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ (d.K : ℝ) ^ 2 := by positivity
    calc (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * 1 := by gcongr
      _ ≤ (d.K : ℝ) ^ 2 * 1 := by linarith
      _ ≤ (d.K : ℝ) ^ 2 * d.J := by gcongr
  unfold aux_sym_3910.size
  split_ifs with h
  · apply aux_le_lem_2212 d hK hT h_step_35628
    have hm : max (d.L ⟨k, h.2⟩) 0 ≤ B * d.J := max_le (hL _) hB
    push_cast at aux_sym_5417 ⊢
    linarith
  · apply aux_le_lem_2212 d hK hT h_step_35628
    push_cast at aux_sym_5417 ⊢
    linarith

private theorem aux_le_lem_10322 {Z : ℕ} (aux_sym_5944 : ∀ j k, d.size j k ≤ Z) (hy : ∀ j, d.aux_sym_3781 j ≤ d.T)
    (j : ℕ) : d.aux_decl_196 j ≤ d.T * ((s + r) * Z) + Z + (d.T + 3) * Z := by
  have hsum : ∑ i, d.size j i ≤ (s + r) * Z := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (d.size j) Z (fun i _ => aux_sym_5944 j i)
  have hsup : Finset.univ.sup (d.size j) ≤ Z := Finset.sup_le fun i _ => aux_sym_5944 j i
  have h_step_35130 : d.auxDef_3880 j ≤ Z := by
    unfold aux_sym_3910.auxDef_3880
    split_ifs
    · exact aux_sym_5944 _ _
    · exact Nat.zero_le _
  have hlast : d.auxDef_12827 j ≤ Z := by
    unfold aux_sym_3910.auxDef_12827
    split_ifs
    · exact aux_sym_5944 _ _
    · exact Nat.zero_le _
  have h1 : d.T * ∑ i, d.size j i ≤ d.T * ((s + r) * Z) := Nat.mul_le_mul_left _ hsum
  have h_step_52459 := hy j
  unfold aux_sym_3910.aux_decl_196
  split_ifs
  · have : (d.aux_sym_3781 j + 3) * d.auxDef_3880 j ≤ (d.T + 3) * Z :=
      Nat.mul_le_mul (by omega) h_step_35130
    omega
  · have : d.aux_sym_3781 j * d.auxDef_12827 j ≤ (d.T + 3) * Z :=
      Nat.mul_le_mul (by omega) hlast
    omega

end Data

private theorem le_of_number_field_matrix_lem {F : Type} [Field F] [NumberField F] {s r g : ℕ} (d : aux_sym_3910 F s r)
    {γ : Type} [Fintype γ] (c : γ → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    {G : ℕ → ℕ} (h_step_26224 : numberFieldSumDef_3 G)
    (hQ : ∀ a l, AuxNs6360 ((g + 1) ^ 3) (Sum.elim c d.x) (V a l))
    (hx : ∑ l, ht (d.x l) ≤ d.K * d.J) (hsr : s + r ≤ d.K)
    (aux_sym_5952 : aux_decl_136 c + aux_sym_7889 F ≤ d.J)
    (h_step_36575 : ∀ a, d.L a ≤ ∑ l, ∑ b, ht (matrixDef_226 d.x V l b) + 2 * aux_sym_7889 F) (a : Fin s) :
    d.L a ≤ ((d.K * d.K * (G ((g + 1) ^ 3) + 1) * (d.K + 1) + 2 : ℕ) : ℝ) * d.J := by
  set M : ℕ := G ((g + 1) ^ 3) with h_step_20107
  have hfe := aux_le_lem_6563 F
  have hc0 : 0 ≤ ∑ q, ht (c q) := Finset.sum_nonneg fun q _ => aux_le_lem_3525 _
  have hx0 : ∀ l, 0 ≤ ht (d.x l) := fun l => aux_le_lem_3525 _
  have hxl : ∀ l, ht (d.x l) ≤ d.K * d.J := fun l =>
    (Finset.single_le_sum (fun l _ => hx0 l) (Finset.mem_univ l)).trans hx
  have h_step_21458 : ∑ q, ht (c q) + 1 + aux_sym_7889 F ≤ d.J := by
    unfold aux_decl_136 at aux_sym_5952; linarith
  have hJ1 : 1 ≤ d.J := by linarith
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ d.K := Nat.cast_nonneg _
  have h_step_12338 : ∀ l b, ht (matrixDef_226 d.x V l b) ≤ (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J := by
    intro l b
    have h1 := h_step_26224 ((g + 1) ^ 3) F _ (Sum.elim c d.x) (V b l) (hQ b l)
    rw [Fintype.sum_sum_type] at h1
    simp only [Sum.elim_inl, Sum.elim_inr] at h1
    have h2 := aux_le_lem_8258 (V b l) (d.x l)
    have h3 : ht (V b l) ≤ M * (d.J + d.K * d.J) := by
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hM)
    show ht (V b l / d.x l) ≤ _
    have h4 := hxl l
    push_cast
    nlinarith
  have hsum : ∑ l, ∑ b, ht (matrixDef_226 d.x V l b) ≤
      (((s + r) * s : ℕ) : ℝ) * ((((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J) := by
    calc ∑ l, ∑ b, ht (matrixDef_226 d.x V l b)
        ≤ ∑ _l : Fin s ⊕ Fin r, ∑ _b : Fin s, (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun b _ => h_step_12338 l b
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
  have hss : (((s + r) * s : ℕ) : ℝ) ≤ ((d.K * d.K : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul hsr (by omega)
  have hP0 : (0 : ℝ) ≤ (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J := by positivity
  have h5 := mul_le_mul_of_nonneg_right hss hP0
  have aux_sym_10106 : aux_sym_7889 F ≤ d.J := by linarith
  calc d.L a ≤ _ := h_step_36575 a
    _ ≤ ((d.K * d.K : ℕ) : ℝ) * ((((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J) + 2 * d.J := by
        linarith
    _ = _ := by push_cast; ring

theorem aux_lem_19944 : auxDef_4995 := by
  intro hF h_step_26224 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC
  obtain ⟨hk, hs, hr, hsr, h_step_24382, h_step_33947, hKW, hθ, h_step_36546, h_step_53399, -, -, aux_sym_5952, hx, -, hQ, -, hMin, -, -⟩ :=
    hP
  obtain ⟨-, hmono, -, h_step_36575, -⟩ := hMin
  obtain ⟨h_step_45934, -, -, -⟩ := hC
  have hK : 0 < d.K := by omega
  have hT : 0 < d.T := by omega
  obtain ⟨N, h_step_26496, hMN, hN⟩ := aux_le_lem_1643 hF g
  have h_step_21305 : (1 : ℝ) ≤ aux_sym_217 0 2 g := by
    have : 1 ≤ aux_sym_217 0 2 g := hN 1 (Nat.one_le_pow _ _ (by omega))
    exact_mod_cast this
  have hfe := aux_le_lem_6563 F
  have hc1 : 1 ≤ aux_decl_136 c := by
    unfold aux_decl_136
    have : 0 ≤ ∑ q, ht (c q) := Finset.sum_nonneg fun q _ => aux_le_lem_3525 _
    linarith
  have hJ' : aux_decl_136 c + aux_sym_7889 F ≤ d.J :=
    le_trans (le_mul_of_one_le_left (by linarith) h_step_21305) aux_sym_5952
  have hL := le_of_number_field_matrix_lem d c V h_step_26224 hQ hx hsr hJ' h_step_36575
  have aux_sym_5944 := aux_lem_23 d hK hT (by linarith) hsr hL
  have hy := aux_le_lem_2147 d hk h_step_36546
  have h_step_48209 : d.K + 1 ≤ (d.K + 1) ^ d.K := Nat.le_self_pow hK.ne' _
  have hKN : d.K ≤ N := by omega
  have h_step_37502 : d.T ≤ N := by omega
  have h_step_45072 : (d.K * d.K * (aux_sym_217 0 1 ((g + 1) ^ 3) + 1) * (d.K + 1) + 2 + d.K ^ 2) * 10 * d.K *
      d.T ≤ (N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N := by
    gcongr
  have aux_sym_8159 := aux_le_lem_5524 N
  have h_step_530 : 1 ≤ d.first := le_max_left _ _
  have h_step_10058 : d.first ≤ s := by
    refine max_le hs ?_
    calc _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_filter_le _ _
      _ = s := by simp
  have aux_sym_3318 : 0 ≤ d.logDef_37 := by
    have := aux_le_lem_592 d
    have : 0 ≤ d.J / (10 * d.K * d.T) := by
      apply div_nonneg (by linarith)
      positivity
    linarith
  simp only [aux_sym_3711.AuxNs4519, aux_sym_3910.aux_sym_8509]
  refine ⟨h_step_530, h_step_10058, by rw [aux_eq_lem_9690]; exact hθ, h_step_45934, ?_, ?_, ?_⟩
  · intro j
    refine ⟨hN _ ?_, fun i => hN _ ?_⟩
    · refine le_trans (aux_le_lem_10322 d aux_sym_5944 hy j) (le_trans ?_ aux_sym_8159)
      calc d.T * ((s + r) * _) + _ + (d.T + 3) * _
          ≤ N * (N * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N)) +
            (N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N +
            (N + 3) * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N) := by
            gcongr
            omega
        _ = _ := by ring
    · refine le_trans (aux_sym_5944 j i) (le_trans h_step_45072 (le_trans ?_ aux_sym_8159))
      exact Nat.le_mul_of_pos_left _ (by omega)
  · intro i hi1 aux_sym_3241
    have aux_sym_8036 : (i : ℕ) + 1 ≠ d.first := by omega
    have hlast : d.auxDef_12827 (i + 1) = d.size (i + 1) i := by
      unfold aux_sym_3910.auxDef_12827
      rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      congr 1
    unfold aux_sym_3910.aux_decl_196
    rw [ite_eq_right_of_eq_false _ _ (eq_false aux_sym_8036), hlast, Nat.add_sub_cancel]
    exact le_tsub_add
  · refine ⟨d.auxDef_3880 d.first, ?_, ?_⟩
    · intro i hi
      have h0 : 0 < s + r := by omega
      unfold aux_sym_3910.auxDef_3880
      rw [dite_eq_left_of_eq_true (eq_true h0)]
      unfold aux_sym_3910.size
      have ha : ((⟨0, h0⟩ : Fin (s + r)) : ℕ) < d.first ∧ ((⟨0, h0⟩ : Fin (s + r)) : ℕ) < s :=
        ⟨h_step_530, hs⟩
      have hb : (i : ℕ) < d.first ∧ (i : ℕ) < s := ⟨hi, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hb)]
      apply Nat.ceil_mono
      apply div_le_div_of_nonneg_right _ aux_sym_3318
      gcongr
      exact hmono (Fin.mk_le_mk.2 (Nat.zero_le _))
    · unfold aux_sym_3910.aux_decl_196
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      exact le_tsub_add

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField aux_sym_5167.AuxNs108

namespace AuxNs6493
variable {F : Type} [Field F]

theorem matrix_det_eq_lem_77 {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (c : ι → F) :
    ((1 : Matrix ι ι F).updateCol i₀ c).det = c i₀ := by
  have h : c = fun k => ∑ i, c i • (1 : Matrix ι ι F) k i := by
    ext k; simp [Matrix.one_apply]
  conv_lhs => rw [h]
  rw [Matrix.det_updateCol_sum, Matrix.det_one]
  simp

theorem matrix_eq_lem_118 {ι κ : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (c : ι → F)
    (M : Matrix ι κ F) (l : ι) (k : κ) :
    ((1 : Matrix ι ι F).updateCol i₀ c * M) l k = c l * M i₀ k + if l = i₀ then 0 else M l k := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [Matrix.updateCol_self]
  congr 1
  rw [Finset.sum_congr rfl fun m hm => by
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hm)]]
  simp [Matrix.one_apply]

theorem sum_eq_of_matrix_lem_47 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (i₀ : ι) (a : ι → F)
    (u : F) (hu : u ≠ 0) (ha : a i₀ ≠ 0) (N : Matrix ι κ F) (Y : Matrix ι κ F)
    (B : Matrix κ κ F)
    (h : ((1 : Matrix ι ι F).updateCol i₀ fun l => a l / u)⁻¹ * N = Y * B) (l : ι) (k : κ) :
    u * N l k = ∑ i, (u * (if l = i₀ then 0 else Y l i) + a l * Y i₀ i) * B i k := by
  set A := (1 : Matrix ι ι F).updateCol i₀ fun l => a l / u with hA
  have aux_sym_6395 : IsUnit A.det := by
    rw [hA, matrix_det_eq_lem_77]
    exact (div_ne_zero ha hu).isUnit
  have hN : N = A * (Y * B) := by
    rw [← h, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ aux_sym_6395, Matrix.one_mul]
  rw [hN, hA, matrix_eq_lem_118]
  simp only [Matrix.mul_apply, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  split_ifs
  · simp
    field_simp
  · field_simp
    ring

theorem eq_zero_of_matrix_lem_57 (hD : AuxNs277) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) :
    M = (aux_decl_115 M τ).1 * (aux_decl_115 M τ).2 ∧ ∀ i k, k < i → (aux_decl_115 M τ).2 i k = 0 := by
  unfold aux_decl_115
  split_ifs with h
  · have hex : ∃ p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F, AuxNs169 M τ p.1 p.2 := by
      obtain ⟨Y, B, h_step_49671⟩ := hD F ι n M τ h
      exact ⟨(Y, B), h_step_49671⟩
    have := Classical.epsilon_spec hex
    exact ⟨this.1, this.2.1⟩
  · exact ⟨(Matrix.mul_one M).symm, fun i k hik => Matrix.one_apply_ne hik.ne'⟩

end AuxNs6493

open AuxNs6493 in
theorem aux_lem_14356 : AuxNs6493 := by
  intro hD F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  have hx : ∀ l, d.x l ≠ 0 := hP.2.2.2.2.2.2.2.2.2.2.2.1.ne_zero
  have hu : ∀ a, d.u a ≠ 0 := fun a => (hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 a).1
  have aux_sym_6589 : ∀ b, d.aux_sym_9852 b ≠ 0 := by
    intro b
    unfold aux_sym_3910.aux_sym_9852
    split_ifs
    · exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos _)).ne')
    · exact one_ne_zero
  refine ⟨by simp [aux_sym_3910.aux_sym_77, aux_sym_3910.aux_sym_9852], fun f => ?_⟩
  dsimp only [aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77]
  refine ⟨fun l => ⟨?_, ?_⟩, rfl, fun j => ⟨?_, ?_, fun l k' => ?_, ?_⟩⟩
  · have hz : d.u (ch.shape f).real ^ (-((ch.shape f).e l)) =
        d.u (ch.shape f).real ^ (-((ch.shape f).e l)).toNat /
          d.u (ch.shape f).real ^ ((ch.shape f).e l).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hu _)]
      congr 1
      omega
    rw [hz]
    have := pow_ne_zero ((ch.shape f).e l).toNat (hu (ch.shape f).real)
    field_simp
  · exact div_mul_cancel₀ _ (mul_ne_zero (hx l) (zpow_ne_zero _ (hu _)))
  · intro h i
    simp [h]
  · intro q hq
    exact (eq_zero_of_matrix_lem_57 hD _ _).2 _ _ hq
  · have hfr : (d.aux_sym_8509 ch).aux_sym_288 (d.aux_sym_77 ch e) j l k' = d.aux_sym_288 (ch.π j) j l k' := rfl
    change _ * _ * (d.aux_sym_8509 ch).aux_sym_288 (d.aux_sym_77 ch e) j l k' = _
    rw [hfr]
    have hM : d.aux_sym_3876 ch (ch.shape f) j =
        (d.matrixDef_282 ch f j).1 * (d.matrixDef_282 ch f j).2 :=
      (eq_zero_of_matrix_lem_57 hD _ _).1
    unfold aux_sym_3910.aux_sym_3876 at hM
    rw [Matrix.mul_assoc] at hM
    by_cases hk : (ch.shape f).kind = 1
    · simp only [matrixDef_245, hk, ↓reduceIte] at hM
      have aux_sym_10077 := sum_eq_of_matrix_lem_47 (ch.shape f).i₀ (fun l => ((ch.shape f).e l : F)) _ (hu _)
        (by exact_mod_cast (hC.1 f).2.2 hk) _ _ _ hM l k'
      rw [Matrix.mul_diagonal] at aux_sym_10077
      simp only [hk, true_and, ↓reduceIte]
      linear_combination aux_sym_10077
    · simp only [matrixDef_245, hk, ↓reduceIte, Matrix.one_mul] at hM
      have h3 := congrFun (congrFun hM l) k'
      rw [Matrix.mul_diagonal, Matrix.mul_apply] at h3
      simp only [hk, false_and, ↓reduceIte, mul_zero, add_zero, mul_assoc, ← Finset.mul_sum, ← h3]
      ring
  · rw [mul_assoc]
    exact div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (hu _)) (pow_ne_zero _ (aux_sym_6589 _)))
end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField

private lemma ne_zero_of_matrix_lem_2 (hD : AuxNs277) {F ι : Type} [Field F] {n : ℕ}
    (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (i : Fin n) : (aux_decl_115 M τ).2 i i ≠ 0 := by
  unfold aux_decl_115
  split_ifs with h
  · obtain ⟨Y, B, h_step_49671⟩ := hD F ι n M τ h
    have hs : AuxNs169 M τ (Classical.epsilon fun p :
        Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        AuxNs169 M τ p.1 p.2).1 (Classical.epsilon fun p : Matrix ι (Fin n) F ×
        Matrix (Fin n) (Fin n) F => AuxNs169 M τ p.1 p.2).2 :=
      Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        AuxNs169 M τ p.1 p.2) ⟨(Y, B), h_step_49671⟩
    intro h0
    have hi := hs.2.2.1 i
    rw [h0, zero_mul] at hi
    exact h i.succ hi.symm
  · simp

private lemma aux_ne_zero_lem_335 {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : aux_sym_3910 F s r)
    (b : Bool) : d.aux_sym_9852 b ≠ 0 := by
  have aux_sym_3318 : d.aux_sym_226 ≠ 0 := (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
  cases b <;> simp [aux_sym_3910.aux_sym_9852, aux_sym_3318]

theorem aux_lem_3449 : auxDef_11224 := by
  intro hD F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_step_31185, -, -, -, -, hK, -⟩ := hP
  refine ⟨fun l => h_step_31185.ne_zero l, fun a => ⟨(hK.1 a).1, aux_ne_zero_lem_335 d a⟩, fun j => ⟨?_, ?_⟩⟩
  · exact hC.2.2.1 j
  · intro f i
    exact ne_zero_of_matrix_lem_2 hD _ _ i

end aux_sym_5167.AuxNs1036

end
