import Proofs.WittSubspace.FixedDegreeHypFinPlaceMatrix

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm
open AbcStatement (ht)

private theorem log_height_le_lem_50 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem abelian_heights_le_lem_912 {F : Type} [Field F] [NumberField F] (x y : F) :
    ht (x / y) ≤ ht x + ht y := by
  unfold AbcStatement.ht
  rw [← add_div, div_eq_mul_inv x y]
  gcongr
  calc Height.logHeight₁ (x * y⁻¹) ≤ Height.logHeight₁ x + Height.logHeight₁ y⁻¹ :=
        Height.logHeight₁_mul_le _ _
    _ = Height.logHeight₁ x + Height.logHeight₁ y := by rw [Height.logHeight₁_inv]

private theorem finrank_le_lem_206 (F : Type) [Field F] [NumberField F] : 1 ≤ finrankLogDef_14 F := by
  unfold finrankLogDef_14 discrFinrankLogDef_4
  have h1 : 0 ≤ Real.log (finrank ℚ F) :=
    Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have h2 : 0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  linarith

private theorem abelian_heights_le_lem_216 (hF : IsCoreArithmeticLePred296) (g : ℕ) : ∃ N : ℕ, g ≤ N ∧
    artinGaloisDef_40 0 1 ((g + 1) ^ 3) ≤ N ∧ ∀ x, x ≤ (N + 2) ^ 14 → x ≤ artinGaloisDef_40 0 2 g := by
  obtain ⟨h_le_hyp_5482, -, h_eq_hyp_9320⟩ := hF 0
  obtain ⟨hmono, deriv_coeff_nat_deg_le_lem_6, -, -⟩ := h_eq_hyp_9320 (coreArithmeticDef_1626 0) h_le_hyp_5482
  have h1 : (g + 1) ^ 3 ≤ (coreArithmeticDef_1626 0)^[0 + 1] g :=
    deriv_coeff_nat_deg_le_lem_6 0 g (g + 1) 3 (by simp only [Function.iterate_zero, id_eq]; omega) (by norm_num)
  refine ⟨(coreArithmeticDef_1626 0)^[10] g, hmono 0 10 g g (by norm_num) le_rfl, ?_, ?_⟩
  · calc artinGaloisDef_40 0 1 ((g + 1) ^ 3) = (coreArithmeticDef_1626 0)^[9] ((g + 1) ^ 3) := rfl
      _ ≤ (coreArithmeticDef_1626 0)^[9] ((coreArithmeticDef_1626 0)^[1] g) := hmono 9 9 _ _ le_rfl h1
      _ = (coreArithmeticDef_1626 0)^[10] g := (Function.iterate_add_apply _ 9 1 g).symm
  · intro x hx
    have h2 := deriv_coeff_nat_deg_le_lem_6 10 g ((coreArithmeticDef_1626 0)^[10] g + 2) 14 (by omega) (by norm_num)
    calc x ≤ _ := hx
      _ ≤ (coreArithmeticDef_1626 0)^[11] g := h2
      _ ≤ (coreArithmeticDef_1626 0)^[81] g := hmono 11 81 g g (by norm_num) le_rfl
      _ = artinGaloisDef_40 0 2 g := rfl

private theorem abelian_heights_le_lem_600 (N : ℕ) :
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
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : WittSubspaceFactorsNs F s r)

private theorem abelian_heights_le_lem_670 : d.defect s = d.y := by
  rw [WittSubspaceFactorsNs.defect]
  simp

private theorem abelian_heights_le_lem_828 {j : ℕ} (hj : j < s) :
    d.defect j + 12 * (d.K + 1) ≤ 2 * (j + 3) * (d.defect (j + 1) + 12 * (d.K + 1)) := by
  have hn : ¬ s ≤ j := by omega
  conv_lhs => rw [WittSubspaceFactorsNs.defect]
  simp only [hn, ↓reduceIte]
  nlinarith [Nat.zero_le (j * d.K), Nat.zero_le (d.defect (j + 1))]

private theorem abelian_heights_le_lem_158 (n : ℕ) : ∀ j, s - j = n → j ≤ s →
    (j + 2).factorial * (d.defect j + 12 * (d.K + 1)) ≤
      2 ^ n * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
  induction n with
  | zero =>
    intro j hn hj
    obtain rfl : j = s := by omega
    rw [abelian_heights_le_lem_670]
    simp
  | succ n ih =>
    intro j hn hj
    have hjs : j < s := by omega
    have h := ih (j + 1) (by omega) (by omega)
    calc (j + 2).factorial * (d.defect j + 12 * (d.K + 1))
        ≤ (j + 2).factorial * (2 * (j + 3) * (d.defect (j + 1) + 12 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ (abelian_heights_le_lem_828 d hjs)
      _ = 2 * ((j + 1 + 2).factorial * (d.defect (j + 1) + 12 * (d.K + 1))) := by
          rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.factorial_succ (j + 2)]
          ring
      _ ≤ 2 * (2 ^ n * (s + 2).factorial * (d.y + 12 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ h
      _ = 2 ^ (n + 1) * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by ring

private theorem abelian_heights_le_lem_270 {k : ℕ} (hk : 0 < k)
    (hT : 20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T)
    (j : ℕ) : d.defect j ≤ d.T := by
  have key : d.defect j ≤ 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
    rcases le_or_gt s j with h | h
    · rw [WittSubspaceFactorsNs.defect]
      simp only [h, ↓reduceIte]
      exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by positivity))
    · have h1 := abelian_heights_le_lem_158 d (s - j) j rfl h.le
      calc d.defect j ≤ (j + 2).factorial * (d.defect j + 12 * (d.K + 1)) :=
            le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
        _ ≤ 2 ^ (s - j) * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := h1
        _ ≤ 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)))
  calc d.defect j ≤ _ := key
    _ ≤ 20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) :=
        Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ d.T := hT

private theorem log_exp_le_lem_14 : d.J / (10 * d.K * d.T) ≤ d.logDef_26 := by
  unfold WittSubspaceFactorsNs.logDef_26 WittSubspaceFactorsNs.tensorLiouvilleDef_6
  calc d.J / (10 * d.K * d.T) = Real.log (Real.exp (d.J / (10 * d.K * d.T))) :=
        (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _)

private theorem abelian_heights_le_lem_276 {x : ℝ} {C : ℕ} (hK : 0 < d.K) (hT : 0 < d.T) (matrix_eq_zero_lem_168 : 0 < d.J)
    (hx : x ≤ C * d.J) : ⌈x / d.logDef_26⌉₊ ≤ C * 10 * d.K * d.T := by
  have hK' : (0 : ℝ) < d.K := by exact_mod_cast hK
  have hT' : (0 : ℝ) < d.T := by exact_mod_cast hT
  have hq : 0 < d.J / (10 * d.K * d.T) := by positivity
  have hs := log_exp_le_lem_14 d
  have hpos : 0 < d.logDef_26 := lt_of_lt_of_le hq hs
  rw [Nat.ceil_le, div_le_iff₀ hpos]
  push_cast
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  calc x ≤ C * d.J := hx
    _ = C * 10 * d.K * d.T * (d.J / (10 * d.K * d.T)) := by field_simp
    _ ≤ C * 10 * d.K * d.T * d.logDef_26 := by gcongr

private theorem matrix_linear_le_lem_2 {B : ℕ} (hK : 0 < d.K) (hT : 0 < d.T) (matrix_eq_zero_lem_168 : 1 ≤ d.J)
    (hsr : s + r ≤ d.K) (hL : ∀ a, d.L a ≤ B * d.J) (j : ℕ) (k : Fin (s + r)) :
    d.size j k ≤ (B + d.K ^ 2) * 10 * d.K * d.T := by
  have h_lt_hyp_1466 : (0 : ℝ) < d.J := by linarith
  have hB : (0 : ℝ) ≤ B * d.J := by positivity
  have diff_on_diff_exists_lem_8 : (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (d.K : ℝ) ^ 2 * d.J := by
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h3 : (((s + r) ^ 2 : ℕ) : ℝ) ≤ (d.K : ℝ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left hsr 2
    have h0 : (0 : ℝ) ≤ ((s + r) ^ 2 : ℕ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ (d.K : ℝ) ^ 2 := by positivity
    calc (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * 1 := by gcongr
      _ ≤ (d.K : ℝ) ^ 2 * 1 := by linarith
      _ ≤ (d.K : ℝ) ^ 2 * d.J := by gcongr
  unfold WittSubspaceFactorsNs.size
  split_ifs with h
  · apply abelian_heights_le_lem_276 d hK hT h_lt_hyp_1466
    have hm : max (d.L ⟨k, h.2⟩) 0 ≤ B * d.J := max_le (hL _) hB
    push_cast at diff_on_diff_exists_lem_8 ⊢
    linarith
  · apply abelian_heights_le_lem_276 d hK hT h_lt_hyp_1466
    push_cast at diff_on_diff_exists_lem_8 ⊢
    linarith

private theorem abelian_heights_le_lem_1142 {Z : ℕ} (IsConvexMeasureExistsPred82 : ∀ j k, d.size j k ≤ Z) (hy : ∀ j, d.defect j ≤ d.T)
    (j : ℕ) : d.power_2 j ≤ d.T * ((s + r) * Z) + Z + (d.T + 3) * Z := by
  have hsum : ∑ i, d.size j i ≤ (s + r) * Z := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (d.size j) Z (fun i _ => IsConvexMeasureExistsPred82 j i)
  have hsup : Finset.univ.sup (d.size j) ≤ Z := Finset.sup_le fun i _ => IsConvexMeasureExistsPred82 j i
  have h_eq_hyp_6100 : d.IsWittSubspaceLtPred22 j ≤ Z := by
    unfold WittSubspaceFactorsNs.IsWittSubspaceLtPred22
    split_ifs
    · exact IsConvexMeasureExistsPred82 _ _
    · exact Nat.zero_le _
  have hlast : d.IsWittSubspaceLtPred52 j ≤ Z := by
    unfold WittSubspaceFactorsNs.IsWittSubspaceLtPred52
    split_ifs
    · exact IsConvexMeasureExistsPred82 _ _
    · exact Nat.zero_le _
  have h1 : d.T * ∑ i, d.size j i ≤ d.T * ((s + r) * Z) := Nat.mul_le_mul_left _ hsum
  have h_step_hyp_59288 := hy j
  unfold WittSubspaceFactorsNs.power_2
  split_ifs
  · have : (d.defect j + 3) * d.IsWittSubspaceLtPred22 j ≤ (d.T + 3) * Z :=
      Nat.mul_le_mul (by omega) h_eq_hyp_6100
    omega
  · have : d.defect j * d.IsWittSubspaceLtPred52 j ≤ (d.T + 3) * Z :=
      Nat.mul_le_mul (by omega) hlast
    omega

end Data

private theorem abelian_heights_le_of_matrix_sum_lem {F : Type} [Field F] [NumberField F] {s r g : ℕ} (d : WittSubspaceFactorsNs F s r)
    {γ : Type} [Fintype γ] (c : γ → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    {G : ℕ → ℕ} (h_eq_hyp_4530 : IsSumLePred28 G)
    (hQ : ∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c d.x) (V a l))
    (hx : ∑ l, ht (d.x l) ≤ d.K * d.J) (hsr : s + r ≤ d.K)
    (matrix_eq_zero_lem_168 : height_2 c + finrankLogDef_14 F ≤ d.J)
    (h_step_hyp_41426 : ∀ a, d.L a ≤ ∑ l, ∑ b, ht (matrixMatrixDef_194 d.x V l b) + 2 * finrankLogDef_14 F) (a : Fin s) :
    d.L a ≤ ((d.K * d.K * (G ((g + 1) ^ 3) + 1) * (d.K + 1) + 2 : ℕ) : ℝ) * d.J := by
  set M : ℕ := G ((g + 1) ^ 3) with h_step_hyp_22732
  have hfe := finrank_le_lem_206 F
  have hc0 : 0 ≤ ∑ q, ht (c q) := Finset.sum_nonneg fun q _ => log_height_le_lem_50 _
  have hx0 : ∀ l, 0 ≤ ht (d.x l) := fun l => log_height_le_lem_50 _
  have hxl : ∀ l, ht (d.x l) ≤ d.K * d.J := fun l =>
    (Finset.single_le_sum (fun l _ => hx0 l) (Finset.mem_univ l)).trans hx
  have h_mem_hyp_1720 : ∑ q, ht (c q) + 1 + finrankLogDef_14 F ≤ d.J := by
    unfold height_2 at matrix_eq_zero_lem_168; linarith
  have hJ1 : 1 ≤ d.J := by linarith
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ d.K := Nat.cast_nonneg _
  have h_abs_hyp_36 : ∀ l b, ht (matrixMatrixDef_194 d.x V l b) ≤ (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J := by
    intro l b
    have h1 := h_eq_hyp_4530 ((g + 1) ^ 3) F _ (Sum.elim c d.x) (V b l) (hQ b l)
    rw [Fintype.sum_sum_type] at h1
    simp only [Sum.elim_inl, Sum.elim_inr] at h1
    have h2 := abelian_heights_le_lem_912 (V b l) (d.x l)
    have h3 : ht (V b l) ≤ M * (d.J + d.K * d.J) := by
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hM)
    show ht (V b l / d.x l) ≤ _
    have h4 := hxl l
    push_cast
    nlinarith
  have hsum : ∑ l, ∑ b, ht (matrixMatrixDef_194 d.x V l b) ≤
      (((s + r) * s : ℕ) : ℝ) * ((((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J) := by
    calc ∑ l, ∑ b, ht (matrixMatrixDef_194 d.x V l b)
        ≤ ∑ _l : Fin s ⊕ Fin r, ∑ _b : Fin s, (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun b _ => h_abs_hyp_36 l b
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
  have hss : (((s + r) * s : ℕ) : ℝ) ≤ ((d.K * d.K : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul hsr (by omega)
  have hP0 : (0 : ℝ) ≤ (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J := by positivity
  have h5 := mul_le_mul_of_nonneg_right hss hP0
  have core_arithmetic_eq_lem_23628 : finrankLogDef_14 F ≤ d.J := by linarith
  calc d.L a ≤ _ := h_step_hyp_41426 a
    _ ≤ ((d.K * d.K : ℕ) : ℝ) * ((((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J) + 2 * d.J := by
        linarith
    _ = _ := by push_cast; ring

theorem abelian_heights_eq_lem_1956 : IsWittSubspaceEqPred594 := by
  intro hF h_eq_hyp_4530 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC
  obtain ⟨hk, hs, hr, hsr, h_step_hyp_27566, h_eq_hyp_5894, hKW, hθ, h_log_hyp_348, h_nat_deg_le_hyp_114, -, -, matrix_eq_zero_lem_168, hx, -, hQ, -, hMin, -, -⟩ :=
    hP
  obtain ⟨-, hmono, -, h_step_hyp_41426, -⟩ := hMin
  obtain ⟨h_step_hyp_51876, -, -, -⟩ := hC
  have hK : 0 < d.K := by omega
  have hT : 0 < d.T := by omega
  obtain ⟨N, h_le_hyp_7400, hMN, hN⟩ := abelian_heights_le_lem_216 hF g
  have h_step_hyp_24042 : (1 : ℝ) ≤ artinGaloisDef_40 0 2 g := by
    have : 1 ≤ artinGaloisDef_40 0 2 g := hN 1 (Nat.one_le_pow _ _ (by omega))
    exact_mod_cast this
  have hfe := finrank_le_lem_206 F
  have hc1 : 1 ≤ height_2 c := by
    unfold height_2
    have : 0 ≤ ∑ q, ht (c q) := Finset.sum_nonneg fun q _ => log_height_le_lem_50 _
    linarith
  have hJ' : height_2 c + finrankLogDef_14 F ≤ d.J :=
    le_trans (le_mul_of_one_le_left (by linarith) h_step_hyp_24042) matrix_eq_zero_lem_168
  have hL := abelian_heights_le_of_matrix_sum_lem d c V h_eq_hyp_4530 hQ hx hsr hJ' h_step_hyp_41426
  have IsConvexMeasureExistsPred82 := matrix_linear_le_lem_2 d hK hT (by linarith) hsr hL
  have hy := abelian_heights_le_lem_270 d hk h_log_hyp_348
  have h_subset_hyp_216 : d.K + 1 ≤ (d.K + 1) ^ d.K := Nat.le_self_pow hK.ne' _
  have hKN : d.K ≤ N := by omega
  have h_le_hyp_10528 : d.T ≤ N := by omega
  have h_step_hyp_50910 : (d.K * d.K * (artinGaloisDef_40 0 1 ((g + 1) ^ 3) + 1) * (d.K + 1) + 2 + d.K ^ 2) * 10 * d.K *
      d.T ≤ (N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N := by
    gcongr
  have matrix_linear_eq_of_mvpoly_poly_lem_444 := abelian_heights_le_lem_600 N
  have h_le_hyp_136 : 1 ≤ d.first := le_max_left _ _
  have h_le_hyp_2726 : d.first ≤ s := by
    refine max_le hs ?_
    calc _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_filter_le _ _
      _ = s := by simp
  have nat_deg_eq_of_mvpoly_poly_lem_12 : 0 ≤ d.logDef_26 := by
    have := log_exp_le_lem_14 d
    have : 0 ≤ d.J / (10 * d.K * d.T) := by
      apply div_nonneg (by linarith)
      positivity
    linarith
  simp only [WittSubspaceNs422.CoreArithmeticNs2644, WittSubspaceFactorsNs.sum_exists_of_abs_lem]
  refine ⟨h_le_hyp_136, h_le_hyp_2726, by rw [abelian_heights_le_lem_670]; exact hθ, h_step_hyp_51876, ?_, ?_, ?_⟩
  · intro j
    refine ⟨hN _ ?_, fun i => hN _ ?_⟩
    · refine le_trans (abelian_heights_le_lem_1142 d IsConvexMeasureExistsPred82 hy j) (le_trans ?_ matrix_linear_eq_of_mvpoly_poly_lem_444)
      calc d.T * ((s + r) * _) + _ + (d.T + 3) * _
          ≤ N * (N * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N)) +
            (N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N +
            (N + 3) * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N) := by
            gcongr
            omega
        _ = _ := by ring
    · refine le_trans (IsConvexMeasureExistsPred82 j i) (le_trans h_step_hyp_50910 (le_trans ?_ matrix_linear_eq_of_mvpoly_poly_lem_444))
      exact Nat.le_mul_of_pos_left _ (by omega)
  · intro i hi1 norm_le_lem_352
    have coeff_ne_zero_of_val_lem : (i : ℕ) + 1 ≠ d.first := by omega
    have hlast : d.IsWittSubspaceLtPred52 (i + 1) = d.size (i + 1) i := by
      unfold WittSubspaceFactorsNs.IsWittSubspaceLtPred52
      rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      congr 1
    unfold WittSubspaceFactorsNs.power_2
    rw [ite_eq_right_of_eq_false _ _ (eq_false coeff_ne_zero_of_val_lem), hlast, Nat.add_sub_cancel]
    exact le_tsub_add
  · refine ⟨d.IsWittSubspaceLtPred22 d.first, ?_, ?_⟩
    · intro i hi
      have h0 : 0 < s + r := by omega
      unfold WittSubspaceFactorsNs.IsWittSubspaceLtPred22
      rw [dite_eq_left_of_eq_true (eq_true h0)]
      unfold WittSubspaceFactorsNs.size
      have ha : ((⟨0, h0⟩ : Fin (s + r)) : ℕ) < d.first ∧ ((⟨0, h0⟩ : Fin (s + r)) : ℕ) < s :=
        ⟨h_le_hyp_136, hs⟩
      have hb : (i : ℕ) < d.first ∧ (i : ℕ) < s := ⟨hi, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hb)]
      apply Nat.ceil_mono
      apply div_le_div_of_nonneg_right _ nat_deg_eq_of_mvpoly_poly_lem_12
      gcongr
      exact hmono (Fin.mk_le_mk.2 (Nat.zero_le _))
    · unfold WittSubspaceFactorsNs.power_2
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      exact le_tsub_add

end Arithmetic2.FixedDegree
