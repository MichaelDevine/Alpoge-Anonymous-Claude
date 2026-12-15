import Proofs.PolynomialRings.AllDegreesFormIdealFinrankSum
import Proofs.MatrixLinear.AllDegreesFormNormLe1156

namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial

private theorem card_sum_mem_of_mvpoly_poly_lem_16 (hA : IsMvpolyPolyExpLePred) {r k : ℕ} {ℓ B : ℝ} {ι : Type}
    (u : Finset ι) (f : ι → MvPolynomial (Fin r) ℤ) (hf : ∀ j ∈ u, MatrixLinearTaylorNs2 ℓ k (f j) B) :
    MatrixLinearTaylorNs2 ℓ k (∑ j ∈ u, f j) (u.card * B) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (hA r k k ℓ 0 0).1
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul,
      add_comm ((u.card : ℝ) * B) B]
    exact (hA r k k ℓ B (u.card * B)).2.2.1 _ _ (hf a (Finset.mem_insert_self a u))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem finrank_exp_le_lem_6 {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hP : IsPresentation s ℓ Λ) (hr : 0 < r) :
    8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ ∧ finrankLogExpDef F ≤ Real.exp Λ ∧
      finrankLogExpDef F * Real.exp (discrFinrankLogDef_4 F) ≤ Real.exp Λ ∧ Real.exp ℓ ≤ Real.exp Λ ∧
      Real.exp r ≤ Real.exp Λ := by
  obtain ⟨h_step_hyp_7750, h_step_hyp_19148, hsize⟩ := hP.size
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hL : 0 ≤ discrFinrankLogDef_4 F := div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _)
  have h_mem_hyp_3708 : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp hL
  have hS : 1 ≤ finrankLogExpDef F := Real.one_le_exp (by positivity)
  have matrix_linear_eq_lem_4016 : 2 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have has_deriv_eq_lem_62 : 1 ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ core_arithmetic_eq_lem_3242
  have hc : 0 < 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F)) := by positivity
  have h_eq_hyp_1326 : 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F)) *
      Real.exp (discrFinrankLogDef_4 F) * finrankLogExpDef F * Real.exp r ≤ Real.exp Λ := by
    have h := Real.exp_le_exp.2 hsize
    rwa [Real.exp_add, Real.exp_add, logDef_62, Real.exp_add, finrankExpDef_4, Real.exp_log hc,
      Real.exp_log (by linarith)] at h
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F) :=
    one_le_mul_of_one_le_of_one_le has_deriv_eq_lem_62 h_mem_hyp_3708
  have h_finrank_le_hyp_28 : 1 ≤ Real.exp (discrFinrankLogDef_4 F) * finrankLogExpDef F := one_le_mul_of_one_le_of_one_le h_mem_hyp_3708 hS
  have val_fld_5846 : finrankLogExpDef F * Real.exp (discrFinrankLogDef_4 F) ≤ Real.exp Λ := by
    calc finrankLogExpDef F * Real.exp (discrFinrankLogDef_4 F)
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F)) * Real.exp r) *
          (finrankLogExpDef F * Real.exp (discrFinrankLogDef_4 F)) :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := h_eq_hyp_1326
  refine ⟨?_, ?_, val_fld_5846, Real.exp_le_exp.2 (by nlinarith), ?_⟩
  · calc 8 * (finrank ℚ F : ℝ) ^ 2
        ≤ (6 * (Real.exp (discrFinrankLogDef_4 F) * (Real.exp (discrFinrankLogDef_4 F) * finrankLogExpDef F)) *
          Real.exp r) * (finrank ℚ F : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : 1 ≤ Real.exp (discrFinrankLogDef_4 F) * (Real.exp (discrFinrankLogDef_4 F) * finrankLogExpDef F) :=
            one_le_mul_of_one_le_of_one_le h_mem_hyp_3708 h_finrank_le_hyp_28
          nlinarith
      _ = _ := by ring
      _ ≤ _ := h_eq_hyp_1326
  · nlinarith
  · calc Real.exp r
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F)) *
          (Real.exp (discrFinrankLogDef_4 F) * finrankLogExpDef F)) * Real.exp r :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := h_eq_hyp_1326

theorem polynomial_rings_eq_lem_4732 : IsPolynomialRingsEqPred242 := by
  intro hT matrix_eq_zero_lem_168 hA hN hV F _ _ r s ℓ Λ δ hP hδ h_le_hyp_10266 i
  obtain ⟨ω, hω⟩ := matrix_linear_eq_lem_10748 F
  obtain ⟨ω', -, hsum, hmul, h_step_hyp_15218, hdiff⟩ := hT F ω hω
  choose z hz using hdiff δ hδ
  obtain ⟨h_le_hyp_12482, h_log_sum_mem_hyp_16, val_fld_5846, h_step_hyp_49220, h_step_hyp_59776⟩ := finrank_exp_le_lem_6 hP i.pos
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have lift : ∀ x : 𝓞 F, ∃ P : MvPolynomial (Fin r) ℤ,
      MatrixLinearTaylorNs2 ℓ 1 P (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
        aeval s P = x := by
    intro x
    obtain ⟨c, hc, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨P, hP1, hP2⟩ := (hN F r 1 1 1 s ℓ _ 0 hP.inf_place_exp_le_lem_6).2.2 c hw
    exact ⟨P, hP1, hP2.trans hc⟩
  choose Ω h_step_hyp_61992 h_step_hyp_18316 using fun j => lift (ω j)
  choose abelianHeightsDef_72 h_step_hyp_58444 h_step_hyp_11928 using fun j => lift (z j)
  have h1 : ∀ j, s i * aeval s (Ω j) =
      ∑ k, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (Ω k) := by
    intro j
    simp only [h_step_hyp_18316]
    conv_lhs => rw [← ω.sum_repr (s i * ω j)]
    simp only [zsmul_eq_mul]
  have h2 : ∀ k, s i * aeval s (abelianHeightsDef_72 k) =
      ∑ j, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (abelianHeightsDef_72 j) := by
    intro k
    simp only [h_step_hyp_11928]
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_sum, map_intCast] at hz hmul ⊢
    rw [hz k, mul_left_comm, hmul (s i) k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz j]
    ring
  have h3 : ∑ j, aeval s (Ω j) * aeval s (abelianHeightsDef_72 j) = δ := by
    simp only [h_step_hyp_18316, h_step_hyp_11928]
    apply RingOfIntegers.ext
    push_cast
    simp_rw [hz]
    calc ∑ j, ((ω j : 𝓞 F) : F) * ((δ : F) * ω' j)
        = (δ : F) * ∑ j, ((ω j : 𝓞 F) : F) * ω' j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = δ := by rw [hsum, mul_one]
  refine ⟨_, matrix_eq_zero_lem_168 F r _ s i (fun j k => ω.repr (s i * ω j) k) Ω abelianHeightsDef_72 δ h1 h2 h3, ?_⟩
  set E := Real.exp Λ with hE
  have h_exp_hyp_182 : 8 ≤ E := by nlinarith
  have val_fld_2826 : 1 ≤ E := by linarith
  have h_finrank_lt_hyp_2 : (finrank ℚ F : ℝ) ≤ E := by nlinarith
  have val_fld_1674 : Real.exp (2 * Λ) = E ^ 2 := by
    rw [hE, ← Real.exp_nat_mul]
    norm_num
  have h_exp_eq_hyp_8 : ∀ k : ℕ, Real.exp (k * r) ≤ E ^ k := fun k => by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h_step_hyp_59776 k
  have core_arithmetic_exists_lem_630 : ∀ (c : ℝ) (n : ℕ), c ≤ E → c * E ^ n ≤ E ^ (n + 1) := fun c n h => by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have mono : ∀ (k k' : ℕ) (B B' : ℝ) (P : MvPolynomial (Fin r) ℤ), k ≤ k' → B ≤ B' →
      MatrixLinearTaylorNs2 ℓ k P B → MatrixLinearTaylorNs2 ℓ k' P B' :=
    fun k k' B B' P hk hB h => (hA r k k' ℓ B B').2.2.2.2 P hk hB h
  have h_log_height_hyp_26 : ∀ j, house ((ω j : 𝓞 F) : F) ≤ E := fun j => (hω.inf_place_exp_le_lem_6 j).trans val_fld_5846
  have h_step_hyp_22656 : ∀ j, house ((z j : 𝓞 F) : F) ≤ 2 * E ^ 2 := by
    intro j
    rw [hz j]
    calc house ((δ : F) * ω' j) ≤ house (δ : F) * house (ω' j) := house_mul_le _ _
      _ ≤ E * (2 * E) :=
          mul_le_mul h_le_hyp_10266 (by linarith [h_step_hyp_15218 j]) (house_nonneg _) (Real.exp_pos _).le
      _ = 2 * E ^ 2 := by ring
  have ht : ∀ j k, |((ω.repr (s i * ω j) k : ℤ) : ℝ)| ≤ E ^ 3 := by
    intro j k
    have hh : house (((s i * ω j : 𝓞 F)) : F) ≤ E * E := by
      calc house (((s i * ω j : 𝓞 F)) : F)
          = house (((s i : 𝓞 F) : F) * ((ω j : 𝓞 F) : F)) := by norm_cast
        _ ≤ house ((s i : 𝓞 F) : F) * house ((ω j : 𝓞 F) : F) := house_mul_le _ _
        _ ≤ E * E := mul_le_mul ((hP.inf_place_exp_le_lem_6 i).trans h_step_hyp_49220) (h_log_height_hyp_26 j) (house_nonneg _)
            (Real.exp_pos _).le
    calc _ ≤ finrankLogExpDef F * house (((s i * ω j : 𝓞 F)) : F) := hω.abs_le_fld_16 _ k
      _ ≤ E * (E * E) := mul_le_mul h_log_sum_mem_hyp_16 hh (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 3 := by ring
  have h_step_hyp_39644 : ∀ j, MatrixLinearTaylorNs2 ℓ 1 (Ω j) (E ^ 3) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [val_fld_1674]
      have := mul_le_mul h_le_hyp_12482 (h_log_height_hyp_26 j) (house_nonneg _) (by positivity)
      have : 2 * E ^ 2 ≤ E ^ 3 := core_arithmetic_exists_lem_630 2 2 (by linarith)
      linarith) (h_step_hyp_61992 j)
  have val_fld_1586 : ∀ j, MatrixLinearTaylorNs2 ℓ 1 (abelianHeightsDef_72 j) (E ^ 4) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [val_fld_1674]
      have := mul_le_mul h_le_hyp_12482 (h_step_hyp_22656 j) (house_nonneg _) (by positivity)
      have : 3 * E ^ 3 ≤ E ^ 4 := core_arithmetic_exists_lem_630 3 3 (by linarith)
      have : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ val_fld_2826 (by norm_num)
      linarith) (h_step_hyp_58444 j)
  have hX : MatrixLinearTaylorNs2 ℓ 1 (X i : MvPolynomial (Fin r) ℤ) E :=
    mono 1 1 _ _ _ le_rfl h_step_hyp_49220 ((hA r 1 1 ℓ 0 0).2.1 i)
  have h_step_hyp_36726 : ∀ j, MatrixLinearTaylorNs2 ℓ 2 (X i * Ω j) (E ^ 5) := fun j =>
    mono _ 2 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (h_exp_eq_hyp_8 1) (by positivity : (0 : ℝ) ≤ E * E ^ 3)
      linarith) ((hN F r 1 1 1 s ℓ E (E ^ 3) hP.inf_place_exp_le_lem_6).2.1 _ _ hX (h_step_hyp_39644 j))
  have h_step_hyp_3786 : ∀ j, MatrixLinearTaylorNs2 ℓ 2 (∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 7) := fun j =>
    mono 2 2 _ _ _ le_rfl (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact core_arithmetic_exists_lem_630 _ 6 h_finrank_lt_hyp_2) (card_sum_mem_of_mvpoly_poly_lem_16 hA Finset.univ _ fun k _ =>
        mono 1 2 _ _ _ (by norm_num) (by
          have := mul_le_mul_of_nonneg_right (ht j k) (by positivity : (0 : ℝ) ≤ E ^ 3)
          linarith) ((hA r 1 1 ℓ (E ^ 3) 0).2.2.2.1 (Ω k) _ (h_step_hyp_39644 k)))
  have hκ : ∀ j, MatrixLinearTaylorNs2 ℓ 2 (X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 8) := by
    intro j
    have hneg := (hA r 2 2 ℓ (E ^ 7) 0).2.2.2.1 _ (-1) (h_step_hyp_3786 j)
    have matrix_linear_le_lem_250 := (hA r 2 2 ℓ (E ^ 5) _).2.2.1 _ _ (h_step_hyp_36726 j) hneg
    rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at matrix_linear_le_lem_250
    refine mono 2 2 _ _ _ le_rfl ?_ matrix_linear_le_lem_250
    have : 2 * E ^ 7 ≤ E ^ 8 := core_arithmetic_exists_lem_630 2 7 (by linarith)
    have : E ^ 5 ≤ E ^ 7 := pow_le_pow_right₀ val_fld_2826 (by norm_num)
    norm_num
    linarith
  have h_le_hyp_11166 : ∀ j, MatrixLinearTaylorNs2 ℓ 3 ((X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) * abelianHeightsDef_72 j)
      (E ^ 14) := fun j =>
    mono _ 3 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (h_exp_eq_hyp_8 2) (by positivity : (0 : ℝ) ≤ E ^ 8 * E ^ 4)
      linarith) ((hN F r 2 1 1 s ℓ (E ^ 8) (E ^ 4) hP.inf_place_exp_le_lem_6).2.1 _ _ (hκ j) (val_fld_1586 j))
  refine mono 3 4 _ _ _ (by norm_num) ?_ (card_sum_mem_of_mvpoly_poly_lem_16 hA Finset.univ _ fun j _ => h_le_hyp_11166 j)
  rw [Finset.card_univ, Fintype.card_fin,
    show (40 : ℝ) * Λ = ((40 : ℕ) : ℝ) * Λ by norm_num, Real.exp_nat_mul]
  exact (core_arithmetic_exists_lem_630 _ 14 h_finrank_lt_hyp_2).trans (pow_le_pow_right₀ val_fld_2826 (by norm_num))

end Arithmetic2.AllDegreesForm
