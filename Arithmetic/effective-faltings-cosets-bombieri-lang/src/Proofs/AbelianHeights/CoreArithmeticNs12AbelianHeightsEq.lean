import Proofs.AbelianHeights.CoreArithmeticNs12ZmodZmod22

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs12

open NumberField Height MvPolynomial Module

namespace AbelianHeightsNs182

theorem abelian_heights_eq_zero_of_mvpoly_poly_lem_6 {F : Type} [Field F] {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : G.IsHomogeneous 0) (hz : eval z G = 0) : G = 0 := by
  by_contra h
  have h0 : G = C (G.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (hG.totalDegree h)
  rw [h0, eval_C] at hz
  exact h (h0.trans (by rw [hz, map_zero]))

theorem finrank_lt_lem {F : Type} [Field F] {N : ℕ} {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    {z : Fin 3 → F} (hG : G.IsHomogeneous N) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : IsDerivMvpolyPolyExistsPred Λ G) (hz : eval z G = 0) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · have h0 := abelian_heights_eq_zero_of_mvpoly_poly_lem_6 hG hz
    obtain ⟨c, hc, -⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_560 (fun _ => 1) (by intro h; simpa using congrFun h 0) (by simp [h0])
    simp [h0] at hc
  · exact h

theorem abelian_heights_eq_lem_820 {F : Type} (z : Fin 3 → F) (y : Fin 1 → Fin 3 → F) :
    (Fin.cons z y : Fin 2 → Fin 3 → F) = ![z, y 0] := by
  ext i : 1
  fin_cases i <;> rfl

theorem abelian_heights_le_lem_218 {q m m' : ℕ} (h : m ≤ m') : abelianHeightsDef_808 q m ≤ abelianHeightsDef_808 q m' := by
  unfold abelianHeightsDef_808 IsFinrankNeZeroPred
  gcongr

theorem card_le_of_zmod_lem_32 {F : Type} [Field F] [NumberField F] {N : ℕ} {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    (hN : 0 < N)
    (h_step_hyp_40776 : coeffHeight (zmodZmodDef_22 Λ G) ≤ coeffHeight (fun _ : Unit => G) + finrank ℚ F * Real.log N) :
    (abelianHeightsDef_808 3 (N - 1 + Λ.card) : ℝ) * (coeffHeight (zmodZmodDef_22 Λ G) + finrank ℚ F) ≤
      ((abelianHeightsDef_808 3 (N + 2) * (N + 1) : ℕ) : ℝ) * (coeffHeight (fun _ : Unit => G) + finrank ℚ F) := by
  have hh : 0 ≤ coeffHeight (fun _ : Unit => G) := logHeight_nonneg _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have diff_on_diff_exists_lem_8 : Real.log N ≤ N := by linarith [Real.log_le_sub_one_of_pos hN']
  have hcard : N - 1 + Λ.card ≤ N + 2 := by
    have := Λ.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  have hm : (abelianHeightsDef_808 3 (N - 1 + Λ.card) : ℝ) ≤ abelianHeightsDef_808 3 (N + 2) := by exact_mod_cast abelian_heights_le_lem_218 hcard
  have h1 : coeffHeight (zmodZmodDef_22 Λ G) + finrank ℚ F ≤
      (N + 1) * (coeffHeight (fun _ : Unit => G) + finrank ℚ F) := by
    have : (finrank ℚ F : ℝ) * Real.log N ≤ finrank ℚ F * N := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hd
    nlinarith [mul_nonneg hN'.le hh]
  calc (abelianHeightsDef_808 3 (N - 1 + Λ.card) : ℝ) * (coeffHeight (zmodZmodDef_22 Λ G) + finrank ℚ F)
      ≤ abelianHeightsDef_808 3 (N - 1 + Λ.card) * ((N + 1) * (coeffHeight (fun _ : Unit => G) + finrank ℚ F)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ ≤ abelianHeightsDef_808 3 (N + 2) * ((N + 1) * (coeffHeight (fun _ : Unit => G) + finrank ℚ F)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
    _ = ((abelianHeightsDef_808 3 (N + 2) * (N + 1) : ℕ) : ℝ) * (coeffHeight (fun _ : Unit => G) + finrank ℚ F) := by
        push_cast
        ring

end AbelianHeightsNs182

open AbelianHeightsNs182 in
theorem abelian_heights_lt_lem_74 : AbelianHeightsNs182 := by
  intro h_step_hyp_26678 h_step_hyp_11368 h_step_hyp_45444 h_step_hyp_8068 h_step_hyp_33766 hCoeff N F _ _ Λ G z q y hG polynomial_rings_eq_of_mvpoly_poly_lem_560 hΛ hz hq htan hli
  have hN : 0 < N := finrank_lt_lem hG polynomial_rings_eq_of_mvpoly_poly_lem_560 hz
  obtain rfl : q = 1 := le_antisymm (h_step_hyp_11368 N F Λ G z q y hG polynomial_rings_eq_of_mvpoly_poly_lem_560 hz htan hli) hq
  refine ⟨rfl, ?_⟩
  have hy : y = fun _ => y 0 := funext fun j => congrArg y (Subsingleton.elim j 0)
  have h_step_hyp_18170 : LinearIndependent F ![z, y 0] := by rwa [abelian_heights_eq_lem_820] at hli
  obtain ⟨c, hc, hzy⟩ := h_step_hyp_45444 N F Λ G z (y 0) hG polynomial_rings_eq_of_mvpoly_poly_lem_560 hz (htan 0) h_step_hyp_18170
  have zmodDef_48 := h_step_hyp_33766 F Λ G z (y 0) c hc hΛ hzy
  rw [← hy] at zmodDef_48
  obtain ⟨hhom, h_supp_mem_hyp_54⟩ := h_step_hyp_8068 N F Λ G hN hG polynomial_rings_eq_of_mvpoly_poly_lem_560
  have mvpoly_poly_coeff_eq_lem_106 := h_step_hyp_26678 3 (N - 1 + Λ.card) (Fin 3 × Fin 3) F (zmodZmodDef_22 Λ G) hhom h_supp_mem_hyp_54 z
  have hcast : ((N - 1 + Λ.card : ℕ) : ℝ) = (N : ℝ) - 1 + Λ.card := by
    rw [Nat.cast_add, Nat.cast_sub hN, Nat.cast_one]
  rw [hcast] at mvpoly_poly_coeff_eq_lem_106
  linarith [card_le_of_zmod_lem_32 hN (hCoeff N F Λ G hN hG)]

end Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs12
