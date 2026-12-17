import Proofs.NumberField.NumberFieldMvpolyFinrank110

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs36

open NumberField Height MvPolynomial Module

namespace AuxNs2129

theorem eq_zero_of_mvpoly_eval_lem_6 {F : Type} [Field F] {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : G.IsHomogeneous 0) (hz : eval z G = 0) : G = 0 := by
  by_contra h
  have h0 : G = C (G.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (hG.totalDegree h)
  rw [h0, eval_C] at hz
  exact h (h0.trans (by rw [hz, map_zero]))

theorem aux_lt_lem_2 {F : Type} [Field F] {N : ℕ} {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    {z : Fin 3 → F} (hG : G.IsHomogeneous N) (aux_sym_4595 : mvpolyFinsetAevalDef_11 Λ G) (hz : eval z G = 0) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · have h0 := eq_zero_of_mvpoly_eval_lem_6 hG hz
    obtain ⟨c, hc, -⟩ := aux_sym_4595 (fun _ => 1) (by intro h; simpa using congrFun h 0) (by simp [h0])
    simp [h0] at hc
  · exact h

theorem aux_eq_lem_4308 {F : Type} (z : Fin 3 → F) (y : Fin 1 → Fin 3 → F) :
    (Fin.cons z y : Fin 2 → Fin 3 → F) = ![z, y 0] := by
  ext i : 1
  fin_cases i <;> rfl

theorem aux_le_lem_1680 {q m m' : ℕ} (h : m ≤ m') : auxDef_13330 q m ≤ auxDef_13330 q m' := by
  unfold auxDef_13330 auxDef_743
  gcongr

theorem card_le_of_finset_lem_60 {F : Type} [Field F] [NumberField F] {N : ℕ} {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    (hN : 0 < N)
    (h_step_36023 : aux_decl_970 (auxDef_618 Λ G) ≤ aux_decl_970 (fun _ : Unit => G) + finrank ℚ F * Real.log N) :
    (auxDef_13330 3 (N - 1 + Λ.card) : ℝ) * (aux_decl_970 (auxDef_618 Λ G) + finrank ℚ F) ≤
      ((auxDef_13330 3 (N + 2) * (N + 1) : ℕ) : ℝ) * (aux_decl_970 (fun _ : Unit => G) + finrank ℚ F) := by
  have hh : 0 ≤ aux_decl_970 (fun _ : Unit => G) := logHeight_nonneg _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have aux_sym_5417 : Real.log N ≤ N := by linarith [Real.log_le_sub_one_of_pos hN']
  have hcard : N - 1 + Λ.card ≤ N + 2 := by
    have := Λ.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  have hm : (auxDef_13330 3 (N - 1 + Λ.card) : ℝ) ≤ auxDef_13330 3 (N + 2) := by exact_mod_cast aux_le_lem_1680 hcard
  have h1 : aux_decl_970 (auxDef_618 Λ G) + finrank ℚ F ≤
      (N + 1) * (aux_decl_970 (fun _ : Unit => G) + finrank ℚ F) := by
    have : (finrank ℚ F : ℝ) * Real.log N ≤ finrank ℚ F * N := mul_le_mul_of_nonneg_left aux_sym_5417 hd
    nlinarith [mul_nonneg hN'.le hh]
  calc (auxDef_13330 3 (N - 1 + Λ.card) : ℝ) * (aux_decl_970 (auxDef_618 Λ G) + finrank ℚ F)
      ≤ auxDef_13330 3 (N - 1 + Λ.card) * ((N + 1) * (aux_decl_970 (fun _ : Unit => G) + finrank ℚ F)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ ≤ auxDef_13330 3 (N + 2) * ((N + 1) * (aux_decl_970 (fun _ : Unit => G) + finrank ℚ F)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
    _ = ((auxDef_13330 3 (N + 2) * (N + 1) : ℕ) : ℝ) * (aux_decl_970 (fun _ : Unit => G) + finrank ℚ F) := by
        push_cast
        ring

end AuxNs2129

open AuxNs2129 in
theorem aux_lem_15910 : AuxNs2129 := by
  intro h_step_23605 h_step_9985 h_step_40110 h_step_7093 h_step_29745 hCoeff N F _ _ Λ G z q y hG aux_sym_4595 hΛ hz hq htan hli
  have hN : 0 < N := aux_lt_lem_2 hG aux_sym_4595 hz
  obtain rfl : q = 1 := le_antisymm (h_step_9985 N F Λ G z q y hG aux_sym_4595 hz htan hli) hq
  refine ⟨rfl, ?_⟩
  have hy : y = fun _ => y 0 := funext fun j => congrArg y (Subsingleton.elim j 0)
  have h_step_16059 : LinearIndependent F ![z, y 0] := by rwa [aux_eq_lem_4308] at hli
  obtain ⟨c, hc, hzy⟩ := h_step_40110 N F Λ G z (y 0) hG aux_sym_4595 hz (htan 0) h_step_16059
  have aux_sym_1515 := h_step_29745 F Λ G z (y 0) c hc hΛ hzy
  rw [← hy] at aux_sym_1515
  obtain ⟨hhom, h_step_31574⟩ := h_step_7093 N F Λ G hN hG aux_sym_4595
  have aux_sym_5060 := h_step_23605 3 (N - 1 + Λ.card) (Fin 3 × Fin 3) F (auxDef_618 Λ G) hhom h_step_31574 z
  have hcast : ((N - 1 + Λ.card : ℕ) : ℝ) = (N : ℝ) - 1 + Λ.card := by
    rw [Nat.cast_add, Nat.cast_sub hN, Nat.cast_one]
  rw [hcast] at aux_sym_5060
  linarith [card_le_of_finset_lem_60 hN (hCoeff N F Λ G hN hG)]

end aux_sym_5167.AuxNs409.AuxNs36
