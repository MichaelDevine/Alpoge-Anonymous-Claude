module

public import Proofs.NumberField.NumberFieldPlaceMvpoly14

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946

open aux_sym_4157 NumberField Height MvPolynomial Module

private theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (h : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, ⟨aux_sym_8921, hsum⟩, ht⟩ := h
  exact ⟨H, hH, ⟨aux_sym_8921.trans he, hsum.trans (Nat.pow_le_pow_right two_pos he)⟩, ht⟩

private theorem aux_sym_3933 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (n : ℕ) : n < G n :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (n + 2))) (hG.2 n)

private theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun n => (aux_sym_3933 hG n).le) hij b

private theorem aux_le_lem_514 {G G' : ℕ → ℕ} (hL : Lift G G') {g d N : ℕ} (hN : N ≤ (g + 1) ^ g) :
    N * d * G (G g) * (1 + G (g + d)) ≤ G' (g + d) := by
  obtain ⟨hG, hG'⟩ := hL
  set b := g + d
  have hb := aux_sym_3933 hG b
  have h_step_4260 := aux_sym_3933 hG (G b)
  have hN' : N ≤ G (G b) := hN.trans <| (Nat.pow_le_pow_left (by omega) g).trans <|
    (Nat.pow_le_pow_right (by omega) (by omega)).trans <| (hG.2 b).trans h_step_4260.le
  have h_step_2695 : G (G g) ≤ G (G b) := hG.1 (hG.1 (by omega))
  set c := G (G b)
  calc N * d * G (G g) * (1 + G b) ≤ c * c * c * c := by gcongr <;> omega
    _ ≤ (c + 2) ^ (c + 2) := by
      rw [show c * c * c * c = c ^ 4 by ring]
      exact (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G^[3] b := hG.2 c
    _ ≤ G' b := (aux_le_lem_5421 hG (by norm_num) b).trans        (hG' b)

theorem aux_lem_8846 : auxDef_4750 := by
  intro h_step_49295 G G' hL hQ hT hN g σ ν _ _ _ _ ρ hcard hρ F _ _ x v aux_sym_6589
  set D := 1 + Real.log |(discr F : ℝ)|
  have hD : 1 ≤ D := le_add_of_nonneg_right (Real.log_nonneg (by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this))
  have hsum : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  rcases le_or_gt ((G (g + finrank ℚ F) : ℝ) * D) (∑ l, ht (x l)) with h_step_34892 | h_step_41736
  · by_cases h_step_38176 : numberFieldDef_210 g x v
    · have h_step_35702 : G g ≤ G' g := (aux_le_lem_5421 hL.1 (i := 1) (by norm_num) g).trans (hL.2 g)
      exact .inl (aux_lem_7501 h_step_35702 (hN g σ ν ρ hcard hρ F x v aux_sym_6589 h_step_38176 h_step_34892))
    refine .inr fun a b ha hb => ?_
    have := not_lt.1 fun h => h_step_38176 ⟨a, b, ha, hb, h⟩
    have : (0 : ℝ) ≤ auxDef_4561 G' g (finrank ℚ F) * D := by positivity
    linarith
  refine .inr fun a b ha hb => ?_
  set d := finrank ℚ F
  have hd : (0 : ℝ) < d := by exact_mod_cast finrank_pos
  have h_step_4656 (I : σ → σ ⊕ ν) :
      logHeight₁ (matrixDetDef_2 x v I) ≤ d * (G (G g) * (1 + ∑ l, ht (x l))) := by
    have := hQ (G g) F (σ ⊕ ν) x _ ((hT g σ ν F ρ x v hcard hρ aux_sym_6589).2.2 I)
    rwa [ht, div_le_iff₀ hd, mul_comm] at this
  have h_step_40890 : Fintype.card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      ((Fintype.card_le_of_embedding (Function.Embedding.inl)).trans hcard))
  have aux_sym_1276 : ((Fintype.card (σ → σ ⊕ ν) * d * G (G g) * (1 + G (g + d)) : ℕ) : ℝ) ≤
      auxDef_4561 G' g d := by exact_mod_cast aux_le_lem_514 hL h_step_40890
  push_cast at aux_sym_1276
  have aux_sym_2202 : 1 + ∑ l, ht (x l) ≤ (1 + G (g + d)) * D := by nlinarith
  calc aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b
      ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (matrixDetDef_2 x v I) := h_step_49295 F _ σ _ _ a b
    _ ≤ Fintype.card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + ∑ l, ht (x l)))) := by
      refine (Finset.sum_le_sum fun I _ => h_step_4656 I).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ Fintype.card (σ → σ ⊕ ν) * (d * (G (G g) * ((1 + G (g + d)) * D))) := by gcongr
    _ ≤ auxDef_4561 G' g d * D := by nlinarith
    _ ≤ _ := by linarith

end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
