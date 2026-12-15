module

public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310

open AbcStatement NumberField Height MvPolynomial Module

private theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (h : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, ⟨IsPolyCoeffNatDegLePred6, hsum⟩, ht⟩ := h
  exact ⟨H, hH, ⟨IsPolyCoeffNatDegLePred6.trans he, hsum.trans (Nat.pow_le_pow_right two_pos he)⟩, ht⟩

private theorem artin_galois_le_lem_1256 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (n : ℕ) : n < G n :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (n + 2))) (hG.2 n)

private theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun n => (artin_galois_le_lem_1256 hG n).le) hij b

private theorem abelian_heights_le_lem_54 {G G' : ℕ → ℕ} (hL : Lift G G') {g d N : ℕ} (hN : N ≤ (g + 1) ^ g) :
    N * d * G (G g) * (1 + G (g + d)) ≤ G' (g + d) := by
  obtain ⟨hG, hG'⟩ := hL
  set b := g + d
  have hb := artin_galois_le_lem_1256 hG b
  have h_eq_hyp_696 := artin_galois_le_lem_1256 hG (G b)
  have hN' : N ≤ G (G b) := hN.trans <| (Nat.pow_le_pow_left (by omega) g).trans <|
    (Nat.pow_le_pow_right (by omega) (by omega)).trans <| (hG.2 b).trans h_eq_hyp_696.le
  have h_le_hyp_724 : G (G g) ≤ G (G b) := hG.1 (hG.1 (by omega))
  set c := G (G b)
  calc N * d * G (G g) * (1 + G b) ≤ c * c * c * c := by gcongr <;> omega
    _ ≤ (c + 2) ^ (c + 2) := by
      rw [show c * c * c * c = c ^ 4 by ring]
      exact (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G^[3] b := hG.2 c
    _ ≤ G' b := (combinatorics_graph_le_lem_1586 hG (by norm_num) b).trans        (hG' b)

theorem abelian_heights_eq_lem_878 : IsWittSubspaceEqPred562 := by
  intro h_mem_hyp_3848 G G' hL hQ hT hN g σ ν _ _ _ _ ρ hcard hρ F _ _ x v core_arithmetic_eq_lem_15176
  set D := 1 + Real.log |(discr F : ℝ)|
  have hD : 1 ≤ D := le_add_of_nonneg_right (Real.log_nonneg (by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this))
  have hsum : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  rcases le_or_gt ((G (g + finrank ℚ F) : ℝ) * D) (∑ l, ht (x l)) with h_eq_hyp_6070 | h_step_hyp_47216
  · by_cases h_step_hyp_43232 : IsMvpolyPolyLogHeightExistsPred58 g x v
    · have h_step_hyp_40434 : G g ≤ G' g := (combinatorics_graph_le_lem_1586 hL.1 (i := 1) (by norm_num) g).trans (hL.2 g)
      exact .inl (abelian_heights_prop_lem_178 h_step_hyp_40434 (hN g σ ν ρ hcard hρ F x v core_arithmetic_eq_lem_15176 h_step_hyp_43232 h_eq_hyp_6070))
    refine .inr fun a b ha hb => ?_
    have := not_lt.1 fun h => h_step_hyp_43232 ⟨a, b, ha, hb, h⟩
    have : (0 : ℝ) ≤ wittSubspaceDef_390 G' g (finrank ℚ F) * D := by positivity
    linarith
  refine .inr fun a b ha hb => ?_
  set d := finrank ℚ F
  have hd : (0 : ℝ) < d := by exact_mod_cast finrank_pos
  have h_step_hyp_5298 (I : σ → σ ⊕ ν) :
      logHeight₁ (matrixDetDef_4 x v I) ≤ d * (G (G g) * (1 + ∑ l, ht (x l))) := by
    have := hQ (G g) F (σ ⊕ ν) x _ ((hT g σ ν F ρ x v hcard hρ core_arithmetic_eq_lem_15176).2.2 I)
    rwa [ht, div_le_iff₀ hd, mul_comm] at this
  have h_card_hyp_132 : Fintype.card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      ((Fintype.card_le_of_embedding (Function.Embedding.inl)).trans hcard))
  have log_height_abs_le_lem : ((Fintype.card (σ → σ ⊕ ν) * d * G (G g) * (1 + G (g + d)) : ℕ) : ℝ) ≤
      wittSubspaceDef_390 G' g d := by exact_mod_cast abelian_heights_le_lem_54 hL h_card_hyp_132
  push_cast at log_height_abs_le_lem
  have matrix_linear_exists_lem_288 : 1 + ∑ l, ht (x l) ≤ (1 + G (g + d)) * D := by nlinarith
  calc infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b
      ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (matrixDetDef_4 x v I) := h_mem_hyp_3848 F _ σ _ _ a b
    _ ≤ Fintype.card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + ∑ l, ht (x l)))) := by
      refine (Finset.sum_le_sum fun I _ => h_step_hyp_5298 I).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ Fintype.card (σ → σ ⊕ ν) * (d * (G (G g) * ((1 + G (g + d)) * D))) := by gcongr
    _ ≤ wittSubspaceDef_390 G' g d * D := by nlinarith
    _ ≤ _ := by linarith

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
