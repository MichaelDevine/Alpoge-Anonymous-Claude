import Proofs.NumberField.NumberFieldPlaceMvpolyEq13
import Proofs.NumberField.NumberFieldPlaceMvpoly37

noncomputable section
namespace aux_sym_5167.AuxNs395
open MvPolynomial NumberField Module Height aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391.AuxNs4605 aux_sym_5167.aux_sym_10058
open aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_4157 (ht aux_sym_8097)
open Fintype (card)

private theorem aux_le_lem_6454 {c Z : ℕ} (g : ℕ) (hc : c ≤ Z) (aux_sym_5944 : 4 ≤ Z) :
    2 * c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z ^ (2 * g + 5) := by
  have h₁ : Z ≤ Z ^ (2 * (g + 1) + 2) := Nat.le_self_pow (by omega) Z
  rw [show Z ^ (2 * g + 5) = Z ^ (2 * (g + 1) + 2) * Z from pow_succ Z _]
  generalize Z ^ (2 * (g + 1) + 2) = A at h₁
  have h₂ : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  calc 2 * c * (1 + 2 ^ A) ≤ 2 * 2 ^ Z * (2 * 2 ^ A) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hc.trans Nat.lt_two_pow_self.le)) (by omega)
    _ = 2 ^ (Z + A + 2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos (le_trans (by omega) (Nat.mul_le_mul_left A aux_sym_5944))

theorem AuxNs2192 : AuxNs2438 := by
  intro aux_sym_7170 h_step_4500 h_step_5812 h_step_20468 h_step_37986 h_step_53597 h_step_686 h_step_46287 h_step_13289 g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hx
  beta_reduce
  have hE : 2 ^ (((aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)) ^ (2 * g + 5) ≤
      aux_sym_8097 3 (10 ^ 15 * (g + 1) ^ 5) := h_step_46287 g
  have hga : g ≤ 2 ^ (20000 * (g + 1) ^ 4 + 1) := by
    have : g + 1 ≤ (g + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨h_step_12891, h_step_1067⟩ := aux_le_lem_1996 h_step_4500 _ g hga
  have hcs : card σ + card ν ≤ g := Fintype.card_sum.ge.trans hcard
  have hg0 : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le)
  have aux_sym_5024 : AuxNs57 (2 ^ (20000 * (g + 1) ^ 4 + 1)) _ (aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] :=
    ⟨(h_step_4500 _).1, fun _ => le_rfl⟩
  have h_step_4656 := fun β => h_step_20468 _ _ _ aux_sym_5024 _ F (σ ⊕ ν) x _
    ((h_step_37986 _ _ _ aux_sym_5024 (2 ^ 2 ^ g) σ ν F ρ x v (hcard.trans hg0) hρ hx).2.2 β)
  have h_step_29829 := fun ρ' x' v' h_step_39170 => h_step_13289 (2 ^ (20000 * (g + 1) ^ 4 + 1)) F σ (card ν + 1) (g + 1) (g + 1) (2 ^ g)
    (20000 * (g + 1) ^ 4) (48 * (g + 1)) (2 * 2 ^ 2 ^ g) ρ' x' v' (Nat.succ_pos _) (Nat.succ_pos _) (by omega) h_step_39170
    (aux_le_lem_665 g) (aux_le_lem_3953 g) le_rfl
  have h_step_6029 : (g + 1) ^ 5 ≤ aux_sym_8097 3 (10 ^ 15 * (g + 1) ^ 5) := (Nat.le_mul_of_pos_left _ (by positivity)).trans (aux_le_lem_8039 _ _)
  clear aux_sym_5024 h_step_13289 h_step_46287
  generalize ((aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) = Z at hE h_step_12891 h_step_1067 h_step_29829
  generalize (aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) = C
    at h_step_12891 h_step_4656
  generalize aux_sym_8097 3 (10 ^ 15 * (g + 1) ^ 5) = E at hE h_step_6029 ⊢
  have h_step_25909 : 2 ^ Z ≤ E := (Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) Z)).trans hE
  by_cases h0 : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := h0
    exact .inl (aux_lem_7501 (aux_lem_19194 (t := x ∘ .inl) (s := s) hs) (Nat.one_le_two_pow.trans h_step_25909))
  push Not at h0
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have sum : ∀ {ι : Type} [Fintype ι] (y : ι → F), ∑ l, logHeight₁ (y l) = finrank ℚ F * ∑ l, ht (y l) := fun y => by
    simp only [ht, ← Finset.sum_div, mul_div_cancel₀ _ d0.ne']
  have h_step_8519 : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun _ _ => div_nonneg (zero_le_logHeight₁ _) d0.le
  obtain ⟨h_step_17050, aux_sym_7575, -⟩ := (aux_sym_7170 F).2 E
  have h_step_8757 := ((aux_sym_7170 F).2 Z).2.2 E (Nat.lt_two_pow_self.le.trans h_step_25909)
  rw [aux_sym_7575, sum]
  refine or_iff_not_imp_right.2 fun aux_sym_3246 => ?_
  push Not at aux_sym_3246
  obtain ⟨a, b, ha, hb, hlt⟩ := aux_sym_3246
  obtain ⟨ρ', x', v', f, h_step_39170, h_step_48908, h_step_13186, hxl, hH, hf⟩ := h_step_686 F (2 ^ 2 ^ g) σ ν ρ x v (by positivity) hρ hx h0
  rw [sum, sum, mul_right_inj' d0.ne'] at hH
  obtain ⟨S, o, o', h₁, h₂, h₃⟩ := h_step_53597 F σ (σ ⊕ ν) (σ ⊕ Fin (card ν + 1)) x v x' v' f a b hf ha hb
  refine hxl ▸ aux_lem_7501 (h_step_29829 ρ' x' v' h_step_39170 h_step_13186 h_step_48908 ?_ ⟨S, o, o', h₁, le_trans ?_ h₂, h₃⟩) h_step_25909
  · rw [hH]
    refine le_of_not_gt fun small => hlt.not_ge ((h_step_5812 F (σ → σ ⊕ ν) σ _ _ a b).trans ?_)
    have hB : card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
      rw [Fintype.card_fun, Fintype.card_sum]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have aux_sym_1480 : ((2 * (card (σ → σ ⊕ ν) * C) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) : ℕ) : ℝ) ≤ E :=
      Nat.cast_le.2 ((aux_le_lem_6454 g ((Nat.mul_le_mul_right C hB).trans h_step_12891) h_step_1067).trans hE)
    generalize 2 ^ Z ^ (2 * (g + 1) + 2) = B at small aux_sym_1480
    push_cast at aux_sym_1480
    have one : 1 + ∑ l, ht (x l) ≤ 2 * (1 + B) * numberFieldFinrankLogDef_10 E F := by
      linarith [mul_le_mul_of_nonneg_left (add_le_add h_step_17050 h_step_8757) (B.cast_nonneg (α := ℝ))]
    rw [sum]
    refine le_add_of_nonneg_of_le (mul_nonneg (one_div_nonneg.2 (add_nonneg g.cast_nonneg zero_le_one))
      (mul_nonneg d0.le h_step_8519)) (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun β _ =>
      (h_step_4656 β).trans (mul_le_mul_of_nonneg_left one C.cast_nonneg)).trans ?_) d0.le)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right aux_sym_1480 (zero_le_one.trans h_step_17050)]
  · have sq : (card σ : ℝ) ^ 2 ≤ E := by
      exact_mod_cast ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))).trans h_step_6029
    have := mul_le_mul_of_nonneg_left (sq.trans (le_mul_of_one_le_right E.cast_nonneg h_step_17050)) d0.le
    rw [hH, mul_sub, mul_div_cancel₀ _ d0.ne', div_eq_mul_one_div]
    push_cast
    linarith

end aux_sym_5167.AuxNs395
