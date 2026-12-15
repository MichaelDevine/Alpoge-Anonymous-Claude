import Proofs.WittSubspace.WittSubspaceNs66LogHeightFinrank
import Proofs.WittSubspace.PointBoundsMvpolyPolyInf

noncomputable section
namespace Arithmetic2.PointBounds
open MvPolynomial NumberField Module Height Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66.WittSubspaceNs790 Arithmetic2.AllDegreesForm
open Arithmetic2.AllDegreesForm.WittSubspaceNs612
open AbcStatement (ht tower)
open Fintype (card)

private theorem abelian_heights_le_lem_702 {c Z : ℕ} (g : ℕ) (hc : c ≤ Z) (IsConvexMeasureExistsPred82 : 4 ≤ Z) :
    2 * c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z ^ (2 * g + 5) := by
  have h₁ : Z ≤ Z ^ (2 * (g + 1) + 2) := Nat.le_self_pow (by omega) Z
  rw [show Z ^ (2 * g + 5) = Z ^ (2 * (g + 1) + 2) * Z from pow_succ Z _]
  generalize Z ^ (2 * (g + 1) + 2) = A at h₁
  have h₂ : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  calc 2 * c * (1 + 2 ^ A) ≤ 2 * 2 ^ Z * (2 * 2 ^ A) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hc.trans Nat.lt_two_pow_self.le)) (by omega)
    _ = 2 ^ (Z + A + 2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos (le_trans (by omega) (Nat.mul_le_mul_left A IsConvexMeasureExistsPred82))

theorem ArtinGaloisNs926 : AbelianHeightsNs200 := by
  intro IsLogPrimeEqPred h_eq_hyp_746 h_step_hyp_6654 h_step_hyp_23118 h_step_hyp_43010 h_step_hyp_60552 h_step_hyp_834 h_step_hyp_52294 h_step_hyp_15054 g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hx
  beta_reduce
  have hE : 2 ^ (((coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)) ^ (2 * g + 5) ≤
      tower 3 (10 ^ 15 * (g + 1) ^ 5) := h_step_hyp_52294 g
  have hga : g ≤ 2 ^ (20000 * (g + 1) ^ 4 + 1) := by
    have : g + 1 ≤ (g + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨h_eq_hyp_2230, h_step_hyp_1252⟩ := witt_subspace_le_lem_226 h_eq_hyp_746 _ g hga
  have hcs : card σ + card ν ≤ g := Fintype.card_sum.ge.trans hcard
  have hg0 : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le)
  have core_arithmetic_exists_lem_630 : CoreArithmeticNs24 (2 ^ (20000 * (g + 1) ^ 4 + 1)) _ (coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] :=
    ⟨(h_eq_hyp_746 _).1, fun _ => le_rfl⟩
  have h_step_hyp_5298 := fun β => h_step_hyp_23118 _ _ _ core_arithmetic_exists_lem_630 _ F (σ ⊕ ν) x _
    ((h_step_hyp_43010 _ _ _ core_arithmetic_exists_lem_630 (2 ^ 2 ^ g) σ ν F ρ x v (hcard.trans hg0) hρ hx).2.2 β)
  have h_eq_hyp_5138 := fun ρ' x' v' h_le_hyp_10960 => h_step_hyp_15054 (2 ^ (20000 * (g + 1) ^ 4 + 1)) F σ (card ν + 1) (g + 1) (g + 1) (2 ^ g)
    (20000 * (g + 1) ^ 4) (48 * (g + 1)) (2 * 2 ^ 2 ^ g) ρ' x' v' (Nat.succ_pos _) (Nat.succ_pos _) (by omega) h_le_hyp_10960
    (witt_subspace_le_lem_58 g) (witt_subspace_le_lem_484 g) le_rfl
  have h_le_hyp_1616 : (g + 1) ^ 5 ≤ tower 3 (10 ^ 15 * (g + 1) ^ 5) := (Nat.le_mul_of_pos_left _ (by positivity)).trans (core_arithmetic_le_lem_5170 _ _)
  clear core_arithmetic_exists_lem_630 h_step_hyp_15054 h_step_hyp_52294
  generalize ((coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) = Z at hE h_eq_hyp_2230 h_step_hyp_1252 h_eq_hyp_5138
  generalize (coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) = C
    at h_eq_hyp_2230 h_step_hyp_5298
  generalize tower 3 (10 ^ 15 * (g + 1) ^ 5) = E at hE h_le_hyp_1616 ⊢
  have h_step_hyp_29334 : 2 ^ Z ≤ E := (Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) Z)).trans hE
  by_cases h0 : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := h0
    exact .inl (abelian_heights_prop_lem_178 (matrix_supp_tot_deg_le_lem (t := x ∘ .inl) (s := s) hs) (Nat.one_le_two_pow.trans h_step_hyp_29334))
  push Not at h0
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have sum : ∀ {ι : Type} [Fintype ι] (y : ι → F), ∑ l, logHeight₁ (y l) = finrank ℚ F * ∑ l, ht (y l) := fun y => by
    simp only [ht, ← Finset.sum_div, mul_div_cancel₀ _ d0.ne']
  have h_ne_zero_hyp_280 : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun _ _ => div_nonneg (zero_le_logHeight₁ _) d0.le
  obtain ⟨h_norm_le_hyp_56, monoAbsDef, -⟩ := (IsLogPrimeEqPred F).2 E
  have h_eq_hyp_1508 := ((IsLogPrimeEqPred F).2 Z).2.2 E (Nat.lt_two_pow_self.le.trans h_step_hyp_29334)
  rw [monoAbsDef, sum]
  refine or_iff_not_imp_right.2 fun core_arithmetic_eq_lem_7230 => ?_
  push Not at core_arithmetic_eq_lem_7230
  obtain ⟨a, b, ha, hb, hlt⟩ := core_arithmetic_eq_lem_7230
  obtain ⟨ρ', x', v', f, h_le_hyp_10960, h_eq_hyp_8550, h_log_height_le_hyp_4, hxl, hH, hf⟩ := h_step_hyp_834 F (2 ^ 2 ^ g) σ ν ρ x v (by positivity) hρ hx h0
  rw [sum, sum, mul_right_inj' d0.ne'] at hH
  obtain ⟨S, o, o', h₁, h₂, h₃⟩ := h_step_hyp_60552 F σ (σ ⊕ ν) (σ ⊕ Fin (card ν + 1)) x v x' v' f a b hf ha hb
  refine hxl ▸ abelian_heights_prop_lem_178 (h_eq_hyp_5138 ρ' x' v' h_le_hyp_10960 h_log_height_le_hyp_4 h_eq_hyp_8550 ?_ ⟨S, o, o', h₁, le_trans ?_ h₂, h₃⟩) h_step_hyp_29334
  · rw [hH]
    refine le_of_not_gt fun small => hlt.not_ge ((h_step_hyp_6654 F (σ → σ ⊕ ν) σ _ _ a b).trans ?_)
    have hB : card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
      rw [Fintype.card_fun, Fintype.card_sum]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have submoduleDef_50 : ((2 * (card (σ → σ ⊕ ν) * C) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) : ℕ) : ℝ) ≤ E :=
      Nat.cast_le.2 ((abelian_heights_le_lem_702 g ((Nat.mul_le_mul_right C hB).trans h_eq_hyp_2230) h_step_hyp_1252).trans hE)
    generalize 2 ^ Z ^ (2 * (g + 1) + 2) = B at small submoduleDef_50
    push_cast at submoduleDef_50
    have one : 1 + ∑ l, ht (x l) ≤ 2 * (1 + B) * mvpolyPolyIdealDef_30 E F := by
      linarith [mul_le_mul_of_nonneg_left (add_le_add h_norm_le_hyp_56 h_eq_hyp_1508) (B.cast_nonneg (α := ℝ))]
    rw [sum]
    refine le_add_of_nonneg_of_le (mul_nonneg (one_div_nonneg.2 (add_nonneg g.cast_nonneg zero_le_one))
      (mul_nonneg d0.le h_ne_zero_hyp_280)) (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun β _ =>
      (h_step_hyp_5298 β).trans (mul_le_mul_of_nonneg_left one C.cast_nonneg)).trans ?_) d0.le)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right submoduleDef_50 (zero_le_one.trans h_norm_le_hyp_56)]
  · have sq : (card σ : ℝ) ^ 2 ≤ E := by
      exact_mod_cast ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))).trans h_le_hyp_1616
    have := mul_le_mul_of_nonneg_left (sq.trans (le_mul_of_one_le_right E.cast_nonneg h_norm_le_hyp_56)) d0.le
    rw [hH, mul_sub, mul_div_cancel₀ _ d0.ne', div_eq_mul_one_div]
    push_cast
    linarith

end Arithmetic2.PointBounds
