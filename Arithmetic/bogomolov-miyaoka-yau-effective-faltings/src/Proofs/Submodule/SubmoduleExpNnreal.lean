import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_14542 : auxDef_10020 := by
  intro T hb h1 h2 h3 h4 h5 g
  refine ⟨7, 17, by norm_num, by norm_num, by decide, 26 * (g - 1), ?_⟩
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b h_step_42392 rfl r ν u ξ G q δ θ hδ hθ hξ hc ε hε
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = aux_sym_2928 Ω F - 1 := ⟨_, rfl⟩
  have g2 : 1 ≤ γ := by
    have : (2 : ℝ) ≤ aux_sym_2928 Ω F := by exact_mod_cast hg
    linarith
  obtain ⟨η, hη, e1⟩ : ∃ η > 0, ε = 28 * γ * η := ⟨ε / (28 * γ), by positivity, by field_simp⟩
  obtain ⟨κ, aux_sym_5270, aux_sym_5336, aux_sym_5555⟩ := aux_sym_3292.aux_lem_375 hB β (s := ⟨Real.exp (-(δ + η)), (Real.exp_pos _).le⟩)
    (s' := ⟨Real.exp (-δ), (Real.exp_pos _).le⟩) (Real.exp_lt_exp.mpr (by linarith))
  replace aux_sym_5336 : Real.exp (-(δ + η)) < β.1 κ := aux_sym_5336
  replace aux_sym_5555 : β.1 κ < Real.exp (-δ) := aux_sym_5555
  have aux_sym_3657 : β.1 κ ≤ 1 := by exact_mod_cast aux_sym_5555.le.trans (Real.exp_le_one_iff.mpr (by linarith))
  have aux_sym_9236 : aux_sym_6360 (β.1 κ) ≤ δ + η := neg_le.mp ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans aux_sym_5336)).mpr aux_sym_5336.le)
  have aux_sym_1352 : β.1 κ ≠ 0 := (map_ne_zero _).mpr aux_sym_5270
  have aux_sym_7933 : ∀ c : Ω, c ≠ 0 → β.1 c ≤ 1 → 0 ≤ aux_sym_6360 (β.1 c) := fun c c0 c1 =>
    aux_sym_1385 ▸ (iff_of_nnreal_lem_7 one_ne_zero ((map_ne_zero _).mpr c0)).mpr c1
  have sc := fun w (hw : w ∈ ({2, 7, 17, 30, 32} : Finset ℕ)) => h4 L Ω F t₀ hB X β hg s b h_step_42392 w _ (G w) δ κ
    (by simp at hw; omega) (by
      rw [Real.exp_neg] at aux_sym_5555
      exact (mul_le_mul_of_nonneg_right aux_sym_5555.le (Real.exp_pos _).le).trans_eq (inv_mul_cancel₀ (Real.exp_pos _).ne'))
    (hc.aux_sym_3679 w hw)
  obtain ⟨q', q0, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ : ∃ q' : Ω, q' ≠ 0 ∧ β.1 q' ≤ 1 ∧ β.1 q' ≤ β.1 q ∧ aux_sym_6360 (β.1 q') ≤ aux_sym_358 (aux_decl_53 β.1) q := by
    rcases le_total (β.1 q) 1 with h | h
    · exact ⟨q, hc.ne, h, le_rfl, le_max_right _ _⟩
    · exact ⟨1, one_ne_zero, by simp, by simpa, by simp [aux_sym_1385, aux_sym_358]⟩
  obtain ⟨C, rfl⟩ := T.aux_sym_6199.family L Ω F t₀ hB X
  obtain ⟨S₀, M₀, hM, -⟩ := T.aux_sym_6199.aux_sym_940 L Ω F t₀ hB hg C β
  have aux_sym_3452 := hb L Ω F t₀ hB C.X β S₀ M₀ hM.pre 2
  obtain ⟨S, M, P, μ, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726, aux_sym_8279⟩ := h1 L Ω F t₀ hB C.X β hg
    (.range fun j : Fin (dim (aux_sym_2928 Ω F) 2) => (if ν ≤ j then κ else q' * κ) • G 2 j) (by
      rintro _ ⟨j, rfl⟩
      have := (sc 2 (by simp)).1 j
      dsimp only
      split_ifs
      · exact this
      · exact mul_smul q' κ (G 2 j) ▸ aux_sym_3452.2.2.1 (aux_sym_9718 aux_sym_1323 (aux_mem_lem_519 this))) (Set.finite_range _) η hη
  have c0 : μ * κ ^ 4 ≠ 0 := mul_ne_zero p2 (pow_ne_zero _ aux_sym_5270)
  have c1 : aux_sym_6360 (β.1 (μ * κ ^ 4)) = aux_sym_6360 (β.1 μ) + 4 * aux_sym_6360 (β.1 κ) := by
    rw [map_mul, map_pow, aux_lem_10854 ((map_ne_zero _).mpr p2) (pow_ne_zero _ aux_sym_1352), aux_lem_27474]
    rfl
  have d1 := h3 L Ω F t₀ hB C.X β hg s b h_step_42392 r u ξ S M P (θ + aux_sym_6360 (β.1 (μ * κ ^ 4)))
    (by linarith [aux_sym_7933 μ p2 aux_sym_838, aux_sym_7933 κ aux_sym_5270 aux_sym_3657]) p1 hξ fun φ hφ a => by
    have := hc.op _ (h5 Ω F C.X β.1 _ ν G q q' κ μ φ aux_sym_3657 aux_sym_838 aux_sym_1492 sc (aux_sym_3452.2.2.2 30) ⟨hφ.1, hφ.2.1⟩ (aux_sym_8279 φ hφ)) a
    have c2 : (0 : ℝ) < β.1 (μ * κ ^ 4) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr c0))
    rw [← hξ a _ (Submodule.smul_mem _ _ hφ.1), map_smul, smul_eq_mul, map_mul, NNReal.coe_mul] at this
    rwa [Real.exp_add, aux_sym_6360, Real.exp_neg, Real.exp_log c2, le_mul_inv_iff₀ c2, mul_comm]
  have d2 := h2 L Ω F t₀ hB C.X β S M p1.model.pre P p1 _ (G 2) (fun j => if ν ≤ j then κ else q' * κ) κ aux_sym_5270 aux_sym_3657
    (fun j => ⟨by split_ifs <;> simp [aux_sym_5270, q0], by split_ifs <;> simp [aux_sym_3657, mul_le_one' aux_sym_1323 aux_sym_3657], aux_sym_7726 ⟨j, rfl⟩⟩)
    (sc 2 (by simp)).2
  have d3 : ∀ j : Fin (dim (aux_sym_2928 Ω F) 2), aux_sym_6360 (β.1 (if ν ≤ j then κ else q' * κ)) =
      aux_sym_6360 (β.1 κ) + if j < ν then aux_sym_6360 (β.1 q') else 0 := fun j => by
    by_cases h : ν ≤ j
    · rw [if_pos h, if_neg h.not_gt, add_zero]
    · rw [if_neg h, if_pos (not_le.mp h), map_mul, aux_lem_10854 ((map_ne_zero _).mpr q0) aux_sym_1352, add_comm]
  have aux_sym_5663 : ((Finset.univ.filter fun j : Fin (dim (aux_sym_2928 Ω F) 2) => j < ν).card : ℝ) ≤ ν := by
    exact_mod_cast (Finset.card_le_card_of_injOn (t := Finset.range ν) Fin.val (fun j hj => by simpa using hj)
      Fin.val_injective.injOn).trans_eq (Finset.card_range ν)
  have aux_sym_6133 : (dim (aux_sym_2928 Ω F) 2 : ℝ) = 3 * γ := by
    rw [dim, Nat.cast_mul, Nat.cast_sub (show 1 ≤ aux_sym_2928 Ω F by omega), hγ]
    norm_num
  simp only [d3, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, aux_sym_6133] at d2
  refine ⟨S, M, P, p1, ?_⟩
  have aux_sym_7310 := mul_le_mul aux_sym_5663 aux_sym_4257 (aux_sym_7933 q' q0 aux_sym_1323) (Nat.cast_nonneg ν)
  rw [show (2 * aux_sym_2928 Ω F - 2 : ℝ) = 2 * γ by linarith, ← hγ, e1]
  nlinarith [mul_le_mul_of_nonneg_left d1 (show 0 ≤ γ by linarith), mul_le_mul_of_nonneg_left aux_sym_9236 (show 0 ≤ γ by linarith),
    mul_le_mul_of_nonneg_left aux_sym_2364 (show 0 ≤ γ by linarith)]

end aux_sym_5167.AuxNs6225.Loc
