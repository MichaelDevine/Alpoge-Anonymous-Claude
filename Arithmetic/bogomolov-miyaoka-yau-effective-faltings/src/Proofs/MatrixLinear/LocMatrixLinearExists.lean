import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem matrix_linear_exists_lem_650 : IsMatrixLinearEqPred1380 := by
  intro T hb h1 h2 h3 h4 h5 g
  refine ⟨7, 17, by norm_num, by norm_num, by decide, 26 * (g - 1), ?_⟩
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b h_step_hyp_47926 rfl r ν u ξ G q δ θ hδ hθ hξ hc ε hε
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = genus Ω F - 1 := ⟨_, rfl⟩
  have g2 : 1 ≤ γ := by
    have : (2 : ℝ) ≤ genus Ω F := by exact_mod_cast hg
    linarith
  obtain ⟨η, hη, e1⟩ : ∃ η > 0, ε = 28 * γ * η := ⟨ε / (28 * γ), by positivity, by field_simp⟩
  obtain ⟨κ, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ArtinGaloisDefsNs6.cont_abs_le_of_closed_lem hB β (s := ⟨Real.exp (-(δ + η)), (Real.exp_pos _).le⟩)
    (s' := ⟨Real.exp (-δ), (Real.exp_pos _).le⟩) (Real.exp_lt_exp.mpr (by linarith))
  replace linear_recurrence_eq_lem_486 : Real.exp (-(δ + η)) < β.1 κ := linear_recurrence_eq_lem_486
  replace linear_recurrence_eq_lem_500 : β.1 κ < Real.exp (-δ) := linear_recurrence_eq_lem_500
  have linear_recurrence_eq_lem_320 : β.1 κ ≤ 1 := by exact_mod_cast linear_recurrence_eq_lem_500.le.trans (Real.exp_le_one_iff.mpr (by linarith))
  have linear_recurrence_eq_lem_844 : matrixLinearDef_900 (β.1 κ) ≤ δ + η := neg_le.mp ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans linear_recurrence_eq_lem_486)).mpr linear_recurrence_eq_lem_486.le)
  have coreArithmeticDef_352 : β.1 κ ≠ 0 := (map_ne_zero _).mpr linear_recurrence_eq_lem_476
  have convexMeasureDef_642 : ∀ c : Ω, c ≠ 0 → β.1 c ≤ 1 → 0 ≤ matrixLinearDef_900 (β.1 c) := fun c c0 c1 =>
    matrix_linear_eq_zero_lem_146 ▸ (log_iff_lem_6 one_ne_zero ((map_ne_zero _).mpr c0)).mpr c1
  have sc := fun w (hw : w ∈ ({2, 7, 17, 30, 32} : Finset ℕ)) => h4 L Ω F t₀ hB X β hg s b h_step_hyp_47926 w _ (G w) δ κ
    (by simp at hw; omega) (by
      rw [Real.exp_neg] at linear_recurrence_eq_lem_500
      exact (mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_500.le (Real.exp_pos _).le).trans_eq (inv_mul_cancel₀ (Real.exp_pos _).ne'))
    (hc.sum_ne_zero_of_abs_lem w hw)
  obtain ⟨q', q0, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ : ∃ q' : Ω, q' ≠ 0 ∧ β.1 q' ≤ 1 ∧ β.1 q' ≤ β.1 q ∧ matrixLinearDef_900 (β.1 q') ≤ tau_2 (matrix_linear_le_lem_4 β.1) q := by
    rcases le_total (β.1 q) 1 with h | h
    · exact ⟨q, hc.ne, h, le_rfl, le_max_right _ _⟩
    · exact ⟨1, one_ne_zero, by simp, by simpa, by simp [matrix_linear_eq_zero_lem_146, tau_2]⟩
  obtain ⟨C, rfl⟩ := T.matrix_linear_eq_lem_7804.family L Ω F t₀ hB X
  obtain ⟨S₀, M₀, hM, -⟩ := T.matrix_linear_eq_lem_7804.schemes_curves_eq_lem_248 L Ω F t₀ hB hg C β
  have matrixLinearDef_486 := hb L Ω F t₀ hB C.X β S₀ M₀ hM.pre 2
  obtain ⟨S, M, P, μ, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, matrix_linear_eq_lem_10522⟩ := h1 L Ω F t₀ hB C.X β hg
    (.range fun j : Fin (dim (genus Ω F) 2) => (if ν ≤ j then κ else q' * κ) • G 2 j) (by
      rintro _ ⟨j, rfl⟩
      have := (sc 2 (by simp)).1 j
      dsimp only
      split_ifs
      · exact this
      · exact mul_smul q' κ (G 2 j) ▸ matrixLinearDef_486.2.2.1 (convex_measure_eq_of_zmod_lem_578 witt_subspace_eq_lem_336 (submodule_mem_lem_82 this))) (Set.finite_range _) η hη
  have c0 : μ * κ ^ 4 ≠ 0 := mul_ne_zero p2 (pow_ne_zero _ linear_recurrence_eq_lem_476)
  have c1 : matrixLinearDef_900 (β.1 (μ * κ ^ 4)) = matrixLinearDef_900 (β.1 μ) + 4 * matrixLinearDef_900 (β.1 κ) := by
    rw [map_mul, map_pow, artin_galois_le_lem_1172 ((map_ne_zero _).mpr p2) (pow_ne_zero _ coreArithmeticDef_352), card_eq_lem_550]
    rfl
  have d1 := h3 L Ω F t₀ hB C.X β hg s b h_step_hyp_47926 r u ξ S M P (θ + matrixLinearDef_900 (β.1 (μ * κ ^ 4)))
    (by linarith [convexMeasureDef_642 μ p2 core_arithmetic_ne_zero_lem_70, convexMeasureDef_642 κ linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_320]) p1 hξ fun φ hφ a => by
    have := hc.op _ (h5 Ω F C.X β.1 _ ν G q q' κ μ φ linear_recurrence_eq_lem_320 core_arithmetic_ne_zero_lem_70 core_arithmetic_exists_lem_182 sc (matrixLinearDef_486.2.2.2 30) ⟨hφ.1, hφ.2.1⟩ (matrix_linear_eq_lem_10522 φ hφ)) a
    have c2 : (0 : ℝ) < β.1 (μ * κ ^ 4) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr c0))
    rw [← hξ a _ (Submodule.smul_mem _ _ hφ.1), map_smul, smul_eq_mul, map_mul, NNReal.coe_mul] at this
    rwa [Real.exp_add, matrixLinearDef_900, Real.exp_neg, Real.exp_log c2, le_mul_inv_iff₀ c2, mul_comm]
  have d2 := h2 L Ω F t₀ hB C.X β S M p1.model.pre P p1 _ (G 2) (fun j => if ν ≤ j then κ else q' * κ) κ linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_320
    (fun j => ⟨by split_ifs <;> simp [linear_recurrence_eq_lem_476, q0], by split_ifs <;> simp [linear_recurrence_eq_lem_320, mul_le_one' witt_subspace_eq_lem_336 linear_recurrence_eq_lem_320], core_arithmetic_iff_lem_736 ⟨j, rfl⟩⟩)
    (sc 2 (by simp)).2
  have d3 : ∀ j : Fin (dim (genus Ω F) 2), matrixLinearDef_900 (β.1 (if ν ≤ j then κ else q' * κ)) =
      matrixLinearDef_900 (β.1 κ) + if j < ν then matrixLinearDef_900 (β.1 q') else 0 := fun j => by
    by_cases h : ν ≤ j
    · rw [if_pos h, if_neg h.not_gt, add_zero]
    · rw [if_neg h, if_pos (not_le.mp h), map_mul, artin_galois_le_lem_1172 ((map_ne_zero _).mpr q0) coreArithmeticDef_352, add_comm]
  have core_arithmetic_le_lem_3474 : ((Finset.univ.filter fun j : Fin (dim (genus Ω F) 2) => j < ν).card : ℝ) ≤ ν := by
    exact_mod_cast (Finset.card_le_card_of_injOn (t := Finset.range ν) Fin.val (fun j hj => by simpa using hj)
      Fin.val_injective.injOn).trans_eq (Finset.card_range ν)
  have combinatorics_graph_eq_lem_3330 : (dim (genus Ω F) 2 : ℝ) = 3 * γ := by
    rw [dim, Nat.cast_mul, Nat.cast_sub (show 1 ≤ genus Ω F by omega), hγ]
    norm_num
  simp only [d3, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, combinatorics_graph_eq_lem_3330] at d2
  refine ⟨S, M, P, p1, ?_⟩
  have matrix_eq_zero_lem_198 := mul_le_mul core_arithmetic_le_lem_3474 matrix_linear_ne_zero_lem_334 (convexMeasureDef_642 q' q0 witt_subspace_eq_lem_336) (Nat.cast_nonneg ν)
  rw [show (2 * genus Ω F - 2 : ℝ) = 2 * γ by linarith, ← hγ, e1]
  nlinarith [mul_le_mul_of_nonneg_left d1 (show 0 ≤ γ by linarith), mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_844 (show 0 ≤ γ by linarith),
    mul_le_mul_of_nonneg_left matrix_linear_le_lem_512 (show 0 ≤ γ by linarith)]

end Arithmetic2.Parshin.Loc
