import Proofs.MatrixLinear.CombinatoricsGraphNsCoreArithmeticNs186

noncomputable section

namespace Arithmetic2.Parshin.CombinatoricsGraphNs

open Module

namespace MatrixLinearNs1598

lemma matrix_linear_le_lem_1066 (h T d μ η r : ℝ) (hd : 0 ≤ d) (hη : 0 < η)
    (hr : 3 ≤ r) (h_step_hyp_37794 : μ * r ≤ d) (hS : h * T ≤ (μ + η) * d) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have h3 : 3 * μ ≤ d := by
    rcases le_or_gt 0 μ with h0 | h0
    · nlinarith
    · linarith
  nlinarith [mul_le_mul_of_nonneg_right h3 hd, mul_nonneg hη.le hd]

lemma matrix_linear_le_lem_2154 (h T x d μ η : ℝ) (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1)
    (hμ : -η ≤ μ) (hx : h * x ≤ η ^ 2) (hS : h * (T - x) ≤ (μ + η) * (d - μ)) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have e1 : η * (-μ) ≤ η * η := mul_le_mul_of_nonneg_left (by linarith) hη.le
  have e2 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left h_le_hyp_6070 hη.le
  nlinarith [sq_nonneg (2 * d - 3 * μ), sq_nonneg μ]

lemma matrix_linear_le_lem_2378 (h x c2 u μ η : ℝ) (hh : 0 < h) (hη : 0 < η) (hμ : -η ≤ μ)
    (hu : u = μ * 2) (hdisc : h * (2 * x - c2) ≤ η) (hidx : h * c2 ≤ u ^ 2)
    (matrix_linear_eq_lem_8968 : 0 < c2 → 0 ≤ u → 3 * x ≤ c2) :
    h * x ≤ 4 * μ ^ 2 / 3 + η / 2 + 2 * η ^ 2 := by
  subst hu
  by_cases hc : 0 < c2
  · by_cases hu0 : 0 ≤ μ * 2
    · have := mul_le_mul_of_nonneg_left (matrix_linear_eq_lem_8968 hc hu0) hh.le
      nlinarith [sq_nonneg η]
    · have hμ0 : μ < 0 := by linarith
      have : μ ^ 2 ≤ η ^ 2 := by nlinarith
      nlinarith
  · have : h * c2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le (not_lt.mp hc)
    nlinarith [sq_nonneg μ, sq_nonneg η]

lemma matrix_linear_le_lem_948 (h T x d μ η : ℝ) (hd : 0 ≤ d) (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1)
    (hμ : -η ≤ μ) (h3 : 3 * μ ≤ d) (hx : h * x ≤ 4 * μ ^ 2 / 3 + η / 2 + 2 * η ^ 2)
    (hS : h * (T - x) ≤ (μ + η) * (d - 2 * μ)) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have e1 : η * (-μ) ≤ η * η := mul_le_mul_of_nonneg_left (by linarith) hη.le
  have e2 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left h_le_hyp_6070 hη.le
  have matrix_linear_eq_lem_9940 : 0 ≤ (d - μ) * (d - 2 * μ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hη.le hd]

lemma matrix_linear_le_lem_1672 (h T x d μ η : ℝ) (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1)
    (h3 : d < 3 * μ) (h2 : 2 * μ ≤ d) (hx : h * x ≤ 4 * μ ^ 2 / 3 + η / 2 + 2 * η ^ 2)
    (hS : h * (T - x) ≤ (d - 2 * μ) * (d - 2 * μ)) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have e2 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left h_le_hyp_6070 hη.le
  have matrix_linear_eq_lem_9940 : 0 ≤ (4 * μ - d) * (d - 2 * μ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hη.le (show 0 ≤ d by linarith)]

end MatrixLinearNs1598

theorem MatrixLinearNs1598 : WittSubspaceNs1038 := by
  intro hI hF hS hP K W N _ _ _ _ _ Z IsConvexMeasureExistsPred82
  have : Module.Finite K W := IsConvexMeasureExistsPred82.fin
  obtain ⟨he, hidx, hcone, -⟩ := hI K W N Z IsConvexMeasureExistsPred82
  have hh : 0 < Z.B Z.H Z.H := IsConvexMeasureExistsPred82.matrix_linear_eq_of_mvpoly_poly_lem_274.1
  have matrix_linear_eq_lem_5466 : ∀ A A' : Submodule K W,
      matrix_linear_le_lem_12 Z 0 A A' = Z.B Z.H (Z.c A') - Z.B Z.H (Z.c A) := by
    intro A A'; simp [matrix_linear_le_lem_12]
  have hd : 0 ≤ Z.B Z.H (Z.c ⊤) := by
    have := IsConvexMeasureExistsPred82.pos ⊥; rwa [IsConvexMeasureExistsPred82.bot.1, map_zero] at this
  by_cases htop : (⊤ : Submodule K W) = ⊥
  · rw [htop, IsConvexMeasureExistsPred82.bot.1, IsConvexMeasureExistsPred82.bot.2]; simp
  apply le_of_forall_pos_le_add
  intro ε hε
  have h_lt_hyp_486 : 0 < 3 * Z.B Z.H (Z.c ⊤) + 14 := by linarith
  obtain ⟨η, hη, h_le_hyp_6070, h_sum_le_hyp_80⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      η * (3 * Z.B Z.H (Z.c ⊤) + 14) ≤ ε := by
    refine ⟨min 1 (ε / (3 * Z.B Z.H (Z.c ⊤) + 14)), lt_min one_pos (div_pos hε h_lt_hyp_486),
      min_le_left _ _, ?_⟩
    have := min_le_right 1 (ε / (3 * Z.B Z.H (Z.c ⊤) + 14))
    rwa [le_div_iff₀ h_lt_hyp_486] at this
  suffices key : 3 * Z.ch ⊤ * Z.B Z.H Z.H ≤ Z.B Z.H (Z.c ⊤) ^ 2 +
      η * (3 * Z.B Z.H (Z.c ⊤) + 14) by linarith
  obtain ⟨A1, μ, hlt, h_step_hyp_27956, hμ, core_arithmetic_eq_lem_7230, h_step_hyp_28640, hdisc⟩ :=
    hF K W N Z IsConvexMeasureExistsPred82 ⊥ (fun e => htop e.symm) η hη
  have hrk : artinGaloisDef_56 (⊥ : Submodule K W) A1 = (finrank K A1 : ℝ) := by
    simp [artinGaloisDef_56, finrank_bot]
  rw [matrix_linear_eq_lem_5466, IsConvexMeasureExistsPred82.bot.1, map_zero, sub_zero, hrk] at h_step_hyp_27956
  simp only [matrix_linear_eq_lem_10600, hrk, IsConvexMeasureExistsPred82.bot.1, IsConvexMeasureExistsPred82.bot.2, sub_zero] at hdisc
  have hr0 : 0 < finrank K A1 := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [finrank_bot] at this
  have h_eq_hyp_7462 := IsConvexMeasureExistsPred82.pos A1
  have hidx1 : Z.B Z.H Z.H * Z.B (Z.c A1) (Z.c A1) ≤ Z.B Z.H (Z.c A1) ^ 2 := by
    have := hidx 0 le_rfl (Z.c A1)
    simp only [mul_zero, zero_mul, add_zero] at this
    exact this
  rcases (by omega : finrank K A1 = 1 ∨ finrank K A1 = 2 ∨ 3 ≤ finrank K A1)
    with hr | hr | hr
  ·
    rw [hr, Nat.cast_one, mul_one] at h_step_hyp_27956
    have core_arithmetic_exists_lem_630 := IsConvexMeasureExistsPred82.step ⊥ A1 bot_le (by rw [hrk, hr, Nat.cast_one])
    rw [IsConvexMeasureExistsPred82.bot.1, IsConvexMeasureExistsPred82.bot.2, sub_zero, sub_zero] at core_arithmetic_exists_lem_630
    have h_step_hyp_45128 := IsConvexMeasureExistsPred82.line A1 (Z.c A1) hr (by rw [sub_self]; exact IsConvexMeasureExistsPred82.zero)
    have hx : Z.B Z.H Z.H * Z.ch A1 ≤ η ^ 2 := by
      rw [core_arithmetic_exists_lem_630]
      by_cases hc : Z.B (Z.c A1) (Z.c A1) ≤ 0
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hh.le hc, sq_nonneg η]
      · replace hc := not_le.mp hc
        have hf : Z.B Z.f (Z.c A1) ≤ 0 := by
          by_contra hf; replace hf := not_le.mp hf; exact absurd (h_step_hyp_45128 hf) (not_le.mpr hc)
        have hu : Z.B Z.H (Z.c A1) < 0 := by
          by_contra hu; replace hu := not_lt.mp hu
          have := hcone Z.H (Z.c A1) hh he hc hu; linarith
        nlinarith
    have hs1 := hS K W N Z IsConvexMeasureExistsPred82 A1 (μ + η) h_step_hyp_28640
    rw [matrix_linear_eq_lem_5466, h_step_hyp_27956] at hs1
    exact MatrixLinearNs1598.matrix_linear_le_lem_2154 _ _ _ _ μ η hη h_le_hyp_6070 hμ hx hs1
  ·
    rw [hr, Nat.cast_ofNat] at h_step_hyp_27956 hdisc
    have hx := MatrixLinearNs1598.matrix_linear_le_lem_2378 _ _ _ _ μ η hh hη hμ h_step_hyp_27956 hdisc hidx1
      (hP K W N Z IsConvexMeasureExistsPred82 A1 hr)
    by_cases h3 : 3 * μ ≤ Z.B Z.H (Z.c ⊤)
    · have hs1 := hS K W N Z IsConvexMeasureExistsPred82 A1 (μ + η) h_step_hyp_28640
      rw [matrix_linear_eq_lem_5466, h_step_hyp_27956, mul_comm μ 2] at hs1
      exact MatrixLinearNs1598.matrix_linear_le_lem_948 _ _ _ _ μ η hd hη h_le_hyp_6070 hμ h3 hx hs1
    · replace h3 := not_le.mp h3
      have h2 : 2 * μ ≤ Z.B Z.H (Z.c ⊤) := by linarith
      have hyp : ∀ A'', A1 ≤ A'' →
          matrix_linear_le_lem_12 Z 0 A1 A'' ≤ (Z.B Z.H (Z.c ⊤) - 2 * μ) * artinGaloisDef_56 A1 A'' := by
        intro A'' h_step_hyp_55504
        rw [matrix_linear_eq_lem_5466]
        rcases eq_or_lt_of_le h_step_hyp_55504 with heq | hlt'
        · subst heq; simp [artinGaloisDef_56]
        · have h_finrank_submodule_eq_hyp_4 := Submodule.finrank_lt_finrank_of_lt hlt'
          have h1 : 1 ≤ artinGaloisDef_56 A1 A'' := by
            unfold artinGaloisDef_56
            have : (finrank K A1 : ℝ) + 1 ≤ finrank K A'' := by exact_mod_cast h_finrank_submodule_eq_hyp_4
            linarith
          have := IsConvexMeasureExistsPred82.pos A''
          nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]
      have hs1 := hS K W N Z IsConvexMeasureExistsPred82 A1 _ hyp
      rw [matrix_linear_eq_lem_5466, h_step_hyp_27956, mul_comm μ 2] at hs1
      exact MatrixLinearNs1598.matrix_linear_le_lem_1672 _ _ _ _ μ η hη h_le_hyp_6070 h3 h2 hx hs1
  ·
    have hs1 := hS K W N Z IsConvexMeasureExistsPred82 ⊥ (μ + η) core_arithmetic_eq_lem_7230
    rw [matrix_linear_eq_lem_5466, IsConvexMeasureExistsPred82.bot.1, IsConvexMeasureExistsPred82.bot.2, map_zero, sub_zero, sub_zero] at hs1
    have hr' : (3 : ℝ) ≤ finrank K A1 := by exact_mod_cast hr
    exact MatrixLinearNs1598.matrix_linear_le_lem_1066 _ _ _ μ η _ hd hη hr' (h_step_hyp_27956 ▸ h_eq_hyp_7462) hs1

end Arithmetic2.Parshin.CombinatoricsGraphNs
