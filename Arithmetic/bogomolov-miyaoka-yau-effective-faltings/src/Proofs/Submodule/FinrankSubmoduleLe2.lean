import Proofs.Submodule.FinrankSubmoduleSum

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_25

open Module

namespace AuxNs3944

lemma aux_le_lem_4585 (h T d μ η r : ℝ) (hd : 0 ≤ d) (hη : 0 < η)
    (hr : 3 ≤ r) (h_step_33373 : μ * r ≤ d) (hS : h * T ≤ (μ + η) * d) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have h3 : 3 * μ ≤ d := by
    rcases le_or_gt 0 μ with h0 | h0
    · nlinarith
    · linarith
  nlinarith [mul_le_mul_of_nonneg_right h3 hd, mul_nonneg hη.le hd]

lemma aux_le_lem_9247 (h T x d μ η : ℝ) (hη : 0 < η) (h_step_21851 : η ≤ 1)
    (hμ : -η ≤ μ) (hx : h * x ≤ η ^ 2) (hS : h * (T - x) ≤ (μ + η) * (d - μ)) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have e1 : η * (-μ) ≤ η * η := mul_le_mul_of_nonneg_left (by linarith) hη.le
  have e2 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left h_step_21851 hη.le
  nlinarith [sq_nonneg (2 * d - 3 * μ), sq_nonneg μ]

lemma aux_le_lem_10301 (h x c2 u μ η : ℝ) (hh : 0 < h) (hη : 0 < η) (hμ : -η ≤ μ)
    (hu : u = μ * 2) (hdisc : h * (2 * x - c2) ≤ η) (hidx : h * c2 ≤ u ^ 2)
    (aux_sym_7039 : 0 < c2 → 0 ≤ u → 3 * x ≤ c2) :
    h * x ≤ 4 * μ ^ 2 / 3 + η / 2 + 2 * η ^ 2 := by
  subst hu
  by_cases hc : 0 < c2
  · by_cases hu0 : 0 ≤ μ * 2
    · have := mul_le_mul_of_nonneg_left (aux_sym_7039 hc hu0) hh.le
      nlinarith [sq_nonneg η]
    · have hμ0 : μ < 0 := by linarith
      have : μ ^ 2 ≤ η ^ 2 := by nlinarith
      nlinarith
  · have : h * c2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le (not_lt.mp hc)
    nlinarith [sq_nonneg μ, sq_nonneg η]

lemma aux_le_lem_4131 (h T x d μ η : ℝ) (hd : 0 ≤ d) (hη : 0 < η) (h_step_21851 : η ≤ 1)
    (hμ : -η ≤ μ) (h3 : 3 * μ ≤ d) (hx : h * x ≤ 4 * μ ^ 2 / 3 + η / 2 + 2 * η ^ 2)
    (hS : h * (T - x) ≤ (μ + η) * (d - 2 * μ)) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have e1 : η * (-μ) ≤ η * η := mul_le_mul_of_nonneg_left (by linarith) hη.le
  have e2 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left h_step_21851 hη.le
  have aux_sym_7858 : 0 ≤ (d - μ) * (d - 2 * μ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hη.le hd]

lemma aux_le_lem_7210 (h T x d μ η : ℝ) (hη : 0 < η) (h_step_21851 : η ≤ 1)
    (h3 : d < 3 * μ) (h2 : 2 * μ ≤ d) (hx : h * x ≤ 4 * μ ^ 2 / 3 + η / 2 + 2 * η ^ 2)
    (hS : h * (T - x) ≤ (d - 2 * μ) * (d - 2 * μ)) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have e2 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left h_step_21851 hη.le
  have aux_sym_7858 : 0 ≤ (4 * μ - d) * (d - 2 * μ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hη.le (show 0 ≤ d by linarith)]

end AuxNs3944

theorem AuxNs3944 : AuxNs5878 := by
  intro hI hF hS hP K W N _ _ _ _ _ Z aux_sym_5944
  have : Module.Finite K W := aux_sym_5944.fin
  obtain ⟨he, hidx, hcone, -⟩ := hI K W N Z aux_sym_5944
  have hh : 0 < Z.B Z.H Z.H := aux_sym_5944.aux_sym_5331.1
  have aux_sym_4448 : ∀ A A' : Submodule K W,
      aux_sym_92 Z 0 A A' = Z.B Z.H (Z.c A') - Z.B Z.H (Z.c A) := by
    intro A A'; simp [aux_sym_92]
  have hd : 0 ≤ Z.B Z.H (Z.c ⊤) := by
    have := aux_sym_5944.pos ⊥; rwa [aux_sym_5944.bot.1, map_zero] at this
  by_cases htop : (⊤ : Submodule K W) = ⊥
  · rw [htop, aux_sym_5944.bot.1, aux_sym_5944.bot.2]; simp
  apply le_of_forall_pos_le_add
  intro ε hε
  have h_step_12848 : 0 < 3 * Z.B Z.H (Z.c ⊤) + 14 := by linarith
  obtain ⟨η, hη, h_step_21851, h_step_29779⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      η * (3 * Z.B Z.H (Z.c ⊤) + 14) ≤ ε := by
    refine ⟨min 1 (ε / (3 * Z.B Z.H (Z.c ⊤) + 14)), lt_min one_pos (div_pos hε h_step_12848),
      min_le_left _ _, ?_⟩
    have := min_le_right 1 (ε / (3 * Z.B Z.H (Z.c ⊤) + 14))
    rwa [le_div_iff₀ h_step_12848] at this
  suffices key : 3 * Z.ch ⊤ * Z.B Z.H Z.H ≤ Z.B Z.H (Z.c ⊤) ^ 2 +
      η * (3 * Z.B Z.H (Z.c ⊤) + 14) by linarith
  obtain ⟨A1, μ, hlt, h_step_24704, hμ, aux_sym_3246, h_step_25307, hdisc⟩ :=
    hF K W N Z aux_sym_5944 ⊥ (fun e => htop e.symm) η hη
  have hrk : aux_sym_332 (⊥ : Submodule K W) A1 = (finrank K A1 : ℝ) := by
    simp [aux_sym_332, finrank_bot]
  rw [aux_sym_4448, aux_sym_5944.bot.1, map_zero, sub_zero, hrk] at h_step_24704
  simp only [aux_sym_8326, hrk, aux_sym_5944.bot.1, aux_sym_5944.bot.2, sub_zero] at hdisc
  have hr0 : 0 < finrank K A1 := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [finrank_bot] at this
  have h_step_42776 := aux_sym_5944.pos A1
  have hidx1 : Z.B Z.H Z.H * Z.B (Z.c A1) (Z.c A1) ≤ Z.B Z.H (Z.c A1) ^ 2 := by
    have := hidx 0 le_rfl (Z.c A1)
    simp only [mul_zero, zero_mul, add_zero] at this
    exact this
  rcases (by omega : finrank K A1 = 1 ∨ finrank K A1 = 2 ∨ 3 ≤ finrank K A1)
    with hr | hr | hr
  ·
    rw [hr, Nat.cast_one, mul_one] at h_step_24704
    have aux_sym_5024 := aux_sym_5944.step ⊥ A1 bot_le (by rw [hrk, hr, Nat.cast_one])
    rw [aux_sym_5944.bot.1, aux_sym_5944.bot.2, sub_zero, sub_zero] at aux_sym_5024
    have h_step_39849 := aux_sym_5944.line A1 (Z.c A1) hr (by rw [sub_self]; exact aux_sym_5944.zero)
    have hx : Z.B Z.H Z.H * Z.ch A1 ≤ η ^ 2 := by
      rw [aux_sym_5024]
      by_cases hc : Z.B (Z.c A1) (Z.c A1) ≤ 0
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hh.le hc, sq_nonneg η]
      · replace hc := not_le.mp hc
        have hf : Z.B Z.f (Z.c A1) ≤ 0 := by
          by_contra hf; replace hf := not_le.mp hf; exact absurd (h_step_39849 hf) (not_le.mpr hc)
        have hu : Z.B Z.H (Z.c A1) < 0 := by
          by_contra hu; replace hu := not_lt.mp hu
          have := hcone Z.H (Z.c A1) hh he hc hu; linarith
        nlinarith
    have hs1 := hS K W N Z aux_sym_5944 A1 (μ + η) h_step_25307
    rw [aux_sym_4448, h_step_24704] at hs1
    exact AuxNs3944.aux_le_lem_9247 _ _ _ _ μ η hη h_step_21851 hμ hx hs1
  ·
    rw [hr, Nat.cast_ofNat] at h_step_24704 hdisc
    have hx := AuxNs3944.aux_le_lem_10301 _ _ _ _ μ η hh hη hμ h_step_24704 hdisc hidx1
      (hP K W N Z aux_sym_5944 A1 hr)
    by_cases h3 : 3 * μ ≤ Z.B Z.H (Z.c ⊤)
    · have hs1 := hS K W N Z aux_sym_5944 A1 (μ + η) h_step_25307
      rw [aux_sym_4448, h_step_24704, mul_comm μ 2] at hs1
      exact AuxNs3944.aux_le_lem_4131 _ _ _ _ μ η hd hη h_step_21851 hμ h3 hx hs1
    · replace h3 := not_le.mp h3
      have h2 : 2 * μ ≤ Z.B Z.H (Z.c ⊤) := by linarith
      have hyp : ∀ A'', A1 ≤ A'' →
          aux_sym_92 Z 0 A1 A'' ≤ (Z.B Z.H (Z.c ⊤) - 2 * μ) * aux_sym_332 A1 A'' := by
        intro A'' h_step_49142
        rw [aux_sym_4448]
        rcases eq_or_lt_of_le h_step_49142 with heq | hlt'
        · subst heq; simp [aux_sym_332]
        · have h_step_50065 := Submodule.finrank_lt_finrank_of_lt hlt'
          have h1 : 1 ≤ aux_sym_332 A1 A'' := by
            unfold aux_sym_332
            have : (finrank K A1 : ℝ) + 1 ≤ finrank K A'' := by exact_mod_cast h_step_50065
            linarith
          have := aux_sym_5944.pos A''
          nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]
      have hs1 := hS K W N Z aux_sym_5944 A1 _ hyp
      rw [aux_sym_4448, h_step_24704, mul_comm μ 2] at hs1
      exact AuxNs3944.aux_le_lem_7210 _ _ _ _ μ η hη h_step_21851 h3 h2 hx hs1
  ·
    have hs1 := hS K W N Z aux_sym_5944 ⊥ (μ + η) aux_sym_3246
    rw [aux_sym_4448, aux_sym_5944.bot.1, aux_sym_5944.bot.2, map_zero, sub_zero, sub_zero] at hs1
    have hr' : (3 : ℝ) ≤ finrank K A1 := by exact_mod_cast hr
    exact AuxNs3944.aux_le_lem_4585 _ _ _ μ η _ hd hη hr' (h_step_24704 ▸ h_step_42776) hs1

end aux_sym_5167.AuxNs6225.aux_sym_25
