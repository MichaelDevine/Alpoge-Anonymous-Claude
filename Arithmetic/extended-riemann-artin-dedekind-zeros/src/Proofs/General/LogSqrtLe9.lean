module
public import Proofs.Measure.MeasureZmodLog25
public import Proofs.Measure.MeasureZmodNnreal29

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531.LogSqrtNs8

open aux_sym_9833 aux_sym_10207.AuxNs200

theorem log_le_lem_595 {aux_sym_7418 D C h W ρ E T Θ : ℝ} {K : ℕ} (h_step_52387 : 0 ≤ aux_sym_7418) (h_step_25290 : aux_sym_7418 ≤ Θ) (hD0 : 0 ≤ D) (hD : D ≤ h * Θ)
    (aux_sym_9176 : 0 ≤ C) (hC : C ≤ Θ ^ K) (h_step_30850 : 0 ≤ W) (hW : W ≤ Θ ^ 2) (h_step_22640 : 0 ≤ ρ) (hρ : ρ ≤ 2 * Θ)
    (h_step_4308 : 0 ≤ E) (hE : E ≤ Θ) (hΘ : 100 ≤ Θ) (hTK : Θ ^ (K + 20) ≤ T) (hh : T ^ 8 ≤ h)
    (aux_sym_5417 : Real.log (h * T ^ 2) ≤ 2 * Θ) :
    aux_sym_7418 * D + C * h * W * ρ * (E + 1) + T ^ 6 * Real.log (h * T ^ 2) ≤ h * T ^ 2 / 10 ^ 9 := by
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have hP1 : (1 : ℝ) ≤ Θ ^ K := one_le_pow₀ h_step_36657
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ h_step_36657) hTK
  have aux_sym_8602 : (0 : ℝ) ≤ h := le_trans (by positivity) hh
  set H := h * Θ ^ 4 * Θ ^ K with hH
  have a1 : aux_sym_7418 * D ≤ H := by
    calc aux_sym_7418 * D ≤ Θ * (h * Θ) := mul_le_mul h_step_25290 hD hD0 (by linarith)
      _ = h * Θ ^ 2 * 1 := by ring
      _ ≤ h * Θ ^ 4 * Θ ^ K := by
        apply mul_le_mul _ hP1 (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_36657 (by norm_num)) aux_sym_8602
  have a2 : C * h * W * ρ * (E + 1) ≤ 4 * H := by
    have e1 : C * h * W ≤ Θ ^ K * h * Θ ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hC aux_sym_8602) hW h_step_30850 (by positivity)
    have e2 : C * h * W * ρ ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) := mul_le_mul e1 hρ h_step_22640 (by positivity)
    have aux_sym_7858 : C * h * W * ρ * (E + 1) ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) * (2 * Θ) :=
      mul_le_mul e2 (by linarith) (by linarith) (by positivity)
    calc _ ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) * (2 * Θ) := aux_sym_7858
      _ = 4 * H := by rw [hH]; ring
  have h_step_44386 : Θ ^ K * Θ ^ 20 ≤ T := by rw [← pow_add]; exact hTK
  have h_step_17156 : (10 : ℝ) ^ 32 ≤ Θ ^ 16 := by
    calc (10 : ℝ) ^ 32 = 100 ^ 16 := by norm_num
      _ ≤ Θ ^ 16 := pow_le_pow_left₀ (by norm_num) hΘ 16
  have hHT : 10 ^ 32 * H ≤ h * T ^ 2 := by
    have aux_sym_8407 : H * Θ ^ 16 ≤ h * T := by
      calc H * Θ ^ 16 = h * (Θ ^ K * Θ ^ 20) := by rw [hH]; ring
        _ ≤ h * T := mul_le_mul_of_nonneg_left h_step_44386 aux_sym_8602
    have aux_sym_6691 : h * T ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) aux_sym_8602
    have h_step_8519 : 0 ≤ H := by positivity
    nlinarith
  have aux_sym_2979 : T ^ 6 * Real.log (h * T ^ 2) ≤ T ^ 6 * (2 * Θ) := mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)
  have aux_sym_7601 : 2 * Θ * 10 ^ 10 ≤ T ^ 4 := by
    have c1 : Θ ^ 20 ≤ T := le_trans (le_mul_of_one_le_left (by positivity) hP1) h_step_44386
    have c2 : 2 * Θ * 10 ^ 10 ≤ Θ ^ 20 := by
      have : (10 : ℝ) ^ 10 * 2 ≤ Θ ^ 19 := by
        calc (10 : ℝ) ^ 10 * 2 ≤ 100 ^ 19 := by norm_num
          _ ≤ Θ ^ 19 := pow_le_pow_left₀ (by norm_num) hΘ 19
      have e : Θ ^ 20 = Θ * Θ ^ 19 := by ring
      rw [e]; nlinarith
    have aux_sym_10146 : T ≤ T ^ 4 := le_self_pow₀ aux_sym_9572 (by norm_num)
    linarith
  have h_step_53901 : T ^ 6 * (2 * Θ) * 10 ^ 10 ≤ h * T ^ 2 := by
    calc T ^ 6 * (2 * Θ) * 10 ^ 10 = T ^ 6 * (2 * Θ * 10 ^ 10) := by ring
      _ ≤ T ^ 6 * T ^ 4 := mul_le_mul_of_nonneg_left aux_sym_7601 (by positivity)
      _ = T ^ 8 * T ^ 2 := by ring
      _ ≤ h * T ^ 2 := mul_le_mul_of_nonneg_right hh (by positivity)
  have h_step_8519 : 0 ≤ H := by positivity
  have hx : 0 ≤ h * T ^ 2 := by positivity
  nlinarith

theorem log_le_lem_267 {aux_sym_7418 aux_sym_6736 D C h W ρ E T Θ : ℝ} (h_step_25290 : aux_sym_7418 ≤ aux_sym_6736) (hD0 : 0 ≤ D) (hC : 0 ≤ C) (hW : 1 ≤ W)
    (hρ : 1 ≤ ρ) (h_step_4308 : 0 ≤ E) (hΘ : 100 ≤ Θ) (h_step_986 : Θ ^ 2 ≤ T) (hh : T ^ 8 ≤ h)
    (aux_sym_5417 : Real.log (h * T ^ 2) ≤ 2 * Θ) :
    aux_sym_7418 * D + C * h * W * ρ * (E + 1) + 3 * T ^ 6 * Real.log (h * T ^ 2) ≤
      aux_sym_6736 * D + (C + 1) * h * W * ρ * (E + 1) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (by nlinarith) h_step_986
  have aux_sym_8602 : 0 ≤ h := le_trans (by positivity) hh
  have a1 : aux_sym_7418 * D ≤ aux_sym_6736 * D := mul_le_mul_of_nonneg_right h_step_25290 hD0
  have a2 : h ≤ h * W * ρ * (E + 1) := by
    have : (1 : ℝ) ≤ W * ρ * (E + 1) := by
      have := mul_le_mul hW hρ (by norm_num) (by linarith)
      nlinarith
    nlinarith
  have a3 : 3 * T ^ 6 * Real.log (h * T ^ 2) ≤ h := by
    have aux_sym_8407 : 3 * T ^ 6 * Real.log (h * T ^ 2) ≤ 3 * T ^ 6 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)
    have aux_sym_6691 : 6 * Θ ≤ T ^ 2 := by nlinarith
    have aux_sym_5404 : 3 * T ^ 6 * (2 * Θ) ≤ T ^ 8 := by
      calc 3 * T ^ 6 * (2 * Θ) = T ^ 6 * (6 * Θ) := by ring
        _ ≤ T ^ 6 * T ^ 2 := mul_le_mul_of_nonneg_left aux_sym_6691 (by positivity)
        _ = T ^ 8 := by ring
    linarith
  nlinarith

theorem aux_le_lem_2745 {T : ℝ} (hT : 1 ≤ T) (ht : 10 ≤ T ^ (1 / 1000 : ℝ)) : 10 * T⁻¹ ≤ T ^ (-(9 / 10 : ℝ)) := by
  have aux_sym_4786 : 0 < T := by linarith
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have e : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add aux_sym_4786]; norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_right (ht.trans h1) (inv_nonneg.mpr aux_sym_4786.le)

theorem aux_le_lem_10240 {aux_sym_2771 o θ T : ℝ} (hθ : θ ≤ 1) (hT : 1 ≤ T) (ht : 10 ≤ T ^ (1 / 1000 : ℝ)) :
    aux_sym_2771 * o + T ^ (-(9 / 10 : ℝ)) + (2 * θ + 8) * T⁻¹ ≤ aux_sym_2771 * o + 2 * T ^ (-(9 / 10 : ℝ)) := by
  have h1 := aux_le_lem_2745 hT ht
  have h0 : 0 ≤ T⁻¹ := inv_nonneg.mpr (by linarith)
  nlinarith

theorem aux_le_lem_5093 {U Θ h_step_48776 : ℝ} (hl : h_step_48776 ≤ Θ) (hΘ : 100 ≤ Θ) : U - Θ ^ 20 ≤ U - 3 * Θ ^ 2 - 20 * h_step_48776 := by
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h3 : Θ ^ 3 ≤ Θ ^ 20 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  have h2 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have e : Θ ^ 3 = Θ * Θ ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hΘ (by positivity)
  nlinarith


theorem sqrt_le_lem_17 {G M aux_sym_2733 δ a c e b : ℝ} (hM : 1 ≤ M) (h_step_41509 : 0 ≤ G) (hG : G ≤ M * aux_sym_2733 ^ 2) (h_step_16038 : 1 ≤ aux_sym_2733)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 0 ≤ e) (hb : 0 ≤ b) (ht : a + c + e + b ≤ 10) :
    (Real.sqrt G + ((a + c) * Real.sqrt M + e + b)) ^ 2 - G + 20 * (δ + c) * M * aux_sym_2733 ≤
      M * (aux_sym_2733 * (12 * (a + c + e + b) + 20 * (δ + c))) := by
  have aux_sym_7333 : 0 ≤ M := by linarith
  have h_step_35520 : 1 ≤ Real.sqrt M := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hM
  have h_step_13022 : Real.sqrt M ^ 2 = M := Real.sq_sqrt aux_sym_7333
  have hsG : Real.sqrt G ≤ Real.sqrt M * aux_sym_2733 := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ aux_sym_2733), ← Real.sqrt_mul aux_sym_7333]; exact Real.sqrt_le_sqrt hG
  have h_step_47085 : Real.sqrt G ^ 2 = G := Real.sq_sqrt h_step_41509
  have h_step_34641 : 0 ≤ Real.sqrt G := Real.sqrt_nonneg G
  set s := a + c + e + b with hs
  have hs0 : 0 ≤ s := by positivity
  have hx0 : 0 ≤ (a + c) * Real.sqrt M + e + b := by positivity
  have hx : (a + c) * Real.sqrt M + e + b ≤ s * Real.sqrt M := by rw [hs]; nlinarith
  have e1 : (Real.sqrt G + ((a + c) * Real.sqrt M + e + b)) ^ 2 - G =
      2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b) + ((a + c) * Real.sqrt M + e + b) ^ 2 := by
    linear_combination h_step_47085
  have e2 : 2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b) ≤ 2 * M * aux_sym_2733 * s := by
    calc 2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b)
        ≤ 2 * (Real.sqrt M * aux_sym_2733) * (s * Real.sqrt M) := by gcongr
      _ = 2 * Real.sqrt M ^ 2 * aux_sym_2733 * s := by ring
      _ = 2 * M * aux_sym_2733 * s := by rw [h_step_13022]
  have aux_sym_7858 : ((a + c) * Real.sqrt M + e + b) ^ 2 ≤ 10 * M * aux_sym_2733 * s := by
    calc ((a + c) * Real.sqrt M + e + b) ^ 2 ≤ (s * Real.sqrt M) ^ 2 := by gcongr
      _ = s * s * Real.sqrt M ^ 2 := by ring
      _ ≤ s * 10 * M := by rw [h_step_13022]; gcongr
      _ ≤ 10 * M * aux_sym_2733 * s := by nlinarith [mul_nonneg (mul_nonneg aux_sym_7333 hs0) (sub_nonneg.mpr h_step_16038)]
  rw [e1]
  nlinarith

theorem aux_le_lem_2080 {M T S s0 : ℝ} (hT : 1 ≤ T) (aux_sym_7333 : 0 ≤ M) (hM : M ≤ T) (hS0 : 0 ≤ S) (hS : S ≤ T)
    (hs0 : 0 ≤ s0) (h1 : 4 * T ^ (-(3 / 4 : ℝ)) ≤ s0 ^ 2) : aux_sym_406 (M * (T ^ 4)⁻¹) S ≤ s0 := by
  have aux_sym_4786 : 0 < T := by linarith
  have hTi : T⁻¹ ≤ T ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hx0 : 0 ≤ M * (T ^ 4)⁻¹ := by positivity
  have hx1 : M * (T ^ 4)⁻¹ ≤ T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc M ≤ T := hM
      _ ≤ T⁻¹ * T ^ 4 := by
        rw [show T⁻¹ * T ^ 4 = T ^ 3 by field_simp]; exact le_self_pow₀ hT (by norm_num)
  have hx2 : M * (T ^ 4)⁻¹ * S ≤ T⁻¹ := by
    have : M * (T ^ 4)⁻¹ * S ≤ T * (T ^ 4)⁻¹ * T := by gcongr
    calc M * (T ^ 4)⁻¹ * S ≤ T * (T ^ 4)⁻¹ * T := this
      _ = (T ^ 2)⁻¹ := by field_simp
      _ ≤ T⁻¹ := inv_anti₀ aux_sym_4786 (le_self_pow₀ hT (by norm_num))
  have hx3 : (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 4 : ℝ)) := by
    calc (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ T⁻¹ ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hx0 hx1 (by norm_num)
      _ = T ^ (-(3 / 4 : ℝ)) := by rw [Real.inv_rpow aux_sym_4786.le, Real.rpow_neg aux_sym_4786.le]
  unfold aux_sym_406
  rw [show s0 = Real.sqrt (s0 ^ 2) from (Real.sqrt_sq hs0).symm]
  apply Real.sqrt_le_sqrt
  linarith

theorem aux_le_lem_6633 {sc : AuxStruct286} {η P : ℝ} (hT : 1 ≤ sc.T) (h_step_25833 : 0 < η) (h_step_21851 : η ≤ 1) (hP : 160000 ≤ P)
    (hP' : P * aux_sym_7357.aux_decl_302 sc 9 ≤ η) :
    aux_sym_7357.aux_decl_302 sc 4 ≤ Real.sqrt η / 200 ∧ aux_sym_7357.auxDef_10536 sc ≤ Real.sqrt η / 200 ∧ sc.T⁻¹ ≤ Real.sqrt η / 200 ∧
      4 * sc.T ^ (-(3 / 4 : ℝ)) ≤ (Real.sqrt η / 200) ^ 2 := by
  have aux_sym_4786 : 0 < sc.T := by linarith
  have he0 : 0 ≤ aux_sym_7357.aux_decl_302 sc 9 := by unfold aux_sym_7357.aux_decl_302; positivity
  have h_step_38540 : aux_sym_7357.aux_decl_302 sc 9 ≤ η / 160000 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hsq : Real.sqrt η ^ 2 = η := Real.sq_sqrt h_step_25833.le
  have h_step_50033 : η ≤ Real.sqrt η := by
    have h1 : Real.sqrt η ≤ 1 := by rw [Real.sqrt_le_one]; exact h_step_21851
    have h0 := Real.sqrt_nonneg η
    nlinarith
  have aux_sym_4030 : sc.T ^ (-(3 / 4 : ℝ)) ≤ aux_sym_7357.aux_decl_302 sc 9 := by
    unfold aux_sym_7357.aux_decl_302; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hTi : sc.T⁻¹ ≤ sc.T ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h4 : aux_sym_7357.aux_decl_302 sc 4 ≤ aux_sym_7357.aux_decl_302 sc 9 := AuxNs3143.aux_le_lem_3757 hT (by norm_num)
  have h3 : aux_sym_7357.auxDef_10536 sc ≤ aux_sym_7357.aux_decl_302 sc 9 := AuxNs3143.aux_le_lem_3757 hT (by norm_num)
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [div_pow, hsq]
  linarith

theorem aux_le_lem_8644 {aux_sym_2733 n δ δ₁ η x₁ x₂ x₃ x₄ : ℝ} (h_step_10436 : 0 ≤ aux_sym_2733) (h_step_16038 : aux_sym_2733 ≤ n) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁)
    (hη : 0 ≤ η) (h₁ : x₁ ≤ Real.sqrt η / 200) (h₂ : x₂ ≤ Real.sqrt η / 200) (h₃ : x₃ ≤ Real.sqrt η / 200)
    (h₄ : x₄ ≤ Real.sqrt η / 200) :
    aux_sym_2733 * (12 * ((8 * δ₁ + Real.sqrt η + 4 * x₁) + x₂ + x₃ + 2 * x₄) + 20 * ((δ + Real.sqrt η + 3 * x₁) + x₂)) ≤
      400 * n * (δ + δ₁ + Real.sqrt η) := by
  have hs := Real.sqrt_nonneg η
  have aux_sym_7472 : 12 * ((8 * δ₁ + Real.sqrt η + 4 * x₁) + x₂ + x₃ + 2 * x₄) + 20 * ((δ + Real.sqrt η + 3 * x₁) + x₂) ≤
      100 * (δ + δ₁ + Real.sqrt η) := by linarith
  have h_step_5343 : 0 ≤ 100 * (δ + δ₁ + Real.sqrt η) := by positivity
  calc _ ≤ aux_sym_2733 * (100 * (δ + δ₁ + Real.sqrt η)) := mul_le_mul_of_nonneg_left aux_sym_7472 h_step_10436
    _ ≤ n * (100 * (δ + δ₁ + Real.sqrt η)) := mul_le_mul_of_nonneg_right h_step_16038 h_step_5343
    _ ≤ 400 * n * (δ + δ₁ + Real.sqrt η) := by nlinarith

end aux_sym_10207.AuxNs200.AuxNs5531.LogSqrtNs8

end
