module
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureZmodFilter22

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_142.AuxNs4769.CardNs

open aux_sym_9833

theorem aux_le_lem_4353 {A C₀ aux_sym_1549 C c m κ : ℕ} (hC : C = 2 * (A + C₀ + aux_sym_1549 + 10)) (hc : 3 ^ 8 * (A + C₀ + 10) ≤ c)
    {sc : AuxStruct286} {Θ ε : ℝ} (hΘ : 100 ≤ Θ) (aux_sym_7601 : Θ ^ c ≤ sc.T) (hε : ε = Θ ^ (-(C : ℝ))) (hm : (m : ℝ) ≤ Θ)
    (hκ : 1 ≤ κ) :
    ((C₀ : ℝ) * ((aux_sym_1549 : ℝ) * (m : ℝ) ^ 3 * √ε + aux_sym_7357.aux_decl_302 sc 5 + aux_sym_7357.aux_decl_302 sc 5 + aux_sym_7357.aux_decl_302 sc 7) *
        √(Fintype.card (aux_sym_10207.AuxNs77.auxDef_993 Unit κ m) : ℝ) + 2 * aux_sym_7357.aux_decl_302 sc 6) / √(κ : ℝ) ≤ Θ ^ (-(A : ℝ)) := by
  subst hC
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_54353 : (0 : ℝ) < Θ ^ A := pow_pos h_step_23845 _
  have h_step_40752 : (1 : ℝ) ≤ Θ ^ C₀ := one_le_pow₀ h_step_36657
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le (pow_pos h_step_23845 _) aux_sym_7601
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_step_36657) aux_sym_7601
  have aux_sym_1276 : ∀ x : ℕ, (x : ℝ) ≤ Θ ^ x := by
    intro x
    induction x with
    | zero => simp
    | succ k ih =>
      have h1 : (1 : ℝ) ≤ Θ ^ k := one_le_pow₀ h_step_36657
      have h2 : 100 * Θ ^ k ≤ Θ ^ k * Θ := by nlinarith
      push_cast
      rw [pow_succ]
      nlinarith
  have hA : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg h_step_23845.le, Real.rpow_natCast]
  have hs : √ε = (Θ ^ A * Θ ^ C₀ * Θ ^ aux_sym_1549 * Θ ^ 10)⁻¹ := by
    rw [hε, Real.sqrt_eq_rpow, ← Real.rpow_mul h_step_23845.le]
    rw [show (-(((2 * (A + C₀ + aux_sym_1549 + 10) : ℕ) : ℝ)) * (1 / 2 : ℝ)) = -(((A + C₀ + aux_sym_1549 + 10 : ℕ)) : ℝ) by
      push_cast; ring]
    rw [Real.rpow_neg h_step_23845.le, Real.rpow_natCast]
    congr 1
    ring
  have hs0 : 0 ≤ √ε := Real.sqrt_nonneg _
  have h_step_1806 : ∀ j ≤ 7, aux_sym_7357.aux_decl_302 sc j ≤ (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ := by
    intro j hj
    unfold aux_sym_7357.aux_decl_302
    have hc' : (3 : ℝ) ^ 8 * ((A : ℝ) + C₀ + 10) ≤ c := by exact_mod_cast hc
    have h_step_37854 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have aux_sym_9176 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _
    have h_step_7205 : (0 : ℝ) ≤ (1 / 3) ^ 7 := by positivity
    calc sc.T ^ (-((1 / 3 : ℝ) ^ j)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 7)) := by
          apply Real.rpow_le_rpow_of_exponent_le aux_sym_9572
          have : (1 / 3 : ℝ) ^ 7 ≤ (1 / 3) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          linarith
      _ ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 7)) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos h_step_23845 _) aux_sym_7601 (by linarith)
      _ = Θ ^ ((c : ℝ) * (-((1 / 3 : ℝ) ^ 7))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_23845.le]
      _ ≤ Θ ^ (-(((A + C₀ + 10 : ℕ)) : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le h_step_36657
          push_cast
          norm_num at hc' ⊢
          linarith
      _ = (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ := by
          rw [Real.rpow_neg h_step_23845.le, Real.rpow_natCast]
          congr 1
          ring
  have h_step_4308 : ∀ j, 0 ≤ aux_sym_7357.aux_decl_302 sc j := fun j => Real.rpow_nonneg aux_sym_4786.le _
  have hcard : (Fintype.card (aux_sym_10207.AuxNs77.auxDef_993 Unit κ m) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by
    simp [aux_sym_10207.AuxNs77.auxDef_993, Fintype.card_prod]
  have hK1 : (1 : ℝ) ≤ √(κ : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hκ
  have hK0 : (0 : ℝ) < √(κ : ℝ) := by linarith
  have h_step_12408 : (0 : ℝ) ≤ √((m : ℝ) + 1) := Real.sqrt_nonneg _
  have hR : √((m : ℝ) + 1) ≤ Θ := by
    rw [Real.sqrt_le_left h_step_23845.le]
    nlinarith
  rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _), hA]
  set K := √(κ : ℝ) with h_step_23840
  set R := √((m : ℝ) + 1) with h_step_40938
  set aux_sym_6595 := aux_sym_7357.aux_decl_302 sc 5
  set aux_sym_8197 := aux_sym_7357.aux_decl_302 sc 6
  set h_step_33036 := aux_sym_7357.aux_decl_302 sc 7
  set E := (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ with h_step_41183
  have h_step_18935 : aux_sym_6595 ≤ E := h_step_1806 5 (by norm_num)
  have h_step_24773 : aux_sym_8197 ≤ E := h_step_1806 6 (by norm_num)
  have h_step_40939 : h_step_33036 ≤ E := h_step_1806 7 (by norm_num)
  have he : aux_sym_6595 + aux_sym_6595 + h_step_33036 ≤ 3 * E := by linarith
  have h_step_15564 : 0 ≤ aux_sym_8197 := h_step_4308 6
  have h_step_44856 : 0 ≤ E := by positivity
  have h_step_36829 : (C₀ : ℝ) * aux_sym_1549 * (m : ℝ) ^ 3 * √ε * R ≤ Θ ^ C₀ * Θ ^ aux_sym_1549 * Θ ^ 3 * √ε * Θ := by
    have h3 : (m : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 3
    have := aux_sym_1276 C₀
    have := aux_sym_1276 aux_sym_1549
    gcongr
  have h_step_41120 : Θ ^ C₀ * Θ ^ aux_sym_1549 * Θ ^ 3 * √ε * Θ = (Θ ^ A * Θ ^ 6)⁻¹ := by
    rw [hs]
    field_simp
  have h_step_45977 : (C₀ : ℝ) * (aux_sym_6595 + aux_sym_6595 + h_step_33036) * R ≤ Θ ^ C₀ * (3 * E) * Θ := by
    have hC := aux_sym_1276 C₀
    have h5 : 0 ≤ aux_sym_6595 := h_step_4308 5
    have h7 : 0 ≤ h_step_33036 := h_step_4308 7
    have hb : 0 ≤ Θ ^ C₀ * (3 * E) := mul_nonneg (by positivity) (by linarith)
    exact mul_le_mul (mul_le_mul hC he (by linarith) (by positivity)) hR h_step_12408 hb
  have hsum : (C₀ : ℝ) * (aux_sym_1549 * (m : ℝ) ^ 3 * √ε + aux_sym_6595 + aux_sym_6595 + h_step_33036) * R + 2 * aux_sym_8197 ≤ (Θ ^ A)⁻¹ := by
    have hsplit : (C₀ : ℝ) * (aux_sym_1549 * (m : ℝ) ^ 3 * √ε + aux_sym_6595 + aux_sym_6595 + h_step_33036) * R =
        (C₀ : ℝ) * aux_sym_1549 * (m : ℝ) ^ 3 * √ε * R + (C₀ : ℝ) * (aux_sym_6595 + aux_sym_6595 + h_step_33036) * R := by ring
    have h_step_42554 : Θ ^ 4 + 3 * Θ + 2 ≤ Θ ^ 10 := by
      have h4 : Θ ≤ Θ ^ 4 := by
        calc Θ = Θ ^ 1 := (pow_one Θ).symm
          _ ≤ Θ ^ 4 := pow_le_pow_right₀ h_step_36657 (by norm_num)
      have aux_sym_10106 : 100 ≤ Θ ^ 6 := by
        calc (100 : ℝ) ≤ Θ := hΘ
          _ = Θ ^ 1 := (pow_one Θ).symm
          _ ≤ Θ ^ 6 := pow_le_pow_right₀ h_step_36657 (by norm_num)
      have aux_sym_464 : 100 * Θ ^ 4 ≤ Θ ^ 6 * Θ ^ 4 :=
        mul_le_mul_of_nonneg_right aux_sym_10106 (by positivity)
      have : Θ ^ 10 = Θ ^ 6 * Θ ^ 4 := by ring
      nlinarith
    have hfin : (Θ ^ A * Θ ^ 6)⁻¹ + Θ ^ C₀ * (3 * E) * Θ + 2 * E ≤ (Θ ^ A)⁻¹ := by
      have h_step_33655 : (0 : ℝ) < Θ ^ C₀ := by positivity
      calc (Θ ^ A * Θ ^ 6)⁻¹ + Θ ^ C₀ * (3 * E) * Θ + 2 * E
          = (Θ ^ 4 * Θ ^ C₀ + 3 * Θ * Θ ^ C₀ + 2) / (Θ ^ A * Θ ^ C₀ * Θ ^ 10) := by
            rw [h_step_41183]
            field_simp
        _ ≤ (Θ ^ C₀ * Θ ^ 10) / (Θ ^ A * Θ ^ C₀ * Θ ^ 10) := by
            gcongr
            nlinarith [mul_le_mul_of_nonneg_left h_step_42554 h_step_33655.le]
        _ = (Θ ^ A)⁻¹ := by
            field_simp
    rw [hsplit]
    linarith
  rw [div_le_iff₀ hK0]
  have h_step_2030 : (C₀ : ℝ) * (aux_sym_1549 * (m : ℝ) ^ 3 * √ε + aux_sym_6595 + aux_sym_6595 + h_step_33036) * (K * R) + 2 * aux_sym_8197 ≤
      ((C₀ : ℝ) * (aux_sym_1549 * (m : ℝ) ^ 3 * √ε + aux_sym_6595 + aux_sym_6595 + h_step_33036) * R + 2 * aux_sym_8197) * K := by
    nlinarith [mul_nonneg h_step_15564 (sub_nonneg.2 hK1)]
  calc _ ≤ _ := h_step_2030
    _ ≤ (Θ ^ A)⁻¹ * K := mul_le_mul_of_nonneg_right hsum hK0.le

end aux_sym_10207.aux_sym_142.AuxNs4769.CardNs

end
