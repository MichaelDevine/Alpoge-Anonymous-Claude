module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldRingHomLt

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs3196

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}

omit [IsGalois ℚ L] in
theorem le_of_alg_hom_lem_21 (c' : L ≃ₐ[ℚ] L) (P : ℕ) : 0 ≤ idealAlgHomPrimeDef L c' P := by
  unfold idealAlgHomPrimeDef
  split_ifs
  · positivity
  · exact le_rfl

omit [IsGalois ℚ L] in
theorem le_of_alg_hom_lem_35 (c' : L ≃ₐ[ℚ] L) (P : ℕ) : idealAlgHomPrimeDef L c' P ≤ 1 := by
  unfold idealAlgHomPrimeDef
  split_ifs
  · by_cases hb : Nat.card {P' : Ideal (𝓞 L) // P' ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} = 0
    · rw [hb, Nat.cast_zero, div_zero]
      exact zero_le_one
    · have := Nat.finite_of_card_ne_zero hb
      apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      have hinj := Nat.card_le_card_of_injective
        (fun (y : {P' : Ideal (𝓞 L) // P' ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ IsArithFrobAt ℤ c' P'}) =>
          (⟨y.1, y.2.1⟩ : {P' : Ideal (𝓞 L) // P' ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)}))
        (fun y z h => Subtype.ext (by simpa using congrArg Subtype.val h))
      exact_mod_cast hinj
  · exact zero_le_one

theorem alg_hom_log_le_lem_7 (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105) :
    ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * (1 / ((R.L' p).P : ℝ)) ≤
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) *
        (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) := by
  have h := R.prime_log_lt_of_alg_hom_lem (fun P _ => 1 / (P : ℝ))
  have h' : ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * (1 / ((R.L' p).P : ℝ)) =
      ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
        Real.log P * ∑ c', idealAlgHomPrimeDef L c' P * (1 / (P : ℝ)) := h
  rw [h']
  have hM : 1 ≤ R.q₀ ^ 2 := Nat.one_le_pow _ _ R.prime_fld_3.pos
  have h_step_14570 : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hG : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have hH : ∑ i ∈ Finset.Icc 1 (R.q₀ ^ 2), (1 / (i : ℝ)) ≤ 1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := by
    have := harmonic_le_one_add_log (R.q₀ ^ 2)
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  calc ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
        Real.log P * ∑ c', idealAlgHomPrimeDef L c' P * (1 / (P : ℝ))
      ≤ ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
          Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ))) := by
        apply Finset.sum_le_sum
        intro P hP
        simp only [Finset.mem_filter, Finset.mem_Iic] at hP
        have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP.2.1.one_lt.le
        have h_step_660 : Real.log P ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast hP.1)
        have hinv : 0 ≤ 1 / (P : ℝ) := by positivity
        have hsum : ∑ c', idealAlgHomPrimeDef L c' P * (1 / (P : ℝ)) ≤
            (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ)) := by
          calc ∑ c', idealAlgHomPrimeDef L c' P * (1 / (P : ℝ)) ≤ ∑ _c' : L ≃ₐ[ℚ] L, 1 * (1 / (P : ℝ)) :=
                Finset.sum_le_sum fun c' _ => mul_le_mul_of_nonneg_right (le_of_alg_hom_lem_35 c' P) hinv
            _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul]
        have h_step_1239 : 0 ≤ ∑ c', idealAlgHomPrimeDef L c' P * (1 / (P : ℝ)) :=
          Finset.sum_nonneg fun c' _ => mul_nonneg (le_of_alg_hom_lem_21 c' P) hinv
        exact mul_le_mul h_step_660 hsum h_step_1239 h_step_14570
    _ ≤ ∑ P ∈ Finset.Icc 1 (R.q₀ ^ 2),
          Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ))) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro P hP
          simp only [Finset.mem_filter, Finset.mem_Iic] at hP
          exact Finset.mem_Icc.mpr ⟨hP.2.1.one_lt.le, hP.1⟩
        · intro P _ _
          exact mul_nonneg h_step_14570 (mul_nonneg hG (by positivity))
    _ = Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          ∑ P ∈ Finset.Icc 1 (R.q₀ ^ 2), (1 / (P : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hH (mul_nonneg h_step_14570 hG)
    _ = _ := by ring

theorem sqrt_le_lem_91 (G e x n a₀ aux_sym_2908 : ℝ) (hG : 0 ≤ G) (he : 0 ≤ e) (hx : 2 ≤ x)
    (hxC : 6912 * G ^ 2 * (1 + e) ^ 2 ≤ x) (aux_sym_1930 : 0 ≤ n) (hn : n ≤ 2 * x) (h_step_17229 : 0 ≤ aux_sym_2908)
    (hl : aux_sym_2908 ≤ 2 * (1 + e) * x) (ha : 0 ≤ a₀) :
    G * aux_sym_2908 * (1 + aux_sym_2908) * (96 * G * n ^ 2 * a₀ * (x ^ 27)⁻¹) ≤ a₀ / (3 * Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  have h_step_5776 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx : Real.sqrt x ≤ x := by
    calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = x := Real.sqrt_sq hx0.le
  rw [le_div_iff₀ (by positivity)]
  have aux_sym_2961 : 1 + aux_sym_2908 ≤ 3 * (1 + e) * x := by nlinarith
  have hA : G * aux_sym_2908 * (1 + aux_sym_2908) ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 := by
    have : aux_sym_2908 * (1 + aux_sym_2908) ≤ (2 * (1 + e) * x) * (3 * (1 + e) * x) :=
      mul_le_mul hl aux_sym_2961 (by linarith) (by positivity)
    calc G * aux_sym_2908 * (1 + aux_sym_2908) = G * (aux_sym_2908 * (1 + aux_sym_2908)) := by ring
      _ ≤ G * ((2 * (1 + e) * x) * (3 * (1 + e) * x)) :=                    mul_le_mul_of_nonneg_left this hG
      _ = 6 * G * (1 + e) ^ 2 * x ^ 2 := by ring
  have h_step_37854 : 0 ≤ G * aux_sym_2908 * (1 + aux_sym_2908) := mul_nonneg (mul_nonneg hG h_step_17229) (by linarith)
  have hB : n ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  have h_step_12408 : 0 ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) (sq_nonneg _)) (sq_nonneg _)
  have hAB : G * aux_sym_2908 * (1 + aux_sym_2908) * n ^ 2 ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) :=
    mul_le_mul hA hB (sq_nonneg n) h_step_12408
  have h_step_26636 : G * aux_sym_2908 * (1 + aux_sym_2908) * n ^ 2 * Real.sqrt x ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) * x :=
    mul_le_mul hAB hsx h_step_5776.le (mul_nonneg h_step_12408 (by positivity))
  have hD : 0 ≤ 288 * G * a₀ * (x ^ 27)⁻¹ := by
    have : 0 ≤ (x ^ 27)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) ha) this
  have h_step_15339 : x ^ 6 ≤ x ^ 27 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have aux_sym_9899 : a₀ * (x ^ 6 * (x ^ 27)⁻¹) ≤ a₀ := by
    apply mul_le_of_le_one_right ha
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ h_step_15339 (by positivity)
  have h_step_13333 : 0 ≤ x ^ 5 * a₀ * (x ^ 27)⁻¹ := by
    have : 0 ≤ (x ^ 27)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg (by positivity) ha) this
  calc G * aux_sym_2908 * (1 + aux_sym_2908) * (96 * G * n ^ 2 * a₀ * (x ^ 27)⁻¹) * (3 * Real.sqrt x)
      = G * aux_sym_2908 * (1 + aux_sym_2908) * n ^ 2 * Real.sqrt x * (288 * G * a₀ * (x ^ 27)⁻¹) := by ring
    _ ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) * x * (288 * G * a₀ * (x ^ 27)⁻¹) :=
        mul_le_mul_of_nonneg_right h_step_26636 hD
    _ = (6912 * G ^ 2 * (1 + e) ^ 2) * (x ^ 5 * a₀ * (x ^ 27)⁻¹) := by ring
    _ ≤ x * (x ^ 5 * a₀ * (x ^ 27)⁻¹) := mul_le_mul_of_nonneg_right hxC h_step_13333
    _ = a₀ * (x ^ 6 * (x ^ 27)⁻¹) := by ring
    _ ≤ a₀ := aux_sym_9899

theorem alg_hom_card_le_lem_6 (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105) (hx : 2 ≤ AuxStruct101.x) (p : R.supp) :
    8 * Fintype.card (L ≃ₐ[ℚ] L) * (AuxStruct101.sc.n : ℝ) ^ 2 * (R.L' p).expDef_32 ((R.L' p).aux_sym_7328 - (R.L' p).m₁) /
        (R.L' p).P *
      ((((⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).auxDef_5233 + 1 / (((R.L' p).N₁ : ℝ) - 1)) ≤
    1 / ((R.L' p).P : ℝ) *
      (96 * Fintype.card (L ≃ₐ[ℚ] L) * (AuxStruct101.sc.n : ℝ) ^ 2 * AuxStruct101.a₀ * AuxStruct101.x ^ (-27 : ℝ)) := by
  set E := R.L' p with hE
  have hx1 : 1 ≤ AuxStruct101.x := by linarith
  have hx0 : 0 < AuxStruct101.x := by linarith
  have ha := R.fld_404
  have hh : 0 < AuxStruct101.h := lt_of_lt_of_le (pow_pos (by linarith [R.aux_sym_5516]) _) R.fld_2191
  have ha₀ : 0 < AuxStruct101.a₀ := mul_pos hh hx0
  have h_step_25930 : 5 ≤ E.P := E.aux_sym_10850
  have h_step_5230 : (0 : ℝ) < E.P := by exact_mod_cast (show 0 < E.P by omega)
  have h_step_660 : 0 < Real.log (E.P : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < E.P by omega))
  have h_step_6298 : (E.N₁ : ℝ) * E.m₁ * E.g.η = Real.log (E.P : ℝ) := E.aux_sym_5647
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.fld_1473
  have h_step_2725 : (0 : ℝ) < E.m₁ := by exact_mod_cast (show 0 < E.m₁ by have := E.fld_423; omega)
  have hη : 0 < E.g.η := by
    rcases lt_or_ge 0 E.g.η with h | h
    · exact h
    · nlinarith [mul_pos (show (0 : ℝ) < E.N₁ by linarith) h_step_2725]
  have h_step_33423 : E.m₁ = ⌈Real.log (E.P : ℝ) * AuxStruct101.x ^ (a + 30)⌉₊ := R.log_fld_3 p.1 p.2
  have h_step_52355 : Real.log (E.P : ℝ) * AuxStruct101.x ^ (a + 30) ≤ E.m₁ := by
    rw [h_step_33423]; exact Nat.le_ceil _
  have hxa : 0 < AuxStruct101.x ^ (a + 30) := Real.rpow_pos_of_pos hx0 _
  have h_step_51458 : (E.N₁ : ℝ) * E.g.η ≤ AuxStruct101.x ^ (-(a + 30)) := by
    have h1 : (E.N₁ : ℝ) * E.g.η = Real.log (E.P : ℝ) / E.m₁ := by
      rw [eq_div_iff h_step_2725.ne', ← h_step_6298]; ring
    rw [h1, Real.rpow_neg hx0.le, div_le_iff₀ h_step_2725]
    calc Real.log (E.P : ℝ) = (AuxStruct101.x ^ (a + 30))⁻¹ * (Real.log (E.P : ℝ) * AuxStruct101.x ^ (a + 30)) := by
          field_simp
      _ ≤ (AuxStruct101.x ^ (a + 30))⁻¹ * E.m₁ := mul_le_mul_of_nonneg_left h_step_52355 (inv_nonneg.mpr hxa.le)
  have hlen : E.auxDef_5233 ≤ E.N₁ * E.g.η := by
    show ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η
    nlinarith
  have hlen0 : 0 ≤ E.auxDef_5233 := by
    show 0 ≤ ((E.N₁ : ℝ) - 1) * E.g.η
    exact mul_nonneg (by linarith) hη.le
  have hy1 : 1 ≤ AuxStruct101.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have hceil : (((⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) ≤ 3 * AuxStruct101.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ AuxStruct101.x ^ (a + 3) by linarith)
    linarith
  have aux_sym_8200 : (((⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.auxDef_5233 ≤ 3 * AuxStruct101.x ^ (-27 : ℝ) := by
    calc (((⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.auxDef_5233 ≤ (3 * AuxStruct101.x ^ (a + 3)) * AuxStruct101.x ^ (-(a + 30)) :=
          mul_le_mul hceil (hlen.trans h_step_51458) hlen0 (by positivity)
      _ = 3 * AuxStruct101.x ^ (-27 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hx0]
          congr 2
          ring
  have h_step_41576 : E.N₁ = ⌈AuxStruct101.x ^ (2 * (a + 30))⌉₊ := R.fld_2924 p.1 p.2
  have h_step_21937 : AuxStruct101.x ^ (2 * (a + 30)) ≤ E.N₁ := by rw [h_step_41576]; exact Nat.le_ceil _
  have h_step_45654 : AuxStruct101.x ^ (28 : ℝ) ≤ AuxStruct101.x ^ (2 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_step_42269 : AuxStruct101.x ^ (28 : ℝ) = AuxStruct101.x * AuxStruct101.x ^ (27 : ℝ) := by
    rw [show (28 : ℝ) = 1 + 27 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have aux_sym_799 : 1 ≤ AuxStruct101.x ^ (27 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have h2t : 2 * AuxStruct101.x ^ (27 : ℝ) ≤ AuxStruct101.x * AuxStruct101.x ^ (27 : ℝ) := mul_le_mul_of_nonneg_right hx (by linarith)
  have h_step_40105 : AuxStruct101.x ^ (27 : ℝ) ≤ (E.N₁ : ℝ) - 1 := by
    have h3 : 2 * AuxStruct101.x ^ (27 : ℝ) ≤ (E.N₁ : ℝ) := by
      calc 2 * AuxStruct101.x ^ (27 : ℝ) ≤ AuxStruct101.x * AuxStruct101.x ^ (27 : ℝ) := h2t
        _ = AuxStruct101.x ^ (28 : ℝ) := h_step_42269.symm
        _ ≤ AuxStruct101.x ^ (2 * (a + 30)) := h_step_45654
        _ ≤ E.N₁ := h_step_21937
    generalize AuxStruct101.x ^ (27 : ℝ) = t at h3 aux_sym_799 ⊢
    generalize ((E.N₁ : ℕ) : ℝ) = N at h3 ⊢
    linarith
  have hlast : 1 / ((E.N₁ : ℝ) - 1) ≤ AuxStruct101.x ^ (-27 : ℝ) := by
    rw [Real.rpow_neg hx0.le, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) h_step_40105
  have hF : (((⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.auxDef_5233 + 1 / ((E.N₁ : ℝ) - 1) ≤ 4 * AuxStruct101.x ^ (-27 : ℝ) := by
    linarith
  have hF0 : 0 ≤ (((⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.auxDef_5233 + 1 / ((E.N₁ : ℝ) - 1) := by
    have : 0 ≤ 1 / ((E.N₁ : ℝ) - 1) := one_div_nonneg.mpr (by linarith)
    have : 0 ≤ (((⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.auxDef_5233 := mul_nonneg (by positivity) hlen0
    linarith
  have aux_sym_8976 : E.expDef_32 (E.aux_sym_7328 - E.m₁) ≤ 3 * AuxStruct101.a₀ := by
    have h1 : R.β * Real.exp ((((E.aux_sym_7328 : ℝ) - 1 - E.m₁)) * E.N₁ * E.g.η) < AuxStruct101.h * AuxStruct101.x :=
      R.exp_fld_5 p.1 p.2
    have h2 : E.g.β = R.β := R.fld_551 p.1 p.2
    have h_step_45035 : E.expDef_32 (E.aux_sym_7328 - E.m₁) = E.g.β * Real.exp (((E.aux_sym_7328 - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := rfl
    have aux_sym_4200 : Real.exp (((E.aux_sym_7328 - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) =
        Real.exp ((((E.aux_sym_7328 : ℝ) - 1 - E.m₁)) * E.N₁ * E.g.η) * Real.exp (E.N₁ * E.g.η) := by
      rw [← Real.exp_add, Nat.cast_sub E.fld_2823]
      congr 1
      ring
    have hB : Real.exp (E.N₁ * E.g.η) ≤ 3 := by
      have h_step_28278 : (E.N₁ : ℝ) * E.g.η ≤ 1 := le_trans E.fld_1624 (by norm_num)
      calc Real.exp (E.N₁ * E.g.η) ≤ Real.exp 1 := Real.exp_le_exp.mpr h_step_28278
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hB0 := Real.exp_pos ((E.N₁ : ℝ) * E.g.η)
    have h_step_27332 : AuxStruct101.a₀ = AuxStruct101.h * AuxStruct101.x := rfl
    rw [h_step_45035, aux_sym_4200, h2, h_step_27332, ← mul_assoc]
    nlinarith [mul_pos hh hx0]
  have hK : (0 : ℝ) ≤ 8 * Fintype.card (L ≃ₐ[ℚ] L) * (AuxStruct101.sc.n : ℝ) ^ 2 := by positivity
  calc 8 * Fintype.card (L ≃ₐ[ℚ] L) * (AuxStruct101.sc.n : ℝ) ^ 2 * E.expDef_32 (E.aux_sym_7328 - E.m₁) / E.P *
        ((((⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.auxDef_5233 + 1 / ((E.N₁ : ℝ) - 1))
      ≤ 8 * Fintype.card (L ≃ₐ[ℚ] L) * (AuxStruct101.sc.n : ℝ) ^ 2 * (3 * AuxStruct101.a₀) / E.P * (4 * AuxStruct101.x ^ (-27 : ℝ)) := by
        apply mul_le_mul _ hF hF0 (div_nonneg (mul_nonneg hK (by linarith)) h_step_5230.le)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left aux_sym_8976 hK) h_step_5230.le
    _ = 1 / (E.P : ℝ) * (96 * Fintype.card (L ≃ₐ[ℚ] L) * (AuxStruct101.sc.n : ℝ) ^ 2 * AuxStruct101.a₀ * AuxStruct101.x ^ (-27 : ℝ)) := by
        ring

theorem alg_hom_sqrt_le_lem (β₀ A a : ℝ) (K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 c : ℕ) (B : ℝ) : ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
      ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 *
          (8 * Fintype.card (L ≃ₐ[ℚ] L) * (AuxStruct101.sc.n : ℝ) ^ 2 * (R.L' p).expDef_32 ((R.L' p).aux_sym_7328 - (R.L' p).m₁) /
              (R.L' p).P *
            ((((⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).auxDef_5233 + 1 / (((R.L' p).N₁ : ℝ) - 1))) ≤
        AuxStruct101.a₀ / (3 * Real.sqrt AuxStruct101.x) := by
  refine ⟨max 2 (6912 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (1 + ((a + 12) * c + 10 * (a + 8))) ^ 2), ?_⟩
  intro AuxStruct101 R hx
  set e : ℝ := (a + 12) * c + 10 * (a + 8) with h_step_49467
  have hx2 : 2 ≤ AuxStruct101.x := le_trans (le_max_left _ _) hx
  have hxC : 6912 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (1 + e) ^ 2 ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < AuxStruct101.x := by linarith
  have hx1 : 1 ≤ AuxStruct101.x := by linarith
  have ha := R.fld_404
  have he : 0 ≤ e := add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg c)) (by linarith)
  have hh : 0 < AuxStruct101.h := lt_of_lt_of_le (pow_pos (by linarith [R.aux_sym_5516]) _) R.fld_2191
  have ha₀ : 0 ≤ AuxStruct101.a₀ := (mul_pos hh hx0).le
  have hG : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have hn : (AuxStruct101.sc.n : ℝ) ≤ 2 * AuxStruct101.x := by
    have h1 : AuxStruct101.sc.n = ⌈AuxStruct101.x⌉₊ := AuxStruct101.aux_sym_4392.n_eq
    rw [h1]
    have := Nat.ceil_lt_add_one hx0.le
    linarith
  have h_step_50213 : (R.q₀ : ℝ) ≤ 2 * AuxStruct101.x ^ e := by
    refine R.fld_2985.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (by norm_num))
    have : (cH : ℝ) ≤ c := by exact_mod_cast R.fld_2797
    rw [h_step_49467]
    nlinarith
  have aux_sym_2439 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.two_le
  have h_step_7959 : Real.log R.q₀ ≤ (1 + e) * AuxStruct101.x := by
    have h1 : Real.log R.q₀ ≤ Real.log (2 * AuxStruct101.x ^ e) := Real.log_le_log (by linarith) h_step_50213
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
    have h2 := Real.log_two_lt_d9
    have h3 : Real.log AuxStruct101.x ≤ AuxStruct101.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have h4 : e * Real.log AuxStruct101.x ≤ e * AuxStruct101.x := mul_le_mul_of_nonneg_left h3 he
    nlinarith
  have h_step_5770 : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) = 2 * Real.log R.q₀ := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have h_step_56024 : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_pow _ _ R.prime_fld_3.pos)
  have h_step_53588 : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) ≤ 2 * (1 + e) * AuxStruct101.x := by
    rw [h_step_5770]
    nlinarith
  have h_step_19903 : AuxStruct101.x ^ (-27 : ℝ) = (AuxStruct101.x ^ 27)⁻¹ := by
    rw [Real.rpow_neg hx0.le]
    norm_cast
  have aux_sym_9176 : 0 ≤ 96 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (AuxStruct101.sc.n : ℝ) ^ 2 * AuxStruct101.a₀ * AuxStruct101.x ^ (-27 : ℝ) := by
    have : 0 ≤ AuxStruct101.x ^ (-27 : ℝ) := (Real.rpow_pos_of_pos hx0 _).le
    exact mul_nonneg (mul_nonneg (by positivity) ha₀) this
  calc ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 *
          (8 * Fintype.card (L ≃ₐ[ℚ] L) * (AuxStruct101.sc.n : ℝ) ^ 2 * (R.L' p).expDef_32 ((R.L' p).aux_sym_7328 - (R.L' p).m₁) /
              (R.L' p).P *
            ((((⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).auxDef_5233 + 1 / (((R.L' p).N₁ : ℝ) - 1)))
      ≤ ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * (1 / ((R.L' p).P : ℝ) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (AuxStruct101.sc.n : ℝ) ^ 2 * AuxStruct101.a₀ * AuxStruct101.x ^ (-27 : ℝ))) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (alg_hom_card_le_lem_6 R hx2 p) (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    _ = (∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * (1 / ((R.L' p).P : ℝ))) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (AuxStruct101.sc.n : ℝ) ^ 2 * AuxStruct101.a₀ * AuxStruct101.x ^ (-27 : ℝ)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) *
          (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ))) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (AuxStruct101.sc.n : ℝ) ^ 2 * AuxStruct101.a₀ * AuxStruct101.x ^ (-27 : ℝ)) :=
        mul_le_mul_of_nonneg_right (alg_hom_log_le_lem_7 R) aux_sym_9176
    _ ≤ AuxStruct101.a₀ / (3 * Real.sqrt AuxStruct101.x) := by
        rw [h_step_19903]
        exact sqrt_le_lem_91 _ _ _ _ _ _ hG he hx2 hxC (Nat.cast_nonneg _) hn h_step_56024 h_step_53588 ha₀

end aux_sym_10207.AuxNs3196
