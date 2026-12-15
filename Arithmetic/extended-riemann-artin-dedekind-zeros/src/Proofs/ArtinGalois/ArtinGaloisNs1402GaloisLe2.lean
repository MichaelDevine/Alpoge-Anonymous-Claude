module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinDedekindLSeriesLogPrimeSum

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1402

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}

omit [IsGalois ℚ L] in
theorem galois_le_lem_2 (c' : L ≃ₐ[ℚ] L) (P : ℕ) : 0 ≤ idealDiscrPrimeDef L c' P := by
  unfold idealDiscrPrimeDef
  split_ifs
  · positivity
  · exact le_rfl

omit [IsGalois ℚ L] in
theorem ideal_card_eq_zero_lem (c' : L ≃ₐ[ℚ] L) (P : ℕ) : idealDiscrPrimeDef L c' P ≤ 1 := by
  unfold idealDiscrPrimeDef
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

theorem log_card_sum_le_lem_48 (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant) :
    ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * (1 / ((R.L' p).P : ℝ)) ≤
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) *
        (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) := by
  have h := R.log_prime_sum_lt_lem_2 (fun P _ => 1 / (P : ℝ))
  have h' : ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * (1 / ((R.L' p).P : ℝ)) =
      ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
        Real.log P * ∑ c', idealDiscrPrimeDef L c' P * (1 / (P : ℝ)) := h
  rw [h']
  have hM : 1 ≤ R.q₀ ^ 2 := Nat.one_le_pow _ _ R.prime_fld_4.pos
  have h_le_hyp_3986 : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hG : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have hH : ∑ i ∈ Finset.Icc 1 (R.q₀ ^ 2), (1 / (i : ℝ)) ≤ 1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := by
    have := harmonic_le_one_add_log (R.q₀ ^ 2)
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  calc ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
        Real.log P * ∑ c', idealDiscrPrimeDef L c' P * (1 / (P : ℝ))
      ≤ ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
          Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ))) := by
        apply Finset.sum_le_sum
        intro P hP
        simp only [Finset.mem_filter, Finset.mem_Iic] at hP
        have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP.2.1.one_lt.le
        have h_log_le_hyp_12 : Real.log P ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast hP.1)
        have hinv : 0 ≤ 1 / (P : ℝ) := by positivity
        have hsum : ∑ c', idealDiscrPrimeDef L c' P * (1 / (P : ℝ)) ≤
            (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ)) := by
          calc ∑ c', idealDiscrPrimeDef L c' P * (1 / (P : ℝ)) ≤ ∑ _c' : L ≃ₐ[ℚ] L, 1 * (1 / (P : ℝ)) :=
                Finset.sum_le_sum fun c' _ => mul_le_mul_of_nonneg_right (ideal_card_eq_zero_lem c' P) hinv
            _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul]
        have h_step_hyp_1454 : 0 ≤ ∑ c', idealDiscrPrimeDef L c' P * (1 / (P : ℝ)) :=
          Finset.sum_nonneg fun c' _ => mul_nonneg (galois_le_lem_2 c' P) hinv
        exact mul_le_mul h_log_le_hyp_12 hsum h_step_hyp_1454 h_le_hyp_3986
    _ ≤ ∑ P ∈ Finset.Icc 1 (R.q₀ ^ 2),
          Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ))) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro P hP
          simp only [Finset.mem_filter, Finset.mem_Iic] at hP
          exact Finset.mem_Icc.mpr ⟨hP.2.1.one_lt.le, hP.1⟩
        · intro P _ _
          exact mul_nonneg h_le_hyp_3986 (mul_nonneg hG (by positivity))
    _ = Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          ∑ P ∈ Finset.Icc 1 (R.q₀ ^ 2), (1 / (P : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hH (mul_nonneg h_le_hyp_3986 hG)
    _ = _ := by ring

theorem sqrt_le_lem_190 (G e x n a₀ MvpolyPolyCardStruct14 : ℝ) (hG : 0 ≤ G) (he : 0 ≤ e) (hx : 2 ≤ x)
    (hxC : 6912 * G ^ 2 * (1 + e) ^ 2 ≤ x) (core_arithmetic_le_lem_1142 : 0 ≤ n) (hn : n ≤ 2 * x) (h_ne_zero_hyp_608 : 0 ≤ MvpolyPolyCardStruct14)
    (hl : MvpolyPolyCardStruct14 ≤ 2 * (1 + e) * x) (ha : 0 ≤ a₀) :
    G * MvpolyPolyCardStruct14 * (1 + MvpolyPolyCardStruct14) * (96 * G * n ^ 2 * a₀ * (x ^ 27)⁻¹) ≤ a₀ / (3 * Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  have h_step_hyp_6616 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx : Real.sqrt x ≤ x := by
    calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = x := Real.sqrt_sq hx0.le
  rw [le_div_iff₀ (by positivity)]
  have val_fld_1682 : 1 + MvpolyPolyCardStruct14 ≤ 3 * (1 + e) * x := by nlinarith
  have hA : G * MvpolyPolyCardStruct14 * (1 + MvpolyPolyCardStruct14) ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 := by
    have : MvpolyPolyCardStruct14 * (1 + MvpolyPolyCardStruct14) ≤ (2 * (1 + e) * x) * (3 * (1 + e) * x) :=
      mul_le_mul hl val_fld_1682 (by linarith) (by positivity)
    calc G * MvpolyPolyCardStruct14 * (1 + MvpolyPolyCardStruct14) = G * (MvpolyPolyCardStruct14 * (1 + MvpolyPolyCardStruct14)) := by ring
      _ ≤ G * ((2 * (1 + e) * x) * (3 * (1 + e) * x)) :=                    mul_le_mul_of_nonneg_left this hG
      _ = 6 * G * (1 + e) ^ 2 * x ^ 2 := by ring
  have h_ne_zero_hyp_1368 : 0 ≤ G * MvpolyPolyCardStruct14 * (1 + MvpolyPolyCardStruct14) := mul_nonneg (mul_nonneg hG h_ne_zero_hyp_608) (by linarith)
  have hB : n ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  have h_step_hyp_14068 : 0 ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) (sq_nonneg _)) (sq_nonneg _)
  have hAB : G * MvpolyPolyCardStruct14 * (1 + MvpolyPolyCardStruct14) * n ^ 2 ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) :=
    mul_le_mul hA hB (sq_nonneg n) h_step_hyp_14068
  have h_supp_eq_hyp_22 : G * MvpolyPolyCardStruct14 * (1 + MvpolyPolyCardStruct14) * n ^ 2 * Real.sqrt x ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) * x :=
    mul_le_mul hAB hsx h_step_hyp_6616.le (mul_nonneg h_step_hyp_14068 (by positivity))
  have hD : 0 ≤ 288 * G * a₀ * (x ^ 27)⁻¹ := by
    have : 0 ≤ (x ^ 27)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) ha) this
  have h_le_hyp_4202 : x ^ 6 ≤ x ^ 27 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have IsTensorLiouvillePropPred10 : a₀ * (x ^ 6 * (x ^ 27)⁻¹) ≤ a₀ := by
    apply mul_le_of_le_one_right ha
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ h_le_hyp_4202 (by positivity)
  have h_eq_hyp_2324 : 0 ≤ x ^ 5 * a₀ * (x ^ 27)⁻¹ := by
    have : 0 ≤ (x ^ 27)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg (by positivity) ha) this
  calc G * MvpolyPolyCardStruct14 * (1 + MvpolyPolyCardStruct14) * (96 * G * n ^ 2 * a₀ * (x ^ 27)⁻¹) * (3 * Real.sqrt x)
      = G * MvpolyPolyCardStruct14 * (1 + MvpolyPolyCardStruct14) * n ^ 2 * Real.sqrt x * (288 * G * a₀ * (x ^ 27)⁻¹) := by ring
    _ ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) * x * (288 * G * a₀ * (x ^ 27)⁻¹) :=
        mul_le_mul_of_nonneg_right h_supp_eq_hyp_22 hD
    _ = (6912 * G ^ 2 * (1 + e) ^ 2) * (x ^ 5 * a₀ * (x ^ 27)⁻¹) := by ring
    _ ≤ x * (x ^ 5 * a₀ * (x ^ 27)⁻¹) := mul_le_mul_of_nonneg_right hxC h_eq_hyp_2324
    _ = a₀ * (x ^ 6 * (x ^ 27)⁻¹) := by ring
    _ ≤ a₀ := IsTensorLiouvillePropPred10

theorem card_le_lem_456 (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant) (hx : 2 ≤ ArtinGaloisNs846.x) (p : R.supp) :
    8 * Fintype.card (L ≃ₐ[ℚ] L) * (ArtinGaloisNs846.sc.n : ℝ) ^ 2 * (R.L' p).expDef_24 ((R.L' p).CoreArithmeticNs2718 - (R.L' p).m₁) /
        (R.L' p).P *
      ((((⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).artinGaloisDef_610 + 1 / (((R.L' p).N₁ : ℝ) - 1)) ≤
    1 / ((R.L' p).P : ℝ) *
      (96 * Fintype.card (L ≃ₐ[ℚ] L) * (ArtinGaloisNs846.sc.n : ℝ) ^ 2 * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-27 : ℝ)) := by
  set E := R.L' p with hE
  have hx1 : 1 ≤ ArtinGaloisNs846.x := by linarith
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have ha := R.prop_fld_306
  have hh : 0 < ArtinGaloisNs846.h := lt_of_lt_of_le (pow_pos (by linarith [R.prop_fld_1142]) _) R.prop_fld_1728
  have ha₀ : 0 < ArtinGaloisNs846.a₀ := mul_pos hh hx0
  have h_step_hyp_29356 : 5 ≤ E.P := E.core_arithmetic_le_lem_6742
  have h_lt_hyp_200 : (0 : ℝ) < E.P := by exact_mod_cast (show 0 < E.P by omega)
  have h_log_le_hyp_12 : 0 < Real.log (E.P : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < E.P by omega))
  have h_log_eq_hyp_4 : (E.N₁ : ℝ) * E.m₁ * E.g.η = Real.log (E.P : ℝ) := E.IsConvexMeasureLePred64
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.prop_fld_1156
  have h_lt_hyp_98 : (0 : ℝ) < E.m₁ := by exact_mod_cast (show 0 < E.m₁ by have := E.prop_fld_324; omega)
  have hη : 0 < E.g.η := by
    rcases lt_or_ge 0 E.g.η with h | h
    · exact h
    · nlinarith [mul_pos (show (0 : ℝ) < E.N₁ by linarith) h_lt_hyp_98]
  have h_step_hyp_37842 : E.m₁ = ⌈Real.log (E.P : ℝ) * ArtinGaloisNs846.x ^ (a + 30)⌉₊ := R.log_eq_fld p.1 p.2
  have h_log_hyp_538 : Real.log (E.P : ℝ) * ArtinGaloisNs846.x ^ (a + 30) ≤ E.m₁ := by
    rw [h_step_hyp_37842]; exact Nat.le_ceil _
  have hxa : 0 < ArtinGaloisNs846.x ^ (a + 30) := Real.rpow_pos_of_pos hx0 _
  have h_le_hyp_14230 : (E.N₁ : ℝ) * E.g.η ≤ ArtinGaloisNs846.x ^ (-(a + 30)) := by
    have h1 : (E.N₁ : ℝ) * E.g.η = Real.log (E.P : ℝ) / E.m₁ := by
      rw [eq_div_iff h_lt_hyp_98.ne', ← h_log_eq_hyp_4]; ring
    rw [h1, Real.rpow_neg hx0.le, div_le_iff₀ h_lt_hyp_98]
    calc Real.log (E.P : ℝ) = (ArtinGaloisNs846.x ^ (a + 30))⁻¹ * (Real.log (E.P : ℝ) * ArtinGaloisNs846.x ^ (a + 30)) := by
          field_simp
      _ ≤ (ArtinGaloisNs846.x ^ (a + 30))⁻¹ * E.m₁ := mul_le_mul_of_nonneg_left h_log_hyp_538 (inv_nonneg.mpr hxa.le)
  have hlen : E.artinGaloisDef_610 ≤ E.N₁ * E.g.η := by
    show ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η
    nlinarith
  have hlen0 : 0 ≤ E.artinGaloisDef_610 := by
    show 0 ≤ ((E.N₁ : ℝ) - 1) * E.g.η
    exact mul_nonneg (by linarith) hη.le
  have hy1 : 1 ≤ ArtinGaloisNs846.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have hceil : (((⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) ≤ 3 * ArtinGaloisNs846.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ ArtinGaloisNs846.x ^ (a + 3) by linarith)
    linarith
  have mvpoly_poly_tot_deg_le_lem_206 : (((⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.artinGaloisDef_610 ≤ 3 * ArtinGaloisNs846.x ^ (-27 : ℝ) := by
    calc (((⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.artinGaloisDef_610 ≤ (3 * ArtinGaloisNs846.x ^ (a + 3)) * ArtinGaloisNs846.x ^ (-(a + 30)) :=
          mul_le_mul hceil (hlen.trans h_le_hyp_14230) hlen0 (by positivity)
      _ = 3 * ArtinGaloisNs846.x ^ (-27 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hx0]
          congr 2
          ring
  have h_step_hyp_47056 : E.N₁ = ⌈ArtinGaloisNs846.x ^ (2 * (a + 30))⌉₊ := R.prop_fld_2336 p.1 p.2
  have h_step_hyp_24784 : ArtinGaloisNs846.x ^ (2 * (a + 30)) ≤ E.N₁ := by rw [h_step_hyp_47056]; exact Nat.le_ceil _
  have h_eq_hyp_7938 : ArtinGaloisNs846.x ^ (28 : ℝ) ≤ ArtinGaloisNs846.x ^ (2 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_step_hyp_47766 : ArtinGaloisNs846.x ^ (28 : ℝ) = ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ (27 : ℝ) := by
    rw [show (28 : ℝ) = 1 + 27 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have core_arithmetic_eq_lem_1284 : 1 ≤ ArtinGaloisNs846.x ^ (27 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have h2t : 2 * ArtinGaloisNs846.x ^ (27 : ℝ) ≤ ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ (27 : ℝ) := mul_le_mul_of_nonneg_right hx (by linarith)
  have h_step_hyp_45438 : ArtinGaloisNs846.x ^ (27 : ℝ) ≤ (E.N₁ : ℝ) - 1 := by
    have h3 : 2 * ArtinGaloisNs846.x ^ (27 : ℝ) ≤ (E.N₁ : ℝ) := by
      calc 2 * ArtinGaloisNs846.x ^ (27 : ℝ) ≤ ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ (27 : ℝ) := h2t
        _ = ArtinGaloisNs846.x ^ (28 : ℝ) := h_step_hyp_47766.symm
        _ ≤ ArtinGaloisNs846.x ^ (2 * (a + 30)) := h_eq_hyp_7938
        _ ≤ E.N₁ := h_step_hyp_24784
    generalize ArtinGaloisNs846.x ^ (27 : ℝ) = t at h3 core_arithmetic_eq_lem_1284 ⊢
    generalize ((E.N₁ : ℕ) : ℝ) = N at h3 ⊢
    linarith
  have hlast : 1 / ((E.N₁ : ℝ) - 1) ≤ ArtinGaloisNs846.x ^ (-27 : ℝ) := by
    rw [Real.rpow_neg hx0.le, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) h_step_hyp_45438
  have hF : (((⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.artinGaloisDef_610 + 1 / ((E.N₁ : ℝ) - 1) ≤ 4 * ArtinGaloisNs846.x ^ (-27 : ℝ) := by
    linarith
  have hF0 : 0 ≤ (((⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.artinGaloisDef_610 + 1 / ((E.N₁ : ℝ) - 1) := by
    have : 0 ≤ 1 / ((E.N₁ : ℝ) - 1) := one_div_nonneg.mpr (by linarith)
    have : 0 ≤ (((⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.artinGaloisDef_610 := mul_nonneg (by positivity) hlen0
    linarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁) ≤ 3 * ArtinGaloisNs846.a₀ := by
    have h1 : R.β * Real.exp ((((E.CoreArithmeticNs2718 : ℝ) - 1 - E.m₁)) * E.N₁ * E.g.η) < ArtinGaloisNs846.h * ArtinGaloisNs846.x :=
      R.exp_lt_fld p.1 p.2
    have h2 : E.g.β = R.β := R.prop_fld_414 p.1 p.2
    have h_step_hyp_50860 : E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁) = E.g.β * Real.exp (((E.CoreArithmeticNs2718 - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := rfl
    have matrix_linear_eq_lem_5150 : Real.exp (((E.CoreArithmeticNs2718 - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) =
        Real.exp ((((E.CoreArithmeticNs2718 : ℝ) - 1 - E.m₁)) * E.N₁ * E.g.η) * Real.exp (E.N₁ * E.g.η) := by
      rw [← Real.exp_add, Nat.cast_sub E.prop_fld_2270]
      congr 1
      ring
    have hB : Real.exp (E.N₁ * E.g.η) ≤ 3 := by
      have h_le_hyp_7904 : (E.N₁ : ℝ) * E.g.η ≤ 1 := le_trans E.prop_fld_1272 (by norm_num)
      calc Real.exp (E.N₁ * E.g.η) ≤ Real.exp 1 := Real.exp_le_exp.mpr h_le_hyp_7904
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hB0 := Real.exp_pos ((E.N₁ : ℝ) * E.g.η)
    have h_ne_zero_hyp_982 : ArtinGaloisNs846.a₀ = ArtinGaloisNs846.h * ArtinGaloisNs846.x := rfl
    rw [h_step_hyp_50860, matrix_linear_eq_lem_5150, h2, h_ne_zero_hyp_982, ← mul_assoc]
    nlinarith [mul_pos hh hx0]
  have hK : (0 : ℝ) ≤ 8 * Fintype.card (L ≃ₐ[ℚ] L) * (ArtinGaloisNs846.sc.n : ℝ) ^ 2 := by positivity
  calc 8 * Fintype.card (L ≃ₐ[ℚ] L) * (ArtinGaloisNs846.sc.n : ℝ) ^ 2 * E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁) / E.P *
        ((((⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.artinGaloisDef_610 + 1 / ((E.N₁ : ℝ) - 1))
      ≤ 8 * Fintype.card (L ≃ₐ[ℚ] L) * (ArtinGaloisNs846.sc.n : ℝ) ^ 2 * (3 * ArtinGaloisNs846.a₀) / E.P * (4 * ArtinGaloisNs846.x ^ (-27 : ℝ)) := by
        apply mul_le_mul _ hF hF0 (div_nonneg (mul_nonneg hK (by linarith)) h_lt_hyp_200.le)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left polynomial_rings_le_of_mvpoly_poly_lem_152 hK) h_lt_hyp_200.le
    _ = 1 / (E.P : ℝ) * (96 * Fintype.card (L ≃ₐ[ℚ] L) * (ArtinGaloisNs846.sc.n : ℝ) ^ 2 * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-27 : ℝ)) := by
        ring

theorem card_sum_le_lem_166 (β₀ A a : ℝ) (K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c : ℕ) (B : ℝ) : ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
      ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 *
          (8 * Fintype.card (L ≃ₐ[ℚ] L) * (ArtinGaloisNs846.sc.n : ℝ) ^ 2 * (R.L' p).expDef_24 ((R.L' p).CoreArithmeticNs2718 - (R.L' p).m₁) /
              (R.L' p).P *
            ((((⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).artinGaloisDef_610 + 1 / (((R.L' p).N₁ : ℝ) - 1))) ≤
        ArtinGaloisNs846.a₀ / (3 * Real.sqrt ArtinGaloisNs846.x) := by
  refine ⟨max 2 (6912 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (1 + ((a + 12) * c + 10 * (a + 8))) ^ 2), ?_⟩
  intro ArtinGaloisNs846 R hx
  set e : ℝ := (a + 12) * c + 10 * (a + 8) with h_step_hyp_55846
  have hx2 : 2 ≤ ArtinGaloisNs846.x := le_trans (le_max_left _ _) hx
  have hxC : 6912 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (1 + e) ^ 2 ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have hx1 : 1 ≤ ArtinGaloisNs846.x := by linarith
  have ha := R.prop_fld_306
  have he : 0 ≤ e := add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg c)) (by linarith)
  have hh : 0 < ArtinGaloisNs846.h := lt_of_lt_of_le (pow_pos (by linarith [R.prop_fld_1142]) _) R.prop_fld_1728
  have ha₀ : 0 ≤ ArtinGaloisNs846.a₀ := (mul_pos hh hx0).le
  have hG : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have hn : (ArtinGaloisNs846.sc.n : ℝ) ≤ 2 * ArtinGaloisNs846.x := by
    have h1 : ArtinGaloisNs846.sc.n = ⌈ArtinGaloisNs846.x⌉₊ := ArtinGaloisNs846.prime_val_lt_lem_2.n_eq
    rw [h1]
    have := Nat.ceil_lt_add_one hx0.le
    linarith
  have h_step_hyp_56714 : (R.q₀ : ℝ) ≤ 2 * ArtinGaloisNs846.x ^ e := by
    refine R.prop_fld_2394.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (by norm_num))
    have : (cH : ℝ) ≤ c := by exact_mod_cast R.prop_fld_2240
    rw [h_step_hyp_55846]
    nlinarith
  have polynomial_rings_eq_lem_1442 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.two_le
  have h_log_hyp_70 : Real.log R.q₀ ≤ (1 + e) * ArtinGaloisNs846.x := by
    have h1 : Real.log R.q₀ ≤ Real.log (2 * ArtinGaloisNs846.x ^ e) := Real.log_le_log (by linarith) h_step_hyp_56714
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
    have h2 := Real.log_two_lt_d9
    have h3 : Real.log ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have h4 : e * Real.log ArtinGaloisNs846.x ≤ e * ArtinGaloisNs846.x := mul_le_mul_of_nonneg_left h3 he
    nlinarith
  have h_log_le_hyp_124 : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) = 2 * Real.log R.q₀ := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have h_log_le_hyp_1218 : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_pow _ _ R.prime_fld_4.pos)
  have h_log_hyp_562 : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) ≤ 2 * (1 + e) * ArtinGaloisNs846.x := by
    rw [h_log_le_hyp_124]
    nlinarith
  have h_eq_hyp_3496 : ArtinGaloisNs846.x ^ (-27 : ℝ) = (ArtinGaloisNs846.x ^ 27)⁻¹ := by
    rw [Real.rpow_neg hx0.le]
    norm_cast
  have val_fld_5594 : 0 ≤ 96 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (ArtinGaloisNs846.sc.n : ℝ) ^ 2 * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-27 : ℝ) := by
    have : 0 ≤ ArtinGaloisNs846.x ^ (-27 : ℝ) := (Real.rpow_pos_of_pos hx0 _).le
    exact mul_nonneg (mul_nonneg (by positivity) ha₀) this
  calc ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 *
          (8 * Fintype.card (L ≃ₐ[ℚ] L) * (ArtinGaloisNs846.sc.n : ℝ) ^ 2 * (R.L' p).expDef_24 ((R.L' p).CoreArithmeticNs2718 - (R.L' p).m₁) /
              (R.L' p).P *
            ((((⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).artinGaloisDef_610 + 1 / (((R.L' p).N₁ : ℝ) - 1)))
      ≤ ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * (1 / ((R.L' p).P : ℝ) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (ArtinGaloisNs846.sc.n : ℝ) ^ 2 * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-27 : ℝ))) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (card_le_lem_456 R hx2 p) (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    _ = (∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * (1 / ((R.L' p).P : ℝ))) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (ArtinGaloisNs846.sc.n : ℝ) ^ 2 * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-27 : ℝ)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) *
          (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ))) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (ArtinGaloisNs846.sc.n : ℝ) ^ 2 * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-27 : ℝ)) :=
        mul_le_mul_of_nonneg_right (log_card_sum_le_lem_48 R) val_fld_5594
    _ ≤ ArtinGaloisNs846.a₀ / (3 * Real.sqrt ArtinGaloisNs846.x) := by
        rw [h_eq_hyp_3496]
        exact sqrt_le_lem_190 _ _ _ _ _ _ hG he hx2 hxC (Nat.cast_nonneg _) hn h_log_le_hyp_1218 h_log_hyp_562 ha₀

end ArtinDedekindLSeries.ArtinGaloisNs1402
