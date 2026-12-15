module
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1490.ArtinGaloisNs146

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


theorem artin_galois_le_lem_834 : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c : ℕ) (B : ℝ)
    (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ p : R.supp,
      (R.L' p).CoreArithmeticNs2718 * (R.L' p).g.η + (⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).artinGaloisDef_610 + 2 * (R.L' p).g.η) ≤
        8 * ArtinGaloisNs846.x ^ (-27 : ℝ) := by
  intro β₀ A a K₀ Q cH
  have hlo : (fun x : ℝ => (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧
      (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
        |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2)] with x hx hx2
    refine ⟨hx2, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp matrix_linear_eq_of_mvpoly_poly_lem_12
  refine ⟨x₀, ?_⟩
  intro convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c B ArtinGaloisNs846 R hx
  obtain ⟨hxe, hxl⟩ := hx₀ _ hx
  have hx3 : 3 ≤ ArtinGaloisNs846.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ ArtinGaloisNs846.x := by linarith
  have hxpos : 0 < ArtinGaloisNs846.x := by linarith
  have h_log_hyp_534 : 2 ≤ Real.log ArtinGaloisNs846.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have ha := R.prop_fld_306
  have h_le_hyp_11060 : (1 : ℝ) ≤ cH := by exact_mod_cast R.prop_fld_356
  set CoreArithmeticNs816 : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with h_step_hyp_5396
  set CombinatoricsGraphNs140 : ℝ := 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) with hDz
  have h_log_abs_le_hyp_6 : 0 ≤ |CombinatoricsGraphNs140| * Real.log ArtinGaloisNs846.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_log_abs_le_hyp_12 : 0 ≤ |CoreArithmeticNs816| * Real.log ArtinGaloisNs846.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_step_hyp_4164 : 3 * (|CoreArithmeticNs816| * Real.log ArtinGaloisNs846.x) + |CombinatoricsGraphNs140| * Real.log ArtinGaloisNs846.x + 3 ≤ ArtinGaloisNs846.x := by
    have e : (3 * |CoreArithmeticNs816| + |CombinatoricsGraphNs140|) * Real.log ArtinGaloisNs846.x = 3 * (|CoreArithmeticNs816| * Real.log ArtinGaloisNs846.x) + |CombinatoricsGraphNs140| * Real.log ArtinGaloisNs846.x := by ring
    linarith
  intro p
  have h_eq_hyp_2692 : (R.L' p).N₁ = ⌈ArtinGaloisNs846.x ^ (2 * (a + 30))⌉₊ := R.prop_fld_2336 p.1 p.2
  have h_log_eq_hyp_2 : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * ArtinGaloisNs846.x ^ (a + 30)⌉₊ := R.log_eq_fld p.1 p.2
  have h_log_eq_hyp_4 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).IsConvexMeasureLePred64
  have h_step_hyp_32 : (R.L' p).g.K = (R.L' p).N₁ * (R.L' p).CoreArithmeticNs2718 := (R.L' p).matrix_linear_eq_lem_10742
  have matrix_linear_eq_lem_5150 : Real.exp ((R.L' p).g.K * (R.L' p).g.η) ≤ R.Z := (R.L' p).exp_le_of_log_lem_10
  have h_eq_hyp_4 : (R.L' p).artinGaloisDef_610 = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
  have h_step_hyp_20410 : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).prop_fld_1156
  have h_le_hyp_3970 : (1 : ℝ) ≤ (R.L' p).m₁ := by exact_mod_cast (R.L' p).prop_fld_324
  set n1 : ℝ := ((R.L' p).N₁ : ℝ) with hn1
  set m1 : ℝ := ((R.L' p).m₁ : ℝ) with hm1
  set abs_ne_zero_lem_140 : ℝ := ((R.L' p).CoreArithmeticNs2718 : ℝ) with hkp
  set η : ℝ := (R.L' p).g.η with h_step_hyp_62146
  set t : ℝ := ArtinGaloisNs846.x ^ (a + 30) with ht
  have h_log_lt_hyp : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have h_lt_hyp_260 : 0 < η := by
    have h0 : 0 < n1 * m1 * η := h_log_eq_hyp_4 ▸ h_log_lt_hyp
    exact pos_of_mul_pos_right h0 (by positivity)
  have h_log_le_hyp_82 : Real.log ((p.1.1.P : ℕ) : ℝ) * t ≤ m1 := by rw [hm1, h_log_eq_hyp_2]; exact Nat.le_ceil _
  have h_le_hyp_3704 : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h_log_le_hyp_82 (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log ((p.1.1.P : ℕ) : ℝ) * t) = n1 * η * t * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : n1 * η * m1 = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by rw [← h_log_eq_hyp_4]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h h_log_lt_hyp
  have h_step_hyp_40586 : ArtinGaloisNs846.x ^ (60 : ℕ) ≤ n1 := by
    have h1 : ArtinGaloisNs846.x ^ ((60 : ℕ) : ℝ) ≤ ArtinGaloisNs846.x ^ (2 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hn1, h_eq_hyp_2692]
    exact h1.trans (Nat.le_ceil _)
  have h_le_hyp_7728 : abs_ne_zero_lem_140 * η * n1 ≤ Real.log R.Z := by
    have hK : ((R.L' p).g.K : ℝ) = n1 * abs_ne_zero_lem_140 := by rw [h_step_hyp_32]; push_cast; rfl
    have h := Real.log_le_log (Real.exp_pos _) matrix_linear_eq_lem_5150
    rw [Real.log_exp, hK] at h
    linarith
  have h_lt_hyp_530 : 0 < R.Z := by linarith [R.prop_fld_1142]
  have h_log_card_le_hyp_24 : Real.log R.Z ≤ |CombinatoricsGraphNs140| * Real.log ArtinGaloisNs846.x := by
    have h := Real.log_le_log h_lt_hyp_530 R.schemes_curves_le_lem_160
    rw [Real.log_rpow hxpos] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have h_lt_hyp_606 : (0 : ℝ) < ArtinGaloisNs846.x ^ (27 : ℕ) := by positivity
  have h_lt_hyp_1810 : 0 < n1 := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ (27 : ℕ) ≤ ArtinGaloisNs846.x ^ (60 : ℕ) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
  have hA : abs_ne_zero_lem_140 * η * ArtinGaloisNs846.x ^ (27 : ℕ) ≤ 1 := by
    have h1 : abs_ne_zero_lem_140 * η * n1 ≤ ArtinGaloisNs846.x := by linarith
    have h2 : abs_ne_zero_lem_140 * η * n1 * ArtinGaloisNs846.x ^ (27 : ℕ) ≤ 1 * n1 := by
      linarith [mul_le_mul_of_nonneg_right h1 h_lt_hyp_606.le]
    have h3 : abs_ne_zero_lem_140 * η * ArtinGaloisNs846.x ^ (27 : ℕ) * n1 ≤ 1 * n1 := by linarith [h2]
    exact le_of_mul_le_mul_right h3 h_lt_hyp_1810
  have hu1 : 1 ≤ ArtinGaloisNs846.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have matrix_eq_zero_lem_168 : (⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℝ) ≤ 2 * ArtinGaloisNs846.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ ArtinGaloisNs846.x ^ (a + 3))
    linarith
  have hut : ArtinGaloisNs846.x ^ (a + 3) * ArtinGaloisNs846.x ^ (27 : ℕ) = t := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_add hxpos]; congr 1; push_cast; ring
  have hlen : (R.L' p).artinGaloisDef_610 + 2 * η ≤ 2 * (n1 * η) := by
    rw [h_eq_hyp_4]
    have e : (n1 - 1) * η = n1 * η - η := by ring
    have := le_mul_of_one_le_left h_lt_hyp_260.le (by linarith : (1 : ℝ) ≤ n1)
    linarith
  have hB : (⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).artinGaloisDef_610 + 2 * η) * ArtinGaloisNs846.x ^ (27 : ℕ) ≤ 4 := by
    have h_ne_zero_hyp_608 : 0 ≤ (R.L' p).artinGaloisDef_610 + 2 * η := by
      rw [h_eq_hyp_4]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ n1 - 1) h_lt_hyp_260.le
      linarith
    calc (⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).artinGaloisDef_610 + 2 * η) * ArtinGaloisNs846.x ^ (27 : ℕ)
        ≤ (2 * ArtinGaloisNs846.x ^ (a + 3)) * (2 * (n1 * η)) * ArtinGaloisNs846.x ^ (27 : ℕ) := by gcongr
      _ = 4 * (n1 * η * (ArtinGaloisNs846.x ^ (a + 3) * ArtinGaloisNs846.x ^ (27 : ℕ))) := by ring
      _ = 4 * (n1 * η * t) := by rw [hut]
      _ ≤ 4 := by linarith
  have hrhs : 8 * ArtinGaloisNs846.x ^ (-27 : ℝ) = 8 / ArtinGaloisNs846.x ^ (27 : ℕ) := by
    rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; push_cast; ring
  rw [hrhs, le_div_iff₀ h_lt_hyp_606]
  have e : (abs_ne_zero_lem_140 * η + (⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).artinGaloisDef_610 + 2 * η)) * ArtinGaloisNs846.x ^ (27 : ℕ) =
      abs_ne_zero_lem_140 * η * ArtinGaloisNs846.x ^ (27 : ℕ) + (⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).artinGaloisDef_610 + 2 * η) * ArtinGaloisNs846.x ^ (27 : ℕ) := by ring
  rw [e]
  linarith


theorem abelian_heights_le_of_log_lem_6 {x G PolynomialRingsNs498 I P matrix_linear_le_of_matrix_lem_2 r n : ℝ} (hx : 1 ≤ x) (h_ne_zero_hyp_1506 : 0 ≤ G) (hG : 320 * G ≤ x) (h_ne_zero_hyp_1368 : 0 ≤ PolynomialRingsNs498)
    (hI : 1 ≤ I) (hP0 : 0 < P) (hP : P ≤ 2 * I * x) (h_lt_hyp_1542 : 0 ≤ matrix_linear_le_of_matrix_lem_2) (h_step_hyp_47926 : matrix_linear_le_of_matrix_lem_2 ≤ 10 * x ^ (-27 : ℝ))
    (hr0 : 0 ≤ r) (hr : r ≤ 2 * x ^ 2) (core_arithmetic_le_lem_1142 : 0 ≤ n) (hn : n ≤ 2 * x) :
    G * (r * n * PolynomialRingsNs498 * matrix_linear_le_of_matrix_lem_2) ≤ I * PolynomialRingsNs498 * x ^ (-8 : ℝ) / (4 * P) := by
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < x ^ (-27 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have h_dvd_hyp_98 : x ^ (-8 : ℝ) = x ^ (-27 : ℝ) * x ^ 19 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
  have hx2 : 0 ≤ 2 * x ^ 2 := by positivity
  have h1 : r * n ≤ (2 * x ^ 2) * (2 * x) := mul_le_mul hr hn core_arithmetic_le_lem_1142 hx2
  have h2 : r * n * PolynomialRingsNs498 ≤ (2 * x ^ 2) * (2 * x) * PolynomialRingsNs498 := mul_le_mul_of_nonneg_right h1 h_ne_zero_hyp_1368
  have h3 : r * n * PolynomialRingsNs498 * matrix_linear_le_of_matrix_lem_2 ≤ (2 * x ^ 2) * (2 * x) * PolynomialRingsNs498 * (10 * x ^ (-27 : ℝ)) :=
    mul_le_mul h2 h_step_hyp_47926 h_lt_hyp_1542 (mul_nonneg (mul_nonneg hx2 (by linarith)) h_ne_zero_hyp_1368)
  have h4 : G * (r * n * PolynomialRingsNs498 * matrix_linear_le_of_matrix_lem_2) ≤ G * ((2 * x ^ 2) * (2 * x) * PolynomialRingsNs498 * (10 * x ^ (-27 : ℝ))) :=
    mul_le_mul_of_nonneg_left h3 h_ne_zero_hyp_1506
  have hI0 : 0 < I := by linarith
  have hnum : 0 ≤ I * PolynomialRingsNs498 * x ^ (-8 : ℝ) := by
    rw [h_dvd_hyp_98]; exact mul_nonneg (mul_nonneg hI0.le h_ne_zero_hyp_1368) (mul_nonneg hu0.le (pow_nonneg hx0.le _))
  have h5 : I * PolynomialRingsNs498 * x ^ (-8 : ℝ) / (8 * I * x) ≤ I * PolynomialRingsNs498 * x ^ (-8 : ℝ) / (4 * P) :=
    div_le_div_of_nonneg_left hnum (by linarith) (by linarith)
  have core_arithmetic_eq_lem_23628 : I * PolynomialRingsNs498 * x ^ (-8 : ℝ) / (8 * I * x) = PolynomialRingsNs498 * x ^ (-27 : ℝ) * x ^ 18 / 8 := by
    rw [h_dvd_hyp_98]
    field_simp
  have h7 : 320 * G * x ^ 3 ≤ x ^ 18 := by
    have h_le_hyp_4668 : x ≤ x ^ 15 := le_self_pow₀ hx (by norm_num)
    calc 320 * G * x ^ 3 ≤ x * x ^ 3 := mul_le_mul_of_nonneg_right hG (by positivity)
      _ ≤ x ^ 15 * x ^ 3 := mul_le_mul_of_nonneg_right h_le_hyp_4668 (by positivity)
      _ = x ^ 18 := by ring
  have h_not_hyp_8 : 0 ≤ PolynomialRingsNs498 * x ^ (-27 : ℝ) := mul_nonneg h_ne_zero_hyp_1368 hu0.le
  have h_eq_hyp_32 := mul_le_mul_of_nonneg_left h7 h_not_hyp_8
  have h_step_hyp_48100 : G * ((2 * x ^ 2) * (2 * x) * PolynomialRingsNs498 * (10 * x ^ (-27 : ℝ))) ≤ PolynomialRingsNs498 * x ^ (-27 : ℝ) * x ^ 18 / 8 := by
    nlinarith [h_eq_hyp_32]
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs1490.ArtinGaloisNs146

namespace ArtinDedekindLSeries.ArtinGaloisNs1490

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem combinatorics_graph_le_lem_30 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ p ∈ R.artinGaloisDef_78,
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((R.r' : ℝ) * ArtinGaloisNs846.sc.n * ArtinGaloisNs846.a₀ *
          (2 * ((R.L' p).N₁ * (R.L' p).g.η) * Real.log ArtinGaloisNs846.x + (⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).artinGaloisDef_610 +
            (R.L' p).CoreArithmeticNs2718 * (R.L' p).g.η)) ≤
        ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-8 : ℝ) / (4 * (Fintype.card R.ArtinGaloisNs1844 : ℝ)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨x₁, hx₁⟩ := ArtinGaloisNs146.artin_galois_le_lem_834 (L := L) β₀ A a K₀ Q cH
  refine ⟨0, fun h_le_hyp_6298 _ convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  have hlo : (fun x : ℝ => 3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log x + 3 * Real.log 2)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧ 320 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ x ∧
      3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log x + 3 * Real.log 2 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2),
      Filter.eventually_ge_atTop (320 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ))] with x hx hx2 h_step_hyp_56972
    refine ⟨hx2, h_step_hyp_56972, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp matrix_linear_eq_of_mvpoly_poly_lem_12
  refine ⟨max x₁ x₂, ?_⟩
  intro ArtinGaloisNs846 R hx p hp
  obtain ⟨hxe, h_step_hyp_56972, hxl⟩ := hx₂ _ (le_trans (le_max_right _ _) hx)
  have hb := hx₁ convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c B ArtinGaloisNs846 R (le_trans (le_max_left _ _) hx) p
  have hx3 : 3 ≤ ArtinGaloisNs846.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ ArtinGaloisNs846.x := by linarith
  have hxpos : 0 < ArtinGaloisNs846.x := by linarith
  have h_log_le_hyp_172 : 2 ≤ Real.log ArtinGaloisNs846.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have h_log_le_hyp_422 : Real.log ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have ha := R.prop_fld_306
  have h_le_hyp_11060 : (1 : ℝ) ≤ cH := by exact_mod_cast R.prop_fld_356
  have hPQ : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2
  have h_log_eq_hyp_2 : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * ArtinGaloisNs846.x ^ (a + 30)⌉₊ := R.log_eq_fld p.1 p.2
  have h_log_eq_hyp_4 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).IsConvexMeasureLePred64
  have h_step_hyp_20410 : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).prop_fld_1156
  have h_log_lt_hyp : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have h_lt_hyp_260 : 0 < (R.L' p).g.η := (R.L' p).g.val_fld_6058
  have h_le_hyp_3704 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * ArtinGaloisNs846.x ^ (a + 30) ≤ 1 := by
    have h_log_le_hyp_82 : Real.log ((p.1.1.P : ℕ) : ℝ) * ArtinGaloisNs846.x ^ (a + 30) ≤ (R.L' p).m₁ := by
      rw [h_log_eq_hyp_2]; exact Nat.le_ceil _
    have h := mul_le_mul_of_nonneg_left h_log_le_hyp_82
      (by positivity : (0 : ℝ) ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η)
    have e1 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((p.1.1.P : ℕ) : ℝ) * ArtinGaloisNs846.x ^ (a + 30)) =
        ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * ArtinGaloisNs846.x ^ (a + 30) * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (R.L' p).m₁ = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by
      rw [← h_log_eq_hyp_4]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h h_log_lt_hyp
  have val_fld_4140 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x ^ (-27 : ℝ) := by
    have h_lt_hyp_606 : (0 : ℝ) < ArtinGaloisNs846.x ^ (27 : ℕ) := by positivity
    have h_eq_hyp_7938 : ArtinGaloisNs846.x ^ (28 : ℕ) ≤ ArtinGaloisNs846.x ^ (a + 30) := by
      have h1 : ArtinGaloisNs846.x ^ ((28 : ℕ) : ℝ) ≤ ArtinGaloisNs846.x ^ (a + 30) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
      rwa [Real.rpow_natCast] at h1
    have h_le_hyp_8626 : (0 : ℝ) ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η := by positivity
    have hk : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ (27 : ℕ) ≤ 1 := by
      have e : ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ (27 : ℕ) = ArtinGaloisNs846.x ^ (28 : ℕ) := by ring
      calc ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ (27 : ℕ)
          ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ (27 : ℕ) := by gcongr
        _ = ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * ArtinGaloisNs846.x ^ (28 : ℕ) := by rw [mul_assoc _ ArtinGaloisNs846.x, e]
        _ ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * ArtinGaloisNs846.x ^ (a + 30) := mul_le_mul_of_nonneg_left h_eq_hyp_7938 h_le_hyp_8626
        _ ≤ 1 := h_le_hyp_3704
    have h_step_hyp_882 : ArtinGaloisNs846.x ^ (-27 : ℝ) = (ArtinGaloisNs846.x ^ (27 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; norm_num
    rw [h_step_hyp_882, ← one_div, le_div_iff₀ h_lt_hyp_606]
    exact hk
  have h_lt_hyp_1466 : (0 : ℝ) ≤ (⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℝ) := Nat.cast_nonneg _
  have hlen0 : 0 ≤ (R.L' p).artinGaloisDef_610 := by
    have e : (R.L' p).artinGaloisDef_610 = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
    rw [e]; exact mul_nonneg (by linarith) h_lt_hyp_260.le
  have h_lt_hyp_1542 : 0 ≤ 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log ArtinGaloisNs846.x +
      (⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).artinGaloisDef_610 + ((R.L' p).CoreArithmeticNs2718 : ℝ) * (R.L' p).g.η := by
    have h1 : 0 ≤ 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log ArtinGaloisNs846.x := by positivity
    have h2 : 0 ≤ (⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).artinGaloisDef_610 := mul_nonneg h_lt_hyp_1466 hlen0
    have h3 : 0 ≤ ((R.L' p).CoreArithmeticNs2718 : ℝ) * (R.L' p).g.η := by positivity
    linarith
  have h_step_hyp_47926 : 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log ArtinGaloisNs846.x +
      (⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).artinGaloisDef_610 + ((R.L' p).CoreArithmeticNs2718 : ℝ) * (R.L' p).g.η ≤
      10 * ArtinGaloisNs846.x ^ (-27 : ℝ) := by
    have h_step_hyp_40256 : 0 ≤ (⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℝ) * (2 * (R.L' p).g.η) := mul_nonneg h_lt_hyp_1466 (by linarith)
    have e : 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log ArtinGaloisNs846.x =
        2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log ArtinGaloisNs846.x) := by ring
    have e2 : (⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).artinGaloisDef_610 + 2 * (R.L' p).g.η) =
        (⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).artinGaloisDef_610 + (⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℝ) * (2 * (R.L' p).g.η) := by ring
    rw [e2] at hb
    rw [e]
    linarith
  have val_fld_5822 : (1 : ℝ) ≤ ArtinGaloisNs846.sc.T := by linarith [ArtinGaloisNs846.sc.artin_galois_le_lem_1846]
  have h_step_hyp_26740 : 1 ≤ ArtinGaloisNs846.h := le_trans (one_le_pow₀ val_fld_5822) ArtinGaloisNs846.prime_val_lt_lem_2.prop_fld_1688
  have h_ne_zero_hyp_1368 : 0 ≤ ArtinGaloisNs846.a₀ := by unfold ArtinGaloisNs692.a₀; positivity
  have hr : (R.r' : ℝ) ≤ 2 * ArtinGaloisNs846.x ^ 2 := by
    have h_mem_hyp_2814 : 1 ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
    have h_le_hyp_3136 : 1 ≤ ArtinGaloisNs846.sc.lo := le_trans (one_le_pow₀ h_mem_hyp_2814) ArtinGaloisNs846.prime_val_lt_lem_2.convex_measure_le_lem_1784
    have polynomial_rings_eq_lem_1442 : (1 : ℝ) ≤ (R.q₀ : ℝ) := by exact_mod_cast R.prime_fld_4.one_lt.le
    have h_le_hyp_8546 : (5 : ℝ) ≤ Q := by exact_mod_cast R.prop_fld_470
    have h_lt_hyp_2086 : (Q : ℝ) ^ R.r' ≤ ArtinGaloisNs846.q := by
      have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * ArtinGaloisNs846.sc.lo ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ polynomial_rings_eq_lem_1442) (one_le_pow₀ h_le_hyp_3136)
      have h2 : (Q : ℝ) ^ R.r' ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * ArtinGaloisNs846.sc.lo ^ 3) :=
        le_mul_of_one_le_right (by positivity) h1
      rw [← mul_assoc] at h2
      exact h2.trans R.prop_fld_1184
    have h_log_hyp_64 : 1 ≤ Real.log Q := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h_lt_hyp_742 : (0 : ℝ) < Q := by linarith
    have h3 := Real.log_le_log (by positivity) h_lt_hyp_2086
    rw [Real.log_pow] at h3
    have h4 : (R.r' : ℝ) ≤ R.r' * Real.log Q := le_mul_of_one_le_right (Nat.cast_nonneg _) h_log_hyp_64
    linarith [ArtinGaloisNs846.log_eventually_lem_2]
  have hn : (ArtinGaloisNs846.sc.n : ℝ) ≤ 2 * ArtinGaloisNs846.x := by
    rw [ArtinGaloisNs846.prime_val_lt_lem_2.n_eq]
    have := Nat.ceil_lt_add_one hxpos.le
    linarith
  have hcard : Fintype.card R.ArtinGaloisNs1844 = ArtinGaloisNs846.N + ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem := by
    simp [ArtinGaloisNs1672.ArtinGaloisNs1844, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h_abs_le_hyp_192 : (ArtinGaloisNs846.N : ℝ) ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin ArtinGaloisNs846.N)))
      (t := (Finset.univ : Finset (Fin ArtinGaloisNs846.I))) (f := ArtinGaloisNs846.core_arithmetic_eq_lem_17920) (fun _ _ => Finset.mem_univ _)
    have e : (ArtinGaloisNs846.N : ℝ) = ((Finset.univ : Finset (Fin ArtinGaloisNs846.N)).card : ℝ) := by simp
    rw [e, h]
    push_cast
    calc ∑ b : Fin ArtinGaloisNs846.I, ((Finset.univ.filter fun ν => ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b).card : ℝ)
        ≤ ∑ _b : Fin ArtinGaloisNs846.I, ArtinGaloisNs846.x := Finset.sum_le_sum fun b _ => ArtinGaloisNs846.card_le_fld_10 b
      _ = ArtinGaloisNs846.I * ArtinGaloisNs846.x := by simp
  have h_lt_hyp_1000 : 0 < ArtinGaloisNs846.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) ArtinGaloisNs846.prop_fld_2004
  have h_step_hyp_8892 : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.val_fld_2190
  have h_lt_hyp_1782 : 0 < R.coreArithmeticDef_826 := by unfold ArtinGaloisNs1672.coreArithmeticDef_826; exact div_pos h_lt_hyp_1000 (by linarith)
  have h_le_hyp_4180 : R.coreArithmeticDef_826 ≤ 1 / 10 := by
    unfold ArtinGaloisNs1672.coreArithmeticDef_826
    have := div_le_self h_lt_hyp_1000.le h_step_hyp_8892
    linarith [ArtinGaloisNs846.prop_fld_1322]
  have val_fld_2826 : (1 : ℝ) ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by nlinarith
  have h_step_hyp_59636 := R.prop_fld_724
  have h_step_hyp_56714 := R.prop_fld_2394
  have hxE : 0 < ArtinGaloisNs846.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := Real.rpow_pos_of_pos hxpos _
  have h_le_hyp_6204 : 2 ≤ R.schemeSchemeDef_22 := by
    unfold ArtinGaloisNs1672.schemeSchemeDef_22
    have h := Real.log_le_log hxE h_step_hyp_59636
    rw [Real.log_rpow hxpos] at h
    nlinarith
  have h_log_abs_le_hyp_4 : R.schemeSchemeDef_22 ≤ Real.log 2 + |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log ArtinGaloisNs846.x := by
    unfold ArtinGaloisNs1672.schemeSchemeDef_22
    have h_norm_lt_hyp_98 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_4.pos
    have h := Real.log_le_log h_norm_lt_hyp_98 h_step_hyp_56714
    rw [Real.log_mul (by norm_num) hxE.ne', Real.log_rpow hxpos] at h
    have := mul_le_mul_of_nonneg_right (le_abs_self ((a + 12) * (cH : ℝ) + 10 * (a + 8))) (by linarith : (0 : ℝ) ≤ Real.log ArtinGaloisNs846.x)
    linarith
  have hpc : (R.poly_coeff_mem_of_mvpoly_lem : ℝ) ≤ 3 * R.schemeSchemeDef_22 := by
    unfold ArtinGaloisNs1672.poly_coeff_mem_of_mvpoly_lem
    exact convex_measure_le_lem_2990 h_lt_hyp_1782 h_le_hyp_4180 h_le_hyp_6204
  have h_le_hyp_15234 : 1 ≤ R.poly_coeff_mem_of_mvpoly_lem := by unfold ArtinGaloisNs1672.poly_coeff_mem_of_mvpoly_lem convexMeasureDef_162; omega
  have hI1 : (1 : ℝ) ≤ ArtinGaloisNs846.I := by exact_mod_cast R.I_pos
  have hP0 : (0 : ℝ) < (Fintype.card R.ArtinGaloisNs1844 : ℝ) := by
    rw [hcard]
    have : 1 ≤ ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := R.I_pos; omega) (by omega))
    exact_mod_cast (by omega : 0 < ArtinGaloisNs846.N + ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem)
  have hP : (Fintype.card R.ArtinGaloisNs1844 : ℝ) ≤ 2 * ArtinGaloisNs846.I * ArtinGaloisNs846.x := by
    rw [hcard]
    push_cast
    have h3 : 3 * R.schemeSchemeDef_22 ≤ ArtinGaloisNs846.x := by linarith
    have : (ArtinGaloisNs846.I : ℝ) * R.poly_coeff_mem_of_mvpoly_lem ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x := mul_le_mul_of_nonneg_left (hpc.trans h3) (Nat.cast_nonneg _)
    linarith
  exact ArtinGaloisNs146.abelian_heights_le_of_log_lem_6 hx1 (Nat.cast_nonneg _) h_step_hyp_56972 h_ne_zero_hyp_1368 hI1 hP0 hP h_lt_hyp_1542 h_step_hyp_47926 (Nat.cast_nonneg _) hr
    (Nat.cast_nonneg _) hn

end ArtinDedekindLSeries.ArtinGaloisNs1490

end
