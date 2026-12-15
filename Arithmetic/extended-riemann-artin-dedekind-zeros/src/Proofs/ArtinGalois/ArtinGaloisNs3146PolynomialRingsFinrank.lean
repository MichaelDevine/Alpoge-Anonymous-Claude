module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs3146

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem polynomial_rings_prop_of_finrank_lem : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c : ℕ) (B : ℝ)
    (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ →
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
  have h_le_hyp_8778 : 1 ≤ CoreArithmeticNs816 := by
    have : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
    linarith
  have h_log_abs_le_hyp_6 : 0 ≤ |CombinatoricsGraphNs140| * Real.log ArtinGaloisNs846.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_log_abs_le_hyp_12 : 0 ≤ |CoreArithmeticNs816| * Real.log ArtinGaloisNs846.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_step_hyp_4164 : 3 * (|CoreArithmeticNs816| * Real.log ArtinGaloisNs846.x) + |CombinatoricsGraphNs140| * Real.log ArtinGaloisNs846.x + 3 ≤ ArtinGaloisNs846.x := by
    have e : (3 * |CoreArithmeticNs816| + |CombinatoricsGraphNs140|) * Real.log ArtinGaloisNs846.x = 3 * (|CoreArithmeticNs816| * Real.log ArtinGaloisNs846.x) + |CombinatoricsGraphNs140| * Real.log ArtinGaloisNs846.x := by ring
    linarith
  have h_le_hyp_11980 : ArtinGaloisNs846.x ≤ R.q₀ := by
    have h1 : ArtinGaloisNs846.x ^ (1 : ℝ) ≤ ArtinGaloisNs846.x ^ CoreArithmeticNs816 := Real.rpow_le_rpow_of_exponent_le hx1 h_le_hyp_8778
    rw [Real.rpow_one] at h1
    exact h1.trans R.prop_fld_724
  have h_lt_hyp_1290 : (0 : ℝ) < R.q₀ := by linarith
  have h_log_hyp_70 : 2 ≤ Real.log R.q₀ := h_log_hyp_534.trans (Real.log_le_log hxpos h_le_hyp_11980)
  intro p hP
  have h_eq_hyp_2692 : (R.L' p).N₁ = ⌈ArtinGaloisNs846.x ^ (2 * (a + 30))⌉₊ := R.prop_fld_2336 p.1 p.2
  have h_log_eq_hyp_2 : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * ArtinGaloisNs846.x ^ (a + 30)⌉₊ := R.log_eq_fld p.1 p.2
  rw [hP] at h_log_eq_hyp_2
  have h_log_eq_hyp_4 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log R.q₀ := by
    rw [← hP]; exact (R.L' p).IsConvexMeasureLePred64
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
  have h_log_lt_hyp : 0 < Real.log R.q₀ := by linarith
  have h_lt_hyp_260 : 0 < η := by
    have h0 : 0 < n1 * m1 * η := h_log_eq_hyp_4 ▸ h_log_lt_hyp
    exact pos_of_mul_pos_right h0 (by positivity)
  have h_log_le_hyp_82 : Real.log R.q₀ * t ≤ m1 := by rw [hm1, h_log_eq_hyp_2]; exact Nat.le_ceil _
  have h_le_hyp_3704 : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h_log_le_hyp_82 (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log R.q₀ * t) = n1 * η * t * Real.log R.q₀ := by ring
    have e2 : n1 * η * m1 = 1 * Real.log R.q₀ := by rw [← h_log_eq_hyp_4]; ring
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

end ArtinDedekindLSeries.ArtinGaloisNs3146
