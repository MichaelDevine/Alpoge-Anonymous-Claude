module
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq
public import Proofs.ArtinGalois.ArtinDedekindLSeriesBlockLogLt
public import Proofs.ArtinGalois.ArtinGaloisNs1136ArtinGaloisEq
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEq

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs2096

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_2044 : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c : ℕ) (B : ℝ)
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


set_option maxHeartbeats 800000 in
theorem artin_galois_prop_lem_2096 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ p : R.supp, ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
      haveI := ArtinGaloisNs846.val_fld_724
      dist (R.IsZmodZmodExistsPred8 X)
          (core_arithmetic_prop_lem_1546 Finset.univ fun k => R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k)) ^ 2 ≤
        (ArtinGaloisNs846.I : ℝ) * ArtinGaloisNs846.x ^ (-25 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  obtain ⟨h_mem_hyp_2718, hB⟩ := artin_galois_le_lem_2044 (L := L) β₀ A a K₀ Q cH
  refine ⟨max cF 8, fun h_le_hyp_6298 hc convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  have hcF : cF ≤ h_le_hyp_6298 := le_trans (le_max_left _ _) hc
  have h_le_hyp_2116 : 8 ≤ h_le_hyp_6298 := le_trans (le_max_right _ _) hc
  obtain ⟨polynomial_rings_eq_lem_7034, hxF⟩ := hF h_le_hyp_6298 hcF convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max (max polynomial_rings_eq_lem_7034 h_mem_hyp_2718) (100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1)), fun ArtinGaloisNs846 R hx p X artinGaloisDef_1172 h_ideal_le_hyp_2 => ?_⟩
  have h_le_hyp_2488 : polynomial_rings_eq_lem_7034 ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_le_hyp_8726 : h_mem_hyp_2718 ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_le_hyp_1736 : 100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by
    have : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    exact_mod_cast this
  have h_step_hyp_39710 : 100 ≤ ArtinGaloisNs846.x := by nlinarith
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have hx1 : 1 ≤ ArtinGaloisNs846.x := by linarith
  haveI := ArtinGaloisNs846.val_fld_724
  obtain ⟨h_step_hyp_21108, h_step_hyp_30600, -, h_step_hyp_36928, h_step_hyp_56278, -, -, -, -, -, h_le_hyp_9248, -⟩ := hxF ArtinGaloisNs846 R h_le_hyp_2488
  have hX1 := hB convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c B ArtinGaloisNs846 R h_le_hyp_8726 p
  set E : SchemesCurvesNs564 L := R.L' p with hE
  have h_step_hyp_2238 : E.ConvexMeasureSitesNs2 h_le_hyp_6298 := R.prop_fld_1178 p.1 p.2
  set f : R.ArtinGaloisNs1844 → SchemesCurvesNs564.ArtinGaloisNs950 L := fun k => E.flat ArtinGaloisNs846.a₀ (R.S k) with h_step_hyp_3754
  have h_step_hyp_8398 : ∀ (b : Fin ArtinGaloisNs846.I) τ u, ∑ i ∈ Finset.range (E.CoreArithmeticNs2718 + 1), ∑ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b},
      R.S k.1 (E.MatrixLinearNs718 ^ i * τ) (u + i * Real.log E.P) ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) / 2 := by
    intro b τ u
    have := h_step_hyp_30600 p b τ u
    simpa only [ArtinGaloisNs1136.artin_galois_eq_of_sum_lem_10 R.absDef_362 b] using this
  have h_le_hyp_9482 : (0 : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 := by positivity
  have h_val_hyp_300 : ∀ k τ j, f k τ j ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := fun k τ j => by
    have h1 : (f k τ j : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 :=
      ArtinGaloisNs1136.artin_galois_le_of_log_sum_lem (h_step_hyp_21108 p (R.absDef_362 k)) h_le_hyp_9482 (h_step_hyp_8398 (R.absDef_362 k)) ⟨k, rfl⟩ τ j
    have h2 : (f k τ j : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by linarith [show (0 : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 from Nat.cast_nonneg _]
    exact_mod_cast h2
  have ha := R.prop_fld_306
  have val_fld_588 : (1 : ℝ) ≤ R.Z := by linarith [R.prop_fld_1142]
  have h_le_hyp_8398 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.one_lt.le
  have h_le_hyp_13488 : ArtinGaloisNs846.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ h_le_hyp_8398
    have h3 : 0 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [R.card_le_fld_14]
  have h_step_hyp_54742 : ArtinGaloisNs846.x ^ (120 : ℕ) ≤ R.Z := by
    refine le_trans ?_ h_le_hyp_13488
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hnx : (ArtinGaloisNs846.sc.n : ℝ) ≤ 2 * ArtinGaloisNs846.x := by
    have hn := ArtinGaloisNs846.prime_val_lt_lem_2.n_eq
    have hce := Nat.ceil_lt_add_one hx0.le
    rw [hn]
    linarith
  have h_diff_hyp : 0 < R.Z := by linarith
  have hcR : 8 ≤ R.matrixDef_284 := le_trans h_le_hyp_2116 h_step_hyp_2238.1
  have hU : MatrixLinearNs1134 (fun o (k : R.ArtinGaloisNs1844) => X k o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun o (k : R.ArtinGaloisNs1844) => X k o) (E' := fun o (b : Fin ArtinGaloisNs846.I) => artinGaloisDef_1172 b o) h_ideal_le_hyp_2
  have h_step_hyp_25466 : ∀ k, MatrixLinearNs1134 (X k) := fun k => (convex_measure_iff_lem_316.mp hU).1 k
  have h_mem_hyp_1064 : ∀ k, ArtinGaloisNs2378 ArtinGaloisNs846.w R.sc' R.matrixDef_284 R.B' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (E.IsSubmoduleIffPred (f k)) := fun k =>
    ⟨(h_step_hyp_36928 k).1, (h_step_hyp_36928 k).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, SchemesCurvesNs564.ArtinGaloisNs1624.convex_measure_le_lem_3034 E (fun τ j => h_val_hyp_300 k τ j)⟩
  set log_eventually_fld : R.ArtinGaloisNs1844 → ArtinGaloisNs846.w.W.M.F := fun k => R.ℛ.matrix_linear_exists_lem_470 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)) ArtinGaloisNs846.q (X k) with h_step_hyp_306
  set absDef_186 : R.ArtinGaloisNs1844 → ArtinGaloisNs846.w.W.M.F := fun k => R.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (f k)) ArtinGaloisNs846.q (X k) with hyc
  have h_step_hyp_40708 : R.IsZmodZmodExistsPred8 X = core_arithmetic_prop_lem_1546 Finset.univ log_eventually_fld := rfl
  show dist (R.IsZmodZmodExistsPred8 X) (core_arithmetic_prop_lem_1546 Finset.univ absDef_186) ^ 2 ≤ (ArtinGaloisNs846.I : ℝ) * ArtinGaloisNs846.x ^ (-25 : ℝ)
  have h_le_hyp_7908 : dist (R.IsZmodZmodExistsPred8 X) (core_arithmetic_prop_lem_1546 Finset.univ absDef_186) ^ 2 = ∑ k, dist (log_eventually_fld k) (absDef_186 k) ^ 2 := by
    rw [h_step_hyp_40708]
    exact ArtinGaloisNs36.sum_eq_lem_1434 (w := ArtinGaloisNs846.w) hU log_eventually_fld absDef_186
      (fun k => R.ℛ.coreArithmeticDef_824 (X k) (h_step_hyp_36928 k) h_step_hyp_56278 (h_step_hyp_25466 k)) (fun k => R.ℛ.coreArithmeticDef_824 (X k) (h_mem_hyp_1064 k) h_step_hyp_56278 (h_step_hyp_25466 k))
      (fun k => R.ℛ.fix (X k) (h_step_hyp_36928 k) h_step_hyp_56278 (h_step_hyp_25466 k)) (fun k => R.ℛ.fix (X k) (h_mem_hyp_1064 k) h_step_hyp_56278 (h_step_hyp_25466 k))
  have hk : ∀ k, dist (log_eventually_fld k) (absDef_186 k) ^ 2 ≤
      artinGaloisDef_168 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)) (E.IsSubmoduleIffPred (f k)) + R.sc'.e * R.sc'.T ^ 2 :=
    fun k => R.ℛ.card_prop_lem_98 (by omega) (by omega) (h_step_hyp_36928 k) (h_mem_hyp_1064 k) h_step_hyp_56278 (h_step_hyp_25466 k)
  have h_eq_hyp_4536 : ∀ b : Fin ArtinGaloisNs846.I, ∑ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b},
      artinGaloisDef_168 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k.1)) (E.IsSubmoduleIffPred (f k.1)) ≤
        Fintype.card (L ≃ₐ[ℚ] L) * ArtinGaloisNs846.sc.n * (8 * ArtinGaloisNs846.x ^ (-27 : ℝ)) := by
    intro b
    refine le_trans (SchemesCurvesNs564.card_sum_le_lem_152 (h_step_hyp_21108 p b) ArtinGaloisNs846.mvpolyPolyMvpolyDef_106) ?_
    exact mul_le_mul_of_nonneg_left hX1 (by positivity)
  have h_eq_hyp_1790 : ∑ k, artinGaloisDef_168 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)) (E.IsSubmoduleIffPred (f k)) ≤
      ArtinGaloisNs846.I * (Fintype.card (L ≃ₐ[ℚ] L) * ArtinGaloisNs846.sc.n * (8 * ArtinGaloisNs846.x ^ (-27 : ℝ))) := by
    rw [← Fintype.sum_fiberwise R.absDef_362 (fun k => artinGaloisDef_168 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)) (E.IsSubmoduleIffPred (f k)))]
    calc _ ≤ ∑ _b : Fin ArtinGaloisNs846.I, (Fintype.card (L ≃ₐ[ℚ] L) * ArtinGaloisNs846.sc.n * (8 * ArtinGaloisNs846.x ^ (-27 : ℝ)) : ℝ) :=
          Finset.sum_le_sum fun b _ => h_eq_hyp_4536 b
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have val_fld_5822 : (1 : ℝ) ≤ R.sc'.T := le_trans (by norm_num) R.sc'.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < R.sc'.T := by linarith
  have h_ideal_eq_hyp_18 : R.sc'.e * R.sc'.T ^ 2 ≤ (R.Z ^ 2)⁻¹ := by
    have he : R.sc'.e ≤ (R.sc'.T ^ R.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
    have h_eq_hyp_7790 : R.sc'.T ^ 8 ≤ R.sc'.T ^ R.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 hcR
    have hZT : R.Z ^ 8 ≤ R.sc'.T := le_trans (pow_le_pow_right₀ val_fld_588 h_le_hyp_2116) h_step_hyp_2238.2.1
    calc R.sc'.e * R.sc'.T ^ 2 ≤ (R.sc'.T ^ 8)⁻¹ * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos val_fld_2864 8) h_eq_hyp_7790)) (sq_nonneg _)
      _ = (R.sc'.T ^ 6)⁻¹ := by
          rw [show R.sc'.T ^ 8 = R.sc'.T ^ 6 * R.sc'.T ^ 2 by ring, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 val_fld_2864.ne'), mul_one]
      _ ≤ (R.sc'.T)⁻¹ := inv_anti₀ val_fld_2864 (le_self_pow₀ val_fld_5822 (by norm_num))
      _ ≤ (R.Z ^ 8)⁻¹ := inv_anti₀ (pow_pos h_diff_hyp 8) hZT
      _ ≤ (R.Z ^ 2)⁻¹ := inv_anti₀ (pow_pos h_diff_hyp 2) (pow_le_pow_right₀ val_fld_588 (by norm_num))
  have h_card_le_hyp_386 : (Fintype.card R.ArtinGaloisNs1844 : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z⁻¹ := by
    calc (Fintype.card R.ArtinGaloisNs1844 : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z * (R.Z ^ 2)⁻¹ :=
          mul_le_mul h_le_hyp_9248 h_ideal_eq_hyp_18 (mul_nonneg R.sc'.polynomial_rings_lt_lem_40.le (sq_nonneg _)) h_diff_hyp.le
      _ = R.Z⁻¹ := by rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ h_diff_hyp.ne', one_mul]
  have hs1 : ∑ k, dist (log_eventually_fld k) (absDef_186 k) ^ 2 ≤ ∑ k, artinGaloisDef_168 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)) (E.IsSubmoduleIffPred (f k)) +
      Fintype.card R.ArtinGaloisNs1844 * (R.sc'.e * R.sc'.T ^ 2) := by
    calc _ ≤ ∑ k, (artinGaloisDef_168 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)) (E.IsSubmoduleIffPred (f k)) + R.sc'.e * R.sc'.T ^ 2) :=
          Finset.sum_le_sum fun k _ => hk k
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_eq_hyp_3496 : ArtinGaloisNs846.x ^ (-27 : ℝ) = (ArtinGaloisNs846.x ^ 27)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have h_le_hyp_6742 : ArtinGaloisNs846.x ^ (-25 : ℝ) = (ArtinGaloisNs846.x ^ 25)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  set u : ℝ := (ArtinGaloisNs846.x ^ 25)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hx2 : (0 : ℝ) < ArtinGaloisNs846.x ^ 2 := by positivity
  have h_eq_hyp_9388 : (ArtinGaloisNs846.x ^ 27)⁻¹ = u * (ArtinGaloisNs846.x ^ 2)⁻¹ := by
    rw [hu, show ArtinGaloisNs846.x ^ 27 = ArtinGaloisNs846.x ^ 25 * ArtinGaloisNs846.x ^ 2 by ring, mul_inv]
  have hdx : 100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ ArtinGaloisNs846.x := by linarith
  have hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ArtinGaloisNs846.sc.n * 8 ≤ (16 / 100) * ArtinGaloisNs846.x ^ 2 := by
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hnx core_arithmetic_exists_lem_828
    have h2 := mul_le_mul_of_nonneg_right hdx hx0.le
    nlinarith
  have hB1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ArtinGaloisNs846.sc.n * (8 * ArtinGaloisNs846.x ^ (-27 : ℝ)) ≤ (16 / 100) * u := by
    rw [h_eq_hyp_3496, h_eq_hyp_9388]
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ArtinGaloisNs846.sc.n * (8 * (u * (ArtinGaloisNs846.x ^ 2)⁻¹)) =
          ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ArtinGaloisNs846.sc.n * 8) * (ArtinGaloisNs846.x ^ 2)⁻¹ * u := by ring
      _ ≤ ((16 / 100) * ArtinGaloisNs846.x ^ 2) * (ArtinGaloisNs846.x ^ 2)⁻¹ * u := by gcongr
      _ = (16 / 100) * u := by field_simp
  have h_step_hyp_21332 : R.Z⁻¹ ≤ u / 100 := by
    have h1 : 100 * ArtinGaloisNs846.x ^ 25 ≤ R.Z := by
      have h2 : 100 * ArtinGaloisNs846.x ^ 25 ≤ ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ 25 := mul_le_mul_of_nonneg_right h_step_hyp_39710 (by positivity)
      have h3 : ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ 25 ≤ ArtinGaloisNs846.x ^ (120 : ℕ) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
      linarith
    calc R.Z⁻¹ ≤ (100 * ArtinGaloisNs846.x ^ 25)⁻¹ := inv_anti₀ (by positivity) h1
      _ = u / 100 := by rw [hu, mul_inv]; ring
  have hI1 : (1 : ℝ) ≤ ArtinGaloisNs846.I := by exact_mod_cast R.I_pos
  have hI0 : (0 : ℝ) ≤ ArtinGaloisNs846.I := by linarith
  have h_eq_hyp_1326 : (ArtinGaloisNs846.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * ArtinGaloisNs846.sc.n * (8 * ArtinGaloisNs846.x ^ (-27 : ℝ))) ≤
      ArtinGaloisNs846.I * ((16 / 100) * u) := mul_le_mul_of_nonneg_left hB1 hI0
  rw [h_le_hyp_7908, h_le_hyp_6742]
  have h_step_hyp_37866 : u / 100 ≤ ArtinGaloisNs846.I * u / 100 := by
    have := mul_le_mul_of_nonneg_right hI1 hu0.le
    linarith
  nlinarith [hs1, h_eq_hyp_1790, h_card_le_hyp_386, h_eq_hyp_1326, h_step_hyp_21332, h_step_hyp_37866]

end ArtinDedekindLSeries.ArtinGaloisNs2096

end
