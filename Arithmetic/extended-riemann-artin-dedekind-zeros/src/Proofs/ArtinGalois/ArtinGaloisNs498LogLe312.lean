module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs498

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_le_lem_312 (C : ℝ) (hC : 0 < C) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → C * Real.log x ^ 3 ≤ x := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (inv_pos.2 hC)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max x₀ 0, fun x hx => ?_⟩
  have h1 := hx₀ x (le_trans (le_max_left _ _) hx)
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  simp only [Real.norm_eq_abs, id] at h1
  rw [abs_of_nonneg hx0] at h1
  have h3 : Real.log x ^ 3 ≤ C⁻¹ * x := le_trans (le_abs_self _) h1
  calc C * Real.log x ^ 3 ≤ C * (C⁻¹ * x) := mul_le_mul_of_nonneg_left h3 hC.le
    _ = x := by field_simp

theorem artin_galois_le_lem_3500 (sc : CoreArithmeticNs3364) : sc.lo ≤ sc.Y := by
  have coeff_ne_zero_of_val_lem : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := coeff_ne_zero_of_val_lem
  exact le_trans (sc.computable_exists_lem_38 P hP).1 (sc.computable_exists_lem_38 P hP).2

theorem log_exp_le_lem_20 {r : ℝ} (hr : 0 < r) (k : ℕ) : r ^ k = Real.exp (k * Real.log r) := by
  rw [Real.exp_nat_mul, Real.exp_log hr]

theorem artin_galois_le_lem_2762 {x ℓ D m n : ℝ} (hℓ : 1 ≤ ℓ) (hx : 1 ≤ x) (hD : 0 ≤ D)
    (hm : m ≤ x * ℓ ^ 2 + 1) (hn : n ≤ x + 1) (h_eq_hyp_6070 : 100 * D * ℓ ^ 3 ≤ x) :
    20 * (m * (D * ℓ)) + 20 * (n * (D * ℓ)) + 20 * (D * ℓ) ≤ x ^ 2 := by
  have hxl : x ≤ x * ℓ ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hℓ)
  have h1 : m + n + 1 ≤ 5 * (x * ℓ ^ 2) := by linarith
  have h2 : 0 ≤ D * ℓ := mul_nonneg hD (by linarith)
  calc 20 * (m * (D * ℓ)) + 20 * (n * (D * ℓ)) + 20 * (D * ℓ) = 20 * ((m + n + 1) * (D * ℓ)) := by ring
    _ ≤ 20 * (5 * (x * ℓ ^ 2) * (D * ℓ)) := by
      have := mul_le_mul_of_nonneg_right h1 h2
      linarith
    _ = x * (100 * D * ℓ ^ 3) := by ring
    _ ≤ x * x := mul_le_mul_of_nonneg_left h_eq_hyp_6070 (by linarith)
    _ = x ^ 2 := by ring

theorem coreArithmeticDef_60 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
      (∀ p : R.supp, (R.L' p).IsArtinGaloisLePred72 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.q ∧ (R.L' p).SchemesCurvesNs40 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2) R.q' ∧
        R.q' * (R.L' p).Υ ≤ (R.L' p).top ∧ ((ArtinGaloisNs846.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2))) ∧
      (∀ p ∈ R.artinGaloisDef_78, (R.L' p).IsArtinGaloisLePred72 ArtinGaloisNs846.sc.n R.r' ArtinGaloisNs846.q) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → (R.L' p).SchemesCurvesNs40 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.sc.n R.q') := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_le_hyp_6298 _ convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |B| + 2 + 2 * |E| := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨x₁, hx₁⟩ := log_le_lem_312 (100 * D + 1) (by positivity)
  refine ⟨max (max x₁ (Real.exp 1)) (5 + 5 * D), fun ArtinGaloisNs846 R hx => ?_⟩
  have hx1 : x₁ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_eq_hyp_2324 : 5 + 5 * D ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < ArtinGaloisNs846.x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have val_fld_1682 : 1 ≤ Real.log ArtinGaloisNs846.x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have h_ne_zero_hyp_608 : 0 ≤ Real.log ArtinGaloisNs846.x := by linarith
  have h_eq_hyp_6070 : 100 * D * Real.log ArtinGaloisNs846.x ^ 3 ≤ ArtinGaloisNs846.x := by
    have h := hx₁ ArtinGaloisNs846.x hx1
    have : 0 ≤ Real.log ArtinGaloisNs846.x ^ 3 := by positivity
    linarith
  have ha : 0 ≤ a := R.prop_fld_306
  have h_le_hyp_11060 : (1 : ℝ) ≤ cH := by exact_mod_cast R.prop_fld_356
  have val_fld_2826 : 1 ≤ E := by
    have : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
    rw [hE]; linarith
  have h_abs_hyp_176 : |E| = E := abs_of_nonneg (by linarith)
  have h_lt_hyp_1290 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_4.pos
  have hxE : 0 < ArtinGaloisNs846.x ^ E := Real.rpow_pos_of_pos hx0 E
  have h_le_hyp_272 : Real.log R.q₀ ≤ Real.log 2 + E * Real.log ArtinGaloisNs846.x := by
    have h := Real.log_le_log h_lt_hyp_1290 (show (R.q₀ : ℝ) ≤ 2 * ArtinGaloisNs846.x ^ E by rw [hE]; exact R.prop_fld_2394)
    rwa [Real.log_mul (by norm_num) hxE.ne', Real.log_rpow hx0] at h
  have h_log_le_hyp_426 : E * Real.log ArtinGaloisNs846.x ≤ Real.log R.q₀ := by
    have h := Real.log_le_log hxE (show ArtinGaloisNs846.x ^ E ≤ (R.q₀ : ℝ) by rw [hE]; exact R.prop_fld_724)
    rwa [Real.log_rpow hx0] at h
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_coeff_nat_deg_eq_hyp_2 : 0 ≤ |B| * Real.log ArtinGaloisNs846.x := mul_nonneg (abs_nonneg B) h_ne_zero_hyp_608
  have h_step_hyp_46626 : 2 * Real.log R.q₀ ≤ D * Real.log ArtinGaloisNs846.x := by
    rw [hD, h_abs_hyp_176]; linarith
  have h_step_hyp_4898 : Real.log ArtinGaloisNs846.x ≤ E * Real.log ArtinGaloisNs846.x := le_mul_of_one_le_left h_ne_zero_hyp_608 val_fld_2826
  have hlg : Real.log ArtinGaloisNs846.x ≤ Real.log R.q₀ := le_trans h_step_hyp_4898 h_log_le_hyp_426
  have hg0 : 0 ≤ Real.log R.q₀ := by linarith
  have h_closed_hyp_32 := ArtinGaloisNs846.prime_val_lt_lem_2
  have val_fld_588 : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.prop_fld_1142
  have h_step_hyp_26740 : 1 ≤ ArtinGaloisNs846.h := le_trans (one_le_pow₀ val_fld_588) R.prop_fld_1728
  have hT : (100 : ℝ) ≤ ArtinGaloisNs846.sc.T := ArtinGaloisNs846.sc.artin_galois_le_lem_1846
  have h_le_hyp_3136 : 1 ≤ ArtinGaloisNs846.sc.lo := by
    have h1 : (1 : ℝ) ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 (by linarith)
    exact le_trans (one_le_pow₀ h1) h_closed_hyp_32.convex_measure_le_lem_1784
  have h_le_hyp_11400 := artin_galois_le_lem_3500 ArtinGaloisNs846.sc
  have h_mem_hyp_2608 : 0 < ArtinGaloisNs846.sc.Y := by linarith
  have h_le_hyp_15048 : 0 < ArtinGaloisNs846.sc.lo := by linarith
  have h_log_le_hyp_208 : 0 ≤ Real.log ArtinGaloisNs846.sc.lo := Real.log_nonneg h_le_hyp_3136
  have h_step_hyp_21018 : Real.log ArtinGaloisNs846.sc.lo ≤ Real.log ArtinGaloisNs846.sc.Y := Real.log_le_log h_le_hyp_15048 h_le_hyp_11400
  have hyw : Real.log ArtinGaloisNs846.sc.Y ≤ D * Real.log ArtinGaloisNs846.x := by
    have h := h_closed_hyp_32.log_le_fld_68
    have : B * Real.log ArtinGaloisNs846.x ≤ |B| * Real.log ArtinGaloisNs846.x := mul_le_mul_of_nonneg_right (le_abs_self B) h_ne_zero_hyp_608
    have : 0 ≤ |E| * Real.log ArtinGaloisNs846.x := mul_nonneg (abs_nonneg E) h_ne_zero_hyp_608
    rw [hD]; linarith
  have h_log_height_eq_hyp_10 : Real.log ArtinGaloisNs846.sc.lo ≤ D * Real.log ArtinGaloisNs846.x := le_trans h_step_hyp_21018 hyw
  have hw0 : 0 ≤ D * Real.log ArtinGaloisNs846.x := mul_nonneg hD0 h_ne_zero_hyp_608
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < ArtinGaloisNs846.q := by
    have := ArtinGaloisNs846.val_fld_724.out
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_eq_hyp_3938 := ArtinGaloisNs846.log_le_fld_28
  have h_log_le_hyp_652 := ArtinGaloisNs846.log_eventually_lem_2
  have h_step_hyp_59316 : ArtinGaloisNs846.x ^ 3 ≤ R.Z := by
    have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.prime_fld_4.one_lt.le)
    have h2 : ArtinGaloisNs846.x ^ (3 : ℕ) ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have h3 : 0 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    exact le_trans h2 (le_trans (le_mul_of_one_le_left h3 h1) R.card_le_fld_14)
  have hx3 : 3 * ArtinGaloisNs846.x ^ 2 + 1 ≤ ArtinGaloisNs846.x ^ 3 := by
    have h1 : 5 * ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : 1 ≤ ArtinGaloisNs846.x ^ 2 := one_le_pow₀ (by linarith)
    calc 3 * ArtinGaloisNs846.x ^ 2 + 1 ≤ 5 * ArtinGaloisNs846.x ^ 2 := by linarith
      _ ≤ ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ 2 := h1
      _ = ArtinGaloisNs846.x ^ 3 := by ring
  have h_le_hyp_11548 : R.Z ≤ R.Z ^ 5 := le_self_pow₀ val_fld_588 (by norm_num)
  have hZ2 : R.Z ≤ R.Z ^ 2 := le_self_pow₀ val_fld_588 (by norm_num)
  have convex_measure_eq_lem_4736 : ArtinGaloisNs846.sc.n = ⌈ArtinGaloisNs846.x⌉₊ := h_closed_hyp_32.n_eq
  have tensor_liouville_le_lem_258 : (ArtinGaloisNs846.sc.n : ℝ) ≤ ArtinGaloisNs846.x + 1 := by rw [convex_measure_eq_lem_4736]; exact (Nat.ceil_lt_add_one hx0.le).le
  have hn_ge : ArtinGaloisNs846.x ≤ (ArtinGaloisNs846.sc.n : ℝ) := by rw [convex_measure_eq_lem_4736]; exact Nat.le_ceil _
  have h_step_hyp_54488 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2)).le
  have h_norm_lt_hyp_26 := artin_galois_le_lem_2762 val_fld_1682 (by linarith : (1 : ℝ) ≤ ArtinGaloisNs846.x) hD0 h_step_hyp_54488 tensor_liouville_le_lem_258 h_eq_hyp_6070
  have hmw : 0 ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) * (D * Real.log ArtinGaloisNs846.x) := mul_nonneg (Nat.cast_nonneg _) hw0
  have h_step_hyp_41738 : 0 ≤ (ArtinGaloisNs846.sc.n : ℝ) * (D * Real.log ArtinGaloisNs846.x) := mul_nonneg (Nat.cast_nonneg _) hw0
  have h_step_hyp_32508 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) * Real.log ArtinGaloisNs846.sc.Y ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * (D * Real.log ArtinGaloisNs846.x) :=
    mul_le_mul_of_nonneg_left hyw (Nat.cast_nonneg _)
  have hny : (ArtinGaloisNs846.sc.n : ℝ) * Real.log ArtinGaloisNs846.sc.Y ≤ ArtinGaloisNs846.sc.n * (D * Real.log ArtinGaloisNs846.x) :=
    mul_le_mul_of_nonneg_left hyw (Nat.cast_nonneg _)
  have hng : (ArtinGaloisNs846.sc.n : ℝ) * Real.log R.q₀ ≤ ArtinGaloisNs846.sc.n * (D * Real.log ArtinGaloisNs846.x) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h_eq_hyp_8206 : Q < R.q₀ := lt_of_le_of_lt R.prop_fld_1034 R.val_fld_690
  have h_lt_hyp_742 : (0 : ℝ) < Q := by exact_mod_cast R.prime_fld.pos
  have h_le_hyp_7830 : Real.log Q ≤ Real.log R.q₀ := Real.log_le_log h_lt_hyp_742 (by exact_mod_cast h_eq_hyp_8206.le)
  have h_eq_hyp_6834 : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n := by
    simp only [ArtinGaloisNs1672.q']; push_cast; ring
  have h_norm_le_hyp_102 : (R.q' : ℝ) ≤ ArtinGaloisNs846.q := by
    rw [h_eq_hyp_6834]
    have h := R.prop_fld_1184
    have h1 : 1 ≤ ArtinGaloisNs846.sc.lo ^ 3 := one_le_pow₀ h_le_hyp_3136
    have h2 : 0 ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n := by positivity
    calc (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * 1 := by ring
      _ ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * ArtinGaloisNs846.sc.lo ^ 3 := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ ArtinGaloisNs846.q := h
  have h_le_hyp_4044 : R.q' ≤ ArtinGaloisNs846.q := by exact_mod_cast h_norm_le_hyp_102
  have h_step_hyp_20778 : 0 < (Q : ℝ) * ArtinGaloisNs846.sc.lo ^ 3 := mul_pos h_lt_hyp_742 (pow_pos h_le_hyp_15048 3)
  have h_step_hyp_2478 : ∀ X : ℝ, X * ((Q : ℝ) * ArtinGaloisNs846.sc.lo ^ 3) ≤ ArtinGaloisNs846.q → X < R.q' := by
    intro X hX
    have h := R.val_fld_1696
    have e : (Q : ℝ) ^ (R.r' + 1) * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * ArtinGaloisNs846.sc.lo ^ 3 =
        ((Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n) * ((Q : ℝ) * ArtinGaloisNs846.sc.lo ^ 3) := by ring
    rw [e] at h
    rw [h_eq_hyp_6834]
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hX h) h_step_hyp_20778.le
  have h_log_exp_eq_hyp : (Q : ℝ) * ArtinGaloisNs846.sc.lo ^ 3 = Real.exp (Real.log Q + 3 * Real.log ArtinGaloisNs846.sc.lo) := by
    rw [Real.exp_add, Real.exp_log h_lt_hyp_742, log_exp_le_lem_20 h_le_hyp_15048]
    norm_num
  have eq : (ArtinGaloisNs846.q : ℝ) = Real.exp (Real.log ArtinGaloisNs846.q) := (Real.exp_log polynomial_rings_eq_lem_1442).symm
  have pf : ∀ p : R.supp, (5 : ℝ) ≤ ((R.L' p).P : ℝ) ∧ ((R.L' p).P : ℝ) ≤ (R.q₀ : ℝ) ^ 2 ∧
      ((R.L' p).Υ : ℝ) ≤ ((R.L' p).P : ℝ) * ArtinGaloisNs846.sc.lo ^ 2 ∧ (R.L' p).sc.Y = ArtinGaloisNs846.sc.Y ∧
      ((R.L' p).top : ℝ) = ((R.L' p).P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
    intro p
    have h5 : 5 ≤ (R.L' p).P := (R.pl p.1 p.2).core_arithmetic_le_lem_6742
    have hmem := (R.mem_supp p.1).1 p.2
    have h_abs_le_hyp_186 : (R.L' p).P ≤ R.q₀ ^ 2 := by
      show (p.1.1.P : ℕ) ≤ R.q₀ ^ 2
      rcases hmem with h | h
      · exact h.2
      · rw [h]; exact le_trans h_eq_hyp_8206.le (Nat.le_self_pow two_ne_zero _)
    refine ⟨by exact_mod_cast h5, by exact_mod_cast h_abs_le_hyp_186, ?_, R.Y'_eq, Nat.cast_pow _ _⟩
    calc ((R.L' p).Υ : ℝ) = (((p.1.1.P : ℕ) : ℝ)) ^ (R.pl p.1 p.2).υ := Nat.cast_pow _ _
      _ ≤ _ := by rw [← R.prop_fld_1988]; exact (R.pl p.1 p.2).prop_fld_170
  have mvpoly_poly_le_of_submodule_lem : ∀ p : R.supp, 0 < ((R.L' p).P : ℝ) ∧ 1 ≤ Real.log ((R.L' p).P : ℝ) ∧
      Real.log ((R.L' p).P : ℝ) ≤ D * Real.log ArtinGaloisNs846.x ∧
      (∀ k : ℕ, ((R.L' p).Υ : ℝ) ^ k ≤
        Real.exp (k * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log ArtinGaloisNs846.sc.lo))) := by
    intro p
    obtain ⟨h_step_hyp_29356, h_eq_hyp_1520, h_le_hyp_814, -, -⟩ := pf p
    have h_lt_hyp_200 : (0 : ℝ) < (R.L' p).P := by linarith
    refine ⟨h_lt_hyp_200, ?_, ?_, ?_⟩
    · have he : Real.exp 1 ≤ 5 := by
        have := Real.exp_one_lt_d9
        norm_num at this
        linarith
      have := Real.log_le_log (Real.exp_pos 1) (le_trans he h_step_hyp_29356)
      rwa [Real.log_exp] at this
    · have h := Real.log_le_log h_lt_hyp_200 h_eq_hyp_1520
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    · intro k
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      calc ((R.L' p).Υ : ℝ) ≤ ((R.L' p).P : ℝ) * ArtinGaloisNs846.sc.lo ^ 2 := h_le_hyp_814
        _ = Real.exp (Real.log ((R.L' p).P : ℝ) + 2 * Real.log ArtinGaloisNs846.sc.lo) := by
          rw [Real.exp_add, Real.exp_log h_lt_hyp_200, log_exp_le_lem_20 h_le_hyp_15048 2]; norm_num
  have h_step_hyp_23288 : ∀ p : R.supp, (ArtinGaloisNs846.q : ℝ) * (R.L' p).Υ ≤
      Real.exp (Real.log ArtinGaloisNs846.q + (Real.log ((R.L' p).P : ℝ) + 2 * Real.log ArtinGaloisNs846.sc.lo)) := by
    intro p
    obtain ⟨-, -, -, h_step_hyp_60100⟩ := mvpoly_poly_le_of_submodule_lem p
    have h := h_step_hyp_60100 1
    rw [pow_one, Nat.cast_one, one_mul] at h
    rw [Real.exp_add, Real.exp_log polynomial_rings_eq_lem_1442]
    exact mul_le_mul_of_nonneg_left h polynomial_rings_eq_lem_1442.le
  have h_le_hyp_5766 : ∀ p : R.supp, ArtinGaloisNs846.q * (R.L' p).Υ ≤ (R.L' p).top := by
    intro p
    obtain ⟨h_lt_hyp_200, h_lt_hyp_1558, h_step_hyp_18680, -⟩ := mvpoly_poly_le_of_submodule_lem p
    obtain ⟨-, -, -, -, htop⟩ := pf p
    have hc : R.Z ^ 5 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : (R.Z ^ 5 - 1) * 1 ≤ (R.Z ^ 5 - 1) * Real.log ((R.L' p).P : ℝ) :=
      mul_le_mul_of_nonneg_left h_lt_hyp_1558 (by linarith)
    have h2 : R.Z ^ 5 * Real.log ((R.L' p).P : ℝ) ≤ (⌈R.Z ^ 5⌉₊ : ℝ) * Real.log ((R.L' p).P : ℝ) :=
      mul_le_mul_of_nonneg_right hc (by linarith)
    have : (ArtinGaloisNs846.q : ℝ) * (R.L' p).Υ ≤ (R.L' p).top := by
      rw [htop, log_exp_le_lem_20 h_lt_hyp_200]
      refine le_trans (h_step_hyp_23288 p) (Real.exp_le_exp.2 ?_)
      linarith
    exact_mod_cast this
  have h_step_hyp_42992 : ∀ p : R.supp, (ArtinGaloisNs846.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2) := by
    intro p
    obtain ⟨-, -, h_step_hyp_18680, -⟩ := mvpoly_poly_le_of_submodule_lem p
    refine le_trans (h_step_hyp_23288 p) (Real.exp_le_exp.2 ?_)
    linarith
  have h_le_hyp_8332 : ∀ p : R.supp, R.q' * (R.L' p).Υ ≤ (R.L' p).top :=
    fun p => le_trans (Nat.mul_le_mul_right _ h_le_hyp_4044) (h_le_hyp_5766 p)
  have h_step_hyp_20876 : ∀ p : R.supp, (R.L' p).sc.Y ^ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
    intro p
    obtain ⟨-, -, h_step_hyp_18680, h_step_hyp_60100⟩ := mvpoly_poly_le_of_submodule_lem p
    obtain ⟨-, -, -, hY, -⟩ := pf p
    rw [hY]
    apply h_step_hyp_2478
    rw [h_log_exp_eq_hyp, log_exp_le_lem_20 h_mem_hyp_2608]
    calc Real.exp (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log ArtinGaloisNs846.sc.Y) * ((R.L' p).Υ : ℝ) ^ 2 *
          Real.exp (Real.log Q + 3 * Real.log ArtinGaloisNs846.sc.lo)
        ≤ Real.exp (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log ArtinGaloisNs846.sc.Y) *
          Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log ArtinGaloisNs846.sc.lo)) *
          Real.exp (Real.log Q + 3 * Real.log ArtinGaloisNs846.sc.lo) := by
          gcongr; exact_mod_cast h_step_hyp_60100 2
      _ ≤ Real.exp (Real.log ArtinGaloisNs846.q) := by
          rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
      _ = ArtinGaloisNs846.q := Real.exp_log polynomial_rings_eq_lem_1442
  have h_step_hyp_52740 : ∀ p : R.supp, (R.L' p).P ^ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2) * (R.L' p).Υ ^ 2 ≤ R.q' := by
    intro p
    obtain ⟨h_lt_hyp_200, h_lt_hyp_1558, h_step_hyp_18680, h_step_hyp_60100⟩ := mvpoly_poly_le_of_submodule_lem p
    have hd : ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by exact_mod_cast Nat.div_le_self _ _
    have core_arithmetic_prop_of_abs_lem_6 : ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * (D * Real.log ArtinGaloisNs846.x) :=
      le_trans (mul_le_mul_of_nonneg_right hd (by linarith))
        (mul_le_mul_of_nonneg_left h_step_hyp_18680 (Nat.cast_nonneg _))
    have : ((R.L' p).P : ℝ) ^ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2) * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
      apply h_step_hyp_2478
      rw [h_log_exp_eq_hyp, log_exp_le_lem_20 h_lt_hyp_200]
      calc Real.exp (((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)) * ((R.L' p).Υ : ℝ) ^ 2 *
            Real.exp (Real.log Q + 3 * Real.log ArtinGaloisNs846.sc.lo)
          ≤ Real.exp (((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)) *
            Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log ArtinGaloisNs846.sc.lo)) *
            Real.exp (Real.log Q + 3 * Real.log ArtinGaloisNs846.sc.lo) := by
            gcongr; exact_mod_cast h_step_hyp_60100 2
        _ ≤ Real.exp (Real.log ArtinGaloisNs846.q) := by
            rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = ArtinGaloisNs846.q := Real.exp_log polynomial_rings_eq_lem_1442
    exact_mod_cast this.le
  refine ⟨fun p => ⟨?_, ?_, h_le_hyp_8332 p, h_step_hyp_42992 p⟩, fun p hp => ?_, fun p hp => ?_⟩
  ·
    obtain ⟨h_lt_hyp_200, h_lt_hyp_1558, h_step_hyp_18680, h_step_hyp_60100⟩ := mvpoly_poly_le_of_submodule_lem p
    obtain ⟨-, -, -, hY, -⟩ := pf p
    unfold SchemesCurvesNs564.IsArtinGaloisLePred72
    refine ⟨?_, ?_, Or.inl (h_le_hyp_5766 p)⟩
    · rw [hY, log_exp_le_lem_20 h_mem_hyp_2608]
      calc Real.exp (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log ArtinGaloisNs846.sc.Y) * ((R.L' p).Υ : ℝ) ^ 4
          ≤ Real.exp (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log ArtinGaloisNs846.sc.Y) *
            Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log ArtinGaloisNs846.sc.lo)) := by
            gcongr; exact_mod_cast h_step_hyp_60100 4
        _ ≤ Real.exp (Real.log ArtinGaloisNs846.q) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = ArtinGaloisNs846.q := Real.exp_log polynomial_rings_eq_lem_1442
    · have hmp : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) * Real.log ((R.L' p).P : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * (D * Real.log ArtinGaloisNs846.x) :=
        mul_le_mul_of_nonneg_left h_step_hyp_18680 (Nat.cast_nonneg _)
      have : ((R.L' p).P : ℝ) ^ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ((R.L' p).Υ : ℝ) ^ 4 ≤ ArtinGaloisNs846.q := by
        rw [log_exp_le_lem_20 h_lt_hyp_200]
        calc Real.exp (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log ((R.L' p).P : ℝ)) * ((R.L' p).Υ : ℝ) ^ 4
            ≤ Real.exp (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log ((R.L' p).P : ℝ)) *
              Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log ArtinGaloisNs846.sc.lo)) := by
              gcongr; exact_mod_cast h_step_hyp_60100 4
          _ ≤ Real.exp (Real.log ArtinGaloisNs846.q) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
          _ = ArtinGaloisNs846.q := Real.exp_log polynomial_rings_eq_lem_1442
      exact_mod_cast this
  ·
    unfold SchemesCurvesNs564.SchemesCurvesNs40
    exact ⟨(h_step_hyp_20876 p).le, h_step_hyp_52740 p, Or.inl (h_le_hyp_8332 p)⟩
  ·
    have hPQ : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2
    obtain ⟨h_lt_hyp_200, h_lt_hyp_1558, h_step_hyp_18680, h_step_hyp_60100⟩ := mvpoly_poly_le_of_submodule_lem p
    obtain ⟨-, -, h_le_hyp_814, hY, -⟩ := pf p
    have hQP : ((R.L' p).P : ℝ) = Q := by
      show ((p.1.1.P : ℕ) : ℝ) = Q
      exact_mod_cast hPQ
    unfold SchemesCurvesNs564.IsArtinGaloisLePred72
    refine ⟨?_, ?_, Or.inl (h_le_hyp_5766 p)⟩
    · rw [hY, log_exp_le_lem_20 h_mem_hyp_2608]
      calc Real.exp (ArtinGaloisNs846.sc.n * Real.log ArtinGaloisNs846.sc.Y) * ((R.L' p).Υ : ℝ) ^ 4
          ≤ Real.exp (ArtinGaloisNs846.sc.n * Real.log ArtinGaloisNs846.sc.Y) *
            Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log ArtinGaloisNs846.sc.lo)) := by
            gcongr; exact_mod_cast h_step_hyp_60100 4
        _ ≤ Real.exp (Real.log ArtinGaloisNs846.q) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = ArtinGaloisNs846.q := Real.exp_log polynomial_rings_eq_lem_1442
    · have h_step_hyp_47216 : (Q : ℝ) ^ 4 * ArtinGaloisNs846.sc.lo ^ 5 ≤ (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n := by
        rw [log_exp_le_lem_20 h_lt_hyp_742, log_exp_le_lem_20 h_le_hyp_15048, log_exp_le_lem_20 h_lt_hyp_1290, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have h1 : ArtinGaloisNs846.x * Real.log R.q₀ ≤ ArtinGaloisNs846.sc.n * Real.log R.q₀ := mul_le_mul_of_nonneg_right hn_ge hg0
        have h2 : (ArtinGaloisNs846.x - 4) * Real.log ArtinGaloisNs846.x ≤ (ArtinGaloisNs846.x - 4) * Real.log R.q₀ :=
          mul_le_mul_of_nonneg_left hlg (by linarith)
        have h3 : 5 * D * Real.log ArtinGaloisNs846.x ≤ (ArtinGaloisNs846.x - 4) * Real.log ArtinGaloisNs846.x :=
          mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_608
        push_cast
        linarith
      have h_le_hyp_10796 : ((R.L' p).Υ : ℝ) ≤ Q * ArtinGaloisNs846.sc.lo ^ 2 := by rw [← hQP]; exact h_le_hyp_814
      have hn3 : 0 ≤ (Q : ℝ) ^ R.r' * ArtinGaloisNs846.sc.lo ^ 3 := mul_nonneg (by positivity) (pow_nonneg h_le_hyp_15048.le 3)
      have : ((R.L' p).P : ℝ) ^ R.r' * ((R.L' p).Υ : ℝ) ^ 4 ≤ ArtinGaloisNs846.q := by
        rw [hQP]
        calc (Q : ℝ) ^ R.r' * ((R.L' p).Υ : ℝ) ^ 4 ≤ (Q : ℝ) ^ R.r' * ((Q : ℝ) * ArtinGaloisNs846.sc.lo ^ 2) ^ 4 := by
              gcongr
          _ = ((Q : ℝ) ^ R.r' * ArtinGaloisNs846.sc.lo ^ 3) * ((Q : ℝ) ^ 4 * ArtinGaloisNs846.sc.lo ^ 5) := by ring
          _ ≤ ((Q : ℝ) ^ R.r' * ArtinGaloisNs846.sc.lo ^ 3) * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n := mul_le_mul_of_nonneg_left h_step_hyp_47216 hn3
          _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * ArtinGaloisNs846.sc.lo ^ 3 := by ring
          _ ≤ ArtinGaloisNs846.q := R.prop_fld_1184
      exact_mod_cast this
  ·
    obtain ⟨h_lt_hyp_200, h_lt_hyp_1558, h_step_hyp_18680, h_step_hyp_60100⟩ := mvpoly_poly_le_of_submodule_lem p
    have h_eq_hyp_5002 : ((R.L' p).P : ℝ) = R.q₀ := by
      show ((p.1.1.P : ℕ) : ℝ) = R.q₀
      exact_mod_cast hp
    unfold SchemesCurvesNs564.SchemesCurvesNs40
    refine ⟨(h_step_hyp_20876 p).le, ?_, Or.inl (h_le_hyp_8332 p)⟩
    have : ((R.L' p).P : ℝ) ^ ArtinGaloisNs846.sc.n * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
      apply h_step_hyp_2478
      rw [h_eq_hyp_5002, h_log_exp_eq_hyp, log_exp_le_lem_20 h_lt_hyp_1290]
      calc Real.exp (ArtinGaloisNs846.sc.n * Real.log R.q₀) * ((R.L' p).Υ : ℝ) ^ 2 *
            Real.exp (Real.log Q + 3 * Real.log ArtinGaloisNs846.sc.lo)
          ≤ Real.exp (ArtinGaloisNs846.sc.n * Real.log R.q₀) *
            Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log ArtinGaloisNs846.sc.lo)) *
            Real.exp (Real.log Q + 3 * Real.log ArtinGaloisNs846.sc.lo) := by
            gcongr; exact_mod_cast h_step_hyp_60100 2
        _ ≤ Real.exp (Real.log ArtinGaloisNs846.q) := by
            rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = ArtinGaloisNs846.q := Real.exp_log polynomial_rings_eq_lem_1442
    exact_mod_cast this.le

end ArtinDedekindLSeries.ArtinGaloisNs498
