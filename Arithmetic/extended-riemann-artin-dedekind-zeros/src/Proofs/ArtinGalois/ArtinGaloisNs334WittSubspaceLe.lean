module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs1136ArtinGaloisEq

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs334

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem witt_subspace_le_lem_642 {x : ℝ} (hx : 3 ≤ x) :
    1 ≤ ⌈x * Real.log x ^ 2⌉₊ / 2 ∧ (⌈x * Real.log x ^ 2⌉₊ : ℝ) ≤ x ^ 4 := by
  have hx0 : 0 < x := by linarith
  have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
  have h_log_hyp_282 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have h_log_hyp_534 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 1 ≤ Real.log x ^ 2 := one_le_pow₀ h_log_hyp_282
  have hy : (1 : ℝ) < x * Real.log x ^ 2 := by nlinarith
  have h2 : 1 < ⌈x * Real.log x ^ 2⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hy)
  refine ⟨by omega, ?_⟩
  have hc := Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg (Real.log x)))
  have hsq : Real.log x ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) h_log_hyp_534 2
  have h3 : x * Real.log x ^ 2 ≤ x ^ 3 := by
    calc x * Real.log x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left hsq hx0.le
      _ = x ^ 3 := by ring
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ (by linarith)
  have h4 : x ^ 4 = x * x ^ 3 := by ring
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx3)]

theorem polynomial_rings_le_lem_666 {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ^ 4 ≤ x ^ (4 * (a + 30)) := by
  have h := Real.rpow_le_rpow_of_exponent_le hx (show (4 : ℝ) ≤ 4 * (a + 30) by linarith)
  have e : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rwa [e] at h

theorem artin_galois_le_lem_394 {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ≤ x ^ (a + 30) := by
  have h := Real.rpow_le_rpow_of_exponent_le hx (show (1 : ℝ) ≤ a + 30 by linarith)
  rwa [Real.rpow_one] at h

variable (E : SchemesCurvesNs564 L)

theorem exp_le_lem_608 (j : ℕ) : 0 < E.expDef_24 j :=
  mul_pos E.g.val_fld_5168 (Real.exp_pos _)

theorem exp_le_lem_588 {i j : ℕ} (h : i ≤ j) : E.expDef_24 i ≤ E.expDef_24 j := by
  unfold SchemesCurvesNs564.expDef_24
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) E.g.val_fld_5168.le
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have hij : (i : ℝ) ≤ j := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hij hN) E.g.val_fld_6058.le

theorem artin_galois_lt_lem_36 {j : ℕ} {μ : ℝ} (h : μ ∈ E.artinGaloisDef_566 j) : E.expDef_24 j < μ := by
  simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion, exists_prop] at h
  obtain ⟨t, ht, hμ⟩ := h
  simp only [SchemesCurvesNs564.card_le_lem_4, Finset.mem_Ico] at ht
  have hη := E.g.val_fld_6058
  have hβ := E.g.val_fld_5168
  obtain ⟨h1, -⟩ := hμ
  refine lt_of_le_of_lt ?_ h1
  unfold SchemesCurvesNs564.expDef_24
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
  have h_step_hyp_17044 : ((j : ℝ) * E.N₁) ≤ t := by exact_mod_cast ht.1
  exact mul_le_mul_of_nonneg_right h_step_hyp_17044 hη.le

end ArtinDedekindLSeries.ArtinGaloisNs334

namespace ArtinDedekindLSeries.ArtinGaloisNs150

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open ArtinDedekindLSeries.ArtinGaloisNs334

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3048 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x → ∀ p : R.supp,
      1 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 ∧ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ (R.L' p).Z ∧ 0 < ((R.L' p).A : ℝ) ∧
      ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) * (2 * ArtinGaloisNs846.a₀) / (R.L' p).P ≤ (R.L' p).A ∧
      ∀ (k : R.ArtinGaloisNs1844) (τ : L ≃ₐ[ℚ] L) (j : ℕ), (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k) τ j ≠ 0 →
        j + (R.L' p).m₁ < (R.L' p).CoreArithmeticNs2718 ∧ (R.L' p).expDef_24 (j + 1) ≤ 2 * ArtinGaloisNs846.a₀ := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max x₁ 3, fun ArtinGaloisNs846 R hx p => ?_⟩
  have hx3 : (3 : ℝ) ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  have hF := (hx₁ ArtinGaloisNs846 R (le_trans (le_max_left _ _) hx)).1
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have ha := R.prop_fld_306
  obtain ⟨h_step_hyp_42396, matrix_linear_iff_lem_194⟩ := witt_subspace_le_lem_642 hx3
  have h_le_hyp_1382 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ ArtinGaloisNs846.x ^ 4 := matrix_linear_iff_lem_194
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.one_lt.le
  have hcard : 3 ≤ 10 * Fintype.card (L ≃ₐ[ℚ] L) := by
    have := Fintype.card_pos_iff.2 ⟨(1 : L ≃ₐ[ℚ] L)⟩
    omega
  have hq3 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ polynomial_rings_eq_lem_774 hcard
  have h_le_hyp_7894 := polynomial_rings_le_lem_666 (by linarith : (1 : ℝ) ≤ ArtinGaloisNs846.x) ha
  have h_le_hyp_7810 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ polynomial_rings_eq_lem_774
  have h_le_hyp_8680 : 0 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have h_step_hyp_58618 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    calc (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (h_le_hyp_1382.trans h_le_hyp_7894) (by positivity)
      _ = (R.q₀ : ℝ) ^ 3 * ArtinGaloisNs846.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * ArtinGaloisNs846.x ^ (4 * (a + 30)) :=
          mul_le_mul_of_nonneg_right hq3 h_le_hyp_8680
      _ ≤ R.Z := R.card_le_fld_14
  have h_le_hyp_2668 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ R.Z := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) ArtinGaloisNs846.mvpolyPolyMvpolyDef_106) (sub_nonneg.2 h_le_hyp_7810)]
  have h_diff_hyp : 0 < R.Z := by linarith [R.prop_fld_1142]
  have hh : 0 < ArtinGaloisNs846.h := lt_of_lt_of_le (pow_pos h_diff_hyp _) R.prop_fld_1728
  have h_step_hyp_47414 : ArtinGaloisNs846.a₀ = ArtinGaloisNs846.h * ArtinGaloisNs846.x := rfl
  have ha₀ : 0 < ArtinGaloisNs846.a₀ := by rw [h_step_hyp_47414]; exact mul_pos hh hx0
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := pow_pos (by linarith) 3
  have h_lt_hyp_2036 : 0 < R.β := by rw [R.β_eq]; exact div_pos (mul_pos hh hx0) polynomial_rings_eq_lem_1442
  have h_step_hyp_30520 : (R.L' p).Z = R.Z := rfl
  have h_step_hyp_26100 : (R.L' p).g.β = R.β := R.prop_fld_414 p.1 p.2
  have hA : ((R.L' p).A : ℝ) = R.β * R.Z := by
    show (((R.L' p).g.β * (R.L' p).Z).toNNReal : ℝ) = _
    rw [h_step_hyp_26100, h_step_hyp_30520, Real.coe_toNNReal _ (mul_pos h_lt_hyp_2036 h_diff_hyp).le]
  refine ⟨h_step_hyp_42396, h_le_hyp_2668, by rw [hA]; exact mul_pos h_lt_hyp_2036 h_diff_hyp, ?_, ?_⟩
  · rw [hA]
    have hP : (1 : ℝ) ≤ ((R.L' p).P : ℝ) := by
      have h5 : 1 ≤ (R.L' p).P := le_trans (by norm_num) (R.L' p).core_arithmetic_le_lem_6742
      exact_mod_cast h5
    have hd : ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) * 2 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by exact_mod_cast Nat.div_mul_le_self ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 2
    have hnum : 0 ≤ ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) * (2 * ArtinGaloisNs846.a₀) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    calc ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) * (2 * ArtinGaloisNs846.a₀) / (R.L' p).P ≤ ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) * (2 * ArtinGaloisNs846.a₀) :=
          div_le_self hnum hP
      _ ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.a₀ := by nlinarith
      _ ≤ R.β * R.Z := by
          rw [R.β_eq, h_step_hyp_47414, div_mul_eq_mul_div, le_div_iff₀ polynomial_rings_eq_lem_1442]
          nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_58618 (mul_pos hh hx0).le]
  · intro k τ j matrix_linear_exists_of_mvpoly_poly_lem_80
    have h_irred_hyp_62 := hF p (R.absDef_362 k)
    rcases ((R.L' p).artinGaloisDef_566 j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
    · exact absurd (ArtinDedekindLSeries.ArtinGaloisNs1136.artin_galois_eq_zero_lem_926 (E := R.L' p) (a₀ := ArtinGaloisNs846.a₀) (S := R.S) k τ j hj)
        matrix_linear_exists_of_mvpoly_poly_lem_80
    have core_arithmetic_eq_lem_15176 : ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k) τ j : ℝ) ≤ R.S k τ (Real.log (ArtinGaloisNs846.a₀ / μ)) :=
      ArtinDedekindLSeries.ArtinGaloisNs1136.log_le_lem_428 h_irred_hyp_62 ⟨k, rfl⟩ τ j hμ
    have h1 : (1 : ℝ) ≤ ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k) τ j : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 matrix_linear_exists_of_mvpoly_poly_lem_80
    have hS : R.S k τ (Real.log (ArtinGaloisNs846.a₀ / μ)) ≠ 0 := by
      intro h0
      rw [h0] at core_arithmetic_eq_lem_15176
      linarith
    have hsupp := (h_irred_hyp_62.supp ⟨k, rfl⟩ τ (Real.log (ArtinGaloisNs846.a₀ / μ)) hS).2
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := artin_galois_lt_lem_36 (R.L' p) hμ
    have hμ0 : 0 < μ := lt_trans (exp_le_lem_608 (R.L' p) j) polynomial_rings_le_of_mvpoly_poly_lem_152
    have h_eq_hyp_9392 : ArtinGaloisNs846.a₀ * Real.exp (-Real.log (ArtinGaloisNs846.a₀ / μ)) = μ := by
      rw [Real.exp_neg, Real.exp_log (div_pos ha₀ hμ0)]
      field_simp
    rw [h_eq_hyp_9392] at hsupp
    have h_le_hyp_10896 : (R.L' p).m₁ ≤ (R.L' p).CoreArithmeticNs2718 := (R.L' p).prop_fld_2270
    have h_lt_hyp_788 : j + (R.L' p).m₁ < (R.L' p).CoreArithmeticNs2718 := by
      by_contra hc
      push_neg at hc
      have := exp_le_lem_588 (R.L' p) (show (R.L' p).CoreArithmeticNs2718 - (R.L' p).m₁ ≤ j by omega)
      linarith
    refine ⟨h_lt_hyp_788, (exp_le_lem_588 (R.L' p) (show j + 1 ≤ (R.L' p).CoreArithmeticNs2718 - (R.L' p).m₁ by omega)).trans ?_⟩
    have htop : R.β * Real.exp ((((R.L' p).CoreArithmeticNs2718 : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) <
        ArtinGaloisNs846.a₀ := R.exp_lt_fld p.1 p.2
    have h_log_eq_hyp_4 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((R.L' p).P : ℝ) :=
      (R.L' p).IsConvexMeasureLePred64
    have hm1 : (R.L' p).m₁ = ⌈Real.log ((R.L' p).P : ℝ) * ArtinGaloisNs846.x ^ (a + 30)⌉₊ := R.log_eq_fld p.1 p.2
    have h_log_hyp_538 : Real.log ((R.L' p).P : ℝ) * ArtinGaloisNs846.x ^ (a + 30) ≤ (R.L' p).m₁ := by
      rw [hm1]
      exact Nat.le_ceil _
    have h_le_hyp_7330 : 0 < Real.log ((R.L' p).P : ℝ) := by
      have h5 : 1 < (R.L' p).P := lt_of_lt_of_le (by norm_num) (R.L' p).core_arithmetic_le_lem_6742
      exact Real.log_pos (by exact_mod_cast h5)
    have hc0 : 0 ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η :=
      mul_nonneg (Nat.cast_nonneg _) (R.L' p).g.val_fld_6058.le
    have hX : 3 ≤ ArtinGaloisNs846.x ^ (a + 30) := hx3.trans (artin_galois_le_lem_394 (by linarith) ha)
    have abs_eq_lem_1044 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (R.L' p).m₁ = Real.log ((R.L' p).P : ℝ) := by
      rw [← h_log_eq_hyp_4]
      ring
    have e1 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((R.L' p).P : ℝ) * ArtinGaloisNs846.x ^ (a + 30)) ≤
        Real.log ((R.L' p).P : ℝ) :=
      (mul_le_mul_of_nonneg_left h_log_hyp_538 hc0).trans abs_eq_lem_1044.le
    have h_subset_hyp_160 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * ArtinGaloisNs846.x ^ (a + 30) ≤ 1 := by
      by_contra hcon
      push_neg at hcon
      have h3 := mul_lt_mul_of_pos_left hcon h_le_hyp_7330
      have h4 : Real.log ((R.L' p).P : ℝ) * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η * ArtinGaloisNs846.x ^ (a + 30)) =
          ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((R.L' p).P : ℝ) * ArtinGaloisNs846.x ^ (a + 30)) := by ring
      linarith
    have norm_le_lem_26 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η ≤ Real.log 2 := by
      nlinarith [Real.log_two_gt_d9, mul_nonneg hc0 (sub_nonneg.2 hX)]
    have h_exp_le_hyp_34 : Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) ≤ 2 :=
      (Real.exp_le_exp.2 norm_le_lem_26).trans (Real.exp_log (by norm_num)).le
    have hsplit : (R.L' p).expDef_24 ((R.L' p).CoreArithmeticNs2718 - (R.L' p).m₁) =
        R.β * Real.exp ((((R.L' p).CoreArithmeticNs2718 : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) *
          Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) := by
      have e : (((R.L' p).CoreArithmeticNs2718 : ℝ) - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η =
          (((R.L' p).CoreArithmeticNs2718 : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η +
            (R.L' p).N₁ * (R.L' p).g.η := by ring
      unfold SchemesCurvesNs564.expDef_24
      rw [h_step_hyp_26100, Nat.cast_sub h_le_hyp_10896, e, Real.exp_add]
      ring
    rw [hsplit]
    calc R.β * Real.exp ((((R.L' p).CoreArithmeticNs2718 : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) *
          Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) ≤
          ArtinGaloisNs846.a₀ * Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) :=
          mul_le_mul_of_nonneg_right htop.le (Real.exp_pos _).le
      _ ≤ ArtinGaloisNs846.a₀ * 2 := mul_le_mul_of_nonneg_left h_exp_le_hyp_34 ha₀.le
      _ = 2 * ArtinGaloisNs846.a₀ := mul_comm _ _

end ArtinDedekindLSeries.ArtinGaloisNs150

end
