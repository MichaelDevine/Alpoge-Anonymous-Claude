module
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois942
public import Proofs.ArtinGalois.ArtinDedekindLSeriesLogLe540
public import Proofs.ArtinGalois.QuantitativeLogExists12
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart2

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1772

namespace ArtinGaloisNs1840

theorem log_exp_le_lem_66 {t : ℝ} (ht : 0 ≤ t) : Real.log (1 + Real.exp t) ≤ t + 1 := by
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h2 : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  nlinarith

theorem log_le_lem_1316 {y Z : ℝ} {k : ℕ} (hy : 0 < y) (IsConvexMeasureExistsPred82 : 1 ≤ Z) (h : y ≤ Z ^ k) :
    Real.log y ≤ k * Z := by
  calc Real.log y ≤ Real.log (Z ^ k) := Real.log_le_log hy h
    _ = k * Real.log Z := Real.log_pow Z k
    _ ≤ k * Z := by
        have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Z)
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith

theorem core_arithmetic_le_lem_4308 {Z ρ artinGaloisDef_1328 : ℝ} {k : ℕ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (h_step_hyp_4080 : ρ ≤ Z) (h_step_hyp_40126 : 0 ≤ artinGaloisDef_1328) (h_le_hyp_3178 : artinGaloisDef_1328 ≤ Z) :
    Z / ((24 * (artinGaloisDef_1328 + 1) * Z ^ k)⁻¹ / ρ) ≤ Z ^ (k + 4) := by
  rw [div_div_eq_mul_div, div_inv_eq_mul]
  have h_diff_hyp : 0 ≤ Z := by linarith
  have a1 : Z * ρ ≤ Z * Z := mul_le_mul_of_nonneg_left h_step_hyp_4080 h_diff_hyp
  have a2 : Z * ρ * (24 * (artinGaloisDef_1328 + 1)) ≤ Z * Z * (24 * (Z + 1)) :=
    mul_le_mul a1 (by linarith) (by linarith) (by positivity)
  have a3 : Z * Z * (24 * (Z + 1)) ≤ Z ^ 4 := by
    have : (0 : ℝ) ≤ Z * Z - 24 * Z - 24 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg h_diff_hyp h_diff_hyp) this]
  have hZc : 0 ≤ Z ^ k := by positivity
  calc Z * ρ * (24 * (artinGaloisDef_1328 + 1) * Z ^ k) = Z * ρ * (24 * (artinGaloisDef_1328 + 1)) * Z ^ k := by ring
    _ ≤ Z ^ 4 * Z ^ k := mul_le_mul_of_nonneg_right (a2.trans a3) hZc
    _ = Z ^ (k + 4) := by ring

theorem inj_le_lem_42 {Z ρ L₁ : ℝ} {k : ℕ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (hk : 21 * ((k : ℝ) + 9) ≤ Z) (h_lt_hyp_894 : 0 ≤ ρ)
    (h_step_hyp_4080 : ρ ≤ Z) (hL₁ : L₁ ≤ ((k : ℝ) + 4) * Z) (h_lt_hyp_1406 : 0 ≤ L₁) :
    ρ * (20 * Z * (1 + L₁)) + 1 + 1 ≤ Z ^ 4 := by
  have h_diff_hyp : 0 ≤ Z := by linarith
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have a1 : 1 + L₁ ≤ ((k : ℝ) + 5) * Z := by nlinarith
  have a2 : 20 * Z * (1 + L₁) ≤ 20 * Z * (((k : ℝ) + 5) * Z) := mul_le_mul_of_nonneg_left a1 (by linarith)
  have a3 : ρ * (20 * Z * (1 + L₁)) ≤ Z * (20 * Z * (((k : ℝ) + 5) * Z)) :=
    mul_le_mul h_step_hyp_4080 a2 (by positivity) h_diff_hyp
  have h_le_hyp_14548 : 1 ≤ Z ^ 3 := one_le_pow₀ (by linarith)
  have mvpoly_poly_eq_lem_1986 : Z * (20 * Z * (((k : ℝ) + 5) * Z)) = 20 * ((k : ℝ) + 5) * Z ^ 3 := by ring
  have polynomial_rings_eq_lem_4406 : 21 * ((k : ℝ) + 5) * Z ^ 3 ≤ Z * Z ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have polynomial_rings_eq_lem_3516 : (2 : ℝ) ≤ ((k : ℝ) + 5) * Z ^ 3 := by nlinarith
  have polynomial_rings_exists_lem_690 : Z ^ 4 = Z * Z ^ 3 := by ring
  linarith

theorem log_le_of_exp_lem_6 {N Z x artinGaloisDef_1328 δ e : ℝ} {k j : ℕ} (val_fld_4070 : 0 < N) (hN : N ≤ Z ^ 4) (IsConvexMeasureExistsPred82 : 100 ≤ Z)
    (hx1 : 1 ≤ x) (h_step_hyp_54742 : x ≤ Z) (h_step_hyp_40126 : 0 ≤ artinGaloisDef_1328) (h_le_hyp_3178 : artinGaloisDef_1328 ≤ Z) (he : e = (24 * (artinGaloisDef_1328 + 1) * Z ^ k)⁻¹)
    (h_step_hyp_22028 : (x * (1 + Real.exp (Z ^ j)))⁻¹ ≤ δ) (hδ1 : δ ≤ 1) :
    Real.log (2 * N / min δ e) ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1 := by
  have h_diff_hyp : 0 ≤ Z := by linarith
  have val_fld_588 : 1 ≤ Z := by linarith
  have hE : 0 ≤ Z ^ j := by positivity
  have hW : 0 < 24 * (artinGaloisDef_1328 + 1) * Z ^ k := by positivity
  have h_lt_hyp_36 : 0 < e := by rw [he]; positivity
  have h_le_hyp_10852 : e ≤ 1 := by
    rw [he]
    apply inv_le_one_of_one_le₀
    have : 1 ≤ Z ^ k := one_le_pow₀ val_fld_588
    nlinarith
  have h_lt_hyp_178 : 0 < δ := lt_of_lt_of_le (by positivity) h_step_hyp_22028
  have h_exp_hyp_160 : δ * e ≤ min δ e :=
    le_min (mul_le_of_le_one_right h_lt_hyp_178.le h_le_hyp_10852) (mul_le_of_le_one_left h_lt_hyp_36.le hδ1)
  have h_step_hyp_6860 : δ⁻¹ ≤ x * (1 + Real.exp (Z ^ j)) := inv_le_of_inv_le₀ (by positivity) h_step_hyp_22028
  have c1 : 2 * N / min δ e ≤ 2 * N / (δ * e) :=
    div_le_div_of_nonneg_left (by linarith) (mul_pos h_lt_hyp_178 h_lt_hyp_36) h_exp_hyp_160
  have c2 : 2 * N / (δ * e) = 2 * N * (24 * (artinGaloisDef_1328 + 1) * Z ^ k) * δ⁻¹ := by
    rw [he]
    field_simp
  have matrix_linear_eq_lem_12938 : 2 * N * (24 * (artinGaloisDef_1328 + 1) * Z ^ k) ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) := by
    have : 0 ≤ Z ^ k := by positivity
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) this
  have combinatoricsGraphDef_634 : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x ≤ Z ^ (k + 7) := by
    have d1 : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * Z :=
      mul_le_mul_of_nonneg_left h_step_hyp_54742 (by positivity)
    have d2 : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * Z = 48 * (Z + 1) * (Z ^ 5 * Z ^ k) := by ring
    have d3 : Z ^ (k + 7) = Z ^ 2 * (Z ^ 5 * Z ^ k) := by ring
    have core_arithmetic_le_lem_3474 : 48 * (Z + 1) ≤ Z ^ 2 := by nlinarith
    have combinatorics_graph_eq_lem_3330 : 0 ≤ Z ^ 5 * Z ^ k := by positivity
    have matrix_eq_zero_lem_198 := mul_le_mul_of_nonneg_right core_arithmetic_le_lem_3474 combinatorics_graph_eq_lem_3330
    rw [d2] at d1
    rw [d3]
    linarith
  have combinatoricsGraphDef_290 : 2 * N / min δ e ≤ Z ^ (k + 7) * (1 + Real.exp (Z ^ j)) := by
    refine c1.trans (c2.le.trans ?_)
    have p1 : 0 ≤ 2 * N * (24 * (artinGaloisDef_1328 + 1) * Z ^ k) := by positivity
    calc 2 * N * (24 * (artinGaloisDef_1328 + 1) * Z ^ k) * δ⁻¹
        ≤ 2 * N * (24 * (artinGaloisDef_1328 + 1) * Z ^ k) * (x * (1 + Real.exp (Z ^ j))) := mul_le_mul_of_nonneg_left h_step_hyp_6860 p1
      _ ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * (x * (1 + Real.exp (Z ^ j))) :=
          mul_le_mul_of_nonneg_right matrix_linear_eq_lem_12938 (by positivity)
      _ = 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x * (1 + Real.exp (Z ^ j)) := by ring
      _ ≤ Z ^ (k + 7) * (1 + Real.exp (Z ^ j)) := mul_le_mul_of_nonneg_right combinatoricsGraphDef_634 (by positivity)
  have hpos : 0 < 2 * N / min δ e := div_pos (by linarith) (lt_min h_lt_hyp_178 h_lt_hyp_36)
  calc Real.log (2 * N / min δ e) ≤ Real.log (Z ^ (k + 7) * (1 + Real.exp (Z ^ j))) := Real.log_le_log hpos combinatoricsGraphDef_290
    _ = Real.log (Z ^ (k + 7)) + Real.log (1 + Real.exp (Z ^ j)) := Real.log_mul (by positivity) (by positivity)
    _ ≤ ((k + 7 : ℕ) : ℝ) * Z + (Z ^ j + 1) := by
        have f1 := log_le_lem_1316 (k := k + 7) (by positivity) val_fld_588 le_rfl
        have f2 := log_exp_le_lem_66 hE
        linarith
    _ = ((k : ℝ) + 7) * Z + Z ^ j + 1 := by push_cast; ring

theorem polynomial_rings_le_lem {Z x artinGaloisDef_1328 ρ N ℓ h : ℝ} {k j : ℕ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (hx1 : 1 ≤ x) (h_step_hyp_54742 : x ≤ Z) (h_step_hyp_40126 : 0 ≤ artinGaloisDef_1328)
    (h_le_hyp_3178 : artinGaloisDef_1328 ≤ Z) (h_lt_hyp_894 : 0 ≤ ρ) (h_step_hyp_4080 : ρ ≤ Z) (val_fld_4070 : 0 ≤ N) (hN : N ≤ Z ^ 4)
    (hℓ : ℓ ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1) (hk : 21 * ((k : ℝ) + 9) ≤ Z)
    (hh : Z ^ (10 * (k + j) + 100) ≤ h) :
    ρ * (artinGaloisDef_1328 * (Z + 1)) + 0 + 2 * artinGaloisDef_1328 * N * ℓ ≤ h / x := by
  have h_diff_hyp : 0 ≤ Z := by linarith
  have val_fld_588 : 1 ≤ Z := by linarith
  have hxpos : 0 < x := by linarith
  rw [le_div_iff₀ hxpos]
  have hP1 : 1 ≤ Z ^ j := one_le_pow₀ val_fld_588
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have g1 : ρ * (artinGaloisDef_1328 * (Z + 1)) ≤ Z * (Z * (2 * Z)) :=
    mul_le_mul h_step_hyp_4080 (mul_le_mul h_le_hyp_3178 (by linarith) (by linarith) h_diff_hyp) (by positivity) h_diff_hyp
  have g2 : 2 * artinGaloisDef_1328 * N ≤ 2 * Z * Z ^ 4 := by
    have := mul_le_mul h_le_hyp_3178 hN val_fld_4070 h_diff_hyp
    linarith
  have hU : 0 ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1 := by positivity
  have coreArithmeticDef_2204 : 2 * artinGaloisDef_1328 * N * ℓ ≤ 2 * Z * Z ^ 4 * (((k : ℝ) + 7) * Z + Z ^ j + 1) :=
    (mul_le_mul_of_nonneg_left hℓ (by positivity)).trans (mul_le_mul_of_nonneg_right g2 hU)
  have hW : 1 ≤ Z * Z ^ j := one_le_mul_of_one_le_of_one_le val_fld_588 hP1
  have artin_galois_eq_lem_10278 : ((k : ℝ) + 7) * Z + Z ^ j + 1 ≤ ((k : ℝ) + 9) * (Z * Z ^ j) := by
    have u1 : Z ≤ Z * Z ^ j := le_mul_of_one_le_right h_diff_hyp hP1
    have core_arithmetic_eq_lem_20322 : Z ^ j ≤ Z * Z ^ j := le_mul_of_one_le_left (by positivity) val_fld_588
    have wittMvpolyPolyDef_84 : ((k : ℝ) + 7) * Z ≤ ((k : ℝ) + 7) * (Z * Z ^ j) := mul_le_mul_of_nonneg_left u1 (by positivity)
    nlinarith
  have artin_galois_eq_lem_1364 : Z * (Z * (2 * Z)) ≤ 2 * Z ^ 5 * (Z * Z ^ j) := by
    have v1 : Z * (Z * (2 * Z)) = 2 * Z ^ 3 := by ring
    have v2 : Z ^ 3 ≤ Z ^ 5 := pow_le_pow_right₀ val_fld_588 (by norm_num)
    have v3 : Z ^ 5 ≤ Z ^ 5 * (Z * Z ^ j) := le_mul_of_one_le_right (by positivity) hW
    rw [v1]
    linarith
  have artin_galois_eq_lem_4184 : 2 * Z * Z ^ 4 * (((k : ℝ) + 7) * Z + Z ^ j + 1) ≤ 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) := by
    have abelianHeightsDef_260 : 2 * Z * Z ^ 4 = 2 * Z ^ 5 := by ring
    rw [abelianHeightsDef_260]
    exact mul_le_mul_of_nonneg_left artin_galois_eq_lem_10278 (by positivity)
  have matrix_linear_eq_lem_266 : 2 * Z ^ 5 * (Z * Z ^ j) + 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) ≤ Z ^ 7 * Z ^ j := by
    have h_eq_hyp_5750 : Z ^ 7 * Z ^ j = Z * (Z ^ 5 * (Z * Z ^ j)) := by ring
    have witt_subspace_eq_lem_2668 : 2 * Z ^ 5 * (Z * Z ^ j) + 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) =
        (2 * ((k : ℝ) + 10)) * (Z ^ 5 * (Z * Z ^ j)) := by ring
    rw [h_eq_hyp_5750, witt_subspace_eq_lem_2668]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have matrix_linear_eq_lem_11610 : Z ^ 7 * Z ^ j * x ≤ h := by
    have linear_recurrence_eq_lem_486 : Z ^ 7 * Z ^ j * x ≤ Z ^ 7 * Z ^ j * Z := mul_le_mul_of_nonneg_left h_step_hyp_54742 (by positivity)
    have linear_recurrence_eq_lem_500 : Z ^ 7 * Z ^ j * Z = Z ^ (j + 8) := by ring
    have linear_recurrence_eq_lem_320 : Z ^ (j + 8) ≤ Z ^ (10 * (k + j) + 100) := pow_le_pow_right₀ val_fld_588 (by omega)
    linarith
  have hsum : ρ * (artinGaloisDef_1328 * (Z + 1)) + 0 + 2 * artinGaloisDef_1328 * N * ℓ ≤ Z ^ 7 * Z ^ j := by linarith
  exact (mul_le_mul_of_nonneg_right hsum hxpos.le).trans matrix_linear_eq_lem_11610

theorem integral_le_lem {artinGaloisDef_1328 T e δ' : ℝ} (h_step_hyp_40126 : 0 ≤ artinGaloisDef_1328) (hT : 0 < T) (he : e = (24 * (artinGaloisDef_1328 + 1) * T)⁻¹) (h_le_hyp_11584 : δ' ≤ e) :
    4 * (artinGaloisDef_1328 + 1) * (e + 0 + 5 * δ') ≤ T⁻¹ := by
  have h1 : 24 * (artinGaloisDef_1328 + 1) * e = T⁻¹ := by
    rw [he]
    field_simp
  have h2 : 0 ≤ 4 * (artinGaloisDef_1328 + 1) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (by linarith : e + 0 + 5 * δ' ≤ 6 * e) h2
  linarith

end ArtinGaloisNs1840

theorem exp_prop_of_log_card_lem_2 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ {Γ : Type} [Fintype Γ] (V : towerBound → Γ), MatrixLinearNs1134 V → Real.log (Fintype.card Γ) ≤ R.Z →
    ∀ ρ : ℝ≥0, 1 ≤ ρ → (ρ : ℝ) ≤ R.Z → ∀ δ : ℝ, (ArtinGaloisNs846.x * (1 + Real.exp (R.Z ^ primitiveElementConstant)))⁻¹ ≤ δ → δ ≤ 1 →
    ∃ y : ArtinGaloisNs846.w.W.M.F, ArtinGaloisNs846.w.IsRat y (R.Z ^ 20) (ArtinGaloisNs846.h / ArtinGaloisNs846.x) ∧ norm_integral_eq_of_measurable_lem (absDef_564 y) ≤ δ ∧
      dist y (ρ • IsMvpolyPolyIdealEqZeroPred12 ArtinGaloisNs846.w.W V) ≤ (R.sc'.T)⁻¹ := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_le_hyp_6298 _ convexMeasureDef_830 primitiveElementConstant c B => ⟨max 1 (21 * ((convexMeasureDef_830 : ℝ) + 9)), ?_⟩⟩
  intro ArtinGaloisNs846 R hx Γ _ V hV hVc ρ h_le_hyp_10326 h_step_hyp_4080 δ h_step_hyp_22028 hδ1
  have hx1 : 1 ≤ ArtinGaloisNs846.x := le_trans (le_max_left _ _) hx
  have hxc : 21 * ((convexMeasureDef_830 : ℝ) + 9) ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  have h_le_hyp_9648 : 100 ≤ R.Z := R.prop_fld_1142
  have val_fld_588 : 1 ≤ R.Z := by linarith
  have h_step_hyp_54742 : ArtinGaloisNs846.x ≤ R.Z := by
    have h1 := R.card_le_fld_14
    have hq : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.prime_fld_4.one_lt.le)
    have hxa : ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := by
      calc ArtinGaloisNs846.x = ArtinGaloisNs846.x ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.prop_fld_306])
    have hpos : 0 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := by positivity
    have h2 := mul_le_mul_of_nonneg_right hq hpos
    linarith
  have h_card_hyp_30 : 21 * ((convexMeasureDef_830 : ℝ) + 9) ≤ R.Z := hxc.trans h_step_hyp_54742
  have h_le_hyp_6058 : 100 ≤ ArtinGaloisNs846.w.artinGaloisDef_1328 := ArtinGaloisNs846.w.val_fld_6436.hundred
  have h_step_hyp_40126 : 0 ≤ ArtinGaloisNs846.w.artinGaloisDef_1328 := by linarith
  have h_le_hyp_3178 : ArtinGaloisNs846.w.artinGaloisDef_1328 ≤ R.Z := by
    have : ArtinGaloisNs846.w.artinGaloisDef_1328 ≤ ArtinGaloisNs846.w.artinGaloisDef_1328 ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    exact this.trans R.artin_galois_le_lem_1856
  have hT : R.sc'.T = R.Z ^ convexMeasureDef_830 := R.prop_fld_284
  have h_lt_hyp_1728 : 0 < R.sc'.T := by rw [hT]; positivity
  have h_le_hyp_2562 : (1 : ℝ) ≤ ρ := by exact_mod_cast h_le_hyp_10326
  have h_lt_hyp_184 : (0 : ℝ) < ρ := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (24 * (ArtinGaloisNs846.w.artinGaloisDef_1328 + 1) * R.sc'.T)⁻¹ := ⟨_, rfl⟩
  have h_le_hyp_1658 : e = (24 * (ArtinGaloisNs846.w.artinGaloisDef_1328 + 1) * R.Z ^ convexMeasureDef_830)⁻¹ := by rw [he, hT]
  have h_lt_hyp_36 : 0 < e := by rw [he]; positivity
  have h_le_hyp_10852 : e ≤ 1 := by
    rw [he]
    apply inv_le_one_of_one_le₀
    have h_le_hyp_12202 : 1 ≤ 24 * (ArtinGaloisNs846.w.artinGaloisDef_1328 + 1) := by linarith
    have val_fld_5822 : 1 ≤ R.sc'.T := by rw [hT]; exact one_le_pow₀ val_fld_588
    exact one_le_mul_of_one_le_of_one_le h_le_hyp_12202 val_fld_5822
  obtain ⟨δ₁, hδ₁⟩ : ∃ d : ℝ, d = e / ρ := ⟨_, rfl⟩
  have h_lt_hyp_2290 : 0 < δ₁ := by rw [hδ₁]; exact div_pos h_lt_hyp_36 h_lt_hyp_184
  have h_le_hyp_5380 : δ₁ ≤ 1 := by
    rw [hδ₁]
    exact (div_le_self h_lt_hyp_36.le h_le_hyp_2562).trans h_le_hyp_10852
  have hH : PlacedTensorLiouville.MatrixLinearNs370.H V ≤ R.Z ^ 2 := by
    rw [AnalyticZeroFree.log_card_eq_lem_12 hV]
    have : R.Z ≤ R.Z ^ 2 := by
      calc R.Z = R.Z ^ 1 := (pow_one _).symm
        _ ≤ R.Z ^ 2 := pow_le_pow_right₀ val_fld_588 (by norm_num)
    linarith
  obtain ⟨y₁, hy₁, hd₁, -⟩ := AnalyticZeroFree.Field.Quantitative.prime_le_of_log_lem ArtinGaloisNs846.w hV.1 val_fld_588 h_lt_hyp_2290 h_le_hyp_5380 hH
  have h_le_hyp_12672 : R.Z / δ₁ ≤ R.Z ^ (convexMeasureDef_830 + 4) := by
    rw [hδ₁, h_le_hyp_1658]
    exact ArtinGaloisNs1840.core_arithmetic_le_lem_4308 h_le_hyp_9648 h_step_hyp_4080 h_step_hyp_40126 h_le_hyp_3178
  have hL₁ : Real.log (R.Z / δ₁) ≤ ((convexMeasureDef_830 : ℝ) + 4) * R.Z := by
    have := ArtinGaloisNs1840.log_le_lem_1316 (div_pos (by linarith) h_lt_hyp_2290) val_fld_588 h_le_hyp_12672
    push_cast at this
    linarith
  have h_lt_hyp_1406 : 0 ≤ Real.log (R.Z / δ₁) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_lt_hyp_2290]
    linarith
  generalize Real.log (R.Z / δ₁) = L₁ at hy₁ hL₁ h_lt_hyp_1406
  have hy₂ := hy₁.smul ρ
  have hd₂ : dist (ρ • y₁) (ρ • IsMvpolyPolyIdealEqZeroPred12 ArtinGaloisNs846.w.W V) ≤ e := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    calc (ρ : ℝ) * dist y₁ (IsMvpolyPolyIdealEqZeroPred12 ArtinGaloisNs846.w.W V) ≤ ρ * δ₁ := mul_le_mul_of_nonneg_left hd₁ ρ.2
      _ = e := by rw [hδ₁]; field_simp
  have hR1 : 1 ≤ (ρ : ℝ) * (20 * R.Z * (1 + L₁)) := by
    have h_le_hyp_11598 : 20 * R.Z ≤ 20 * R.Z * (1 + L₁) := le_mul_of_one_le_right (by linarith) (by linarith)
    exact one_le_mul_of_one_le_of_one_le h_le_hyp_2562 (by linarith)
  have h_lt_hyp_178 : 0 < δ := lt_of_lt_of_le (by positivity) h_step_hyp_22028
  have h_lt_hyp_370 : 0 < min δ e := lt_min h_lt_hyp_178 h_lt_hyp_36
  have h_le_hyp_11244 : min δ e ≤ 1 / 4 := by
    have : e ≤ 1 / 4 := by
      rw [he]
      have val_fld_5822 : 1 ≤ R.sc'.T := by rw [hT]; exact one_le_pow₀ val_fld_588
      have h4 : 4 ≤ 24 * (ArtinGaloisNs846.w.artinGaloisDef_1328 + 1) * R.sc'.T := by
        have : 4 ≤ 24 * (ArtinGaloisNs846.w.artinGaloisDef_1328 + 1) := by linarith
        calc (4 : ℝ) ≤ 24 * (ArtinGaloisNs846.w.artinGaloisDef_1328 + 1) := this
          _ ≤ 24 * (ArtinGaloisNs846.w.artinGaloisDef_1328 + 1) * R.sc'.T := le_mul_of_one_le_right (by linarith) val_fld_5822
      rw [one_div]
      exact inv_anti₀ (by norm_num) h4
    exact (min_le_right _ _).trans this
  have hN : ConvexMeasureConeNs14 ((ρ • IsMvpolyPolyIdealEqZeroPred12 ArtinGaloisNs846.w.W V) ⊞₂ (0 : ArtinGaloisNs846.w.W.M.F)) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_2852]
    exact (convex_measure_eq_lem_3042 hV.1).smul ρ
  have hz : ArtinGaloisNs846.w.IsRat (0 : ArtinGaloisNs846.w.W.M.F) 1 0 := (Ext.IsRat.mvpoly_poly_eq_lem_20 : ArtinGaloisNs846.w.IsRat 0 0 0).mono zero_le_one le_rfl
  obtain ⟨u, hu, hu0, hud⟩ :=
    log_le_lem_540 ArtinGaloisNs846.w hy₂ hz hR1 le_rfl hN hd₂ (dist_self _).le h_lt_hyp_370 h_le_hyp_11244
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_2852] at hud
  have val_fld_5996 := ArtinGaloisNs1840.inj_le_lem_42 h_le_hyp_9648 h_card_hyp_30 h_lt_hyp_184.le h_step_hyp_4080 hL₁ h_lt_hyp_1406
  have val_fld_4070 : 0 < (ρ : ℝ) * (20 * R.Z * (1 + L₁)) + 1 + 1 := by linarith
  have hL₂ := ArtinGaloisNs1840.log_le_of_exp_lem_6 val_fld_4070 val_fld_5996 h_le_hyp_9648 hx1 h_step_hyp_54742 h_step_hyp_40126 h_le_hyp_3178 h_le_hyp_1658 h_step_hyp_22028 hδ1
  refine ⟨u, hu.mono ?_ ?_, hu0.trans (min_le_left _ _), hud.trans ?_⟩
  · have g1 := mul_le_mul h_le_hyp_3178 val_fld_5996 val_fld_4070.le (by linarith : (0 : ℝ) ≤ R.Z)
    have g2 : R.Z * R.Z ^ 4 ≤ R.Z ^ 20 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ val_fld_588 (by norm_num)
    linarith
  · exact ArtinGaloisNs1840.polynomial_rings_le_lem h_le_hyp_9648 hx1 h_step_hyp_54742 h_step_hyp_40126 h_le_hyp_3178 h_lt_hyp_184.le h_step_hyp_4080 val_fld_4070.le val_fld_5996 hL₂ h_card_hyp_30 R.prop_fld_1728
  · exact ArtinGaloisNs1840.integral_le_lem h_step_hyp_40126 h_lt_hyp_1728 he (min_le_right _ _)

end ArtinGaloisNs1772

end ArtinDedekindLSeries
