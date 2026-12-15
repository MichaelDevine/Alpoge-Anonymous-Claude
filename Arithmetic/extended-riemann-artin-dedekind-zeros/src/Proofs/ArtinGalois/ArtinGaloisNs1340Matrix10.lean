module

public import Proofs.ArtinGalois.ArtinGaloisNs38ArtinGaloisPrime
public import Proofs.ArtinGalois.ArtinGaloisNs38PolynomialRingsMem
public import Proofs.ArtinGalois.ArtinGaloisNs38LogExpLe
public import Proofs.ArtinGalois.ArtinGaloisNs2822ArtinGaloisLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1340
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs38

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem matrixDef_10 (w₀ : CombinatoricsGraphNs232 L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (coreArithmeticDef_2740 : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L))
    (w : CombinatoricsGraphNs232 L) (hw : w.toConvexMeasureReductionNs = w₀.toConvexMeasureReductionNs) {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G)
    {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_le_hyp_5606 : c₀ ≤ 1)
    (hP : ∀ P ∈ ω.S, max (Classical.choose (polynomial_rings_mem_of_has_deriv_deriv_lem w₀ hgen hconj coreArithmeticDef_2740)) (Classical.choose (log_exp_le_lem_94 w₀ hgen hconj))
      ≤ (P : ℝ) ∧ r < (P : ℕ))
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (h_le_hyp_860 : ConvexMeasureNs1968 ω n k f β₀ h η) (hS : S ^ 12 ≤ h) (hG : h / c₀ ≤ G)
    {q₁ m : ℕ} [NeZero q₁] [NeZero m] (hm : Classical.choose (log_exp_le_lem_94 w₀ hgen hconj) ^ r * S ^ 30 ≤ m)
    (h_le_hyp_3488 : (4 : ℝ) ^ r * S ^ 30 ≤ m) (h_eq_hyp_6070 : ContainsSpecialLinear ω S n q₁)
    (h_eq_hyp_5914 : (Fintype.card w.D : ℝ) * Real.log (q₁ * m * m) ≤ S)
    {B₁ e₁ ν : ℝ} (hB₁ : 0 ≤ B₁) (he₁ : 0 ≤ e₁) (hν : 0 ≤ ν) (he : e₁ + 3 / S ≤ 1)
    (h_le_hyp_7698 : B₁ + S ^ 31 + Classical.choose (polynomial_rings_mem_of_has_deriv_deriv_lem w₀ hgen hconj coreArithmeticDef_2740) *
        (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40 ≤ G)
    (h_step_hyp_42862 : ∀ P ∈ ω.S, ∀ (s : ZMod ((P : ℕ) ^ n))
      (E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)),
      MatrixLinearNs1134 (fun o i => E i o) → norm_integral_eq_of_measurable_lem (primeZmodDef_52 w P n (fun β i => c₀ • CoreArithmeticNs1442 (n := k) f h η r β i) (fun _ => s) E) ≤ ν)
    (hQ : w.combinatoricsGraphDef_32.ConvexMeasureNs74 ω S n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • CoreArithmeticNs1442 (n := k) f h η r ν.1 ν.2.1) (fun _ => q₁ * m * m) B₁ e₁)
    (τ : L ≃ₐ[ℚ] L) :
    ArtinGaloisNs3200 w ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • artinGaloisDef_1022 (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q₁)
      (B₁ + S ^ 31 + Classical.choose (polynomial_rings_mem_of_has_deriv_deriv_lem w₀ hgen hconj coreArithmeticDef_2740) *
        (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40)
      (e₁ + 3 / S) := by
  classical
  have h_le_hyp_1344 : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have h_lt_hyp_2038 : 0 < S := by linarith
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have polynomial_rings_eq_lem_1442 : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
  haveI : NeZero (q₁ * m) := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne m)⟩
  haveI : NeZero (q₁ * m * m) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne m)⟩
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
    have hc : Fintype.card w.D = Module.finrank ℚ L := by
      rw [← Module.finrank_eq_card_basis w.ω, NumberField.RingOfIntegers.rank]
    have h1 : 1 ≤ Fintype.card w.D := by
      rw [hc]
      exact Module.finrank_pos
    exact_mod_cast h1
  have val_fld_1682 : q₁ ≤ q₁ * m := Nat.le_mul_of_pos_right q₁ hm0
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : q₁ * m ≤ q₁ * m * m := Nat.le_mul_of_pos_right _ hm0
  have h4 : 4 * S ^ 20 ≤ S ^ 80 := by
    have h_le_hyp_4054 : (4 : ℝ) ≤ S ^ 60 := le_trans (by linarith) (le_self_pow₀ hS1 (by norm_num))
    calc 4 * S ^ 20 ≤ S ^ 60 * S ^ 20 := by gcongr
      _ = S ^ 80 := by ring
  have h_step_hyp_46940 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ), q₁ ≤ q → q ≤ q₁ * m * m →
      w.ArtinGaloisNs1154 ω S n (fun _ : σ => q) := by
    intro σ _ _ q hlo hhi α
    refine ⟨?_, fun P hP' => ?_⟩
    · have h_mem_hyp_2086 : (0 : ℝ) < q := by exact_mod_cast lt_of_lt_of_le polynomial_rings_eq_lem_1442 hlo
      have hle : Real.log q ≤ Real.log  ((q₁ : ℝ) * m * m) := Real.log_le_log h_mem_hyp_2086 (by exact_mod_cast hhi)
      exact le_trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)) h_eq_hyp_5914
    · have h_mem_hyp_3346 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
      calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ)    : ℝ) ^ n * (4 * S ^ 20) := by ring
        _ ≤ ((P : ℕ) : ℝ) ^ n * S ^ 80 := mul_le_mul_of_nonneg_left h4 h_mem_hyp_3346
        _ ≤ q₁ := h_eq_hyp_6070 P hP'
        _ ≤ q := by exact_mod_cast hlo
  have h_step_hyp_36302 : ContainsSpecialLinear ω S n (q₁ * m) := fun P hP' => le_trans (h_eq_hyp_6070 P hP') (by exact_mod_cast val_fld_1682)
  have h_le_hyp_10786 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S := by
    intro P hP'
    have h_lt_hyp_200 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have h80 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ n ≤ (q₁ : ℝ) * m * m := by
      have hb := h_eq_hyp_6070 P hP'
      have hq : (q₁ : ℝ) ≤ (q₁ : ℝ) * m * m := by exact_mod_cast le_trans val_fld_1682 polynomial_rings_mem_of_mvpoly_poly_lem_170
      have h_ne_zero_hyp_1918 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
      nlinarith
    have diff_on_diff_exists_lem_8 : (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Real.log ((q₁ : ℝ) * m * m) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h_mem_hyp_3346
    have h_log_le_hyp_998 : 0 ≤ Real.log ((q₁ : ℝ) * m * m) := by
      have := Real.log_natCast_nonneg (q₁ * m * m)
      push_cast at this
      exact this
    exact le_trans diff_on_diff_exists_lem_8 (le_trans (le_mul_of_one_le_left h_log_le_hyp_998 hD1) h_eq_hyp_5914)
  have h_poly_hyp_56 : ∀ P ∈ ω.S, r < (P : ℕ) := fun P hP' => (hP P hP').2
  have h_lt_hyp_368 : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have h_le_hyp_9304 : (c₀ : ℝ) ≤ 1 := by exact_mod_cast h_le_hyp_5606
  have h_step_hyp_26740 : 1 ≤ h := h_le_hyp_860.2.2.2.2.2.2.1
  have h_compact_hyp_6 := Classical.choose_spec (polynomial_rings_mem_of_has_deriv_deriv_lem w₀ hgen hconj coreArithmeticDef_2740)
  have h_step_hyp_9172 := Classical.choose_spec (log_exp_le_lem_94 w₀ hgen hconj)
  have hX : 0 ≤ Classical.choose (polynomial_rings_mem_of_has_deriv_deriv_lem w₀ hgen hconj coreArithmeticDef_2740) *
      (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) := by
    have val_fld_2704 : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have h_step_hyp_24144 : 1 ≤ 2 * h * S ^ 5 / c₀ := by
      rw [le_div_iff₀ h_lt_hyp_368]
      nlinarith
    have hlg : 0 ≤ Real.log (2 * h * S ^ 5 / c₀) := Real.log_nonneg h_step_hyp_24144
    have h_step_hyp_17194 : 0 ≤ h / c₀ := div_nonneg (by linarith) h_lt_hyp_368.le
    exact mul_nonneg h_compact_hyp_6.1.le (add_nonneg (mul_nonneg h_step_hyp_17194 (sq_nonneg _)) (mul_nonneg (by positivity) hlg))
  have h_le_hyp_3982 : 0 ≤ S ^ 40 := by positivity
  have h_le_hyp_6924 : 0 ≤ S ^ 31 := by positivity
  have h_le_hyp_11554 : B₁ ≤ G := by linarith
  have h_le_hyp_2024 : B₁ + S ^ 31 ≤ G := by linarith
  have h_eq_hyp_1090 : 0 < S⁻¹ := inv_pos.mpr h_lt_hyp_2038
  have h_step_hyp_1202 : S⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h_le_hyp_1344
  have h_le_hyp_10120 : (0 : ℝ) ≤ S⁻¹ ^ 10 := by positivity
  have hδ1 : S⁻¹ ^ 11 ≤ S⁻¹ ^ 10 := pow_le_pow_of_le_one h_eq_hyp_1090.le (by linarith) (by norm_num)
  have hδ2 : 3 * S⁻¹ ^ 11 + S⁻¹ ^ 11 ≤ S⁻¹ ^ 10 := by
    have : 3 * S⁻¹ ^ 11 + S⁻¹ ^ 11 = (4 * S⁻¹) * S⁻¹ ^ 10 := by ring
    rw [this]
    exact mul_le_of_le_one_left h_le_hyp_10120 (by linarith)
  have h_eq_hyp_5282 : 3 * S ^ 5 + 20 ≤ S ^ 6 := by
    have val_fld_2704 : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have : S ^ 6 = S * S ^ 5 := by ring
    rw [this]
    nlinarith
  have hiS : 0 ≤ 1 / S := by positivity
  have h_step_hyp_51168 : 3 / S = 3 * (1 / S) := by ring
  have h_step_hyp_25594 : AnalyticZeroFree.ArtinGaloisNs1154 ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D => q₁ * m * m) := by
    intro α
    obtain ⟨h1, h2⟩ := (h_step_hyp_46940 (σ := (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) (q₁ * m * m)
      (le_trans val_fld_1682 polynomial_rings_mem_of_mvpoly_poly_lem_170) le_rfl) α
    exact ⟨le_trans (le_mul_of_one_le_left (Real.log_natCast_nonneg _) hD1) h1, h2⟩
  have h_mem_hyp_2010 := h_compact_hyp_6.2 w hw hreg (fun P hP' => le_trans (le_max_left _ _) (hP P hP').1) f h η hc₀ h_le_hyp_5606 hcard h_poly_hyp_56
    h_le_hyp_860 hS hG (q₂ := q₁ * m) h_step_hyp_36302 (h_step_hyp_46940 (q₁ * m) val_fld_1682 polynomial_rings_mem_of_mvpoly_poly_lem_170) (one_le_pow₀ hS1) le_rfl h_le_hyp_2024 (by linarith)
    (by linarith) (by positivity) hδ1 hν h_step_hyp_42862
    (fun v hv1 h_log_le_hyp_782 => enter hreg f h η hc₀ h_le_hyp_5606 hcard h_poly_hyp_56 (q₂ := q₁ * m) (q₃ := q₁ * m * m) (m := m) rfl h_step_hyp_36302 h_le_hyp_3488
      (h_step_hyp_46940 (q₁ * m) val_fld_1682 polynomial_rings_mem_of_mvpoly_poly_lem_170) h_step_hyp_25594
      (ArtinGaloisNs2822.artin_galois_eq_of_log_card_lem_4 w f h η h_le_hyp_5606 hcard h_le_hyp_860 h_le_hyp_10786) h_le_hyp_11554 (by linarith) hQ v ⟨hv1, h_log_le_hyp_782⟩) τ
  have h_eq_hyp_5576 := h_step_hyp_9172.2 w hw hreg (fun P hP' => le_trans (le_max_right _ _) (hP P hP').1) f h η hc₀ h_le_hyp_5606 hcard h_poly_hyp_56
    h_le_hyp_860 (q₁ := q₁) (q₂ := q₁ * m) (m := m) rfl hm h_eq_hyp_6070 (h_step_hyp_46940 q₁ le_rfl (le_trans val_fld_1682 polynomial_rings_mem_of_mvpoly_poly_lem_170))
    (h_step_hyp_46940 (q₁ * m) val_fld_1682 polynomial_rings_mem_of_mvpoly_poly_lem_170) (ArtinGaloisNs2822.artin_galois_eq_of_log_card_lem w.matrix_linear_mem_lem_64 f h η h_le_hyp_5606 hcard h_le_hyp_860 h_le_hyp_10786) h_eq_hyp_5282 h_le_hyp_7698 (by positivity)
    (by linarith) hδ2 τ h_mem_hyp_2010
  have h_eq_hyp_1590 : e₁ + 1 / S + 1 / S + 1 / S = e₁ + 3 / S := by ring
  rw [← h_eq_hyp_1590]
  exact h_eq_hyp_5576

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1340
