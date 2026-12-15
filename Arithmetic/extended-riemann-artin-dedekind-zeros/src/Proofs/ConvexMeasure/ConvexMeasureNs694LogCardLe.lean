module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs694

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem log_card_le_lem_158 {Γ : Type} [Fintype Γ] {Z : towerBound → Γ} (h : Loc Z) :
    H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [convex_measure_eq_lem_3884 hI]
  exact ComplexAnalyticNs196.log_card_sum_le_lem_20 _

theorem card_le_lem_262 (IsMatrixLinearNePred4 : ℝ) :
    ((Finset.Icc (-⌊IsMatrixLinearNePred4⌋) ⌊IsMatrixLinearNePred4⌋).card : ℝ) ≤ 2 * max IsMatrixLinearNePred4 0 + 1 := by
  rw [Int.card_Icc]
  rcases le_or_gt 0 ⌊IsMatrixLinearNePred4⌋ with hF | hF
  · have e : (((⌊IsMatrixLinearNePred4⌋ + 1 - -⌊IsMatrixLinearNePred4⌋).toNat : ℕ) : ℤ) = 2 * ⌊IsMatrixLinearNePred4⌋ + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have e' : (((⌊IsMatrixLinearNePred4⌋ + 1 - -⌊IsMatrixLinearNePred4⌋).toNat : ℕ) : ℝ) = 2 * (⌊IsMatrixLinearNePred4⌋ : ℝ) + 1 := by
      rw [← Int.cast_natCast, e]; push_cast; ring
    rw [e']
    have h1 := Int.floor_le IsMatrixLinearNePred4
    have h2 := le_max_left IsMatrixLinearNePred4 0
    linarith
  · rw [Int.toNat_eq_zero.mpr (by omega)]
    simp only [Nat.cast_zero]
    have := le_max_right IsMatrixLinearNePred4 0
    linarith

theorem log_le_lem_1508 (IsMatrixLinearNePred4 Θ : ℝ) (diff_on_diff_exists_lem_8 : Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2) :
    Real.log (2 * max IsMatrixLinearNePred4 0 + 1) ≤ Θ ^ 2 + 2 := by
  have hΘ := sq_nonneg Θ
  rcases le_or_gt IsMatrixLinearNePred4 1 with h1 | h1
  · have h0 := le_max_right IsMatrixLinearNePred4 0
    have hpos : 0 < 2 * max IsMatrixLinearNePred4 0 + 1 := by linarith
    have hle : max IsMatrixLinearNePred4 0 ≤ 1 := max_le h1 zero_le_one
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  · have hm : max IsMatrixLinearNePred4 0 = IsMatrixLinearNePred4 := max_eq_left (by linarith)
    rw [hm]
    have h_step_hyp_14068 : 0 < IsMatrixLinearNePred4 := by linarith
    have h3 : 2 * IsMatrixLinearNePred4 + 1 ≤ 3 * IsMatrixLinearNePred4 := by linarith
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    calc Real.log (2 * IsMatrixLinearNePred4 + 1) ≤ Real.log (3 * IsMatrixLinearNePred4) := Real.log_le_log (by linarith) h3
      _ = Real.log 3 + Real.log IsMatrixLinearNePred4 := Real.log_mul (by norm_num) h_step_hyp_14068.ne'
      _ ≤ Θ ^ 2 + 2 := by linarith

theorem card_le_of_inj_abs_lem {κ m N : ℕ} [NeZero N] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ))
    (hinj : Function.Injective (convexMeasureDef_790 𝓔 N)) (IsMatrixLinearNePred4 : ℝ) (hR : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) :
    Fintype.card (MatrixLinearNs2330 𝓔 N) ≤ (Finset.Icc (-⌊IsMatrixLinearNePred4⌋) ⌊IsMatrixLinearNePred4⌋).card ^ (κ * (m + 1)) := by
  classical
  have hmem : ∀ x α, convexMeasureDef_790 𝓔 N x α ∈ Finset.Icc (-⌊IsMatrixLinearNePred4⌋) ⌊IsMatrixLinearNePred4⌋ := by
    intro x α
    have h := abs_le.mp (hR x α)
    rw [Finset.mem_Icc]
    constructor
    · have h' : ((-convexMeasureDef_790 𝓔 N x α : ℤ) : ℝ) ≤ IsMatrixLinearNePred4 := by push_cast; linarith [h.1]
      have := Int.le_floor.mpr h'
      omega
    · exact Int.le_floor.mpr h.2
  let g : MatrixLinearNs2330 𝓔 N → (MatrixLinearNs1586 κ m → ↥(Finset.Icc (-⌊IsMatrixLinearNePred4⌋) ⌊IsMatrixLinearNePred4⌋)) := fun x α => ⟨convexMeasureDef_790 𝓔 N x α, hmem x α⟩
  have hg : Function.Injective g := by
    intro x y hxy
    apply hinj
    funext α
    exact congrArg Subtype.val (congrFun hxy α)
  calc Fintype.card (MatrixLinearNs2330 𝓔 N) ≤ Fintype.card (MatrixLinearNs1586 κ m → ↥(Finset.Icc (-⌊IsMatrixLinearNePred4⌋) ⌊IsMatrixLinearNePred4⌋)) :=
        Fintype.card_le_of_injective g hg
    _ = (Finset.Icc (-⌊IsMatrixLinearNePred4⌋) ⌊IsMatrixLinearNePred4⌋).card ^ (κ * (m + 1)) := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem artinGaloisDef_934 : ∃ c : ℕ, ∀ (C : ℕ) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0)
    (i₀ kl val_fld_1420 : ℕ), ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ Z : towerBound → MatrixLinearNs2330 𝓔 N, Loc Z → H Z ≤ sc.T ^ (1 / 900 : ℝ)) ∧
      (∀ Z : towerBound → MatrixLinearNs796 (κ := κ) Q, Loc Z → H Z ≤ sc.T ^ (1 / 900 : ℝ)) := by
  refine ⟨18000, ?_⟩
  intro C sc g ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 hR diff_on_diff_exists_lem_8 Q _ hQ
  have hΘ : (100 : ℝ) ≤ Θ := hS.core_arithmetic_le_lem_686
  have hT : Θ ^ 18000 ≤ sc.T := hS.prop_fld_538
  have val_fld_2864 : 0 ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ ((1 : ℝ) / 9000) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have h_step_hyp_36694 : Θ ^ 2 ≤ u := by
    have h1 : ((Θ ^ 2) ^ (9000 : ℕ)) ^ (((9000 : ℕ) : ℝ)⁻¹) = Θ ^ 2 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have h2 : ((Θ ^ 2) ^ (9000 : ℕ)) ^ (((9000 : ℕ) : ℝ)⁻¹) ≤ sc.T ^ (((9000 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity)
        (by calc (Θ ^ 2) ^ (9000 : ℕ) = Θ ^ 18000 := by ring
              _ ≤ sc.T := hT) (by positivity)
    rw [h1] at h2
    rw [hu]
    convert h2 using 2
    norm_num
  have hu1 : 1 ≤ u := le_trans (by nlinarith) h_step_hyp_36694
  have h_step_hyp_15096 : sc.T ^ (1 / 900 : ℝ) = u ^ 10 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864]; norm_num
  have h_step_hyp_54196 : sc.T ^ (1 / 1000 : ℝ) = u ^ 9 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864]; norm_num
  have hK : ((κ * (m + 1) : ℕ) : ℝ) ≤ Θ * (Θ + 1) := by
    push_cast
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.prop_fld_800) hS.r_le
    exact mul_le_mul hS.val_fld_5624 (by linarith) (by positivity) (by linarith)
  refine ⟨fun Z IsConvexMeasureExistsPred82 => ?_, fun Z IsConvexMeasureExistsPred82 => ?_⟩
  · refine (log_card_le_lem_158 IsConvexMeasureExistsPred82).trans ?_
    rw [h_step_hyp_15096]
    have hB := card_le_lem_262 IsMatrixLinearNePred4
    have hc := card_le_of_inj_abs_lem 𝓔 hinj IsMatrixLinearNePred4 hR
    have h_log_le_hyp_1098 := log_le_lem_1508 IsMatrixLinearNePred4 Θ diff_on_diff_exists_lem_8
    have h_log_hyp_532 : Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (Θ ^ 2 + 2) := by
      rcases Nat.eq_zero_or_pos (Fintype.card (MatrixLinearNs2330 𝓔 N)) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
      · have hcR : (Fintype.card (MatrixLinearNs2330 𝓔 N) : ℝ) ≤ (2 * max IsMatrixLinearNePred4 0 + 1) ^ (κ * (m + 1)) := by
          calc (Fintype.card (MatrixLinearNs2330 𝓔 N) : ℝ)
              ≤ (((Finset.Icc (-⌊IsMatrixLinearNePred4⌋) ⌊IsMatrixLinearNePred4⌋).card ^ (κ * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hc
            _ = ((Finset.Icc (-⌊IsMatrixLinearNePred4⌋) ⌊IsMatrixLinearNePred4⌋).card : ℝ) ^ (κ * (m + 1)) := by push_cast; ring
            _ ≤ _ := pow_le_pow_left₀ (by positivity) hB _
        calc Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ Real.log ((2 * max IsMatrixLinearNePred4 0 + 1) ^ (κ * (m + 1))) :=
              Real.log_le_log (by exact_mod_cast h0) hcR
          _ = ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * max IsMatrixLinearNePred4 0 + 1) := Real.log_pow _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left h_log_le_hyp_1098 (by positivity)
    have ha : Θ + 1 ≤ Θ ^ 2 := by nlinarith
    have hb : Θ ^ 2 + 2 ≤ Θ ^ 3 := by nlinarith
    calc Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (Θ ^ 2 + 2) := h_log_hyp_532
      _ ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ Θ * Θ ^ 2 * Θ ^ 3 := by gcongr
      _ = (Θ ^ 2) ^ 3 := by ring
      _ ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) h_step_hyp_36694 3
      _ ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  · refine (log_card_le_lem_158 IsConvexMeasureExistsPred82).trans ?_
    rw [h_step_hyp_15096]
    have hcard : (Fintype.card (MatrixLinearNs796 (κ := κ) Q) : ℝ) = ∏ α : MatrixLinearNs1586 κ m, (Q α.2 : ℝ) := by
      rw [Fintype.card_pi]; push_cast; simp only [ZMod.card]
    rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
    have h_le_hyp_11710 : 0 ≤ u ^ 9 := pow_nonneg hu0 9
    have hsum : ∑ α : MatrixLinearNs1586 κ m, Real.log (Q α.2) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (u ^ 9 / 2) := by
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset (MatrixLinearNs1586 κ m)) (fun α => Real.log (Q α.2))
        (u ^ 9 / 2) (fun α _ => by have := hQ α.2; rwa [h_step_hyp_54196] at this)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul] at this
      exact_mod_cast this
    have h_le_hyp_10286 : 0 ≤ Θ - 1 := by linarith
    have h_le_hyp_6660 : 0 ≤ Θ := by linarith
    calc _ ≤ ((κ * (m + 1) : ℕ) : ℝ) * (u ^ 9 / 2) := hsum
      _ ≤ Θ * (Θ + 1) * (u ^ 9 / 2) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ Θ ^ 2 * u ^ 9 := by nlinarith [mul_nonneg (mul_nonneg h_le_hyp_11710 h_le_hyp_6660) h_le_hyp_10286]
      _ ≤ u * u ^ 9 := mul_le_mul_of_nonneg_right h_step_hyp_36694 h_le_hyp_11710
      _ = u ^ 10 := by ring

end ArtinDedekindLSeries.Filter.ConvexMeasureNs694
