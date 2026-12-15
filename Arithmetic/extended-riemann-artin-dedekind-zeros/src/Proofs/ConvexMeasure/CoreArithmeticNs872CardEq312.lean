module

public import Proofs.ConvexMeasure.CoreArithmeticNs2954ConvexMeasure186
public import Proofs.ConvexMeasure.CoreArithmeticNs2954CardNonempty
public import Proofs.CoreArithmetic.CoreArithmeticNs2954CoreArithmeticLog
public import Proofs.CoreArithmetic.CoreArithmeticNs2954SqrtLe24
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs544CoreArithmeticEq
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.CoreArithmetic.CoreArithmeticNs872LogCardLePart3
public import Proofs.CoreArithmetic.CoreArithmeticNs872LogCardLe
public import Proofs.CoreArithmetic.CoreArithmeticNs96CoreArithmetic1720
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem card_eq_lem_312 {Φ : Type} [Fintype Φ] [DecidableEq Φ] (β : ℝ) (r h₀ N₂ : ℕ) :
    (Fintype.card ((Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) =
      2 ^ h₀ * Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N₂) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  simp only [ArtinGaloisNs1314, Fintype.card_prod, Fintype.card_fin, CoreArithmeticNs96.coreArithmeticDef_2400]
  push_cast
  ring

theorem card_eq_lem_78 {Φ : Type} [Fintype Φ] [DecidableEq Φ] (β : ℝ) (r h₀ N₂ N₃ N₄ : ℕ) :
    (Fintype.card ((Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1)) : ℝ) =
      N₄ * Fintype.card (((Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

theorem convex_measure_le_lem_1490 {h N₃ N₄ MatrixLinearNs206 CoreArithmeticNs2910 E₁ K n L X : ℝ} (hh : 0 ≤ h) (hN₃ : 1 ≤ N₃) (h_le_hyp_8866 : 1 ≤ N₄) (h_exp_hyp_84 : 1 ≤ MatrixLinearNs206)
    (hK : 0 ≤ K) (hE : 0 ≤ E₁) (hn : 2 ≤ n) (hX : X ≤ N₃ * (h * CoreArithmeticNs2910 * L + h * MatrixLinearNs206 * (E₁ + K * n ^ 2))) :
    N₄ * X + h ≤ h * (N₃ * N₄ * CoreArithmeticNs2910 * L) + h * (N₄ * (MatrixLinearNs206 * N₃)) * ((K + 1) * (E₁ + n ^ 2)) := by
  have h1 : N₄ * X ≤ N₄ * (N₃ * (h * CoreArithmeticNs2910 * L + h * MatrixLinearNs206 * (E₁ + K * n ^ 2))) :=
    mul_le_mul_of_nonneg_left hX (by linarith)
  have hQ : 1 ≤ N₄ * (MatrixLinearNs206 * N₃) := one_le_mul_of_one_le_of_one_le h_le_hyp_8866 (one_le_mul_of_one_le_of_one_le h_exp_hyp_84 hN₃)
  have hq : 1 ≤ N₄ * (MatrixLinearNs206 * N₃) * (K * E₁ + n ^ 2) :=
    one_le_mul_of_one_le_of_one_le hQ (by nlinarith [mul_nonneg hK hE])
  have h2 : h ≤ h * (N₄ * (MatrixLinearNs206 * N₃) * (K * E₁ + n ^ 2)) := le_mul_of_one_le_right hh hq
  have e : h * (N₃ * N₄ * CoreArithmeticNs2910 * L) + h * (N₄ * (MatrixLinearNs206 * N₃)) * ((K + 1) * (E₁ + n ^ 2)) =
      N₄ * (N₃ * (h * CoreArithmeticNs2910 * L + h * MatrixLinearNs206 * (E₁ + K * n ^ 2))) + h * (N₄ * (MatrixLinearNs206 * N₃) * (K * E₁ + n ^ 2)) := by ring
  rw [e]
  linarith

set_option maxHeartbeats 800000 in
theorem log_card_le_lem_44 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_step_hyp_47426 Θ : ℝ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {k₀ : ℤ} {h₀ N₂ N₃ N₄ eA h_step_hyp_3376 G' : ℕ} {E₁ D R o ε : ℝ},
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η (Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N₂)) → CombinatoricsGraphNs h η β r k₀ →
    r ≤ sc.n → 1 ≤ N₂ → (2 : ℝ) ^ h₀ ≤ Θ → (r * eA : ℝ) ≤ 2 ^ h₀ →
    100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    Θ ^ 300 ≤ N₃ → (N₃ : ℝ) ≤ Θ ^ 301 → Θ ^ 700 ≤ N₄ → (N₄ : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (100 * Real.log sc.T) ^ 2 ≤ sc.n →
    h_step_hyp_3376 + (G' + 1) * r + 3 * sc.n ≤ eA → 3 * sc.n * Real.log sc.Y + sc.n ≤ eA * Real.log 2 →
    (eA : ℝ) * Real.log 2 ≤ h_step_hyp_47426 → 5 * sc.n ≤ h_step_hyp_3376 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) → 0 ≤ E₁ →
    D ≤ h * (∑ p : ArtinGaloisNs1314 Φ β r × Fin N₂, AbelianHeightsNs136.wt (convexMeasureDef_854 (β := β) h η p.1) η r 0 (TensorLiouvilleNs168.logDef_38 η)) * (eA * Real.log 2) +
      h * Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N₂) * E₁ →
    0 ≤ ε → 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) ≤ 1 / 2 →
    (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)) * sc.n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    AbelianHeightsNs16 w sc h η (fun p : ArtinGaloisNs1314 Φ β r × Fin N₂ => convexMeasureDef_854 (β := β) h η p.1) (fun _ => 2 ^ eA) D R o ε →
    Nonempty (TensorLiouvilleNs168.ConvexMeasureStruct144 w sc h η r (Λ := Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄))
      (fun α => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ α.1) (fun s => h_step_hyp_3376 + (G' + 1) * s) (C * (E₁ + sc.n ^ 2)) sc.n
      (Θ ^ 100 * Real.sqrt (N₃ * N₄) * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) + 3 * η)) := by
  obtain ⟨h_step_hyp_40480, h_step_hyp_45616, hS⟩ := card_le_lem_1180 hH
  obtain ⟨h_step_hyp_24850, h_step_hyp_2696, CoreArithmeticNs3844, zmodDef_324, hR⟩ := log_card_le_lem_296 hH
  obtain ⟨h_step_hyp_35916, h_step_hyp_14356, CC, -, hC⟩ := log_card_le_lem_268 hH
  obtain ⟨h_step_hyp_19470, hF⟩ := core_arithmetic_le_lem_4942 1
  refine ⟨h_step_hyp_40480 + h_step_hyp_24850 + h_step_hyp_35916 + h_step_hyp_19470, h_step_hyp_45616 + h_step_hyp_2696 + h_step_hyp_14356 + 1, 4 + 2 * CoreArithmeticNs3844, by linarith, fun ce hce => ?_⟩
  obtain ⟨cS, hS'⟩ := hS ce (by omega)
  obtain ⟨matrixDef_284, hR'⟩ := hR ce (by omega)
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC'⟩ := hC ce (by omega)
  obtain ⟨cF, hF'⟩ := hF ce (by omega)
  refine ⟨cS * 3 + matrixDef_284 * 12 + mvpoly_poly_coeff_le_lem_92 * 350 + cF + 602000 + ⌈CoreArithmeticNs3844⌉₊, ?_⟩
  intro B x h_step_hyp_47426 Θ w sc h η β r Φ _ _ _ k₀ h₀ N₂ N₃ N₄ eA h_step_hyp_3376 G' E₁ D R o ε hx hst hN hrn hN₂ h_norm_sum_le_hyp_6 h_le_hyp_11308 diff_on_diff_exists_lem_8
    hN₃ h_le_hyp_12054 h_le_hyp_8866 h_step_hyp_62012 h_log_le_hyp_298 he h_le_hyp_15186 h_log_le_hyp_774 he₀ h_step_hyp_14068 h_step_hyp_12692 hD0 h_le_hyp_6236 h_le_hyp_1724 ho h_step_hyp_23638 h_step_hyp_6494 hε0 hs hsn s0
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans hst.prime_val_lt_lem_2.prop_fld_1688
  have hΘ : (100 : ℝ) ≤ Θ := hst.step.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_lt_hyp_1032 : 0 < η := hst.val_fld_6058
  have h_le_hyp_14512 : η ≤ 1 / 10000 := hst.step.convex_measure_le_lem_2342
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hst.step.prop_fld_2204
  have prop_fld_1586 : Θ ^ 602000 ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans hst.step.pow_le
  have hcard : (Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N₂) : ℝ) ≤ Θ := hst.step.names
  have h_le_hyp_1782 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  obtain ⟨-, -, h_eq_hyp_1070, h_step_hyp_57794, h_le_hyp_11400, -⟩ := hF' hx (hst.mono hx (by omega) (by omega) le_rfl)
  have h_eq_hyp_1020 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have h_log_hyp_176 : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have h_le_hyp_1174 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left h_eq_hyp_1020 (Nat.cast_nonneg (α := ℝ) sc.n)
    linarith [hst.coreArithmeticDef_1150, hst.prop_fld_430]
  have core_arithmetic_mem_lem_832 : ((cS * 3 + matrixDef_284 * 12 + mvpoly_poly_coeff_le_lem_92 * 350 + cF + 602000 + ⌈CoreArithmeticNs3844⌉₊ : ℕ) : ℝ) ≤ sc.n := by
    have := hst.log_le_fld_56
    have h0 : (0 : ℝ) ≤ ((cS * 3 + matrixDef_284 * 12 + mvpoly_poly_coeff_le_lem_92 * 350 + cF + 602000 + ⌈CoreArithmeticNs3844⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    exact (le_mul_of_one_le_right h0 h_log_hyp_176).trans this
  have h_le_hyp_6220 : CoreArithmeticNs3844 ≤ Θ := by
    have h1 : CoreArithmeticNs3844 ≤ (⌈CoreArithmeticNs3844⌉₊ : ℝ) := Nat.le_ceil CoreArithmeticNs3844
    have h2 : (⌈CoreArithmeticNs3844⌉₊ : ℝ) ≤ ((cS * 3 + matrixDef_284 * 12 + mvpoly_poly_coeff_le_lem_92 * 350 + cF + 602000 + ⌈CoreArithmeticNs3844⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌈CoreArithmeticNs3844⌉₊ ≤ cS * 3 + matrixDef_284 * 12 + mvpoly_poly_coeff_le_lem_92 * 350 + cF + 602000 + ⌈CoreArithmeticNs3844⌉₊)
    linarith
  have : NeZero N₂ := ⟨by omega⟩
  have : NeZero (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) := ⟨by unfold CoreArithmeticNs96.coreArithmeticDef_2400; positivity⟩
  have h_le_hyp_13890 : (1 : ℝ) ≤ N₃ := le_trans (one_le_pow₀ h_le_hyp_10286) hN₃
  have h_le_hyp_10148 : (1 : ℝ) ≤ N₄ := le_trans (one_le_pow₀ h_le_hyp_10286) h_le_hyp_8866
  have : NeZero N₃ := ⟨by intro h0; rw [h0] at h_le_hyp_13890; norm_num at h_le_hyp_13890⟩
  obtain ⟨h_le_hyp_1830, h_step_hyp_6038, h_step_hyp_43854, h_le_hyp_2198⟩ := CoreArithmeticNs2954.sqrt_le_lem_24 hT hΘ prop_fld_1586 h_le_hyp_1724 ho h_le_hyp_13890 h_le_hyp_12054 h_le_hyp_10148
  have h_step_hyp_4924 : MatrixLinearNs1402 ce cS h_step_hyp_45616 B x h_step_hyp_47426 (Θ ^ 3) sc h η (2 ^ (h₀ + 1) * Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N₂)) := by
    refine MatrixLinearNs1402.pow hx (by norm_num) ?_ (hst.mono hx (by omega) (by omega) le_rfl)
    push_cast
    have h2 : (2 : ℝ) ^ (h₀ + 1) ≤ 2 * Θ := by rw [pow_succ]; linarith
    calc (2 : ℝ) ^ (h₀ + 1) * (Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N₂) : ℝ) ≤ (2 * Θ) * Θ :=
          mul_le_mul h2 hcard (Nat.cast_nonneg _) (by linarith)
      _ ≤ Θ * Θ * Θ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith)
      _ = Θ ^ 3 := by ring
  have prop_fld_734 : ε ≤ 1 / 2 := by
    have hs1 : (2 : ℝ) ^ h₀ * ε ≤ 1 / 2 := by
      have := Real.sqrt_nonneg ((sc.n : ℝ) / 2 ^ h₀)
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ h₀) h_lt_hyp_1032.le
      have := mul_add ((2 : ℝ) ^ h₀) ε η
      linarith
    exact (le_mul_of_one_le_left hε0 h_le_hyp_1782).trans hs1
  have hU := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ sc.T) (1 / 1000 : ℝ)
  have h7 : 7 * sc.n ≤ eA := by omega
  obtain ⟨e', h_le_hyp_1266, h_step_hyp_49212, s1, -⟩ := hS' (P := fun p : ArtinGaloisNs1314 Φ β r × Fin N₂ => convexMeasureDef_854 (β := β) h η p.1) (m := r)
    (U := sc.T ^ (1 / 1000 : ℝ) / 2) hx h_step_hyp_4924 (fun α => core_arithmetic_prop_lem_1776 hN α.1) hrn (by linarith) le_rfl h_step_hyp_14068
    (h_step_hyp_12692.trans (le_self_pow₀ h_le_hyp_10286 (by norm_num))) hD0
    (h_le_hyp_6236.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ h_le_hyp_10286 (by norm_num)) (by linarith))) h_le_hyp_1724
    (ho.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))) hε0 (by linarith) h_log_le_hyp_774 h7 diff_on_diff_exists_lem_8 s0
  obtain ⟨s1'⟩ := CoreArithmeticNs2954.convex_measure_prop_lem_616 hN s1
  have h_le_hyp_14928 : (e' : ℝ) ≤ eA := by exact_mod_cast h_le_hyp_1266
  have h_le_hyp_3150 : (eA : ℝ) ≤ e' + sc.n := by exact_mod_cast h_step_hyp_49212
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h_log_le_hyp_884 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_card_le_hyp_88 := card_eq_lem_312 (Φ := Φ) β r h₀ N₂
  have h_step_hyp_45820 : (Fintype.card ((Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) ≤ Θ ^ 2 := by
    rw [h_card_le_hyp_88, sq]; exact mul_le_mul h_norm_sum_le_hyp_6 hcard (Nat.cast_nonneg _) (by linarith)
  have matrixLinearDef_752 : MatrixLinearNs1402 ce matrixDef_284 h_step_hyp_2696 B x h_step_hyp_47426 (Θ ^ 12) sc h η
      (Fintype.card ((Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1))) :=
    MatrixLinearNs1402.pow hx (by norm_num) (h_step_hyp_45820.trans (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)))
      (hst.mono hx (by omega) (by omega) le_rfl)
  have h_eq_hyp_6942 : 2 ^ h₀ * (D + h) ≤ h * Θ ^ 12 := by
    calc (2 : ℝ) ^ h₀ * (D + h) ≤ Θ * (2 * h * Θ) :=
          mul_le_mul h_norm_sum_le_hyp_6 (by have := mul_le_mul_of_nonneg_left h_le_hyp_10286 (by linarith : (0 : ℝ) ≤ h); linarith)
            (by linarith) (by linarith)
      _ = h * (2 * Θ ^ 2) := by ring
      _ ≤ h * Θ ^ 12 := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        calc 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = Θ ^ 3 := by ring
          _ ≤ Θ ^ 12 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have h_le_hyp_14966 : 0 ≤ Θ ^ 3 * o + sc.T ^ (-(9 / 10 : ℝ)) :=
    add_nonneg (mul_nonneg (by positivity) h_le_hyp_1724) (Real.rpow_nonneg (by linarith) _)
  have h_sqrt_le_hyp_62 : 0 ≤ 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) :=
    add_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.sqrt_nonneg _)
  have h_step_hyp_5260 : ∀ α : (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
      5 * sc.n ≤ h_step_hyp_3376 + (G' + 1) * (α.2 : ℕ) := fun α => he₀.trans (Nat.le_add_right _ _)
  have hfe : ∀ α : (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
      h_step_hyp_3376 + (G' + 1) * (α.2 : ℕ) + 2 * sc.n ≤ e' := by
    intro α
    have := Nat.mul_le_mul_left (G' + 1) (Nat.lt_succ_iff.1 α.2.2)
    omega
  have h_log_le_hyp_168 := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170.le (Nat.cast_nonneg (α := ℝ) sc.n)
  have h_ideal_eq_hyp_48 := mul_le_mul_of_nonneg_right h_le_hyp_3150 h_log_le_hyp_884.le
  obtain ⟨s2⟩ := hR' (P := TensorLiouvilleNs168.convexMeasureDef_310 r fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1)
    (m := r) (f := fun α => h_step_hyp_3376 + (G' + 1) * (α.2 : ℕ)) N₃ hx matrixLinearDef_752 (by positivity) (le_of_eq (by ring))
    (mul_nonneg (by positivity) (by linarith)) h_eq_hyp_6942 h_le_hyp_14966 h_le_hyp_1830 hrn
    ((mul_le_mul_of_nonneg_right h_le_hyp_14928 h_log_le_hyp_884.le).trans h_log_le_hyp_774) (by linarith) h_sqrt_le_hyp_62 hs
    (fun α => (CoreArithmeticNs2954.convex_measure_le_lem_344 hN α).1) h_step_hyp_5260 hfe
    (by calc (Θ ^ 12) ^ 25 = Θ ^ 300 := by ring
          _ ≤ _ := hN₃) h_step_hyp_6038 s1'
  have hwt := fun α : (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1) => CoreArithmeticNs2954.convex_measure_le_lem_344 (h₀ := h₀) (N₂ := N₂) hN α
  set ArtinGaloisNs2734 : ℝ := ∑ α : (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), AbelianHeightsNs136.wt (TensorLiouvilleNs168.convexMeasureDef_310 r (fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1) α) η r 0 (TensorLiouvilleNs168.logDef_38 η) with hWr
  set CoreArithmeticNs2910 : ℝ := ∑ α : (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), AbelianHeightsNs136.wt (TensorLiouvilleNs168.convexMeasureDef_310 r (fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1) α) η r 0 (TensorLiouvilleNs168.logDef_38 η) * ((h_step_hyp_3376 + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ)
    with h_eq_hyp_7034
  have hsum : ∑ α : (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), AbelianHeightsNs136.wt (TensorLiouvilleNs168.convexMeasureDef_310 r (fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1) α) η r 0 (TensorLiouvilleNs168.logDef_38 η) *
      ((e' : ℝ) - ((h_step_hyp_3376 + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ)) = e' * ArtinGaloisNs2734 - CoreArithmeticNs2910 := by
    rw [hWr, h_eq_hyp_7034, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have h_step_hyp_19550 : (1 : ℝ) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N₂) := by exact_mod_cast Fintype.card_pos
  have h_le_hyp_12856 : 0 ≤ ArtinGaloisNs2734 := Finset.sum_nonneg fun α _ => (hwt α).2.1
  have h_le_hyp_11398 : ArtinGaloisNs2734 ≤ r * (2 ^ h₀ * Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N₂)) := by
    rw [← h_card_le_hyp_88, hWr]
    calc _ ≤ ∑ _α : (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), (r : ℝ) := Finset.sum_le_sum fun α _ => (hwt α).2.2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_le_hyp_1996 : CoreArithmeticNs2910 ≤ e' * ArtinGaloisNs2734 := by
    rw [h_eq_hyp_7034, hWr, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [mul_comm (e' : ℝ)]
    have hle : h_step_hyp_3376 + (G' + 1) * (α.2 : ℕ) ≤ e' := by have := hfe α; omega
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (hwt α).2.1
  have hW := CoreArithmeticNs2954.convex_measure_prop_of_sum_lem (Φ := Φ) (h₀ := h₀) (N₂ := N₂) hN
  obtain ⟨val_fld_5152, h_step_hyp_47042⟩ := CoreArithmeticNs2954.core_arithmetic_prop_of_log_lem_24 (h := h) (n := sc.n) (r := r) (eA := eA) (e' := e') (H := 2 ^ h₀)
    (M₀ := Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N₂)) (N₃ := N₃) (ArtinGaloisNs2734 := ArtinGaloisNs2734) (CoreArithmeticNs2910 := CoreArithmeticNs2910) (E₁ := E₁) (D := D)
    (ε₁ := 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)) (C₂ := CoreArithmeticNs3844) (Θ := Θ)
    h_step_hyp_26740 hn2 (Nat.cast_nonneg _) (by exact_mod_cast hrn) h_step_hyp_23638 h_le_hyp_13890 h_step_hyp_19550 h_le_hyp_1782 (by linarith) (by linarith) h_le_hyp_14928
    (Nat.cast_nonneg _) h_sqrt_le_hyp_62 hsn h_step_hyp_6494 hW h_le_hyp_11308 h_le_hyp_12856 h_le_hyp_11398 h_le_hyp_1996 hΘ h_le_hyp_6236 h_norm_sum_le_hyp_6 hcard h_le_hyp_12054 h_le_hyp_1174 h_le_hyp_6220
  rw [← h_card_le_hyp_88, ← hsum] at h_step_hyp_47042 val_fld_5152
  obtain ⟨s2', -⟩ := AbelianHeightsNs16.mono (le_max_left _ (0 : ℝ)) le_rfl le_rfl le_rfl s2
  have h_mem_hyp_2798 : (Fintype.card (((Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) : ℝ) ≤ Θ ^ 350 := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc _ ≤ Θ ^ 2 * Θ ^ 301 := mul_le_mul h_step_hyp_45820 h_le_hyp_12054 (Nat.cast_nonneg _) (by positivity)
      _ = Θ ^ 303 := by ring
      _ ≤ Θ ^ 350 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have h_step_hyp_13186 : MatrixLinearNs1402 ce mvpoly_poly_coeff_le_lem_92 h_step_hyp_14356 B x h_step_hyp_47426 (Θ ^ 350) sc h η (Fintype.card (((Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃)) :=
    MatrixLinearNs1402.pow hx (by norm_num) h_mem_hyp_2798 (hst.mono hx (by omega) (by omega) le_rfl)
  have hsq : Real.sqrt N₃ ≤ Θ ^ 151 := by
    rw [show Θ ^ 151 = Real.sqrt ((Θ ^ 151) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt (h_le_hyp_12054.trans ?_)
    rw [← pow_mul]; exact pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have h_le_hyp_668 : (Θ ^ 12) ^ 13 * Real.sqrt N₃ ≤ Θ ^ 350 := by
    calc _ ≤ (Θ ^ 12) ^ 13 * Θ ^ 151 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Θ ^ 307 := by ring
      _ ≤ Θ ^ 350 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have hfA : ∀ p : ((Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃, ((h_step_hyp_3376 + (G' + 1) * (p.1.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ≤ h_step_hyp_47426 := fun p => by
    have hle : h_step_hyp_3376 + (G' + 1) * (p.1.2 : ℕ) ≤ eA := by have := hfe p.1; omega
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) h_log_le_hyp_884.le).trans h_log_le_hyp_774
  have h_le_hyp_11478 : 0 ≤ N₃ * (h * CoreArithmeticNs2910 * Real.log 2 + h * (Fintype.card ((Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) *
      (E₁ + (3 + 2 * CoreArithmeticNs3844) * sc.n ^ 2)) := by
    have h_le_hyp_754 : 0 ≤ CoreArithmeticNs2910 := Finset.sum_nonneg fun α _ => mul_nonneg (hwt α).2.1 (Nat.cast_nonneg _)
    have hK0 : 0 ≤ (3 + 2 * CoreArithmeticNs3844) * (sc.n : ℝ) ^ 2 := mul_nonneg (by linarith) (by positivity)
    exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_le_hyp_754) h_log_le_hyp_884.le)
      (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)))
  obtain ⟨witt_subspace_eq_lem_2272⟩ := hC' (P := fun p : ((Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃ => TensorLiouvilleNs168.convexMeasureDef_310 r (fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1) p.1) (m := r)
    (f := fun p : ((Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃ => h_step_hyp_3376 + (G' + 1) * (p.1.2 : ℕ)) N₄ hx h_step_hyp_13186 (by positivity) h_le_hyp_668
    (le_max_right _ _) (max_le h_step_hyp_47042 (by positivity))
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) h_le_hyp_14966) (Real.rpow_nonneg (by linarith) _)) h_step_hyp_43854 hrn hfA
    (by linarith) (by linarith) (fun p => (hwt p.1).1) (fun p => h_step_hyp_5260 p.1)
    (by calc (Θ ^ 350) ^ 2 = Θ ^ 700 := by ring
          _ ≤ _ := h_le_hyp_8866) h_step_hyp_62012 h_log_le_hyp_298 s2'
  obtain ⟨witt_subspace_eq_lem_3180⟩ := CoreArithmeticNs2954.card_nonempty_lem (fun s => h_step_hyp_3376 + (G' + 1) * s) witt_subspace_eq_lem_2272
  refine ⟨(AbelianHeightsNs16.mono ?_ ?_ ?_ ?_ witt_subspace_eq_lem_3180).choose⟩
  · have hS : ∑ α : (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1), AbelianHeightsNs136.wt (TensorLiouvilleNs168.convexMeasureDef_310 r (fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1) α) η r 0 (TensorLiouvilleNs168.logDef_38 η) *
        ((h_step_hyp_3376 + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 = N₃ * N₄ * CoreArithmeticNs2910 * Real.log 2 := by
      rw [← Finset.sum_mul, h_eq_hyp_7034]
      congr 1
      exact CoreArithmeticNs2954.convex_measure_prop_of_card_sum_lem_4 (fun s => h_step_hyp_3376 + (G' + 1) * s)
    have h_exp_hyp_84 : (1 : ℝ) ≤ Fintype.card ((Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) := by
      rw [h_card_le_hyp_88]; exact one_le_mul_of_one_le_of_one_le h_le_hyp_1782 h_step_hyp_19550
    have hc3 : (Fintype.card (((Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) : ℝ) = Fintype.card ((Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) * N₃ := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    simp only [TensorLiouvilleNs168.logCardSumDef_2]
    rw [hS, card_eq_lem_78 β r h₀ N₂ N₃ N₄, hc3]
    refine (convex_measure_le_lem_1490 (h := h) (CoreArithmeticNs2910 := CoreArithmeticNs2910) (K := 3 + 2 * CoreArithmeticNs3844) (L := Real.log 2) (by linarith) h_le_hyp_13890 h_le_hyp_10148 h_exp_hyp_84 (by linarith) h_step_hyp_23638 hn2
      ?_).trans (le_of_eq ?_)
    · exact max_le val_fld_5152 h_le_hyp_11478
    · ring
  · rw [card_eq_lem_78 β r h₀ N₂ N₃ N₄]
  · exact h_le_hyp_2198
  · exact le_of_eq (by ring)

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872
