module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs584

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

theorem convex_measure_le_lem_508 (c₀ : ℕ) : ∃ c : ℕ, c₀ ≤ c ∧ ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc δ δ₁ o e Λ : ℝ} {q₁ q₂ q' : ℕ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc δ δ₁ o e Λ → 0 < q₂ →
    4 ^ convexMeasureDef_68 β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    ∃ artinGaloisDef_686 q₁' R' : ℕ, 0 < artinGaloisDef_686 ∧ 0 < q₁' ∧ (q₂ : ℝ) * sc.T ^ 10 ≤ artinGaloisDef_686 ∧ (artinGaloisDef_686 : ℝ) * sc.T ^ 4 ≤ q' ∧
      4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * artinGaloisDef_686 ≤ q₁' ∧ (q₁' : ℝ) * sc.T ^ c₀ ≤ q₁ ∧ (q₂ : ℝ) ≤ q₁' ∧
      convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 + 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 := by
  refine ⟨c₀ + 22, by omega, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc δ δ₁ o e Λ q₁ q₂ q' hN hR hq₂ hq₁ hq'
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.polynomial_rings_exists_lem_300.1
  have h_dvd_hyp_98 : (8 : ℝ) ≤ 10 ^ 5000 :=
    calc (8 : ℝ) ≤ 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h_eq_hyp_7790 : (8 : ℝ) ≤ sc.T := h_dvd_hyp_98.trans hT
  clear h_dvd_hyp_98 hT
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ := hN.val_fld_5168
  have hrN : (r : ℝ) ≤ convexMeasureDef_68 β r := by
    have h1 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := hN.prop_fld_1198
      have : (0 : ℝ) ≤ r := by positivity
      nlinarith
    exact h1.trans (Nat.le_ceil _)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have hN1 : (1 : ℝ) ≤ convexMeasureDef_68 β r := hr1.trans hrN
  have h_le_hyp_10286 : 1 ≤ Θ := hN1.trans hR.val_fld_5334
  have h_step_hyp_44056 : (convexMeasureDef_68 β r : ℝ) ≤ sc.T :=
    hR.val_fld_5334.trans ((le_self_pow₀ h_le_hyp_10286 (by omega)).trans hR.env.prop_fld_1010)
  have h_le_hyp_15372 : (1 : ℝ) ≤ q₂ := by exact_mod_cast hq₂
  have h_ne_zero_hyp_532 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have hA1 : (1 : ℝ) ≤ (q₂ : ℝ) * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le h_le_hyp_15372 h_ne_zero_hyp_532
  have h_le_hyp_9682 : (q₂ : ℝ) * sc.T ^ 10 ≤ (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) := Nat.le_ceil _
  have h_le_hyp_12896 : ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ 2 * ((q₂ : ℝ) * sc.T ^ 10) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (q₂ : ℝ) * sc.T ^ 10 by positivity)
    linarith
  have h_le_hyp_13506 : (1 : ℝ) ≤ (4 : ℝ) ^ convexMeasureDef_68 β r := one_le_pow₀ (by norm_num)
  have hB1 : (1 : ℝ) ≤ (4 : ℝ) ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 := by
    have : (1 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1 := by linarith
    have := one_le_mul_of_one_le_of_one_le h_le_hyp_13506 this
    exact one_le_mul_of_one_le_of_one_le this h_ne_zero_hyp_532
  have h_le_hyp_3182 : ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤
      (4 : ℝ) ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) := by
    have : (0 : ℝ) ≤ ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) := by positivity
    nlinarith
  have hX1 : (1 : ℝ) ≤
      (4 : ℝ) ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) := by
    linarith
  have hρ : ((convexMeasureDef_276 β r : ℕ) : ℝ) ≤ 3 * sc.T := by
    simp only [convexMeasureDef_276]; push_cast; linarith
  have h_step_hyp_36758 : sc.T ^ (c₀ + 22) ≤ h := hR.env.polynomial_rings_le_lem_1844
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans h_step_hyp_36758
  have h_mem_hyp_2814 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have hG : h * sc.T ≤ sc.G :=
    (le_self_pow₀ h_mem_hyp_2814 (by omega)).trans hR.env.prop_fld_2206
  have val_fld_650 : (8 : ℝ) ≤ sc.G := by nlinarith
  refine ⟨⌈(q₂ : ℝ) * sc.T ^ 10⌉₊,
    ⌈(4 : ℝ) ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ)⌉₊,
    ⌈convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) * sc.G ^ 2 + 2⌉₊, ?_, ?_, h_le_hyp_9682, ?_, ?_, ?_, ?_, Nat.le_ceil _, ?_⟩
  · exact Nat.ceil_pos.mpr (by positivity)
  · exact Nat.ceil_pos.mpr (by linarith)
  · have core_arithmetic_eq_lem_23628 : (2 : ℝ) ≤ sc.T ^ 6 := by
      have : sc.T ≤ sc.T ^ 6 := le_self_pow₀ val_fld_5822 (by norm_num)
      linarith
    have h_step_hyp_27294 : (2 : ℝ) * sc.T ^ 14 ≤ sc.T ^ 20 := by
      calc (2 : ℝ) * sc.T ^ 14 ≤ sc.T ^ 6 * sc.T ^ 14 := by gcongr
        _ = sc.T ^ 20 := by ring
    calc ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) * sc.T ^ 4 ≤ 2 * ((q₂ : ℝ) * sc.T ^ 10) * sc.T ^ 4 := by
          gcongr
      _ = (q₂ : ℝ) * (2 * sc.T ^ 14) := by ring
      _ ≤ (q₂ : ℝ) * sc.T ^ 20 := by gcongr
      _ ≤ q' := hq'
  · exact_mod_cast Nat.le_ceil _
  · have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
      (4 : ℝ) ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) by positivity)
    have h2 : (4 : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) ≤ sc.T ^ 2 := by nlinarith
    have hPc : (0 : ℝ) ≤ sc.T ^ c₀ := by positivity
    calc ((⌈(4 : ℝ) ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 *
            (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ)⌉₊ : ℕ) : ℝ) * sc.T ^ c₀
        ≤ (2 * ((4 : ℝ) ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 *
            (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ))) * sc.T ^ c₀ := by gcongr; linarith
      _ ≤ (2 * ((4 : ℝ) ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 *
            (2 * ((q₂ : ℝ) * sc.T ^ 10)))) * sc.T ^ c₀ := by gcongr
      _ = (4 : ℝ) ^ convexMeasureDef_68 β r * (4 * ((convexMeasureDef_68 β r : ℝ) + 1)) * sc.T ^ (20 + c₀) * q₂ := by ring
      _ ≤ (4 : ℝ) ^ convexMeasureDef_68 β r * sc.T ^ 2 * sc.T ^ (20 + c₀) * q₂ := by gcongr
      _ = (4 : ℝ) ^ convexMeasureDef_68 β r * sc.T ^ (c₀ + 22) * q₂ := by ring
      _ ≤ q₁ := hq₁
  · have : (q₂ : ℝ) ≤ (q₂ : ℝ) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) h_ne_zero_hyp_532
    have := Nat.le_ceil ((4 : ℝ) ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 *
      (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ))
    linarith
  · have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) * sc.G ^ 2 + 2 by
      unfold convexMeasureDef_756; positivity)
    have h_mem_hyp_2864 : convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) ≤ 5 * sc.G := by
      unfold convexMeasureDef_756
      have h0 : (0 : ℝ) ≤ h := by linarith
      calc 7 / 5 * h * (convexMeasureDef_276 β r : ℝ) ≤ 7 / 5 * h * (3 * sc.T) := by gcongr
        _ = 21 / 5 * (h * sc.T) := by ring
        _ ≤ 5 * sc.G := by nlinarith
    have val_fld_4718 : (0 : ℝ) ≤ sc.G ^ 2 := by positivity
    have h3 : convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) * sc.G ^ 2 ≤ 5 * sc.G ^ 3 := by
      calc convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) * sc.G ^ 2 ≤ 5 * sc.G * sc.G ^ 2 := by gcongr
        _ = 5 * sc.G ^ 3 := by ring
    have val_fld_4290 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have h4 : 8 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 8 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := by gcongr
        _ = sc.G ^ 4 := by ring
    linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs584
