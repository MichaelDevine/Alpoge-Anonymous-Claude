module
public import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart14
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472Part6
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472Part3
public import Proofs.ConvexMeasure.ConvexMeasureNs64LogSumEventuallyPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart13

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_4168 (hn : 0 < n) (κ : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] (h_le_hyp_2918 : κ + 3 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / (16 * √n * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) ≤ 1 / 16 ∧
    12 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ κ ≤ lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * (√(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / (16 * √n * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s))) ∧ (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ≤ 1 / √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3912,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2142,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 (768 * √n) (κ + 2) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1254 n) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518] with s hw ⟨w₁, w₂⟩ hl ⟨ht, core_arithmetic_prop_lem_1342, _⟩
  clear h_le_hyp_2918
  have hn' : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have ht' : 1 ≤ √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := Real.one_le_sqrt.2 (by linarith)
  have ht₀ : 0 < (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by linarith
  have hst : √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := Real.sqrt_le_iff.2 ⟨ht₀.le, by nlinarith⟩
  have hinv : (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · calc 12 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ κ = 768 * √n * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ (κ + 2) / 2 * ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ / 2 / (16 * √n * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s))) := by field_simp; ring
      _ ≤ s.lam / 2 * (√(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / (16 * √n * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s))) := by
          have : 0 ≤ s.lam := by linarith
          gcongr
      _ ≤ _ := by gcongr; exact hw.convex_measure_le_lem_1784
  · calc (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) = (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ := sq _
      _ ≤ 1 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ := by gcongr
      _ ≤ 1 / √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by rw [one_mul, one_div]; gcongr
structure _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs30 (d : ConvexMeasureNs62 A) {s : Sc} (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : towerBound → ℤ
  Y : towerBound → ℤ
  val_fld_108 : Loc X
  val_fld_3066 : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  val_fld_1484 : IsRat d y₁ ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1) D₁
  val_fld_2850 : IsRat d y₂ ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1) D₂
  core_arithmetic_eq_lem_3856 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.PolynomialRingsNs2238 j α) X
  lift₂ : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → convexMeasureDef_312
  E₁ : ∀ p : PolynomialRingsNs922 C₀ s.J, towerBound → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : PolynomialRingsNs922 C₀ s.J, towerBound → ZMod ((p.1 : ℕ) ^ n)
  deriv_norm_eventually_lem : ∀ p, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E₁ p) (E₂ p))
  hat : ∀ p v, ConvexMeasureNs1482 s (mvpolyPolyDef_42 (E₁ p) (E₂ p) (coreArithmeticDef_22 k v)) (convex_measure_eq_lem_1760 (g v) X) ∧ ConvexMeasureNs1482 s (E₂ p) (convex_measure_eq_lem_1760 (g v) Y)
abbrev _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs30.x {s : Sc} {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs30 d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : PolynomialRingsNs922 C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := convexMeasureDef_462 (𝒮 p).T j α (mvpolyPolyDef_42 (U.E₁ p) (U.E₂ p) (coreArithmeticDef_22 k v)) (U.E₂ p)
variable (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.abs_sum_eventually_lem
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] : ∃ C' : ℕ, C' = 5 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ)
    (U : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs30 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
    ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.ConvexMeasureReductionNs2 (z v)) ∧ (∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).integrable_integral_eq_of_tendsto_lem| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      ConvexMeasureNs2124 (ε₁ + ε₂ + s.convexMeasureDef_126 1) fun p => ∀ v,
        dist (A.primeDef_126 p.1 (z v)) ((𝒮 p).convexMeasureDef_4 (U.x p v)) ≤ lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * (ε₁ + ε₂) + 3) := by
  obtain ⟨C', h_step_hyp_24334, val_fld_5684⟩ := Arithmetic2.ConvexMeasureBoxNs.abs_eventually_lem_18 hA h₀
  refine ⟨C', by omega, ?_⟩
  filter_upwards [val_fld_5684,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3912,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 0 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s val_fld_5684 hw hl 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα h_le_hyp_11480 h_le_hyp_440
  clear h_step_hyp_24334
  obtain ⟨z, R, fin, int, hR, mean, hD, sum_ne_zero_of_abs_lem⟩ := val_fld_5684 _ _ _ _ U.val_fld_1484 U.val_fld_2850 h_le_hyp_11480 h_le_hyp_440
  refine ⟨fun v => U.g v • z, R, fun v => fin.matrix_linear_eq_lem_120 _, fun v => convex_measure_iff_lem_166.1
    ((convex_measure_prop_lem_1528 (U.g v)).2 (convex_measure_iff_lem_166.2 int)), hR, fun v => by rwa [(convex_measure_eq_lem_924 _ _).2], ?_, ?_⟩
  · exact prime_abs_sum_le_lem fun v => (d.convex_measure_eq_lem_2552 (U.g v) fin).trans_le hD
  · refine ((U.core_arithmetic_eq_lem_3856.core_arithmetic_eq_lem_264 U.lift₂).core_arithmetic_eq_lem_264 sum_ne_zero_of_abs_lem).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [convex_measure_eq_lem_3732]
    refine matrix_linear_le_of_zmod_lem (𝒮 p) hj hα U.val_fld_108 U.val_fld_3066 (fun E E' hE h_exp_le_hyp_114 => ?_) _ (U.hat p v).1 (U.hat p v).2
    rw [convexMeasureDef_462, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, ConvexMeasureIncNs.convex_measure_eq_lem_510]
    refine (h₃ _ _).trans ?_
    have : 0 ≤ lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam := by linarith [hw.convex_measure_le_lem_1784]
    gcongr
    exacts [h₁ E hE, h₂ E' h_exp_le_hyp_114]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.log_eventually_lem_42 (C₁ : ℝ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₁ : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] : ∃ C' : ℕ, C' = 21 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs30 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (norm_integral_eq_of_measurable_lem h * (∑ v, a v - norm_integral_eq_of_measurable_lem h))) ∧
      ConvexMeasureNs2124 (ε₁ + ε₂ + 3 * s.convexMeasureDef_126 1) fun p => (∀ v, k * |a v - norm_integral_eq_of_measurable_lem (U.x p v)| ≤ k * (lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.primeDef_126 p.1 h) ((𝒮 p).convexMeasureDef_4 (IsConvexMeasureExistsPred82 p.1 (coreArithmeticDef_22 k) (U.x p) Q)) ≤ k * (lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * (ε₁ + ε₂) + 6)) := by
  obtain ⟨c₁, h_step_hyp_24334, val_fld_5684⟩ := Arithmetic2.ConvexMeasureBoxNs.abs_sum_eventually_lem (n := n) hA h₀
  obtain ⟨c₂, h_step_hyp_6592, h_eq_hyp_7622⟩ := Arithmetic2.ConvexMeasureBoxNs.log_sum_eventually_lem_4 hA 2
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [val_fld_5684,
    h_eq_hyp_7622,
    Arithmetic2.ConvexMeasureBoxNs.log_sum_le_lem_74 (n := n) hA h₀ C₁,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3912,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 1 c₁ (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 2 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 4 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))]
    with s val_fld_5684 h_eq_hyp_7622 h_step_hyp_26672 hw hc₁ h_le_hyp_5118 ⟨_, _, h_le_hyp_4776⟩ hl 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk artin_galois_exists_lem_838 hQ diff_on_diff_exists_lem_8 hα h_le_hyp_11480 h_le_hyp_440
  clear h_step_hyp_24334 h_step_hyp_6592
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have matrix_eq_zero_lem_168 : 1 ≤ s.J := by linarith
  have hl₁ : 1 ≤ s.lam := by linarith
  have hlo : 1 ≤ lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam := by linarith [hw.convex_measure_le_lem_1784]
  have hJ₁ : s.J ≤ s.J ^ 2 := le_self_pow₀ matrix_eq_zero_lem_168 two_ne_zero
  have h_le_hyp_962 : s.J ^ 2 / 2 ≤ s.J ^ 3 := (half_le_self (sq_nonneg _)).trans (pow_le_pow_right₀ matrix_eq_zero_lem_168 (by norm_num))
  obtain ⟨z, R, hf, hz, hR, mean, hD, sum_ne_zero_of_abs_lem⟩ := val_fld_5684 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (h_le_hyp_11480.trans h_le_hyp_962) (h_le_hyp_440.trans h_le_hyp_962)
  obtain ⟨h_eq_hyp_8354, log_height_finrank_le_lem_62⟩ := convex_measure_prop_of_abs_lem_32 hA hf hz hQ mean
  have h_eq_hyp_7622 := h_eq_hyp_7622 (convexMeasureDef_222 z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl
    (artin_galois_exists_lem_838.trans (le_self_pow₀ hl₁ two_ne_zero)) hR
  have h_step_hyp_26672 := h_step_hyp_26672 𝒮 z R Q hf hz hQ artin_galois_exists_lem_838 hR diff_on_diff_exists_lem_8 (hD.trans <|
    calc k * (lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * (D₁ + D₂ + s.lam ^ c₁)) ≤ k * (lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * (2 * s.J ^ 2)) := by
          gcongr; linarith
      _ ≤ s.lam * (s.lam * (2 * s.J ^ 2)) := by gcongr; exact hw.lo_le
      _ = 2 * s.lam ^ 2 * s.J ^ 2 := by ring
      _ ≤ s.J ^ 2 * s.J ^ 2 := by gcongr; linarith
      _ = s.J ^ 4 := by ring)
  refine ⟨_, fun v => norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254, log_height_finrank_le_lem_62.mono ?_ (h_eq_hyp_7622.trans ?_),
    (sum_ne_zero_of_abs_lem.core_arithmetic_eq_lem_264 h_step_hyp_26672).mono (by linarith) fun p ⟨h₁, h₂⟩ => ⟨fun v => ?_, ?_⟩⟩
  · calc (k : ℝ) * R + 2 * k ≤ s.lam * s.lam ^ 2 + 2 * s.lam ^ 3 := by
          gcongr; exact artin_galois_exists_lem_838.trans (le_self_pow₀ hl₁ three_ne_zero)
      _ = 3 * s.lam ^ 3 := by ring
      _ ≤ s.lam * s.lam ^ 3 := by gcongr; linarith
      _ = s.lam ^ 4 := by ring
  · have one : 1 ≤ k * lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
    have h₂ : s.lam ^ c₂ ≤ k * lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * s.lam ^ c₂ := le_mul_of_one_le_left (by positivity) one
    have h₃ := mul_le_mul_of_nonneg_left (convex_measure_le_lem (show 2 ≤ s.lam by linarith) c₁ c₂) (zero_le_one.trans one)
    change ∑ v, d.D (z v) + Real.log Q * (_ * (∑ v, norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254 - _)) + _ ≤ _
    linarith
  · have := (abs_le_of_prime_lem_8 (𝒮 p) _ _).trans ((abs_le_of_prime_lem_4 p.1 _ _).trans (add_le_add (mean v) (h₁ v)))
    gcongr
    linarith
  · linarith [(abs_le_of_prime_lem_4 p.1 _ _).trans (add_le_add h_eq_hyp_8354 (h₂ (U.x p))), prime_abs_sum_le_lem h₁]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.log_eventually_lem_32 (C₁ : ℝ) (κ : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₁ : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_2918 : κ + 3 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al) : ∃ C' : ℕ, C' = 21 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs30 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / (16 * √n * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + (Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108 s) * Real.log Q + s.lam ^ C') ∧
      ConvexMeasureNs2124 (ε₁ + ε₂ + 3 * s.convexMeasureDef_126 1) fun p => dist (A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4
        ((𝒮 p).T.PolynomialRingsNs2238 j (α - 1 / k) (mvpolyPolyDef_42 (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.PolynomialRingsNs2238 j (1 / k) (U.E₂ p))) ≤
        ε₁ + ε₂ + 12 * s.convexMeasureDef_126 1 + 2 * (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C', h_step_hyp_24334, h_mem_hyp_2336⟩ := Arithmetic2.ConvexMeasureBoxNs.log_eventually_lem_42 (n := n) hA h₀ C₁
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h_mem_hyp_2336,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_4168 (n := n) hn κ (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3912,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 2 κ (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 4 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_312 h₀]
    with s h_mem_hyp_2336 ⟨b₁, b₂, b₃⟩ hw hκ ⟨ht, _, h_le_hyp_4776⟩ hl h_le_hyp_10786 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk core_arithmetic_eq_lem_17526 hQ diff_on_diff_exists_lem_8 hα hα' hε h_le_hyp_11480 h_le_hyp_440
  clear h_le_hyp_2918 h_step_hyp_24334
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlo : 1 ≤ lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam := by linarith [hw.convex_measure_le_lem_1784]
  have one : 1 ≤ k * lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
  have hkp : ∀ p : PolynomialRingsNs922 C₀ s.J, k ≤ p.1 := fun p => by
    have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
    exact_mod_cast (core_arithmetic_eq_lem_17526.trans hκ).trans (h_le_hyp_4776.trans (this.trans p.2.1))
  obtain ⟨h, a, log_height_finrank_le_lem_62, good⟩ := h_mem_hyp_2336 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) (core_arithmetic_eq_lem_17526.trans hκ) hQ diff_on_diff_exists_lem_8
    ⟨by linarith, hα'⟩ h_le_hyp_11480 h_le_hyp_440
  have hti : s.convexMeasureDef_126 1 = s.lam⁻¹ := pow_one _
  have coe : ((((k : ℝ≥0) * zmodDef_76 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam)⁻¹ : ℝ≥0) : ℝ) = (k * lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, zmodDef_76, Real.coe_toNNReal _ (by linarith)]
  refine ⟨_, (log_height_finrank_le_lem_62.smul hA ((k : ℝ≥0) * zmodDef_76 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe, inv_mul_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_left (by positivity) one
  ·
    have small : ε₁ + ε₂ + 3 * s.convexMeasureDef_126 1 < 1 := by
      have h₁ : s.lam⁻¹ ≤ 4⁻¹ := by gcongr
      have h₂ := le_mul_of_one_le_left (add_nonneg (convex_measure_ne_lem_22 U.core_arithmetic_eq_lem_3856 h_le_hyp_10786) (convex_measure_ne_lem_22 U.lift₂ h_le_hyp_10786)) hk'
      linarith
    obtain ⟨p, ha, hb⟩ := good.core_arithmetic_eventually_of_abs_lem small h_le_hyp_10786
    have hβ : k * (lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * (ε₁ + ε₂) + 6) ≤ lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / (8 * √n * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) :=
      calc _ = lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * (k * (ε₁ + ε₂)) + 6 * k := by ring
        _ ≤ lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * (√(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / (16 * √n * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s))) +
            lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * (√(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / (16 * √n * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s))) :=
            add_le_add (mul_le_mul_of_nonneg_left hε (by linarith)) (by linarith)
        _ = _ := by ring
    have count := sum_le_of_abs_lem_10 hw (by linarith) hj hk (hkp p) hα hα' (U.deriv_norm_eventually_lem p) Q (𝒮 p).T (by linarith) b₃ hβ ha
      ((abs_le_of_prime_lem_8 (𝒮 p) _ _).trans hb)
    rw [coe, inv_mul_le_iff₀ (by linarith), Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108]
    linarith [mul_le_mul_of_nonneg_left count (Real.log_natCast_nonneg Q)]
  · rw [MatrixLinearNs110.convex_measure_eq_lem_6320]
    refine matrix_linear_le_lem_1970 (𝒮 p) hw (by linarith) hj hk (hkp p) hα hα' (U.deriv_norm_eventually_lem p) Q (hp.2.trans ?_)
    have : 6 ≤ lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * (12 * s.convexMeasureDef_126 1) := by
      calc (6 : ℝ) = s.lam / 2 * (12 * s.lam⁻¹) := by field_simp; norm_num
        _ ≤ _ := by rw [hti]; gcongr; exact hw.convex_measure_le_lem_1784
    rw [mul_assoc, mul_add _ (ε₁ + ε₂)]
    gcongr
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
