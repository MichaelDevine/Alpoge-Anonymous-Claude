module
public import Proofs.CoreArithmetic.CoreArithmeticNs24FieldMatrix138Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs24CardLtInjPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConvexMeasureLe
public import Proofs.CoreArithmetic.CoreArithmeticNs24ArtinGaloisNs38Part3

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666 ConvexMeasureNs2096
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {C₀ : ℕ}
structure _root_.Arithmetic2.ConvexMeasureBoxNs.ArtinGaloisNs38 (d : ConvexMeasureNs62 A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ) (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ≤ r * s.mvpolyPolyDef_720 16
  high : (r : ℝ) * s.mvpolyPolyDef_720 16 ≤ R + 3 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + s.convexMeasureDef_126 16
  fin : A.ConvexMeasureReductionNs2 z₀
  IsConvexMeasureLePred64 : IsConvexMeasureEqPred84 z₀ (s.mvpolyPolyDef_720 16) (r * s.mvpolyPolyDef_720 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.integrable_integral_eq_of_tendsto_lem| ≤ 2 * s.convexMeasureDef_126 16
  sum_ne_zero_of_abs_lem : dist z₀ (y ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • G) ≤ 3 * s.convexMeasureDef_126 16
  red : ConvexMeasureNs2124 (s.convexMeasureDef_126 16) fun p : PolynomialRingsNs922 C₀ s.J =>
    dist (A.primeDef_126 p.1 z₀) (A.primeDef_126 p.1 y ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • A.primeDef_126 p.1 G) ≤ 3 * s.convexMeasureDef_126 16
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.core_arithmetic_eventually_lem_54 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : c + 2 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ C₁ : ℕ, C₁ = c + 52 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, Arithmetic2.ConvexMeasureBoxNs.ArtinGaloisNs38 d C₀ s y G R (D + s.lam ^ C₁) r z₀) := by
  obtain ⟨C', h_step_hyp_24334, box⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2242 hA h₀ 16 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨c + C' + 2, by omega, ?_⟩
  filter_upwards [box,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 5 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 2 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 4 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 2 (c + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288]
    with s box ht hl h_step_hyp_59314 matrix_eq_zero_lem_168 hJ₁ anti y G R D hy hG hR hD
  clear h_le_hyp_4588 h_step_hyp_24334
  have l₁ : 1 ≤ s.lam := by linarith
  have ϱ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2288 (zero_le_one.trans l₁) (by linarith)
  have tensorPower : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have tensorLiouvilleDef_34 : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ₁ (by norm_num)
  have range : (convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam : ℝ) * ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1) ≤ 2 * s.lam * ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1) := by gcongr
  have convexMeasureDef_696 : 2 * s.lam * ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1) ≤ s.lam ^ 3 :=
    calc 2 * s.lam * ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1) ≤ 2 * s.lam * s.lam := by gcongr; linarith
      _ ≤ s.lam * s.lam * s.lam := by gcongr; linarith
      _ = s.lam ^ 3 := by ring
  have height : (convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam : ℝ) * s.lam ^ c ≤ 2 * s.lam ^ (c + 1) := by
    rw [pow_succ', ← mul_assoc]
    gcongr
  obtain ⟨w, hw, sum_ne_zero_of_abs_lem, red⟩ := box y _ R _ D _ hy (hG.smul hA (convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam)) (hR.trans (tensorPower (by norm_num)))
    (range.trans (convexMeasureDef_696.trans (tensorPower (by norm_num)))) (hD.trans tensorLiouvilleDef_34) (height.trans (matrix_eq_zero_lem_168.trans tensorLiouvilleDef_34))
  have pos : 0 < s.convexMeasureDef_126 16 := anti.2.2.1 16
  have one : s.convexMeasureDef_126 16 ≤ 1 := anti.2.2.2 (Nat.zero_le 16)
  have R₀ := IsRat.core_arithmetic_eventually_lem_16 hy
  have top : 0 ≤ R + 3 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by positivity
  set r := ⌈(R + 3 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) / s.convexMeasureDef_126 16⌉₊
  have low : R + 3 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ≤ r * s.convexMeasureDef_126 16 := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have high : (r : ℝ) * s.convexMeasureDef_126 16 ≤ R + 3 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + s.convexMeasureDef_126 16 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg top pos.le)).le pos.le
    rwa [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at this
  obtain ⟨z₀, fin, IsConvexMeasureLePred64, ht', mvpoly_poly_tot_deg_le_lem_236, mean⟩ := hw.convex_measure_prop_lem hA pos (R' := r * s.convexMeasureDef_126 16) (by nlinarith)
  rw [← convex_measure_eq_lem_2516 (zero_le_one.trans l₁)] at low IsConvexMeasureLePred64
  refine ⟨r, z₀, low, (convex_measure_eq_lem_2516 (zero_le_one.trans l₁) 16).symm ▸ high, fin, IsConvexMeasureLePred64, ht'.trans ?_, mean, ?_,
    red.mono le_rfl fun p hp => ?_⟩
  · have : s.lam ^ (c + C' + 1) * 4 ≤ s.lam ^ (c + C' + 2) := by rw [pow_succ _ (c + C' + 1)]; gcongr
    linarith [tensorPower (show c + 1 ≤ c + C' + 1 by omega), tensorPower (show C' ≤ c + C' + 1 by omega),
      pow_nonneg (zero_le_one.trans l₁) C']
  · linarith [dist_triangle z₀ w (y ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • G)]
  · rw [MatrixLinearNs110.convex_measure_eq_lem_6320] at hp
    linarith [dist_triangle (A.primeDef_126 p.1 z₀) (A.primeDef_126 p.1 w) (A.primeDef_126 p.1 y ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • A.primeDef_126 p.1 G),
      convex_measure_le_lem_2554 p.1 z₀ w]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.inj_le_lem_44 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.convexMeasureDef_254 C₀ + 1) → convexMeasureDef_312) (σ : Fin (2 * r) → Fin (s.convexMeasureDef_254 C₀ + 1)), A.ConvexMeasureReductionNs2 z₀ →
    IsConvexMeasureEqPred84 z₀ (s.mvpolyPolyDef_720 16) (r * s.mvpolyPolyDef_720 16) → (r : ℝ) * s.mvpolyPolyDef_720 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (zmodDef_310 ℚ ∘ σ) →
    A.ConvexMeasureReductionNs2 (injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    ConvexMeasureNs2124 (s.convexMeasureDef_126 21) fun p : PolynomialRingsNs922 C₀ s.J => Function.Injective (zmodDef_310 (PrimeZmodPrimeStruct p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : PrimeZmodPrimeStruct p.1) ≠ zmodDef_310 _ (σ v)) →
      dist (A.primeDef_126 p.1 (injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r (fun i => g i • z₀) σ x))
        (injDef_116 (A.res p.1).mass (zmodDef_310 _) (s.mvpolyPolyDef_720 16) r (fun i => g i • A.primeDef_126 p.1 z₀) σ x) ≤ s.convexMeasureDef_126 21 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_of_log_sum_lem hA h₀ 21 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.core_arithmetic_le_of_log_lem_34 h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 (4 * C) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_964 C),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 1 16 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288]
    with s fib sizes hl hC matrix_eq_zero_lem_168 hJ₁ anti r z₀ g σ fin IsConvexMeasureLePred64 hr hD h
  obtain ⟨count, log, -, -⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have pos : 0 < s.mvpolyPolyDef_720 16 := by rw [← NNReal.coe_pos, convex_measure_eq_lem_2516 l₀.le]; exact anti.2.2.1 16
  have one : (s.mvpolyPolyDef_720 16 : ℝ) ≤ 1 := by rw [convex_measure_eq_lem_2516 l₀.le]; exact anti.2.2.2 (Nat.zero_le 16)
  obtain ⟨core_arithmetic_le_lem_5908, ht⟩ := log_le_of_inj_lem g hA pos fin IsConvexMeasureLePred64 h
  refine ⟨core_arithmetic_le_lem_5908, ht.trans (add_le_add_right ?_ _), ?_⟩
  · have C₀ := hA.nonneg
    calc _ ≤ s.mvpolyPolyDef_720 16 * (C * (2 * r) ^ 2 * s.lam) := by gcongr
      _ ≤ 1 * (C * (2 * s.lam ^ 20) ^ 2 * s.lam) := by gcongr
      _ = 4 * C * s.lam ^ 41 := by ring
      _ ≤ s.lam * s.lam ^ 41 := by gcongr
      _ = s.lam ^ 42 := by ring
  obtain ⟨h₁, h₂⟩ := sum_eq_lem_848 g (σ := σ) hA pos fin IsConvexMeasureLePred64
  obtain ⟨E, hE, hH, hg⟩ := core_arithmetic_eq_of_inj_lem_8 h h₁
  have PolynomialRingsNs1248 : E.PolynomialRingsNs1248 = 2 * r := by simp [hE, ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, injDef_84]
  have sum : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := by
    have e : ∑ v, d.D (E.z v) = d.D z₀ * s.lam ^ 16 := by
      have inv : (s.mvpolyPolyDef_720 16 : ℝ) * s.lam ^ 16 = 1 := by rw [convex_measure_eq_lem_2516 l₀.le]; exact core_arithmetic_le_lem_4428 l₀ 0 16
      rw [← h₂, mul_right_comm, inv, one_mul, hE]
      rfl
    calc _ = d.D z₀ * s.lam ^ 16 := e
      _ ≤ s.J ^ 2 * s.J := by gcongr; linarith
      _ ≤ s.J ^ 4 := by rw [← pow_succ]; exact pow_le_pow_right₀ hJ₁ (by norm_num)
  refine (fib E ?_ ?_ sum).mono le_rfl fun p hp h' x hx => (core_arithmetic_prop_of_prime_inj_lem_2 g p.1 h h' hE hg hp x hx).trans ?_
  · rw [PolynomialRingsNs1248, pow_succ']
    push_cast
    gcongr
  · rw [PolynomialRingsNs1248, hH]
    push_cast
    exact log.trans (le_self_pow₀ (by linarith) (by norm_num))
  · exact mul_le_of_le_one_left (anti.2.2.1 21).le one
end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
