module

public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.AnalyticZeroFreeExpLe84
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart4
public import Proofs.ConvexMeasure.ConvexMeasureDigitsNsDigitsConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs1706MatrixLinear162
public import Proofs.ConvexMeasure.ConvexMeasureNs1920ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs2230ConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs728ZmodNe84
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureExp
public import Proofs.ConvexMeasure.WittSubspaceNs42ConvexMeasureLe
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2

public import Proofs.CoreArithmetic.CoreArithmeticNs3190CoreArithmeticLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1654

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs50.CoreArithmeticNs3190

set_option maxHeartbeats 800000 in
theorem exp_exists_of_prime_lem_6 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (q₀ : ℕ) [NeZero q₀], q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → ConvexMeasureNs1910 m a → (∀ j μ, a j μ ≤ 1) → g.CoreArithmeticNs2604 a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.absDef_114 i) →
    ∀ (s Q : ℕ) [NeZero s] [NeZero Q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ Q → q₀ ^ m * s ≤ Q →
      Real.log Q ≤ sc.T / 2 →
    ∀ (J : w.ConvexMeasureNs1206 sc Q a) (B : towerBound → ZMod Q) (X : towerBound → ZMod (q₀ ^ m * s)), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X) →
      tensorLiouvilleDef_126 (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨h_step_hyp_11406, h_step_hyp_20566⟩ := ConvexMeasureNs2230.exp_le_of_prime_lem hS
  obtain ⟨artinGaloisDef_324, hI⟩ := ConvexMeasureNs1920.exp_le_lem_442 hS (h_step_hyp_11406 + 3) (2 * c₁ + 10) (by omega) (by omega)
  refine ⟨artinGaloisDef_324 + 4 * (4 * c₁ + 16) + 4, ?_⟩
  intro w sc g hR hG q₀ _ hq₀ h_le_hyp_7478 l L h_step_hyp_45838 h_le_hyp_860 a m hm hst h_val_hyp_138 hon hsupp s Q _ _ matrix_linear_eq_lem_12664 h_le_hyp_532 h_log_hyp_64 J B X hBX
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨⟨he, h_mem_hyp_2884⟩, hK, h_le_hyp_7728, h_step_hyp_55652, h_le_hyp_10894, h_mem_hyp_2684, h_step_hyp_57014, h_step_hyp_14172, h_mem_hyp_2592⟩ := hR
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_55652
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hRI : ConvexMeasureNs326 artinGaloisDef_324 sc g := ConvexMeasureNs326.mono (by omega) ⟨⟨he, h_mem_hyp_2884⟩, hK, h_le_hyp_7728, h_step_hyp_55652, h_le_hyp_10894, h_mem_hyp_2684, h_step_hyp_57014, h_step_hyp_14172, h_mem_hyp_2592⟩
  have h_mem_hyp_2910 : (g.β * sc.T) ^ artinGaloisDef_324 ≤ sc.G := le_trans (pow_le_pow_right₀ h_le_hyp_5008 (by omega)) hG
  obtain ⟨sc', hω, hn, hlo, hY, hT', matrix_linear_eq_zero_lem_1192, hee, hG', hτ', hR', h_mem_hyp_784, h_le_hyp_8892, h_step_hyp_23306⟩ := hI w sc g hRI h_mem_hyp_2910
  have h_le_hyp_9354 : 2 ≤ q₀ := hq₀.two_le
  have h_le_hyp_8398 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
  obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := core_arithmetic_le_lem_344 h_le_hyp_9354 (A := Real.exp (3 * sc.T / 2))
    (Real.one_le_exp (by linarith))
  have h_step_hyp_39660 : sc.T ≤ Real.exp (sc.T / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := sc.T / 2) (by linarith)
    nlinarith
  have h_exp_le_hyp_72 : ((q₀ ^ k : ℕ) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Nat.cast_pow]
    calc (q₀ : ℝ) ^ k ≤ q₀ * Real.exp (3 * sc.T / 2) := core_arithmetic_eq_lem_1694
      _ ≤ Real.exp (sc.T / 2) * Real.exp (3 * sc.T / 2) :=
          mul_le_mul_of_nonneg_right (h_le_hyp_7478.trans h_step_hyp_39660) (Real.exp_pos _).le
      _ = Real.exp (2 * sc.T) := by rw [← Real.exp_add]; ring_nf
  have h_lt_hyp_2098 : Real.exp (3 * sc.T / 2) ≤ ((q₀ ^ k : ℕ) : ℝ) := by rw [Nat.cast_pow]; exact schemes_curves_mem_lem_272
  have h_lt_hyp_742 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_hyp_56302 : (Q : ℝ) ≤ Real.exp (sc.T / 2) := by
    rw [← Real.log_le_iff_le_exp h_lt_hyp_742]; exact h_log_hyp_64
  have h_step_hyp_45072 : (1 : ℝ) ≤ sc.T ^ (artinGaloisDef_324 + 4 * (4 * c₁ + 16) + 4) := one_le_pow₀ val_fld_5822
  have h_le_hyp_3778 : (q₀ : ℝ) ^ m ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) h_step_hyp_45072) matrix_linear_eq_lem_12664
  have artin_galois_eq_lem_782 : m ≤ k := by
    by_contra hcon
    have h1 : (q₀ : ℝ) ^ k ≤ (q₀ : ℝ) ^ m := pow_le_pow_right₀ h_le_hyp_8398 (by omega)
    have h2 : Real.exp (sc.T / 2) < Real.exp (3 * sc.T / 2) := Real.exp_lt_exp.2 (by linarith)
    linarith
  have hTT' : sc.T ≤ sc'.T := by rw [hT']; exact le_self_pow₀ val_fld_5822 (by omega)
  have h_step_hyp_50432 : 2 * sc.T ≤ sc'.T := by
    rw [hT']
    have h1 : sc.T ^ 2 ≤ sc.T ^ (2 * c₁ + 10) := pow_le_pow_right₀ val_fld_5822 (by omega)
    nlinarith
  obtain ⟨J', hJ'⟩ := CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w J hω hn hlo hY hTT' hee hG'.ge hτ'.le
    (by rw [hY, hn, hτ']; exact J.hat)
  obtain ⟨h_ne_zero_hyp_2002, h_det_hyp_82, hBX⟩ := convex_measure_iff_lem_102.1 hBX
  haveI : NeZero (q₀ ^ k) := inferInstance
  obtain ⟨B₂, hB₂, h_step_hyp_45328⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (q₀ ^ k)) (Z := mvpoly_poly_eq_lem_28 B X) (Loc.mvpoly_poly_eq_lem_28 h_ne_zero_hyp_2002.1 h_det_hyp_82.1)
  have h_eq_hyp_166 : MatrixLinearNs1134 (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) ∧ Indep (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) X := by
    have h := Indep.wittSubspaceDef_454 h_ne_zero_hyp_2002 hBX fun x : ZMod (q₀ ^ m * s) => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
    exact h
  have hL : MatrixLinearNs1134 (fun o => B₂ o + (((mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) o).val : ℕ) : ZMod (q₀ ^ k))) ∧
      Indep (fun o => B₂ o + (((mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) o).val : ℕ) : ZMod (q₀ ^ k))) (mvpoly_poly_eq_lem_28 B X) := by
    have h := Indep.wittSubspaceDef_454 hB₂ h_step_hyp_45328 fun z : ZMod Q × ZMod (q₀ ^ m * s) =>
      Equiv.addRight ((((z.1 + ((z.2.val : ℤ) : ZMod Q)).val : ℕ) : ZMod (q₀ ^ k)))
    exact h
  have h_le_hyp_15018 : 0 < q₀ ^ m := pow_pos hq₀.pos m
  have hU : ∀ o, ((((X o).val / q₀ ^ m : ℕ) : ZMod s)).val = (X o).val / q₀ ^ m := fun o =>
    ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt (X o)))
  have h_step_hyp_40824 : ∀ o, ((((X o).val % q₀ ^ m : ℕ) : ZMod (q₀ ^ m))).val = (X o).val % q₀ ^ m := fun o =>
    ZMod.val_natCast_of_lt (Nat.mod_lt _ h_le_hyp_15018)
  have hUX : IsConvexMeasureEqPred184 (fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) X := fun ω ω' h => by simp only [h]
  have h_step_hyp_44596 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X) := convex_measure_iff_lem_102.2 ⟨h_ne_zero_hyp_2002, h_det_hyp_82, hBX⟩
  have hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B X) B₂) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_44596, hB₂, h_step_hyp_45328.symm⟩
  have h_le_hyp_4116 : 2 * q₀ ^ m ≤ Q := by
    have h1 : (2 : ℝ) ≤ sc.T ^ (artinGaloisDef_324 + 4 * (4 * c₁ + 16) + 4) :=
      le_trans (by linarith) (le_self_pow₀ val_fld_5822 (by omega))
    have h3 : (2 : ℝ) * q₀ ^ m ≤ Q :=
      calc (2 : ℝ) * q₀ ^ m ≤ sc.T ^ (artinGaloisDef_324 + 4 * (4 * c₁ + 16) + 4) * q₀ ^ m :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (q₀ : ℝ) ^ m * sc.T ^ (artinGaloisDef_324 + 4 * (4 * c₁ + 16) + 4) := mul_comm _ _
        _ ≤ Q := matrix_linear_eq_lem_12664
    exact_mod_cast h3
  obtain ⟨M, val_fld_5182, h_eq_hyp_9294, hW⟩ := ConvexMeasureNs1706.zmod_prop_lem_34 w h_le_hyp_532 h_le_hyp_4116 hu _ hU _ h_step_hyp_40824
  obtain ⟨J₂⟩ := h_step_hyp_23306 a (q₀ ^ k) J.convex_measure_eq_lem_2594 hon h_val_hyp_138 h_lt_hyp_2098 h_exp_le_hyp_72
  have h_le_hyp_6480 : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc'.T) := by
    refine h_le_hyp_860.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : 1 / sc'.T ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) hTT'
    linarith
  have h_le_hyp_12458 : (1 : ℝ) ≤ g.β * sc'.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 (by linarith)
  have h_step_hyp_5810 : sc'.Y ^ sc'.n * (g.β * sc'.T) ^ (h_step_hyp_11406 * (sc'.n + 1)) ≤ (q₀ : ℝ) ^ k := by
    rw [hY, hn]
    have h1 : (g.β * sc'.T) ^ (h_step_hyp_11406 * (sc.n + 1)) ≤ (g.β * sc'.T) ^ ((h_step_hyp_11406 + 3) * (sc.n + 1)) :=
      pow_le_pow_right₀ h_le_hyp_12458 (Nat.mul_le_mul_right _ (by omega))
    rcases lt_or_ge (sc.Y ^ sc.n) 0 with h_mem_hyp_2608 | h_mem_hyp_2608
    · have : sc.Y ^ sc.n * (g.β * sc'.T) ^ (h_step_hyp_11406 * (sc.n + 1)) < 0 :=
        mul_neg_of_neg_of_pos h_mem_hyp_2608 (by positivity)
      linarith [pow_pos (show (0 : ℝ) < q₀ by positivity) k]
    calc sc.Y ^ sc.n * (g.β * sc'.T) ^ (h_step_hyp_11406 * (sc.n + 1))
        ≤ sc.Y ^ sc.n * (g.β * sc'.T) ^ ((h_step_hyp_11406 + 3) * (sc.n + 1)) := mul_le_mul_of_nonneg_left h1 h_mem_hyp_2608
      _ ≤ Real.exp (3 * sc.T / 2) := h_mem_hyp_784
      _ ≤ (q₀ : ℝ) ^ k := schemes_curves_mem_lem_272
  have h_le_hyp_11818 : (q₀ : ℝ) ^ k ≤ Real.exp sc'.T := by
    have := h_exp_le_hyp_72; rw [Nat.cast_pow] at this
    exact this.trans (Real.exp_le_exp.2 h_step_hyp_50432)
  obtain ⟨η, IsMatrixAbsExistsPred8, h_le_hyp_12562, h_step_hyp_8566⟩ := h_step_hyp_20566 w sc' g (ConvexMeasureNs326.mono (by omega) hR') q₀ hq₀ (h_le_hyp_7478.trans hTT') l L h_step_hyp_45838 h_le_hyp_6480
    a m (by rw [hn]; exact hm) hst h_val_hyp_138 hon hsupp k artin_galois_eq_lem_782 h_step_hyp_5810 h_le_hyp_11818
    (fun η h1 h2 h3 => h_step_hyp_23306 η (q₀ ^ k) (hn ▸ h1) h2 h3 h_lt_hyp_2098 h_exp_le_hyp_72)
  have h_ne_hyp_298 : (0 : ℝ) < q₀ := by positivity
  have h_step_hyp_62610 : 4 * g.β * (Q : ℝ) ≤ (q₀ : ℝ) ^ k :=
    calc 4 * g.β * (Q : ℝ) ≤ 4 * g.β * Real.exp (sc.T / 2) :=
          mul_le_mul_of_nonneg_left h_step_hyp_56302 (by linarith)
      _ ≤ Real.exp (3 * sc.T / 2) := h_le_hyp_8892
      _ ≤ (q₀ : ℝ) ^ k := schemes_curves_mem_lem_272
  have h_ne_zero_hyp_1696 : 0 < g.β := by linarith
  have h_step_hyp_30222 : 4 * (Q : ℝ) ≤ sc.τ * (q₀ : ℝ) ^ k := by
    calc 4 * (Q : ℝ) = g.β⁻¹ * (4 * g.β * Q) := by field_simp
      _ ≤ g.β⁻¹ * (q₀ : ℝ) ^ k := mul_le_mul_of_nonneg_left h_step_hyp_62610 (inv_nonneg.2 h_ne_zero_hyp_1696.le)
      _ ≤ sc.τ * (q₀ : ℝ) ^ k := mul_le_mul_of_nonneg_right h_mem_hyp_2884 (by positivity)
  have h_step_hyp_21402 : 4 * (q₀ : ℝ) ^ m ≤ sc'.τ * (q₀ : ℝ) ^ k := by
    rw [hτ']; linarith [mul_le_mul_of_nonneg_left h_le_hyp_3778 (show (0 : ℝ) ≤ 4 by norm_num)]
  have hN := ConvexMeasureDigitsNs.convex_measure_prop_of_zmod_lem_140 w artin_galois_eq_lem_782 J₂ IsMatrixAbsExistsPred8 h_le_hyp_12562 h_step_hyp_21402 h_step_hyp_8566 val_fld_5182
  have h_scheme_hyp_4 := funext h_eq_hyp_9294
  rw [← h_scheme_hyp_4] at hN
  have h_exp_norm_hyp := hW (J₂.Y _) (J₂.fix _ hL.1)
  have h_step_hyp_16176 := CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_2132 w J₂ hL.1
  set p : ℝ := ((q₀ ^ m : ℕ) : ℝ) / (Q : ℝ) with hp
  have infPlaceFinPlaceDiscrDef : 0 ≤ Real.sqrt (Real.binEntropy p) := Real.sqrt_nonneg _
  have he'0 : 0 ≤ sc'.e := sc'.polynomial_rings_lt_lem_40.le
  have h_step_hyp_24714 : 0 ≤ sc'.T := by linarith
  have h_le_hyp_206 : 0 ≤ 1 / sc'.T + 1000 * sc'.e * sc'.T + 50 * sc'.e * Real.sqrt sc'.T +
      2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) := by positivity
  have h_step_hyp_18170 : tensorLiouvilleDef_126 (J₂.Y fun o => B₂ o + (((mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) o).val : ℕ) : ZMod (q₀ ^ k)))
      (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) B₂)) ≤
      1 / sc'.T + 1000 * sc'.e * sc'.T + 50 * sc'.e * Real.sqrt sc'.T +
        2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) := by
    have h1 : 2 * norm_integral_eq_of_measurable_lem (J₂.Y fun o => B₂ o + (((mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) o).val : ℕ) : ZMod (q₀ ^ k))) *
        Real.sqrt (Real.binEntropy p) ≤ 2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) :=
      mul_le_mul_of_nonneg_right (by linarith) infPlaceFinPlaceDiscrDef
    linarith only [h_exp_norm_hyp, hN, h1]
  have h_step_hyp_12642 : IsConvexMeasureEqPred184 (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) (mvpoly_poly_eq_lem_28 B X) := fun ω ω' h => by
    have h1 : B ω = B ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    simp only [mvpolyPolyDef_12, core_arithmetic_iff_lem_206, h1, h2]
  have h_step_hyp_19702 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) (mvpoly_poly_eq_lem_28 B X) := fun ω ω' h => by
    have h1 : B ω = B ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    simp only [mvpoly_poly_eq_lem_28, h1, h2]
  have h_step_hyp_42590 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) (mvpoly_poly_eq_lem_28 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))) (mvpoly_poly_eq_lem_28 B X) :=
    fun ω ω' h => by
      have h1 := h_step_hyp_12642 ω ω' h
      have h2 := h_step_hyp_19702 ω ω' h
      simp only [mvpoly_poly_eq_lem_28] at h1 h2 ⊢
      rw [h1, h2]
  have h_step_hyp_38944 : Indep (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) B₂ := Indep.mono h_step_hyp_45328.symm h_step_hyp_12642 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
  have hcard : (Fintype.card (ZMod (q₀ ^ k)) : ℝ) ≤ Real.exp sc'.T := by
    rw [ZMod.card]; exact h_exp_le_hyp_72.trans (Real.exp_le_exp.2 h_step_hyp_50432)
  have h_mem_hyp_746 : (Q : ℝ) / ((q₀ ^ k : ℕ) : ℝ) ≤ sc'.τ / 4 := by
    rw [hτ', div_le_div_iff₀ (by rw [Nat.cast_pow]; positivity) (by norm_num), Nat.cast_pow]
    linarith only [h_step_hyp_30222]
  have hO := ConvexMeasureNs728.zmod_ne_lem_84 hB₂ (V := fun o => (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) o).val) (Q := Q) (fun o => ZMod.val_lt _)
  have hpr : card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => B₂ o + (((mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) o).val : ℕ) : ZMod (q₀ ^ k))) o ≠
      (fun b : ZMod (q₀ ^ k) => ((b.val : ℕ) : ℤ)) (B₂ o) + ((1 : ℕ) : ℤ) * core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) o) ≤ sc'.τ / 4 := by
    refine le_trans (le_of_eq ?_) (hO.trans h_mem_hyp_746)
    congr 1
    funext o
    simp only [core_arithmetic_iff_lem_206, Nat.cast_one, one_mul]
  have hd := PolynomialRingsNs50.convex_measure_prop_of_exp_coprime_lem w J₂ J' le_rfl (fun P _ => Nat.coprime_one_left P) hB₂.1 hcard h_eq_hyp_166.1 h_step_hyp_38944
    (fun b : ZMod (q₀ ^ k) => ((b.val : ℕ) : ℤ)) hL.1 hpr
  have hUV : Indep (mvpoly_poly_eq_lem_28 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) B₂ :=
    Indep.mono h_step_hyp_45328.symm h_step_hyp_19702 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
  have h_step_hyp_51548 := Indep.mono h_step_hyp_45328.symm h_step_hyp_42590 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 B₂)
  have h_step_hyp_62922 : Indep (fun o => B₂ o + (((mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) o).val : ℕ) : ZMod (q₀ ^ k)))
      (mvpoly_poly_eq_lem_28 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) := Indep.mono hL.2 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) h_step_hyp_19702
  have h_step_hyp_61668 := (convex_measure_eq_zero_lem_106 (W := w.A.toConvexMeasureNs210) h_step_hyp_62922 (J₂.fix _ hL.1)).2
  have h_step_hyp_30858 : Loc (mvpoly_poly_eq_lem_28 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) := Loc.mvpoly_poly_eq_lem_28 h_ne_zero_hyp_2002.1 (h_det_hyp_82.1.convex_measure_eq_lem_7476 hUX)
  have h_le_hyp_1604 : H (mvpoly_poly_eq_lem_28 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) ≤ 2 * sc.T := by
    have h1 := convex_measure_le_lem_106 h_ne_zero_hyp_2002.1 (h_det_hyp_82.1.convex_measure_eq_lem_7476 hUX)
    have h2 := log_card_sum_le_lem_82 h_det_hyp_82.1 hUX
    have h3 : H B = Real.log Q := by rw [h_ne_zero_hyp_2002.H, ZMod.card]
    have h4 : H X ≤ Real.log Q := by
      rw [h_det_hyp_82.H, ZMod.card]
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) (by exact_mod_cast h_le_hyp_532)
    linarith only [h1, h2, h3, h4, h_log_hyp_64, val_fld_5822]
  have val_fld_5230 : H B₂ ≤ 2 * sc.T := by
    rw [hB₂.H, ZMod.card, Real.log_le_iff_le_exp (by rw [Nat.cast_pow]; positivity)]
    exact h_exp_le_hyp_72
  have hΛ : (1 : ℝ) ≤ sc.T ^ (c₁ + 2) := one_le_pow₀ val_fld_5822
  have h_step_hyp_47926 := PolynomialRingsNs50.WittSubspaceNs42.convex_measure_le_lem_3420 w.A h_step_hyp_30858 hB₂.1 h_eq_hyp_166.1.1 hUV h_step_hyp_51548 (J₂.mean _ hL.1) (J'.mean _ h_eq_hyp_166.1)
    (J'.fix _ h_eq_hyp_166.1) hΛ h_le_hyp_206 h_le_hyp_1604 val_fld_5230 hd h_step_hyp_18170 (by rw [h_step_hyp_61668]; linarith only [h_le_hyp_206])
  have hfin : tensorLiouvilleDef_126 (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤
      tensorLiouvilleDef_126 (J'.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))) := by
    rw [hJ']
    have h_supp_subset_hyp_34 : Indep B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s) := Indep.mono hBX (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) hUX
    rw [(convex_measure_eq_zero_lem_1022 (W := w.A.toConvexMeasureNs210) h_supp_subset_hyp_34).1]
    have h1 := convex_measure_le_lem_3684 (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B)
      (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))
    have h2 := (convex_measure_eq_zero_lem_106 (W := w.A.toConvexMeasureNs210) (Indep.mono h_eq_hyp_166.2 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) hUX) (J.fix _ h_eq_hyp_166.1)).2
    linarith only [h1, h2]
  have hp0 : 0 ≤ p := by positivity
  have h_step_hyp_55770 : p ≤ (sc.T ^ (4 * (4 * c₁ + 16)))⁻¹ := by
    have h_mem_hyp_1064 : sc.T ^ (4 * (4 * c₁ + 16)) ≤ sc.T ^ (artinGaloisDef_324 + 4 * (4 * c₁ + 16) + 4) :=
      pow_le_pow_right₀ val_fld_5822 (by omega)
    have hm : (q₀ : ℝ) ^ m * sc.T ^ (4 * (4 * c₁ + 16)) ≤ Q :=
      le_trans (mul_le_mul_of_nonneg_left h_mem_hyp_1064 (by positivity)) matrix_linear_eq_lem_12664
    rw [hp, Nat.cast_pow, div_le_iff₀ h_lt_hyp_742, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hm
  have hnum := sqrt_le_lem_184 (cF := h_step_hyp_11406) h_le_hyp_13692 hT' matrix_linear_eq_zero_lem_1192 hp0 h_step_hyp_55770
  linarith only [hfin, h_step_hyp_47926, hnum]

end ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1654
