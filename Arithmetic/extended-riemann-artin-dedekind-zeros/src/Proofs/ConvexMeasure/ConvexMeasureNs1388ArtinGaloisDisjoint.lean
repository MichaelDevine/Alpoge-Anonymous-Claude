module

public import Proofs.ConvexMeasure.ConvexMeasureNs1388MatrixLinearNs708
public import Proofs.ConvexMeasure.ConvexMeasureNs1570MatrixLinearExists
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasure86
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrimePart2
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureExp
public import Proofs.CoreArithmetic.CoreArithmeticNs1638CoreArithmeticLe
public import Proofs.ConvexMeasure.ConvexMeasureNs2150CombinatoricsGraphAbs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1388

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem artin_galois_prop_of_disjoint_lem_4 (hS : IsExpGaloisExistsPred) (k c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (s : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      MatrixLinearNs708 c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.ConvexMeasureNs1206 s Q a) (B : towerBound → ZMod Q) (X : towerBound → ZMod q), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X) →
        dist (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B)
          (absDef_484 X (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤
          2 * ((50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
              20 * coreArithmeticDef_620 (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T))) +
            √(2 * (s.T ^ c₁)⁻¹ + 2 * (50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
              20 * coreArithmeticDef_620 (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T))) * √(Real.log Q))) := by
  obtain ⟨linearRecurrenceDef_38, matrix_eq_zero_lem_168⟩ := ConvexMeasureNs1570.zmod_eq_lem_188 hS k
  obtain ⟨cF, hF⟩ := PolynomialRingsNs50.exp_exists_of_prime_lem_8 hS c₁
  refine ⟨linearRecurrenceDef_38 + cF + 2, ?_⟩
  intro w s g q₀ l L m a q _ h_closed_hyp_32 Q _ hQ h_log_hyp_64 J B X hBX
  obtain ⟨hG', matrix_linear_eq_zero_lem_1192, ⟨J', hJ'⟩, Q₂, hQ₂, h_step_hyp_51052, h_log_hyp_436, ⟨J₂⟩⟩ :=
    matrix_eq_zero_lem_168 w s g q₀ l L m a q (h_closed_hyp_32.mono (by omega)) Q hQ h_log_hyp_64 J
  haveI := hQ₂
  obtain ⟨h_step_hyp_53930, h_le_hyp_14450, hq₀, h_le_hyp_7478, h_step_hyp_45838, hL, hm, hst, hle, hon, h_le_hyp_860, h_eq_hyp_6618, -⟩ :=
    h_closed_hyp_32.mono (show cF ≤ linearRecurrenceDef_38 + cF + 2 by omega)
  have hip := hF w s g h_step_hyp_53930 h_le_hyp_14450 q₀ hq₀ h_le_hyp_7478 l L h_step_hyp_45838 hL a m hm hst hle hon h_le_hyp_860 q h_eq_hyp_6618 Q hQ h_log_hyp_64 J B X hBX
  obtain ⟨⟨⟨matrix_linear_eq_lem_6442, -⟩, -⟩, -⟩ := h_closed_hyp_32.mono (show 2 ≤ linearRecurrenceDef_38 + cF + 2 by omega)
  have hT := s.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < s.T := by linarith
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_lt_hyp_440 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h_step_hyp_4534 : q ≤ Q := by
    have h1 : (q : ℝ) ≤ q * s.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
    exact_mod_cast h1.trans hQ
  have h_le_hyp_82 : s.τ ≤ (s.T ^ 12)⁻¹ := by
    have h1 : s.e / s.T ≤ (s.T ^ 3)⁻¹ := by
      rw [div_le_iff₀ val_fld_2864]
      have h3 : s.T ^ 3 = s.T ^ 2 * s.T := by ring
      calc s.e ≤ (s.T ^ 2)⁻¹ := matrix_linear_eq_lem_6442
        _ = (s.T ^ 3)⁻¹ * s.T := by rw [h3, mul_inv, mul_assoc, inv_mul_cancel₀ val_fld_2864.ne', mul_one]
    calc s.τ ≤ (s.e / s.T) ^ 4 := s.prop_fld_2020
      _ ≤ ((s.T ^ 3)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg s.polynomial_rings_lt_lem_40.le val_fld_2864.le) h1 4
      _ = (s.T ^ 12)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hτ1 : s.τ ≤ 1 := h_le_hyp_82.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have h_le_hyp_12978 : Q ≤ Q₂ := by
    have : (Q : ℝ) ≤ Q₂ := by nlinarith [s.core_arithmetic_lt_lem_244]
    exact_mod_cast this
  obtain ⟨D, h_step_hyp_36800, h_le_hyp_12454⟩ := sum_eq_zero_of_submodule_card_lem (ZMod Q₂) hBX.1
  have h_step_hyp_35438 : Indep B X := (convex_measure_iff_lem_102.1 hBX).2.2
  have h_ne_zero_hyp_2002 : MatrixLinearNs1134 B := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hBX
  have h_det_hyp_82 : MatrixLinearNs1134 X := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hBX
  have hXD : Indep X D := h_le_hyp_12454.symm.mono (CombinatoricsGraphNs104.inj_eq_lem_156 B X) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 D)
  have h_step_hyp_48646 : Indep B (mvpoly_poly_eq_lem_28 X D) := (Indep.convex_measure_eq_lem_18 h_le_hyp_12454 h_step_hyp_35438).2.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 B) (fun ω ω' h => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
  have h_lt_hyp_20 : MatrixLinearNs1134 fun ω => (B ω, X ω, D ω) :=
    convex_measure_iff_lem_102.2 ⟨h_ne_zero_hyp_2002, convex_measure_iff_lem_102.2 ⟨h_det_hyp_82, h_step_hyp_36800, hXD⟩, h_step_hyp_48646⟩
  set V : towerBound → ZMod Q := mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) with h_step_hyp_56340
  have h_step_hyp_13050 : IsConvexMeasureEqPred184 V (mvpoly_poly_eq_lem_28 B X) :=
    CombinatoricsGraphNs104.convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 B X) (fun p : ZMod Q × ZMod q => p.1 + ((p.2.val : ℤ) : ZMod Q))
  have h_le_hyp_6386 : MatrixLinearNs1134 V := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (hBX.matrix_linear_eq_lem_2346 (fun x : ZMod q => ((x.val : ℤ) : ZMod Q)))
  have h_step_hyp_26468 : Indep V D := h_le_hyp_12454.symm.mono h_step_hyp_13050 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 D)
  set ι : ZMod Q → ZMod Q₂ := fun b => ((b.val : ℕ) : ZMod Q₂) with hι
  set V₃ : towerBound → ZMod Q₂ := fun ω => D ω + ι (V ω) with hV₃
  have h_step_hyp_10316 : MatrixLinearNs1134 V₃ := (Indep.wittSubspaceDef_454 h_step_hyp_36800 h_step_hyp_26468.symm (fun v => Equiv.addRight (ι v))).1
  set B'' : towerBound → ZMod Q₂ := fun ω => D ω + ι (B ω) with h_le_hyp_15102
  set V₂ : towerBound → ZMod Q₂ := mvpolyPolyDef_12 B'' (core_arithmetic_iff_lem_206 X) with hV₂
  have h_step_hyp_53240 : MatrixLinearNs1134 V₂ := by
    have h := (Indep.wittSubspaceDef_454 h_step_hyp_36800 h_le_hyp_12454
      (fun p : ZMod Q × ZMod q => Equiv.addRight (ι p.1 + ((p.2.val : ℤ) : ZMod Q₂)))).1
    have heq : V₂ = fun ω => (Equiv.addRight (ι (B ω) + (((X ω).val : ℤ) : ZMod Q₂))) (D ω) := by
      funext ω
      simp only [hV₂, h_le_hyp_15102, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, Equiv.coe_addRight]
      ring
    rw [heq]
    exact h
  have hcast : ∀ n : ℕ, n < Q₂ → ((n : ZMod Q₂)).val = n := fun n hn => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  have hunit := PolynomialRingsNs50.convex_measure_prop_of_exp_coprime_lem w J₂ J' (CoreArithmeticNs3504 := 1) le_rfl (fun P _ => Nat.coprime_one_left P) h_step_hyp_36800.1
    (by
      show (Fintype.card (ZMod Q₂) : ℝ) ≤ Real.exp (4 * s.T)
      rw [ZMod.card]
      calc (Q₂ : ℝ) = Real.exp (Real.log Q₂) := (Real.exp_log h_lt_hyp_440).symm
        _ ≤ Real.exp (4 * s.T) := Real.exp_le_exp.2 (by linarith))
    h_le_hyp_6386 h_step_hyp_26468 (fun d : ZMod Q₂ => ((d.val : ℕ) : ℤ)) h_step_hyp_10316 (by
      refine (AnalyticZeroFree.ConvexMeasureNs2150.zmod_le_lem_32 (B := fun ω => Q₂ - Q ≤ (D ω).val) fun ω h => ?_).trans ?_
      · by_contra hlt
        push_neg at hlt
        apply h
        have hVl : (V ω).val < Q := ZMod.val_lt _
        have h_eq_hyp_1598 : (ι (V ω)).val = (V ω).val := hcast _ (by omega)
        have matrix_linear_le_lem_250 : (D ω + ι (V ω)).val = (D ω).val + (V ω).val := by
          rw [ZMod.val_add_of_lt (by rw [h_eq_hyp_1598]; omega), h_eq_hyp_1598]
        have key : (((D ω + ι (V ω)).val : ℕ) : ℤ) = (((D ω).val : ℕ) : ℤ) + ((1 : ℕ) : ℤ) * (((V ω).val : ℕ) : ℤ) := by
          rw [matrix_linear_le_lem_250]; push_cast; ring
        exact key
      · refine (AnalyticZeroFree.ConvexMeasureNs2150.convex_measure_le_of_zmod_lem_82 h_step_hyp_36800 (Q₂ - Q)).trans ?_
        rw [Nat.sub_sub_self h_le_hyp_12978]
        show (Q : ℝ) / Q₂ ≤ s.τ / 4
        rw [div_le_div_iff₀ h_lt_hyp_440 (by norm_num)]
        linarith)
  rw [hJ'] at hunit
  have h_eq_hyp_636 : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 V₃ ω ≠ core_arithmetic_iff_lem_206 V₂ ω) ≤ (q : ℝ) / Q := by
    refine (AnalyticZeroFree.ConvexMeasureNs2150.zmod_le_lem_32 (B := fun ω => Q - q ≤ (B ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      have h_poly_hyp_12 : (X ω).val < q := ZMod.val_lt _
      have hx : ((((X ω).val : ℤ) : ZMod Q)).val = (X ω).val := by
        rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hV : (V ω).val = (B ω).val + (X ω).val := by
        show (B ω + (((X ω).val : ℤ) : ZMod Q)).val = _
        rw [ZMod.val_add_of_lt (by rw [hx]; omega), hx]
      have h32 : V₃ ω = V₂ ω := by
        show D ω + ι (V ω) = D ω + ι (B ω) + (((X ω).val : ℤ) : ZMod Q₂)
        simp only [hι, hV, Nat.cast_add, Int.cast_natCast]
        ring
      show (((V₃ ω).val : ℕ) : ℤ) = (((V₂ ω).val : ℕ) : ℤ)
      rw [h32]
    · refine (AnalyticZeroFree.ConvexMeasureNs2150.convex_measure_le_of_zmod_lem_82 h_ne_zero_hyp_2002 (Q - q)).trans ?_
      rw [Nat.sub_sub_self h_step_hyp_4534]
  have h_le_hyp_15062 : (q : ℝ) / Q ≤ (s.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ h_ne_zero_hyp_604]
    have h_ne_zero_hyp_2010 : 0 < s.T ^ 10 := by positivity
    calc (q : ℝ) = (s.T ^ 10)⁻¹ * (q * s.T ^ 10) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ h_ne_zero_hyp_2010.ne', one_mul]
      _ ≤ (s.T ^ 10)⁻¹ * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have h_le_hyp_4414 : (q : ℝ) / Q ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ s.T ^ 10 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    exact h_le_hyp_15062.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h4)
  have h_step_hyp_30140 := AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_176 w J₂ J₂ h_step_hyp_10316 h_step_hyp_53240 h_le_hyp_4414 h_eq_hyp_636
  have hd : dist (J.Y V ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) (J₂.Y V₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) ≤
      50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
        20 * coreArithmeticDef_620 (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T)) := by
    have h2 : dist (J₂.Y V₃ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) (J₂.Y V₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) ≤
        dist (J₂.Y V₃) (J₂.Y V₂) := by
      have := convex_measure_eq_lem_7224 (J₂.Y V₃) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) (J₂.Y V₂) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D)
      simpa using this
    calc dist (J.Y V ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) (J₂.Y V₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D)
        ≤ dist (J.Y V ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) (J₂.Y V₃ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) +
          dist (J₂.Y V₃ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) (J₂.Y V₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) := dist_triangle _ _ _
      _ ≤ _ := add_le_add (by rw [dist_comm]; exact hunit) (h2.trans h_step_hyp_30140)
  have ha0 : (J.Y V).integrable_integral_eq_of_tendsto_lem = 0 := J.mean V h_le_hyp_6386
  have matrix_eq_lem_2288 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B X) (J.Y V) := ConvexMeasureConeNs2.mono (J.fix V h_le_hyp_6386) h_step_hyp_13050
  have h_le_hyp_14066 : (J₂.Y V₂).integrable_integral_eq_of_tendsto_lem = 0 := J₂.mean V₂ h_step_hyp_53240
  have h_eq_hyp_2346 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (fun ω => D ω + ι (B ω)) X) (J₂.Y V₂) :=
    ConvexMeasureConeNs2.mono (J₂.fix V₂ h_step_hyp_53240)
      (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 B'' X) (fun p : ZMod Q₂ × ZMod q => p.1 + ((p.2.val : ℤ) : ZMod Q₂)))
  have h_eq_hyp_6020 := (PolynomialRingsNs50.convex_measure_prop_lem_86 w.A h_lt_hyp_20 ι ha0 matrix_eq_lem_2288 h_le_hyp_14066 h_eq_hyp_2346 hd hip).2.2
  have hH : H B = Real.log Q := by rw [h_ne_zero_hyp_2002.H, ZMod.card]
  rw [hH] at h_eq_hyp_6020
  exact h_eq_hyp_6020

theorem log_zmod_le_lem_6 (hS : IsExpGaloisExistsPred) :
    ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (s : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      MatrixLinearNs708 c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.ConvexMeasureNs1206 s Q a) (B : towerBound → ZMod Q) (X : towerBound → ZMod q), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X) →
        dist (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B)
          (absDef_484 X (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ (4 * s.T)⁻¹ := by
  obtain ⟨c, hc⟩ := artin_galois_prop_of_disjoint_lem_4 hS 4 5
  refine ⟨c + 2, ?_⟩
  intro w s g q₀ l L m a q _ h_closed_hyp_32 Q _ hQ h_log_hyp_64 J B X hBX
  refine (hc w s g q₀ l L m a q (h_closed_hyp_32.mono (by omega)) Q hQ h_log_hyp_64 J B X hBX).trans ?_
  obtain ⟨⟨⟨matrix_linear_eq_lem_6442, -⟩, -⟩, -⟩ := h_closed_hyp_32.mono (show 2 ≤ c + 2 by omega)
  have hT := s.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < s.T := by linarith
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_le_hyp_82 : s.τ ≤ (s.T ^ 12)⁻¹ := by
    have h1 : s.e / s.T ≤ (s.T ^ 3)⁻¹ := by
      rw [div_le_iff₀ val_fld_2864]
      have h3 : s.T ^ 3 = s.T ^ 2 * s.T := by ring
      calc s.e ≤ (s.T ^ 2)⁻¹ := matrix_linear_eq_lem_6442
        _ = (s.T ^ 3)⁻¹ * s.T := by rw [h3, mul_inv, mul_assoc, inv_mul_cancel₀ val_fld_2864.ne', mul_one]
    calc s.τ ≤ (s.e / s.T) ^ 4 := s.prop_fld_2020
      _ ≤ ((s.T ^ 3)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg s.polynomial_rings_lt_lem_40.le val_fld_2864.le) h1 4
      _ = (s.T ^ 12)⁻¹ := by rw [inv_pow, ← pow_mul]
  have h_le_hyp_15062 : (q : ℝ) / Q ≤ (s.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ h_ne_zero_hyp_604]
    have h_ne_zero_hyp_2010 : 0 < s.T ^ 10 := by positivity
    calc (q : ℝ) = (s.T ^ 10)⁻¹ * (q * s.T ^ 10) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ h_ne_zero_hyp_2010.ne', one_mul]
      _ ≤ (s.T ^ 10)⁻¹ * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  exact CoreArithmeticNs1638.core_arithmetic_le_lem_3550 hT (by positivity) h_le_hyp_15062 s.core_arithmetic_lt_lem_244.le h_le_hyp_82 (by positivity) le_rfl le_rfl
    (Real.log_nonneg h_step_hyp_9322) (by linarith)

theorem log_zmod_le_lem (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (s : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      MatrixLinearNs708 c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ c ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.ConvexMeasureNs1206 s Q a) (B : towerBound → ZMod Q) (X : towerBound → ZMod q), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X) →
        dist (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B)
          (absDef_484 X (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ (s.T ^ c₁)⁻¹ := by
  obtain ⟨c, hc⟩ := artin_galois_prop_of_disjoint_lem_4 hS (2 * c₁ + 2) (2 * c₁ + 2)
  refine ⟨c + 8 * c₁ + 10, ?_⟩
  intro w s g q₀ l L m a q _ h_closed_hyp_32 Q _ hQ h_log_hyp_64 J B X hBX
  have hT := s.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < s.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ s.T := by linarith
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_hyp_55480 : (q : ℝ) * s.T ^ (8 * c₁ + 10) ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by omega)) (by positivity)) hQ
  have h_le_hyp_9270 : (q : ℝ) * s.T ^ 10 ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by omega)) (by positivity)) hQ
  refine (hc w s g q₀ l L m a q (h_closed_hyp_32.mono (by omega)) Q h_le_hyp_9270 h_log_hyp_64 J B X hBX).trans ?_
  obtain ⟨⟨⟨heC, -⟩, -⟩, -⟩ := h_closed_hyp_32.mono (show 8 * c₁ + 10 ≤ c + 8 * c₁ + 10 by omega)
  have hτ : s.τ ≤ (s.T ^ (8 * c₁ + 10))⁻¹ := by
    have he0 := s.polynomial_rings_lt_lem_40
    have h1 : s.e / s.T ≤ s.e := div_le_self he0.le val_fld_5822
    have he1 : s.e ≤ 1 := s.tot_deg_le_lem_36.trans (by rw [div_le_one val_fld_2864]; exact val_fld_5822)
    have h2 : (s.e / s.T) ^ 4 ≤ s.e / s.T :=
      pow_le_of_le_one (by positivity) (h1.trans he1) (by norm_num)
    exact s.prop_fld_2020.trans (h2.trans (h1.trans heC))
  have h_le_hyp_15062 : (q : ℝ) / Q ≤ (s.T ^ (8 * c₁ + 10))⁻¹ := by
    rw [div_le_iff₀ h_ne_zero_hyp_604]
    have h_step_hyp_1460 : 0 < s.T ^ (8 * c₁ + 10) := by positivity
    calc (q : ℝ) = (s.T ^ (8 * c₁ + 10))⁻¹ * (q * s.T ^ (8 * c₁ + 10)) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ h_step_hyp_1460.ne', one_mul]
      _ ≤ (s.T ^ (8 * c₁ + 10))⁻¹ * Q := mul_le_mul_of_nonneg_left h_step_hyp_55480 (by positivity)
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  exact CoreArithmeticNs1638.core_arithmetic_le_lem_1708 c₁ hT (by positivity) h_le_hyp_15062 s.core_arithmetic_lt_lem_244.le hτ (by positivity) le_rfl le_rfl
    (Real.log_nonneg h_step_hyp_9322) (by linarith)

end ArtinDedekindLSeries.ConvexMeasureNs1388
