import Proofs.WittSubspace.Bounded2MatrixIffPrimePart2
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe
import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176
open NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

set_option maxHeartbeats 800000 in
theorem combinatorics_graph_eq_lem_1862 : IsCoreArithmeticEqPred3050 := by
  intro convexMeasureDef_102 house move core_arithmetic_prop_lem_420 metric gram finish order swap full aux val_fld_102 A n L hN 𝒜 σ _ _ _ _ z
      w o α γ Y D c exp_eventually_lem_18 step
    core_arithmetic_exists_lem_1016 Y₁ hY lift Z val_fld_160
  obtain ⟨y, ⟨fin, convexMeasureDef_462, hD⟩, rep⟩ := lift Z val_fld_160
  obtain ⟨K, k, un⟩ : ∃ K k, CombinatoricsGraphNs724.CoreArithmeticNs2644 L K k := ⟨_, _, CombinatoricsGraphNs724.matrix_linear_le_lem_2140 hN⟩
  obtain ⟨polynomial_rings_eq_lem_3886, AbelianHeightsNs490, h_le_hyp_14038, errs, a, fact, IsAbsLePred194, h_step_hyp_2278⟩ := CoreArithmeticNs2100.matrix_linear_le_lem_2140 hN
  have M := convexMeasureDef_102 L.S
  have ne : α ≠ γ := fun e => by rw [e] at step; omega
  have order' : ∀ β, (o ∘ Equiv.swap α γ) β ≤ n := fun β => exp_eventually_lem_18.order _
  have sum' : ∑ β, (o ∘ Equiv.swap α γ) β = ∑ β, o β := Equiv.sum_comp (Equiv.swap α γ) o
  obtain ⟨sq, -, -, prods, -⟩ := order L.S o exp_eventually_lem_18.order
  obtain ⟨sq', weights, -⟩ := order L.S _ order'
  obtain ⟨h0, h_step_hyp_20404, hT, below, -, -, -, PolynomialRingsNs736⟩ := un.height
  obtain ⟨-, -, h_eq_hyp_6052, space⟩ := un.coreArithmeticDef_1400
  obtain ⟨-, -, ex, x1, h_le_hyp_14828⟩ := un.range
  have h_eq_hyp_8424 := hN.combinatorics_graph_le_lem_2790.1
  have h_le_hyp_6934 : (c : ℝ) + 5 ≤ L.U := by exact_mod_cast (show c + 5 ≤ L.U by have := exp_eventually_lem_18.card_le_of_mvpoly_poly_lem_20; omega)
  have coreArithmeticDef_426 : ∑ β, o β ≤ L.U := le_of_add_le_left exp_eventually_lem_18.sum
  have h_sum_le_hyp_76 : ((∑ β, o β : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 coreArithmeticDef_426
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left exp_eventually_lem_18.card
  have h_eq_hyp_8246 := hN.normDef_24.1
  have h_eq_hyp_8616 := un.schemes_curves_prop_lem_482.1
  have core_arithmetic_ne_zero_lem_264 : 0 ≤ L.μ₁ := by linarith
  have linear_recurrence_eq_lem_476 := L.S.prop_fld_2326
  have h_le_hyp_14670 : c * L.ε + 5 * L.ε ≤ L.U * L.ε :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h_le_hyp_6934 (by linarith))
  have val_fld_852 : c * L.μ₁ + 5 * L.μ₁ ≤ L.U * L.μ₁ :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h_le_hyp_6934 core_arithmetic_ne_zero_lem_264)
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have lin_indep_exists_lem : ∀ p, L.π ≤ p → L.S.ConvexMeasureNs1988 Z p :=
      fun p hp P hP => ((core_arithmetic_prop_lem_420 Z _ L.x val_fld_160).1 L.S exp_eventually_lem_18.matrix_linear_mem_of_mvpoly_poly_lem_134 P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.normDef_24).trans hp)⟩
  have matrix_linear_eq_of_val_lem_14 : ∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) < ∑ β, o β :=
    Finset.sum_lt_sum (fun β _ => min_le_left _ _)
        ⟨α, Finset.mem_univ α, by simp only [Function.comp, Equiv.swap_apply_left]; omega⟩
  have val_fld_5470 : tac_step_4 L.S (coreArithmeticDef_992 (o ∘ Equiv.swap α γ)) 0 = tac_step_4 L.S (coreArithmeticDef_992 o) 0 :=
    (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1
        (sq'.trans (sum' ▸ sq.symm))
  obtain ⟨small, h_step_hyp_61146, -⟩ := un.norm (tac_step_4 L.S (coreArithmeticDef_992 o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left linear_recurrence_eq_lem_476 (by exact_mod_cast Nat.one_le_of_lt matrix_linear_eq_of_val_lem_14))
        (sq ▸ mul_le_mul_of_nonneg_right h_sum_le_hyp_76 linear_recurrence_eq_lem_476)
  have obj : A.ConvexMeasureNs4 L.ρ L.top y := ⟨fin, convexMeasureDef_462, hD.trans (below D c exp_eventually_lem_18.ht (by linarith))⟩
  have MatrixLinearNs2180 := h0.trans hT
  have K0 : 0 < L.U ^ 13 := pow_pos (by omega) 13
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast K0
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 K0.ne'
  have split : (L.U : ℝ) ^ 45 * L.top = (L.U ^ 13 : ℕ) * ((L.U : ℝ) ^ 32 * L.top) := by
    push_cast; ring
  have low : ∀ {x : A.M.F}, A.ConvexMeasureNs4 L.ρ ((L.U : ℝ) ^ 32 * L.top) x → L.S.AbelianHeightsNs112 x := fun h =>
    ⟨h.1, h.2.1.mono ((Nat.le_mul_of_pos_left _ K0).trans polynomial_rings_eq_lem_3886),
      h.2.2.trans (((le_mul_of_one_le_left (by linarith) K1).trans_eq split.symm).trans AbelianHeightsNs490)⟩
  have statement_type_bridge : MatrixLinearNs2764 (convexMeasureDef_90 1 (matrix_linear_exists_lem_20 id Z)) Z L.π :=
    le_trans (show card_abs_prod_le_lem (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [MatrixLinearNs370.card_abs_prod_le_lem]) h_eq_hyp_8246.le
  have combinatorics_graph_eq_of_sum_lem_38 : IsCoreArithmeticPropPred62 id w w := ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, convex_measure_prop_lem_1110⟩ := core_arithmetic_exists_lem_1016 Z val_fld_160
  have quot : ∀ v : Fin (L.U ^ 13), ∃ t : ℤ, ((L.U ^ 13).factorial : ℤ) =
      -(((v : ℕ) : ℤ) + 1) * t := fun v =>
    neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v) v.2)
  choose t ht using quot
  have artin_galois_le_lem_3538 : ∀ v, |(t v : ℝ)| ≤ (L.U ^ 13).factorial := fun v => by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast Nat.factorial_pos _)
        ((abs_dvd _ _).2 (Dvd.intro_left _ (ht v).symm))
  have polynomial_rings_mem_of_has_deriv_deriv_lem : ∀ Q : ℕ, 0 < Q → ((L.U ^ 13).factorial : ℝ) * Q ≤ Real.exp Y →
      ∃ C : A.CoreArithmeticNs2430 (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g (t v * Q) • y,
        A.ConvexMeasureNs4 (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.convex_measure_eq_lem_120 0) ∧
            L.S.MatrixLinearCommNs Z w (((L.U ^ 13 : ℕ) : ℝ≥0) •
          coreArithmeticDef_992 (o ∘ Equiv.swap α γ)) (C.convex_measure_eq_lem_120 0) (((L.U ^ 13 : ℕ) : ℝ≥0) * (c * L.ε + L.ε / 2))
              (90 * L.π)
          (c * L.μ₁ + L.μ₁) := fun Q CoreArithmeticNs3418 hQ => by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (L.U ^ 13).factorial * Q := ⟨_, rfl⟩
    have unit := M.mono (M.unit (m : A.CoreArithmeticNs16) (2 * L.J)
        (by rw [hm]; exact_mod_cast (mul_pos (Nat.factorial_pos _) CoreArithmeticNs3418).ne')
      ((house _ 0).2.1.trans ((house (0 : A.CoreArithmeticNs16) 0).2.2.2.2.2.2.1 m _ (by linarith) (by
        rw [hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (by positivity)]
        exact hQ.trans (Real.exp_le_exp.2 hY))))) le_rfl
      (q' := fun P => IsUnit (m : WittSubspaceNs46 P.1) ∧ ∀ β,
          IsUnit (P.2 (Function.update (1 : σ → A.CoreArithmeticNs16) γ m β))) fun P _ h =>
        ⟨map_intCast P.2 m ▸ h, fun β => by
          rcases eq_or_ne β γ with rfl | hβ
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hβ, Pi.one_apply, map_one]
            exact isUnit_one⟩
    obtain ⟨C, hC⟩ := full L hN Z (coreArithmeticDef_556 (Function.update 1 γ m) w) _ (fun _ : Unit => γ)
        (fun _ => α) y
      (fun v => g (t v * Q)) c _ order' (sum' ▸ coreArithmeticDef_426)
          ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => by
        simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega⟩ obj
      (M.mono (M.and rep unit) le_rfl fun P hP ⟨h, u₁, tensorLiouvilleDef_56⟩ =>
        ⟨(((swap L.S P Z w o y _ _ hP exp_eventually_lem_18.order).1 _ tensorLiouvilleDef_56).2 h).1, fun v => by
          obtain ⟨φ, o₁, o₂⟩ := convex_measure_prop_lem_1110 (t v * Q) (by
            rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
            exact (mul_le_mul_of_nonneg_right (artin_galois_le_lem_3538 v) (Nat.cast_nonneg _)).trans hQ)
          have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t v * Q)) _ val_fld_160.1 o₁ o₂
          exact (swap L.S P Z w o _ _ _ hP exp_eventually_lem_18.order).2 α γ _ _ m ne (by omega)
              (by rw [hm, ht v]; ring) u₁
            ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩⟩)
    obtain ⟨h_step_hyp_60048, h_step_hyp_3470⟩ := hC 0 (by simpa using (house (0 : A.CoreArithmeticNs16) 0).2.2.2.2.2.2.1 0 (2 * L.J)
                                                             (by linarith) (by
      simpa using (Real.exp_pos _).le)) fun v _ h => by
        have : (0 : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
        omega
    rw [show ∀ w' : σ → 𝒜 → A.CoreArithmeticNs16, coreArithmeticDef_198 (fun _ : Unit => γ) (fun _ => α)
        (fun _ => (0 : A.CoreArithmeticNs16)) w' = w' from
      fun w' => by funext β l; simp [coreArithmeticDef_198]] at h_step_hyp_3470
    refine ⟨C, h_step_hyp_60048, M.mono (M.and h_step_hyp_3470 unit) (by linarith) fun P hP ⟨h, _, tensorLiouvilleDef_56⟩ => ?_⟩
    have h₁ := (move L.S P Z _ _ _ _ _ hP h).smul ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹
    rw [inv_smul_smul₀ Kne] at h₁
    have h₂ := (move L.S P Z _ _ _ _ _ hP (((swap L.S P Z w _ _ _ _ hP order').1 _ tensorLiouvilleDef_56).1 h₁)).smul
        (L.U ^ 13 : ℕ)
    rw [← mul_smul, ← mul_assoc, ← NNReal.coe_mul, mul_inv_cancel₀ Kne, one_smul, NNReal.coe_one,
        one_mul] at h₂
    exact ⟨h₂.1, fun E hE => (h₂.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; rfl)⟩
  have prop_fld_1942 : ∀ {b : ℝ}, 0 ≤ b → b ≤ Real.exp L.x → ((L.U ^ 13).factorial : ℝ) * b ≤ Real.exp Y :=
      fun matrix_linear_eq_lem_4104 hb =>
    (mul_le_mul fact hb matrix_linear_eq_lem_4104 (Real.exp_pos _).le).trans
        (by rw [← Real.exp_add, Real.exp_le_exp]; linarith)
  obtain ⟨C₀, h_step_hyp_28976, val_fld_2600⟩ := polynomial_rings_mem_of_has_deriv_deriv_lem 1 one_pos
      (prop_fld_1942 (Nat.cast_nonneg _) (by simpa using zero_le_one.trans x1))
  obtain ⟨y', obj', coeff_deg_le_of_mvpoly_poly_lem⟩ := finish L hN Z Z id _ _ _ _ 1 _ ((L.U : ℝ) ^ 32 * L.top) _ _
      (pos_iff_ne_zero.2 Kne) h_step_hyp_28976.1
    (h_step_hyp_28976.2.2.trans_eq (by rw [split, NNReal.coe_natCast])) val_fld_2600
        (lin_indep_exists_lem _ le_rfl) val_fld_160.1 statement_type_bridge combinatorics_graph_eq_of_sum_lem_38 card
    (weights.trans (sum' ▸ h_sum_le_hyp_76))
  have h_step_hyp_29392 : L.S.AbelianHeightsNs112 y := low ⟨fin, convexMeasureDef_462, obj.2.2.trans (by linarith)⟩
  obtain ⟨-, prod, ny, -⟩ := metric L.S Z _ _ _ y y' _ _ _ _ _ (lin_indep_exists_lem _ (by linarith)) h_step_hyp_29392
      (low obj') rep coeff_deg_le_of_mvpoly_poly_lem (by linarith)
  have h_eq_hyp_4662 := (metric L.S Z _ _ _ y' y' _ _ _ _ _ (lin_indep_exists_lem _ (by linarith)) (low obj')
      (low obj') coeff_deg_le_of_mvpoly_poly_lem coeff_deg_le_of_mvpoly_poly_lem (by linarith)).2.2.1
  rw [prods _ order', val_fld_5470, abs_le] at prod
  rw [val_fld_5470, abs_le] at h_eq_hyp_4662
  rw [abs_le] at ny
  obtain ⟨q, h_step_hyp_55190, qx, -, twist⟩ := aux L hN Z z w o (fun _ : Unit => α)
      (fun _ => γ) y y' g t 1 Y c val_fld_160
    ⟨exp_eventually_lem_18.card, exp_eventually_lem_18.matrix_linear_mem_of_mvpoly_poly_lem_134, exp_eventually_lem_18.order, exp_eventually_lem_18.sum, le_trans (by simp) exp_eventually_lem_18.ht,
        le_of_add_le_right exp_eventually_lem_18.card_le_of_mvpoly_poly_lem_20⟩
    (by have := exp_eventually_lem_18.card_le_of_mvpoly_poly_lem_20; omega) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ =>
        Nat.eq_sub_of_add_eq step⟩ obj rep
    convex_measure_prop_lem_1110 hY
    (Fintype.card_fin _).le (fun v => ⟨Dvd.intro_left _ (ht v).symm,
      (mul_le_mul_of_nonneg_right (artin_galois_le_lem_3538 v) (by positivity)).trans (prop_fld_1942 (by positivity) ex)⟩) obj'
          (by linarith [h_eq_hyp_4662.2])
    one_ne_zero (by simpa using (house (0 : A.CoreArithmeticNs16) 0).2.2.2.2.2.2.1 1 (2 * L.J) (by linarith) (by
      simpa using zero_le_one.trans (x1.trans h_le_hyp_14828)))
  have witt_subspace_eq_lem_336 : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have linear_recurrence_eq_lem_96 : (0 : ℝ) < (L.U ^ 13).factorial := by exact_mod_cast Nat.factorial_pos _
  have first : ((q : ℕ) : ℝ) ≤ Real.exp Y / (L.U ^ 13).factorial :=
    (le_div_iff₀' linear_recurrence_eq_lem_96).2 (prop_fld_1942 (by linarith) ((Real.log_le_iff_le_exp (by linarith)).1 qx))
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (witt_subspace_eq_lem_336.le.trans first) witt_subspace_eq_lem_336
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_add, pow_one] at hi
    linarith
  rw [le_div_iff₀' linear_recurrence_eq_lem_96] at lo
  have long : Y - (a + L.x) ≤ m * Real.log (q : ℕ) := by
    have := Real.log_le_log (by positivity) hi.le
    rw [Real.log_div (Real.exp_pos _).ne' linear_recurrence_eq_lem_96.ne', Real.log_exp, Real.log_pow, Nat.cast_succ] at this
    linarith [(Real.log_le_iff_le_exp linear_recurrence_eq_lem_96).2 fact]
  have mvpolyPolyMvpolyDef_106 : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans
        lo).trans
      (Real.exp_le_exp.2 hY)
  have h_log_le_hyp_254 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨prop_fld_1612, sum_ne_zero_of_abs_lem⟩ := twist m m0
  obtain ⟨C, h_step_hyp_9518, h_step_hyp_4476⟩ := polynomial_rings_mem_of_has_deriv_deriv_lem ((q : ℕ) ^ m) (pow_pos q.2.pos m) (by rwa [Nat.cast_pow])
  have law := hN.core_arithmetic_eq_lem_20108.1.wittSubspaceDef_534 C q 0 _ 0 ((m : ℝ≥0) • y) (fin.smul _) (convexMeasureDef_462.smul m) (by omega)
      (fun v => by omega)
    (by rw [pow_zero]; exact isCoprime_one_right) (by
      have : NumberField.house (0 : A.F) = 0 := by simpa using house_intCast (K := A.F) 0
      simp [this])
  rw [show coreArithmeticDef_210 C 0 ((q : ℕ) ^ 0) = C.convex_measure_eq_lem_120
      0 by rw [coreArithmeticDef_210, ConvexMeasureReductionNs.CoreArithmeticNs2430.convex_measure_eq_lem_120, pow_zero, Nat.cast_one], Nat.cast_zero, zero_mul,
    zero_mul, add_zero, add_assoc] at law
  have h_step_hyp_51010 : L.S.AbelianHeightsNs112 (((L.U ^ 13 : ℕ) : ℝ≥0) • y') := ⟨obj'.1.smul _, (obj'.2.1.smul _).mono polynomial_rings_eq_lem_3886, by
    rw [← A.convex_measure_exists_lem_334 _ 0, A.convex_measure_eq_lem_1554, NNReal.coe_natCast]
    exact ((mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _)).trans_eq split.symm).trans AbelianHeightsNs490⟩
  have IsMatrixLePred24 := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (lin_indep_exists_lem _ (by linarith))
      ⟨h_step_hyp_9518.1, h_step_hyp_9518.2.1.mono polynomial_rings_eq_lem_3886, h_step_hyp_9518.2.2.trans AbelianHeightsNs490⟩
    h_step_hyp_51010 h_step_hyp_4476 (M.mono coeff_deg_le_of_mvpoly_poly_lem le_rfl fun P hP h => (move L.S P Z _ _ y' _ _ hP
      ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul _) (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at IsMatrixLePred24
  have ones : ∑ _v : Fin (L.U ^ 13), (1 : ℝ≥0) = (L.U ^ 13 : ℕ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have tr := hN.low.2.2.1
  have IsSumEqZeroPred6 : ∀ a : SchemesCurvesNs400, A.D (a • y) = A.D y := fun a => A.convex_measure_eq_lem_2552 a fin
  have total := val_fld_102 q y y' _ _ (fun v => g (t v * ((q : ℕ) ^ m : ℕ))) (fun _ => 1) m _ _
      (5 * (L.U * L.ε)) 0 _
    (law.trans (add_le_add le_rfl errs)) rfl (fun v => by rw [one_smul, dist_self])
    (fun v => by rw [Nat.cast_pow]; exact sum_ne_zero_of_abs_lem v
                   ((mul_le_mul_of_nonneg_right (artin_galois_le_lem_3538 v) (by positivity)).trans lo)) (by
      rw [ones, NNReal.coe_natCast]
      linarith [mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (zero_le_one.trans K1)]) prop_fld_1612
  rw [ones, NNReal.coe_natCast, mul_zero, zero_mul, add_zero,
      Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => IsSumEqZeroPred6 _, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul] at total
  have bracket : tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2 + 2 *
      (5 * (L.U * L.ε)) * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤
      -L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U / 10 := by
    have drop := mul_le_mul_of_nonneg_right
        (show ((∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) : ℕ) : ℝ) + 1 ≤ (∑ β, o β : ℕ) by
      exact_mod_cast matrix_linear_eq_of_val_lem_14) linear_recurrence_eq_lem_476
    rw [← sq] at drop
    generalize tac_step_4 L.S (coreArithmeticDef_992 o) 0 = r at drop small h_step_hyp_61146 ny prod
    have e1 : 1 ≤ L.U * L.ε := by linarith
    have b₁ := mul_le_mul_of_nonneg_right (show c * L.ε ≤ L.U * L.ε by linarith)
        (show 0 ≤ r by linarith)
    have b₂ := mul_le_mul (show c * L.ε + L.ε / 2 + L.ε / 2 ≤ L.U * L.ε by linarith)
      (show r + 2 * (c * L.ε) ≤ 2 * r by linarith) (by linarith) (by linarith)
    have b₃ := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith)
        (show _ ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 by linarith [ny.1]) 2
    have b₄ := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith)
        (zero_le_one.trans e1)
    have h_le_hyp_11920 := mul_le_mul_of_nonneg_right (show norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ L.U * L.S.lam by linarith [ny.2])
        (zero_le_one.trans e1)
    have b₆ := one_le_mul_of_one_le_of_one_le (show 1 ≤ (L.U : ℝ) * L.S.lam by linarith) e1
    have h_le_hyp_15390 : L.S.mvpoly_poly_eq_lem_4 ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) tr
    linarith [prod.2, un.small.1, sq_nonneg (L.U * L.ε),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg (L.U * L.ε))]
  have height : A.D (C.convex_measure_eq_lem_120 0) ≤
      ((L.U ^ 13 : ℕ) : ℝ≥0) * (L.S.κ * (D - Y) + (c + 1 : ℕ) * L.IsLogPrimeEqPred + (c + 1 : ℕ) * L.h) := by
    have b₁ := mul_le_mul_of_nonneg_left bracket h_log_le_hyp_254
    have b₂ := mul_le_mul_of_nonneg_right mvpolyPolyMvpolyDef_106 (show 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U by positivity)
    have b₃ := mul_le_mul_of_nonneg_left long linear_recurrence_eq_lem_476
    have e : L.IsLogPrimeEqPred = L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by rw [CoreArithmeticGeneratorsNs.IsLogPrimeEqPred]; ring
    rw [mul_left_comm, ← mul_add, ← mul_add] at total
    rw [NNReal.coe_natCast, Nat.cast_succ]
    exact total.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  obtain ⟨x, h_step_hyp_10308, h_step_hyp_33016⟩ := finish L hN Z Z id _ _ _ _ 1 _ _ _ _
      (pos_iff_ne_zero.2 Kne) h_step_hyp_9518.1 height h_step_hyp_4476 (lin_indep_exists_lem _ le_rfl) val_fld_160.1
    statement_type_bridge combinatorics_graph_eq_of_sum_lem_38 card (weights.trans (sum' ▸ h_sum_le_hyp_76))
  refine ⟨x, h_step_hyp_10308, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at h_step_hyp_33016

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

variable {A : ConvexMeasureReductionNs} {n : ℕ}

private theorem core_arithmetic_le_lem_5202 {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) : 101 ≤ L.J := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.combinatorics_graph_le_lem_2790.1
  have hx : (100 : ℝ) ≤ L.x := hU.trans hL.size.2.2.2
  have hH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have := mul_le_mul deriv_coeff_nat_deg_le_lem_6 (le_refl (L.H + L.x)) (by linarith) (by linarith)
  linarith [hL.size.1]

private theorem core_arithmetic_le_lem_2256 {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) : 0 ≤ L.h := by
  have := core_arithmetic_le_lem_5202 hL
  unfold CoreArithmeticGeneratorsNs.h
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

private theorem core_arithmetic_lt_lem_752 {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) : L.IsLogPrimeEqPred = (L.U : ℝ) ^ 2 * L.h := by
  have hU : (0 : ℝ) < L.U := by exact_mod_cast (by have := hL.combinatorics_graph_le_lem_2790.1; omega : 0 < L.U)
  unfold CoreArithmeticGeneratorsNs.IsLogPrimeEqPred CoreArithmeticGeneratorsNs.h
  field_simp

private theorem core_arithmetic_le_lem_6446 {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) : 0 ≤ L.IsLogPrimeEqPred := by
  rw [core_arithmetic_lt_lem_752 hL]
  exact mul_nonneg (by positivity) (core_arithmetic_le_lem_2256 hL)

private theorem core_arithmetic_le_lem_2896 (L : CoreArithmeticGeneratorsNs A n) : 0 ≤ L.ε := by
  unfold CoreArithmeticGeneratorsNs.ε
  positivity

private theorem core_arithmetic_le_lem_5734 {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.coreArithmeticDef_1400.2.2.1

private theorem core_arithmetic_le_lem_3310 {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) : 2 * L.J ≤ L.μ₁ := by
  have matrix_eq_zero_lem_168 := core_arithmetic_le_lem_5202 hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.combinatorics_graph_le_lem_2790.1
  have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have h1 : 2 * L.J ≤ L.J ^ 2 := by nlinarith
  have h2 : L.J ^ 2 ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := le_mul_of_one_le_left (by positivity) deriv_coeff_nat_deg_le_lem_6
  linarith [hL.coreArithmeticDef_1400.2.2.1]

private theorem core_arithmetic_prop_lem_1954 (S : CoreArithmeticNs106 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → convexMeasureDef_52} {w : σ → 𝒜 → A.CoreArithmeticNs16} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.MatrixLinearCommNs Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.MatrixLinearCommNs Z w a y e' p' m' := by
  unfold CoreArithmeticNs106.MatrixLinearCommNs CoreArithmeticNs106.ConvexMeasureNs2124 CoreArithmeticNs106.AbelianHeightsLogDerivNs at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.finrank_le_lem_336)),
    fun P hP h_le_hyp_15198 => ⟨(hq P hP h_le_hyp_15198).1, fun E hE => ((hq P hP h_le_hyp_15198).2 E ?_).trans he⟩⟩
  unfold IsZmodZmodExistsPred4 at *
  exact ⟨hE.1, hE.2.trans hp⟩

private theorem core_arithmetic_prop_of_card_lem_42 (hb : CombinatoricsGraphNs1022) {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → convexMeasureDef_52} {z : 𝒜 → ℝ} (IsConvexMeasureExistsPred82 : ConvexMeasureNs2086 Z z 0)
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) : L.S.ConvexMeasureNs1988 Z L.π := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.combinatorics_graph_le_lem_2790.1
  have deriv_coeff_nat_deg_le_lem_6 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 := by
    have : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hcard : (Fintype.card 𝒜 : ℝ) ≤ L.N := by exact_mod_cast hN
  have val_fld_4070 : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  have h2 : 2 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have hle : 2 * (Fintype.card 𝒜 : ℝ) * Real.exp (n * L.S.artinGaloisDef_1300 - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.normDef_24.2.2.1
  intro P hP
  obtain ⟨E, hE⟩ := (hb Z z L.x IsConvexMeasureExistsPred82).1 L.S hz P hP
  unfold IsZmodZmodExistsPred4 at *
  exact ⟨E, hE.1, hE.2.trans hle⟩

private theorem core_arithmetic_prop_lem_3006 {σ σ' : Type} (o : σ → ℕ) (o' : σ' → ℕ) :
    absDef_178 (coreArithmeticDef_992 (n := n) o) (coreArithmeticDef_992 o') = coreArithmeticDef_992 (Sum.elim o o') := by
  funext q
  rcases q with ⟨α | α, j⟩ <;> rfl

variable {L : CoreArithmeticGeneratorsNs A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.CoreArithmeticNs16} {o : σ → ℕ} {D : ℝ} {c : ℕ}

private theorem core_arithmetic_prop_lem_2118 (hlb : CoreArithmeticNs3218) (hL : L.WittSubspaceNs36) (hw : ∀ P, ConvexMeasureNs2250 P w) :
    L.MatrixLinearNs1664 z w 0 0 0 := by
  classical
  have h0 : coreArithmeticDef_992 (n := n) (0 : σ → ℕ) = 0 := by
    funext q
    simp [coreArithmeticDef_992]
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664
  rw [h0]
  simpa using ((hlb L hL).2 z w).1 hw

private theorem core_arithmetic_prop_lem_434 (hlb : CoreArithmeticNs3218) (hL : L.WittSubspaceNs36) (h : L.MatrixLinearNs1664 z w o D c) {D' : ℝ}
    {c' : ℕ} (hD : D ≤ D') (hc : c ≤ c') : L.MatrixLinearNs1664 z w o D' c' := by
  classical
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664 at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ hc
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_left hD L.S.prop_fld_2326
  have h2 := mul_le_mul_of_nonneg_right hc' (core_arithmetic_le_lem_6446 hL)
  have h3 := mul_le_mul_of_nonneg_right hc' (core_arithmetic_le_lem_2256 hL)
  linarith

private theorem core_arithmetic_prop_lem_2172 (hlb : CoreArithmeticNs3218) (hL : L.WittSubspaceNs36) (h : L.MatrixLinearNs1664 z w o D c) :
    L.MatrixLinearNs1664 z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) := by
  classical
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664 at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ (Nat.le_succ c)
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.combinatorics_graph_le_lem_2790.1
  have hx : (0 : ℝ) ≤ L.x := by linarith [hL.size.2.2.2]
  have hH : (0 : ℝ) ≤ L.H := by linarith [hL.size.2.2.1]
  have deriv_coeff_nat_deg_le_lem_6 : (L.U : ℝ) ^ 31 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJx : (L.U : ℝ) ^ 30 * L.x * L.U ≤ L.J := by
    have e : (L.U : ℝ) ^ 30 * L.x * L.U = (L.U : ℝ) ^ 31 * L.x := by ring
    have h1 := mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 hx
    have h2 : (L.U : ℝ) ^ 36 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hL.size.1]
  have hκ : L.S.κ ≤ (L.S.lam : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by positivity
    linarith [hL.lam.2.2]
  have h_lt_hyp_678 : (0 : ℝ) < L.U := by linarith
  have key : L.S.κ * ((L.U : ℝ) ^ 30 * L.x) ≤ L.IsLogPrimeEqPred := by
    unfold CoreArithmeticGeneratorsNs.IsLogPrimeEqPred
    rw [le_div_iff₀ h_lt_hyp_678]
    have := mul_le_mul hκ hJx (by positivity) (by positivity)
    linarith
  have e : L.S.κ * (D - (L.U : ℝ) ^ 30 * L.x) = L.S.κ * D - L.S.κ * ((L.U : ℝ) ^ 30 * L.x) := by
    ring
  push_cast
  rw [e]
  linarith [core_arithmetic_le_lem_2256 hL]

private theorem core_arithmetic_prop_of_inj_lem_18 (hlb : CoreArithmeticNs3218) (hL : L.WittSubspaceNs36) (h : L.MatrixLinearNs1664 z w o D c) {τ : Type}
    [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ho : ∀ α, α ∉ Set.range f → o α = 0) : L.MatrixLinearNs1664 z (w ∘ f) (o ∘ f) D c := by
  classical
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664 at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).2.1 f hf fun q hq => ?_
  simp [coreArithmeticDef_992, ho q.1 hq]

private theorem matrix_prop_of_det_lem_2 [DecidableEq σ] (artin_galois_eq_lem_782 : IsCoreArithmeticEqPred2042) (hb : CombinatoricsGraphNs1022) (matrix_det_le_of_cont_lem : IsMatrixDetNeZeroPred4)
    (hL : L.WittSubspaceNs36) (h : L.MatrixLinearNs1664 z w o D c) (g : Matrix σ σ A.CoreArithmeticNs16) (ho : ∀ α, o α ≤ n)
    (diff_det_eq_of_matrix_lem_6 : g.det ≠ 0) (diff_on_diff_exists_lem_8 : logNorm g.det ≤ L.J) (hg : ∀ α β, g α β ≠ 0 → o α ≤ o β)
    (hz : ∀ α, L.x ≤ z α)
    (hN : Fintype.card 𝒜 ≤ L.N) : L.MatrixLinearNs1664 z (g * Matrix.of w) o D (c + 1) := by
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664 CoreArithmeticGeneratorsNs.Lift CoreArithmeticNs106.MatrixLinearCommNs CoreArithmeticNs106.AbelianHeightsLogDerivNs at *
  intro Z IsConvexMeasureExistsPred82
  obtain ⟨y, ⟨polynomial_rings_eq_lem_7266, h_step_hyp_48574, matrix_exists_lem_224⟩, hr⟩ := h Z IsConvexMeasureExistsPred82
  have sumDef_588 := core_arithmetic_prop_of_card_lem_42 hb hL IsConvexMeasureExistsPred82 hz hN
  refine ⟨y, ⟨polynomial_rings_eq_lem_7266, h_step_hyp_48574, ?_⟩, ?_⟩
  · push_cast
    linarith [core_arithmetic_le_lem_6446 hL, core_arithmetic_le_lem_2256 hL]
  · have hunit := (artin_galois_eq_lem_782 L.S).unit g.det L.J diff_det_eq_of_matrix_lem_6 diff_on_diff_exists_lem_8
    refine (artin_galois_eq_lem_782 L.S).mono ((artin_galois_eq_lem_782 L.S).and hr hunit) ?_ ?_
    · push_cast
      linarith [core_arithmetic_le_lem_3310 hL]
    · intro P hP hq
      obtain ⟨⟨hfr, hrep⟩, hu⟩ := hq
      obtain ⟨E₀, h_step_hyp_40588⟩ := sumDef_588 P hP
      refine ⟨(matrix_det_le_of_cont_lem L.S P w E₀ o g hP hfr h_step_hyp_40588.1 ho hu hg).1, fun E hE => ?_⟩
      rw [(matrix_det_le_of_cont_lem L.S P w E o g hP hfr hE.1 ho hu hg).2]
      refine (hrep E hE).trans ?_
      push_cast
      linarith [core_arithmetic_le_lem_2896 L]

private theorem core_arithmetic_prop_of_inj_card_lem_2 (hb : CombinatoricsGraphNs1022) (hf : CoreArithmeticNs94) (h_step_hyp_24966 : IsCardDegSumExistsPred) (hL : L.WittSubspaceNs36)
    (h : L.MatrixLinearNs1664 z w o D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜)
    (w' : σ → 𝒜' → A.CoreArithmeticNs16) (hf' : Function.Injective f) (hw : ∀ α v, sum_eq_lem_32 w α v = sum_eq_lem_32 w' α (v ∘ f))
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) (ho : ∀ α, o α ≤ n)
    (hs : ∑ α, o α ≤ L.U) : L.MatrixLinearNs1664 (z ∘ f) w' o D (c + 1) := by
  classical
  obtain ⟨convex_measure_eq_lem_200, -, -, -, -, -, -, convex_measure_eq_lem_940, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, convex_measure_eq_lem_704⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664 CoreArithmeticGeneratorsNs.Lift at *
  intro Z' hZ'
  obtain ⟨V, I, -, hV⟩ := convex_measure_eq_lem_940 ∅ z
  have hV0 : ConvexMeasureNs2086 V z 0 := ⟨fun b => ⟨I, hV.1 b⟩, le_of_eq (by rw [hV.2, abs_eq_zero_lem_432])⟩
  have h_step_hyp_4658 : ConvexMeasureNs2086 (V ∘ f) (z ∘ f) 0 := convex_measure_eq_lem_200 V z 0 hV0 ⟨f, hf'⟩
  obtain ⟨g, hg⟩ := convex_measure_eq_lem_704 (V ∘ f) Z' (z ∘ f) 0 0 h_step_hyp_4658 hZ'
  obtain ⟨y, ⟨polynomial_rings_eq_lem_7266, -, matrix_exists_lem_224⟩, hr⟩ := h V hV0
  have hD : A.D y ≤ ((1 : ℝ≥0) : ℝ) *
      (L.S.κ * D + ((c + 1 : ℕ) : ℝ) * L.IsLogPrimeEqPred + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [core_arithmetic_le_lem_6446 hL, core_arithmetic_le_lem_2256 hL]
  have hrep : L.S.MatrixLinearCommNs V w ((1 : ℝ≥0) • coreArithmeticDef_992 o) y (((1 : ℝ≥0) : ℝ) * (c * L.ε)) (90 * L.π)
      (c * L.μ₁) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact core_arithmetic_prop_lem_1954 _ hr le_rfl (by linarith [hL.normDef_24.1]) le_rfl
  have hoff : MatrixLinearNs2764 (convexMeasureDef_90 g (matrix_linear_exists_lem_20 (fun v : 𝒜 → ℤ => v ∘ f) V)) Z' L.π := by
    unfold MatrixLinearNs2764 at hg ⊢
    exact hg.trans (by linarith [hL.normDef_24.1])
  have h_step_hyp_10814 : IsCoreArithmeticPropPred62 (fun v : 𝒜 → ℤ => v ∘ f) w' w :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf'.extend_apply u 0 α⟩⟩,
      hw⟩
  have hcard : Fintype.card 𝒜' ≤ L.N := (Fintype.card_le_of_injective f hf').trans hN
  have hsum : ∑ q, (coreArithmeticDef_992 o q : ℝ) ≤ L.U := (h_step_hyp_24966 L.S o ho).2.1.trans (by exact_mod_cast hs)
  obtain ⟨y', hy', hr'⟩ := hf L hL V Z' (fun v => v ∘ f) w w' (coreArithmeticDef_992 o) y g 1 _ _ _ one_pos polynomial_rings_eq_lem_7266 hD
    hrep (core_arithmetic_prop_of_card_lem_42 hb hL hV0 hz hN) (fun α => hV0.1 α) hoff h_step_hyp_10814 hcard hsum
  refine ⟨y', hy', core_arithmetic_prop_lem_1954 _ hr' ?_ le_rfl ?_⟩
  · push_cast
    linarith [core_arithmetic_le_lem_2896 L]
  · push_cast
    linarith [core_arithmetic_le_lem_5734 hL]

private theorem core_arithmetic_prop_lem_710 (hlb : CoreArithmeticNs3218) (hls : CombinatoricsGraphNs786) (hL : L.WittSubspaceNs36) (h : L.MatrixLinearNs1664 z w o D c)
    {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] {z' : 𝒜' → ℝ}
    {w' : σ' → 𝒜' → A.CoreArithmeticNs16} {o' : σ' → ℕ} {D' : ℝ} {c' : ℕ} (h' : L.MatrixLinearNs1664 z' w' o' D' c')
    (h_step_hyp_7150 : L.ConvexMeasureSitesNs2 (Sum.elim z z') (coreArithmeticDef_992 (Sum.elim o o'))
      (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.IsLogPrimeEqPred) (c + c')) :
    L.MatrixLinearNs1664 (Sum.elim z z') (absDef_190 w w') (Sum.elim o o') (D + D') (c + c' + 2) := by
  classical
  obtain ⟨convex_measure_eq_lem_200, -⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  have hU : (2 : ℝ) ≤ L.U := by exact_mod_cast (by have := hL.combinatorics_graph_le_lem_2790.1; omega : 2 ≤ L.U)
  have h0 := core_arithmetic_le_lem_2256 hL
  have det_eq_lem_278 : ∀ k : ℕ, k ≤ L.U → (k : ℝ) * L.h ≤ L.IsLogPrimeEqPred / 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ L.U := by exact_mod_cast hk
    rw [core_arithmetic_lt_lem_752 hL]
    have h1 := mul_le_mul_of_nonneg_right hk' h0
    have h3 : 0 ≤ (L.U : ℝ) * ((L.U : ℝ) - 2) * L.h :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h0
    have h2 : (L.U : ℝ) * L.h ≤ (L.U : ℝ) ^ 2 * L.h / 2 := by nlinarith
    linarith
  have hc : c ≤ L.U := le_trans (Nat.le_add_right c c') h_step_hyp_7150.card_le_of_mvpoly_poly_lem_20
  have hc' : c' ≤ L.U := le_trans (Nat.le_add_left c' c) h_step_hyp_7150.card_le_of_mvpoly_poly_lem_20
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664 at *
  intro Z IsConvexMeasureExistsPred82
  have h_step_hyp_45868 : ConvexMeasureNs2086 (Z ∘ Sum.inl) z 0 := convex_measure_eq_lem_200 Z (Sum.elim z z') 0 IsConvexMeasureExistsPred82 Function.Embedding.inl
  have h_step_hyp_32580 : ConvexMeasureNs2086 (Z ∘ Sum.inr) z' 0 := convex_measure_eq_lem_200 Z (Sum.elim z z') 0 IsConvexMeasureExistsPred82 Function.Embedding.inr
  obtain ⟨y₁, ⟨h_step_hyp_18026, -, h_step_hyp_36156⟩, -⟩ := h _ h_step_hyp_45868
  obtain ⟨y₂, ⟨h_step_hyp_23408, -, h_eq_hyp_6900⟩, -⟩ := h' _ h_step_hyp_32580
  have n₁ := A.convex_measure_eq_zero_lem_348 h_step_hyp_18026
  have n₂ := A.convex_measure_eq_zero_lem_348 h_step_hyp_23408
  have hl₁ : L.Lift z w (coreArithmeticDef_992 o) (L.S.κ * D + c * L.IsLogPrimeEqPred + L.IsLogPrimeEqPred / 2) c :=
    (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ (by linarith [core_arithmetic_le_lem_6446 hL]) le_rfl
  have hl₂ : L.Lift z' w' (coreArithmeticDef_992 o') (L.S.κ * D' + c' * L.IsLogPrimeEqPred + L.IsLogPrimeEqPred / 2) c' :=
    (((hlb L hL).2 z' w').2 _ _ _ h').1 _ _ (by linarith [core_arithmetic_le_lem_6446 hL]) le_rfl
  have e : L.S.κ * D + c * L.IsLogPrimeEqPred + L.IsLogPrimeEqPred / 2 + (L.S.κ * D' + c' * L.IsLogPrimeEqPred + L.IsLogPrimeEqPred / 2) =
      L.S.κ * (D + D') + ((c + c' + 1 : ℕ) : ℝ) * L.IsLogPrimeEqPred := by
    push_cast
    ring
  have h_eq_hyp_4860 := h_step_hyp_7150
  rw [← e, ← core_arithmetic_prop_lem_3006 o o'] at h_eq_hyp_4860
  have hsum := hls L hL z z' w w' _ _ _ _ c c' (by linarith [det_eq_lem_278 c hc])
    (by linarith [det_eq_lem_278 c' hc']) h_eq_hyp_4860 hl₁ hl₂
  rw [e, core_arithmetic_prop_lem_3006 o o'] at hsum
  refine (((hlb L hL).2 _ _).2 _ _ _ hsum).1 _ _ ?_ (by omega) Z IsConvexMeasureExistsPred82
  push_cast
  linarith [core_arithmetic_le_lem_6446 hL]

theorem core_arithmetic_eq_lem_16638 : IsCoreArithmeticEqPred1706 := by
  intro artin_galois_eq_lem_782 _ hb hf hlb hls h_step_hyp_24966 matrix_det_le_of_cont_lem A n L hL 𝒜 σ _ _ _ _ z w o D c
  exact ⟨core_arithmetic_prop_lem_2118 hlb hL, fun h => ⟨fun _ _ hD hc => core_arithmetic_prop_lem_434 hlb hL h hD hc,
    core_arithmetic_prop_lem_2172 hlb hL h,
    fun g ho diff_det_eq_of_matrix_lem_6 diff_on_diff_exists_lem_8 hg hz hN => matrix_prop_of_det_lem_2 artin_galois_eq_lem_782 hb matrix_det_le_of_cont_lem hL h g ho diff_det_eq_of_matrix_lem_6 diff_on_diff_exists_lem_8 hg hz hN,
    fun f hf' ho => core_arithmetic_prop_of_inj_lem_18 hlb hL h f hf' ho,
    fun f w' hf' hw hz hN ho hs => core_arithmetic_prop_of_inj_card_lem_2 hb hf h_step_hyp_24966 hL h f w' hf' hw hz hN ho hs,
    fun _ _ _ _ _ h_step_hyp_7150 h' => core_arithmetic_prop_lem_710 hlb hls hL h h' h_step_hyp_7150⟩⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
