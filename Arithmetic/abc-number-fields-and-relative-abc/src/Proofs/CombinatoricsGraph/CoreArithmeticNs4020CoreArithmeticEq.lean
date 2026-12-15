import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290Part2
import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLe

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

theorem core_arithmetic_eq_lem_13640 : IsPrimeZmodLePred4 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y r hN hj hS hY hr hle hlo
  obtain ⟨P, h_le_hyp_10246, val_fld_2604⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ j) × ZMod (p ^ j)) hS.loc
  set A : towerBound → ZMod (p ^ j) := fun ω => (P ω).1
  set E : towerBound → ZMod (p ^ j) := fun ω => (P ω).2
  have hP : mvpoly_poly_eq_lem_28 A E = P := rfl
  rw [← hP] at h_le_hyp_10246 val_fld_2604
  refine convex_measure_prop_lem_398 hr.eqv hY.1 h_le_hyp_10246 ?_
  obtain ⟨core_arithmetic_mem_lem_1174, submoduleDef_44, h_step_hyp_26738⟩ := convex_measure_iff_lem_102.1 h_le_hyp_10246
  have iA : Indep A (mvpoly_poly_eq_lem_28 E Z) := convex_measure_ne_lem_56 h_step_hyp_26738 val_fld_2604
  have artinGaloisDef_1418 : IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 E Z) := ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _
  have h_step_hyp_7534 : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 E Z) := ConvexMeasureNs506.inj_eq_lem_156 _ _
  set X : towerBound → ZMod Q := x ∘ Z with hX
  set MatrixLinearNs2518 : towerBound → ZMod Q := mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 E) with h_step_hyp_8462
  set F : W.M.F := l • IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2518 with hF
  have h_step_hyp_30838 : IsConvexMeasureEqPred184 MatrixLinearNs2518 (mvpoly_poly_eq_lem_28 E Z) := fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    simp [h_step_hyp_8462, hX, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, h.1, h.2]
  have fa : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E Z) a := hS.fix.mono h_step_hyp_7534
  have IsArtinGaloisExistsPred252 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E Z) F := convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 ((submoduleDef_44.1.mvpoly_poly_eq_lem_28 hS.loc).convex_measure_eq_lem_7476 h_step_hyp_30838)).mono h_step_hyp_30838) l
  have matrixLinearDef_580 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E Z) (a ⊞₂ F) := convex_measure_eq_lem_178 fa IsArtinGaloisExistsPred252
  have hYE : Y E = absDef_484 E (a ⊞₂ F) := by
    rw [hY.2 E submoduleDef_44 (ConvexMeasureNs506.convex_measure_eq_lem_6492 val_fld_2604 (ConvexMeasureNs506.inj_eq_lem_156 A E)), coreArithmeticDef_2774]
    refine convex_measure_eq_lem_4194 (fun ω ω' h => by simp [core_arithmetic_iff_lem_206, h]) (fun ω ω' h => ?_) _
    have := congrArg (Int.cast : ℤ → ZMod (p ^ j)) h
    rwa [ConvexMeasureNs506.zmod_le_lem_2, ConvexMeasureNs506.zmod_le_lem_2] at this
  have proj : ∀ S : towerBound → ZMod (p ^ j), MatrixLinearNs1134 S → Indep S (mvpoly_poly_eq_lem_28 E Z) →
      absDef_484 (mvpoly_poly_eq_lem_28 S E) (r S ⊞₂ (a ⊞₂ F)) = r S ⊞₂ Y E := fun S uS matrixLinearDef_988 => by
    rw [hYE]
    exact convex_measure_eq_lem_5218 matrixLinearDef_988 artinGaloisDef_1418 (hr.coreArithmeticDef_824 S uS) (hr.eqv.polynomial_rings_exists_lem uS) matrixLinearDef_580
  obtain ⟨-, -, -, ⟨diff_on_diff_exists_lem_8, ht, htJ⟩, h_step_hyp_30140⟩ := hN
  have matrix_eq_zero_lem_168 : 16 ≤ J := by nlinarith
  have h_lt_hyp_1466 : 0 < J := by linarith
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hinv : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) matrix_eq_zero_lem_168
  have h_eq_hyp_1090 : 0 ≤ J⁻¹ := inv_nonneg.2 h_lt_hyp_1466.le
  have h3 : J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one h_eq_hyp_1090 (by linarith) (by norm_num)
  have h_le_hyp_6508 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one h_eq_hyp_1090 (by linarith) (by norm_num)
  have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := by positivity
  obtain ⟨h_step_hyp_62106, h_step_hyp_45808⟩ := ConvexMeasureNs506.shift core_arithmetic_mem_lem_1174 iA artinGaloisDef_1418
  set Rx : towerBound → ZMod (p ^ j) := fun ω => ((x (Z ω)).val : ZMod (p ^ j)) with h_step_hyp_37832
  obtain ⟨uD, tensorLiouvilleDef_188⟩ := ConvexMeasureNs506.shift (f := fun ω => -Rx ω) core_arithmetic_mem_lem_1174 iA fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    simp [h_step_hyp_37832, h.2]
  set D : towerBound → ZMod (p ^ j) := fun ω => A ω + -Rx ω with hD
  set κ : ZMod Q → ZMod (p ^ j) := fun w => (w.val : ZMod (p ^ j)) with hκ
  obtain ⟨h_step_hyp_33786, h_step_hyp_31784⟩ := ConvexMeasureNs506.shift (f := fun ω => κ (MatrixLinearNs2518 ω)) uD tensorLiouvilleDef_188 fun ω ω' h =>
      congrArg κ (h_step_hyp_30838 ω ω' h)
  have wrap : card_abs_prod_le_lem (fun ω => A ω + E ω ≠ D ω + κ (MatrixLinearNs2518 ω)) ≤ 2 * J⁻¹ ^ 3 := by
    have sub : ∀ ω, core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 E)) ω = core_arithmetic_iff_lem_206 X ω + core_arithmetic_iff_lem_206 E ω → A ω + E ω = D ω + κ (MatrixLinearNs2518 ω) :=
        fun ω hw => by
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ j)) hw
      simp only [core_arithmetic_iff_lem_206, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
      simp only [hD, hκ, h_step_hyp_37832, h_step_hyp_8462, hX]
      rw [show ((mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E) ω).val : ZMod (p ^ j)) =
          ((x (Z ω)).val : ZMod (p ^ j)) + E ω from h2]
      ring
    refine (ConvexMeasureNs506.convex_measure_iff_lem_124 (B := fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 E)) ω ≠ core_arithmetic_iff_lem_206 X ω + core_arithmetic_iff_lem_206 E ω)
      fun ω coeff_ne_zero_of_val_lem hw => coeff_ne_zero_of_val_lem (sub ω hw)).trans ?_
    have iX : Indep X (core_arithmetic_iff_lem_206 E) := ConvexMeasureNs506.convex_measure_eq_lem_5114
        (ConvexMeasureNs506.convex_measure_eq_lem_6492 val_fld_2604.symm fun ω ω' h => by simp [hX, h])
      fun ω ω' h => by simp [mvpoly_poly_eq_lem_28, core_arithmetic_iff_lem_206] at h ⊢; rw [h.2]
    refine (convex_measure_ne_lem_50 hS.deriv_norm_eventually_lem iX (m := m) fun ω => (ConvexMeasureNs506.abs_zmod_le_lem_14 E ω).trans ?_).trans ?_
    · push_cast; linarith [hS.size.1]
    · rw [div_le_iff₀ hQ]
      have e : J⁻¹ ^ 5 * J ^ 5 = 1 := by rw [← mul_pow, inv_mul_cancel₀ h_lt_hyp_1466.ne', one_pow]
      have m0 : 0 ≤ m := by linarith [hS.size.1]
      nlinarith [hS.size.2.1, pow_nonneg h_eq_hyp_1090 5, pow_nonneg h_eq_hyp_1090 3]
  have c1 : dist (r (fun ω => A ω + E ω)) (r fun ω => D ω + κ (MatrixLinearNs2518 ω)) ≤ 1 := by
    refine (log_card_le_lem_302 hr.eqv (val_iff_lem.1 hle) h_step_hyp_62106 h_step_hyp_33786 wrap (by linarith)).trans ?_
    have card : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have := Real.log_nonneg (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
      calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
        _ ≤ J := diff_on_diff_exists_lem_8.trans htJ
    have le : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log
        (Fintype.card (ZMod (p ^ j)))) ≤
        √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
      gcongr
    have convexMeasureDef_642 : (0 : ℝ) ≤ l := l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)]
  have polynomialRingsDef_480 := hr.coreArithmeticDef_824 D uD
  have c2 : r (fun ω => D ω + κ (MatrixLinearNs2518 ω)) ⊞₂ (a ⊞₂ F) = (r D ⊞₂ a) ⊞₂ F := by
    calc r (fun ω => D ω + κ (MatrixLinearNs2518 ω)) ⊞₂ (a ⊞₂ F) = r (fun ω => D ω + κ (MatrixLinearNs2518 ω)) ⊞₂ (F ⊞₂ a) := by
          rw [convex_measure_eq_lem_5090 a F]
      _ = (r (fun ω => D ω + κ (MatrixLinearNs2518 ω)) ⊞₂ F) ⊞₂ a :=
          (convex_measure_eq_lem_3186 h_step_hyp_31784 (hr.coreArithmeticDef_824 _ h_step_hyp_33786) (hr.eqv.polynomial_rings_exists_lem h_step_hyp_33786) IsArtinGaloisExistsPred252 fa).2
      _ = (r D ⊞₂ F) ⊞₂ a := by rw [hF, convex_measure_eq_lem_4232 hr.eqv hle uD
                                  (ConvexMeasureNs506.convex_measure_eq_lem_5114 tensorLiouvilleDef_188 h_step_hyp_30838) κ]
      _ = r D ⊞₂ (a ⊞₂ F) := by rw [← (convex_measure_eq_lem_3186 tensorLiouvilleDef_188 polynomialRingsDef_480 (hr.eqv.polynomial_rings_exists_lem uD) IsArtinGaloisExistsPred252 fa).2, convex_measure_eq_lem_5090 F a]
      _ = (r D ⊞₂ a) ⊞₂ F := (convex_measure_eq_lem_3186 tensorLiouvilleDef_188 polynomialRingsDef_480 (hr.eqv.polynomial_rings_exists_lem uD) fa IsArtinGaloisExistsPred252).2
  have matrix_linear_eq_lem_12938 : dist ((r D ⊞₂ a) ⊞₂ F) (r A ⊞₂ (a ⊞₂ F)) ≤ d := by
    rw [(convex_measure_eq_lem_3186 iA (hr.coreArithmeticDef_824 A core_arithmetic_mem_lem_1174) (hr.eqv.polynomial_rings_exists_lem core_arithmetic_mem_lem_1174) fa IsArtinGaloisExistsPred252).2]
    refine (convex_measure_le_lem_2110 _ _ _).trans ?_
    have back : (fun ω => D ω + ((x (Z ω)).val : ZMod (p ^ j))) = A := funext fun ω => by
      simp [hD, h_step_hyp_37832]
    have := hlo D uD (ConvexMeasureNs506.convex_measure_eq_lem_5114 tensorLiouvilleDef_188 h_step_hyp_7534)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ h_step_hyp_62106 h_step_hyp_45808, ← proj _ core_arithmetic_mem_lem_1174 iA, convex_measure_eq_lem_4194 (Z' := mvpoly_poly_eq_lem_28 A E) (fun ω ω' h => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1, h.2], h.2⟩) (fun ω ω' h => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1, h.2⟩)]
  refine (convex_measure_le_lem_992 _ _ _).trans ((dist_triangle _
      (r (fun ω => D ω + κ (MatrixLinearNs2518 ω)) ⊞₂ (a ⊞₂ F)) _).trans ?_)
  have h_eq_hyp_2988 := (convex_measure_le_lem_2110 _ _ (a ⊞₂ F)).trans c1
  rw [c2] at h_eq_hyp_2988 ⊢
  linarith

end Arithmetic2.E.CoreArithmeticNs4020

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense]

private theorem core_arithmetic_le_of_zmod_lem_10 {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : CoreArithmeticNs2644 p n l θ R t J)
    (hj : j ≤ n)
    {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E) ≤ t := by
  refine (log_card_le_lem_262 convex_measure_eq_lem_1964 convex_measure_eq_lem_2336 hE).trans ?_
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have ht : (0 : ℝ) ≤ t := by linarith [hN.artinGaloisDef_934.2.1]
  rw [ZMod.card, Nat.cast_pow, Real.log_pow, ← Real.sqrt_sq ht]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp).trans hN.artinGaloisDef_934.1)

private theorem core_arithmetic_le_of_log_zmod_lem {n j Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ}
    (hN : CoreArithmeticNs2644 p n l θ R t J)
    (hj : j ≤ n) (hQ : Real.log Q ≤ J) {U U' : towerBound → ZMod (p ^ j) × ZMod Q} (hU : MatrixLinearNs1134 U)
    (hU' : MatrixLinearNs1134 U')
    (hpr : card_abs_prod_le_lem (fun ω => U ω ≠ U' ω) ≤ J⁻¹ ^ 3) : l * dist (IsMvpolyPolyIdealEqZeroPred12 W U) (IsMvpolyPolyIdealEqZeroPred12 W U') ≤ 1 := by
  obtain ⟨h_step_hyp_1538, h4, htJ⟩ := hN.artinGaloisDef_934
  have matrix_eq_zero_lem_168 : 16 ≤ J := by nlinarith
  have h_lt_hyp_1466 : 0 < J := by linarith
  have h_le_hyp_8702 : 0 ≤ J⁻¹ ^ 3 := by positivity
  have hτ : J⁻¹ ^ 3 ≤ 1 / 16 := by
    have : J⁻¹ ≤ 1 / 16 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) matrix_eq_zero_lem_168
    calc J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one (by positivity) (this.trans (by norm_num)) (by norm_num)
      _ ≤ 1 / 16 := this
  have sum_ne_zero_of_abs_lem := log_card_le_lem_302 (x := IsMvpolyPolyIdealEqZeroPred12 W) convex_measure_eq_zero_lem_496 (ConvexMeasureNs506.convex_measure_eq_lem_6786 convex_measure_eq_lem_2336) hU hU' hpr (by linarith)
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
        Real.log_mul (by exact_mod_cast pow_ne_zero j (NeZero.ne p)) (by
      exact_mod_cast NeZero.ne Q), Nat.cast_pow, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by exact_mod_cast hj) hp]
  have artinGaloisDef_934 : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h_le_hyp_8702, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith)
  have root : √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log
      (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left card h_le_hyp_8702])
  have coreArithmeticDef_620 := hN.coreArithmeticDef_620
  have hl : (0 : ℝ) ≤ l := l.coe_nonneg
  have hs := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  calc (l : ℝ) * dist (IsMvpolyPolyIdealEqZeroPred12 W U) (IsMvpolyPolyIdealEqZeroPred12 W U') ≤
        l * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
        refine mul_le_mul_of_nonneg_left (sum_ne_zero_of_abs_lem.trans ?_) hl
        simp only [NNReal.coe_one, mul_zero, zero_add, mul_one]
        linarith
    _ ≤ 1 := by nlinarith

private theorem IsMvpolyPolyEqPred34 {j : ℕ} {Δ Γ : Type} {q : ConvexMeasureNs1340 W j} (hq : ConvexMeasureStruct116 q) (l : ℝ≥0)
    {A B : towerBound → ZMod (p ^ j)}
    {K : towerBound → Δ} {V : towerBound → Γ} (hAB : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) (hK : Indep (mvpoly_poly_eq_lem_28 A B) K) (hV : IsConvexMeasureEqPred184 V K)
    {a : W.M.F}
    (ha : ConvexMeasureConeNs2 K a) : (q B ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => A ω + B ω)) ⊞₂ (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) =
      (q B ⊞₂ a) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) V) := by
  obtain ⟨core_arithmetic_mem_lem_1174, h_eq_hyp_9048, h_eq_hyp_7604⟩ := convex_measure_iff_lem_102.1 hAB
  obtain ⟨uS, matrixLinearDef_988⟩ := ConvexMeasureNs506.shift core_arithmetic_mem_lem_1174 h_eq_hyp_7604 (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 B)
  have hK' : Indep (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) B) K := hK.mono (by tac_step_22) (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 K)
  have h_step_hyp_14250 : Loc V := hK.2.1.convex_measure_eq_lem_7476 hV
  rw [convex_measure_eq_lem_5090 (q B) (l • IsMvpolyPolyIdealEqZeroPred12 W _), convex_measure_eq_lem_5090 a (l • IsMvpolyPolyIdealEqZeroPred12 W V),
    convex_measure_eq_lem_6716 matrixLinearDef_988 hK' ((convex_measure_eq_lem_3042 uS.1).smul l) (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 uS.1) l) (hq.coreArithmeticDef_824 B h_eq_hyp_9048) (hq.eqv.polynomial_rings_exists_lem h_eq_hyp_9048)
      (convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 h_step_hyp_14250).mono hV) l) ha, ← convex_measure_eq_lem_5054,
          ← (convex_measure_eq_zero_lem_1022 (hK'.mono (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _) hV)).1]

theorem core_arithmetic_eq_lem_9106 : IsPrimeZmodLePred14 := by
  intro p _ _ W _ n j Q _ Δ l θ R ρ t J m d ν Z x a Y q hN hj hS hY hq hρ matrix_linear_lt_lem_254 hm hH hν
  have IsConvexMeasureExistsPred82 : Loc Z := hS.loc
  obtain ⟨E, submoduleDef_44, h_step_hyp_43428⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ j)) IsConvexMeasureExistsPred82
  obtain ⟨U, artinGaloisDef_738, iU⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ j) × ZMod (p ^ j)) (submoduleDef_44.1.mvpoly_poly_eq_lem_28 IsConvexMeasureExistsPred82)
  obtain ⟨A, B, rfl⟩ : ∃ A B : towerBound → ZMod (p ^ j), U = mvpoly_poly_eq_lem_28 A B :=
      ⟨fun ω => (U ω).1, fun ω => (U ω).2, rfl⟩
  obtain ⟨core_arithmetic_mem_lem_1174, h_eq_hyp_9048, h_eq_hyp_7604⟩ := convex_measure_iff_lem_102.1 artinGaloisDef_738
  obtain ⟨coreArithmeticDef_854, h_step_hyp_3230⟩ := ConvexMeasureNs506.shift core_arithmetic_mem_lem_1174 h_eq_hyp_7604 (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 B)
  obtain ⟨h_step_hyp_23576, h_step_hyp_53114⟩ := iU.convex_measure_eq_lem_18 h_step_hyp_43428
  have h_step_hyp_56196 : Indep (mvpoly_poly_eq_lem_28 A B) Z := iU.mono (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 _) (ConvexMeasureNs506.inj_eq_lem_156 E Z)
  obtain ⟨IsMvpolyPolyMatrixExistsPred80, h_step_hyp_48996⟩ := ConvexMeasureNs506.shift (f := A) submoduleDef_44 h_step_hyp_53114 (by tac_step_22)
  have h_step_hyp_61802 : Indep (mvpoly_poly_eq_lem_28 A B) (mvpoly_poly_eq_lem_28 Z fun ω => E ω + A ω) :=
    (h_step_hyp_48996.convex_measure_eq_lem_18 h_step_hyp_56196).2.mono (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 _) (by tac_step_22)
  have h_step_hyp_14100 : Indep (mvpoly_poly_eq_lem_28 A B) (mvpoly_poly_eq_lem_28 Z E) := iU.mono (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 _) (by tac_step_22)
  have h_step_hyp_43450 : Indep (fun ω => E ω + A ω) Z :=
      h_step_hyp_48996.mono (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 _) (ConvexMeasureNs506.inj_eq_lem_156 _ _)
  have h_step_hyp_15132 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E A) :=
    convex_measure_iff_lem_102.2 ⟨submoduleDef_44, core_arithmetic_mem_lem_1174, (iU.mono (ConvexMeasureNs506.convex_measure_eq_lem_7102 A B) (ConvexMeasureNs506.convex_measure_eq_lem_7102 E Z)).symm⟩
  have h_le_hyp_10960 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : (0 : ℝ) ≤ t := by linarith [hN.artinGaloisDef_934.2.1]
  set matrixDef_400 := q B ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => A ω + B ω)
  have fx : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A B) matrixDef_400 :=
    convex_measure_eq_lem_178 ((hq.eqv.polynomial_rings_exists_lem h_eq_hyp_9048).mono (ConvexMeasureNs506.inj_eq_lem_156 _ _))
        (convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 coreArithmeticDef_854.1).mono (by tac_step_22)) l)
  have IsCombinatoricsGraphLePred60 : ConvexMeasureConeNs14 matrixDef_400 :=
    (convex_measure_eq_lem_350 h_step_hyp_3230.symm (hq.coreArithmeticDef_824 B h_eq_hyp_9048) (hq.eqv.polynomial_rings_exists_lem h_eq_hyp_9048) (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 coreArithmeticDef_854.1) l)).2
        ((convex_measure_eq_lem_3042 coreArithmeticDef_854.1).smul l)
  have hD : norm_integral_eq_of_measurable_lem matrixDef_400 ≤ 3 * ρ * l * t := by
    have h₁ := matrix_linear_lt_lem_254 B h_eq_hyp_9048
    have h₂ := core_arithmetic_le_of_zmod_lem_10 (W := W) hN hj coreArithmeticDef_854
    have hl : (0 : ℝ) ≤ l := l.coe_nonneg
    refine (convex_measure_le_lem_1508 _ _).trans ?_
    rw [convex_measure_eq_lem_6884]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hl, mul_le_mul_of_nonneg_right h_le_hyp_10960 (mul_nonneg hl ht)]
  have polynomial_rings_mem_lem_312 : exp_le_of_measurable_lem W l q A = absDef_484 A matrixDef_400 := convex_measure_eq_lem_2370 hq.eqv l artinGaloisDef_738
  have key : ∀ {E' : towerBound → ZMod (p ^ j)}, MatrixLinearNs1134 E' → Indep E' Z → Indep (mvpoly_poly_eq_lem_28 A B) (mvpoly_poly_eq_lem_28 Z E') →
      dist (absDef_484 (mvpoly_poly_eq_lem_28 A E') (matrixDef_400 ⊞₂ (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E'))))) (exp_le_of_measurable_lem W l q A ⊞₂ Y E') ≤
        √(6 * ρ * l * t * ν) := by
    intro E' u' i' h'
    have polynomial_rings_eq_lem_1896 : IsConvexMeasureEqPred184 (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E')) (mvpoly_poly_eq_lem_28 Z E') := by tac_step_22
    have hy : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z E') (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E'))) :=
      convex_measure_eq_lem_178 (hS.fix.mono (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _))
          (convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 ((IsConvexMeasureExistsPred82.mvpoly_poly_eq_lem_28 u'.1).convex_measure_eq_lem_7476 polynomial_rings_eq_lem_1896)).mono polynomial_rings_eq_lem_1896) l)
    have ye : Y E' = absDef_484 E' (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E'))) := by
      rw [hY.2 E' u' i', coreArithmeticDef_2774, convex_measure_eq_lem_4194 (fun ω ω' e => by simp [core_arithmetic_iff_lem_206, e])
          (ConvexMeasureNs506.zmod_eq_lem_1072 E')]
    have := ConvexMeasureNs506.convex_measure_le_lem_3888 h' (ConvexMeasureNs506.convex_measure_eq_lem_7102 A B)
        (ConvexMeasureNs506.inj_eq_lem_156 Z E') fx hy IsCombinatoricsGraphLePred60 (D := 3 * ρ * l * t) (ν := ν)
      (by rw [← polynomial_rings_mem_lem_312]; exact hm.coreArithmeticDef_824 A core_arithmetic_mem_lem_1174) hD (by rw [← ye]; exact hν E' u')
    rwa [← polynomial_rings_mem_lem_312, ← ye, show 2 * (3 * (ρ : ℝ) * l * t) * ν = 6 * ρ * l * t * ν by ring] at this
  let S : (ZMod (p ^ j) × ZMod (p ^ j)) × ZMod (p ^ j) → ℤ := fun v =>
    ((v.1.1 + v.1.2).val : ℤ) + (v.2.val : ℤ) - ((v.2 + v.1.1).val : ℤ)
  have h_step_hyp_57186 : ∀ ω, |(S ((mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) ω) : ℝ)| ≤ m := fun ω => by
    have h₁ := ConvexMeasureNs506.abs_zmod_le_lem_10 (fun ω => A ω + B ω) ω
    have h₂ := ConvexMeasureNs506.abs_zmod_le_lem_10 E ω
    have h₃ := ConvexMeasureNs506.abs_zmod_le_lem_10 (fun ω => E ω + A ω) ω
    have h₄ := ConvexMeasureNs506.zmod_le_lem_82 (fun ω => A ω + B ω) ω
    have h₅ := ConvexMeasureNs506.zmod_le_lem_82 E ω
    have h₆ := ConvexMeasureNs506.zmod_le_lem_82 (fun ω => E ω + A ω) ω
    have e : (S ((mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) ω) : ℝ) =
        core_arithmetic_iff_lem_206 (fun ω => A ω + B ω) ω + core_arithmetic_iff_lem_206 E ω - core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω := by
      simp [S, mvpoly_poly_eq_lem_28, core_arithmetic_iff_lem_206]
    have hm' := hS.size.1
    push_cast at h₁ h₂ h₃
    rw [e, abs_le]
    constructor <;> linarith
  have hrs : matrixLinearDef_666 (p ^ j) (S ∘ (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E)) = B := funext fun ω => by
    simp only [matrixLinearDef_666, S, Function.comp_apply]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  obtain ⟨g, ⟨artinGaloisDef_1138, mvpolyPolyDef_502⟩, tac_step_4⟩ := hH (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) S h_step_hyp_23576 h_step_hyp_57186 (by rw [hrs]; exact h_eq_hyp_9048)
  rw [hrs] at tac_step_4
  have h_step_hyp_54316 : ∀ {Γ' : Type} {V : towerBound → Γ'}, IsConvexMeasureEqPred184 V (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) → convex_measure_eq_lem_1760 g V = V :=
      fun hV => convex_measure_eq_lem_7710 artinGaloisDef_1138 hV
  have cont_mem_lem_4 : convex_measure_eq_lem_1760 g A = A := h_step_hyp_54316 (by tac_step_22)
  have matrix_linear_eq_of_cont_lem_18 : convex_measure_eq_lem_1760 g B = B := h_step_hyp_54316 (by tac_step_22)
  have mvpolyPolyDef_420 : convex_measure_eq_lem_1760 g E = E := h_step_hyp_54316 (by tac_step_22)
  have h_step_hyp_62556 : Indep (x ∘ Z) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) :=
      h_step_hyp_23576.symm.mono (fun ω ω' e => by simp [e]) (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 _)
  obtain ⟨u₁, i₁⟩ := ConvexMeasureNs506.convex_measure_prop_of_zmod_lem_138 (V := core_arithmetic_iff_lem_206 fun ω => E ω + A ω) hS.deriv_norm_eventually_lem h_step_hyp_62556 (by tac_step_22)
  obtain ⟨u₃, i₃⟩ :=
    ConvexMeasureNs506.convex_measure_prop_of_zmod_lem_138 (V := fun ω => S ((mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) ω) + core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω)
        hS.deriv_norm_eventually_lem h_step_hyp_62556 (by tac_step_22)
  have hC : IsConvexMeasureEqPred184 (fun ω => A ω + B ω) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) := by tac_step_22
  have h_step_hyp_32224 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 fun ω => E ω + A ω))) :=
    convex_measure_iff_lem_102.2 ⟨coreArithmeticDef_854, u₁, (i₁.mono (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 _) hC).symm⟩
  have h_step_hyp_17316 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω)
      (mvpolyPolyDef_12 (x ∘ Z) fun ω => S ((mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) ω) + core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω)) :=
    convex_measure_iff_lem_102.2 ⟨coreArithmeticDef_854, u₃, (i₃.mono (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 _) hC).symm⟩
  have hg₁ : convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 fun ω => E ω + A ω))) =
      mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (convex_measure_eq_lem_1760 g (x ∘ Z)) (core_arithmetic_iff_lem_206 fun ω => E ω + A ω)) := by
    show mvpoly_poly_eq_lem_28 (fun ω => convex_measure_eq_lem_1760 g A ω + convex_measure_eq_lem_1760 g B ω)
        (mvpolyPolyDef_12 (convex_measure_eq_lem_1760 g (x ∘ Z)) (core_arithmetic_iff_lem_206 fun ω => convex_measure_eq_lem_1760 g E ω + convex_measure_eq_lem_1760 g A ω)) = _
    rw [cont_mem_lem_4, matrix_linear_eq_of_cont_lem_18, mvpolyPolyDef_420]
  have log_eventually_lem_8 : (l : ℝ) * dist (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g
      (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 fun ω => E ω + A ω)))))
      (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) fun ω =>
               S ((mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) ω) + core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω))) ≤ 1 := by
    refine core_arithmetic_le_of_log_zmod_lem hN hj hS.size.2.2 (h_step_hyp_32224.convex_measure_eq_lem_1760 g) h_step_hyp_17316 ?_
    rw [hg₁]
    refine (ConvexMeasureNs506.convex_measure_iff_lem_124 fun ω coeff_ne_zero_of_val_lem e => coeff_ne_zero_of_val_lem (Prod.ext rfl ?_)).trans mvpolyPolyDef_502
    show convex_measure_eq_lem_1760 g (x ∘ Z) ω + _ = (x ∘ Z) ω + _
    rw [e]
    simp only [mvpolyPolyDef_12, Function.comp_apply]
    push_cast
    ring
  have hV₃ : ∀ ω, mvpolyPolyDef_12 (x ∘ Z) (fun ω => S ((mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) ω) + core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω) ω =
      mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E) ω + (((A ω + B ω).val : ℤ) : ZMod Q) := fun ω => by
    simp only [mvpolyPolyDef_12, S, mvpoly_poly_eq_lem_28, core_arithmetic_iff_lem_206]
    push_cast
    ring
  have IsArtinGaloisLtPred82 : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω)
      (mvpolyPolyDef_12 (x ∘ Z) fun ω => S ((mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) ω) + core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω)) =
      IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E))) := by
    refine convex_measure_eq_lem_5488 (fun ω ω' e => ?_) (fun ω ω' e => ?_)
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₂ : mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E) ω = mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E) ω' := congrArg Prod.snd e
      exact Prod.ext e₁ (by
        show mvpolyPolyDef_12 (x ∘ Z) (fun ω => S (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E ω) + core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω) ω =
          mvpolyPolyDef_12 (x ∘ Z) (fun ω => S (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E ω) + core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω) ω'
        rw [hV₃, hV₃, e₂, e₁])
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₃ : mvpolyPolyDef_12 (x ∘ Z) (fun ω => S ((mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) ω) + core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω) ω =
          mvpolyPolyDef_12 (x ∘ Z) (fun ω => S ((mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) ω) + core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω) ω' :=
                   congrArg Prod.snd e
      rw [hV₃, hV₃, e₁] at e₃
      exact Prod.ext e₁ (add_right_cancel e₃)
  have convexMeasureDef_860 : g • ((q B ⊞₂ a) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω)
      (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 fun ω => E ω + A ω)))) =
      (q B ⊞₂ g • a) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω)
          (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 fun ω => E ω + A ω)))) := by
    rw [convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, (hq.eqv.polynomial_rings_exists_lem h_eq_hyp_9048) g matrix_linear_eq_of_cont_lem_18, smul_comm, convex_measure_eq_lem_5350 g h_step_hyp_32224.1]
  have move : dist (g • ((q B ⊞₂ a) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W
      (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 fun ω => E ω + A ω)))))
      ((q B ⊞₂ a) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E)))) ≤ d + 1 := by
    rw [convexMeasureDef_860, ← IsArtinGaloisLtPred82]
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [convex_measure_eq_lem_5090 (q B), convex_measure_eq_lem_5090 (q B)]
      exact tac_step_4
    · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      exact log_eventually_lem_8
  have k₁ := key IsMvpolyPolyMatrixExistsPred80 h_step_hyp_43450 h_step_hyp_61802
  have k₂ := key submoduleDef_44 h_step_hyp_43428 h_step_hyp_14100
  rw [IsMvpolyPolyEqPred34 hq l artinGaloisDef_738 h_step_hyp_61802 (by tac_step_22) (hS.fix.mono (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _)),
    convex_measure_eq_lem_4194 (Z' := mvpoly_poly_eq_lem_28 A E) (fun ω ω' e => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by simp [e.1, e.2]⟩) (fun ω ω' e => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (by rw [← e.1] at e; exact e.2)⟩)] at k₁
  rw [IsMvpolyPolyEqPred34 hq l artinGaloisDef_738 h_step_hyp_14100 (by tac_step_22) (hS.fix.mono (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _))] at k₂
  have polynomial_rings_mem_lem_416 := convex_measure_le_lem_1530 (mvpoly_poly_eq_lem_28 A E)
    ((q B ⊞₂ a) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 fun ω => E ω + A ω)))) g
        (h_step_hyp_54316 (by tac_step_22))
  rw [convex_measure_eq_lem_4778, h_step_hyp_54316 (by tac_step_22)] at polynomial_rings_mem_lem_416
  have mid := (convex_measure_le_lem_992 (mvpoly_poly_eq_lem_28 A E) _ _).trans move
  rw [polynomial_rings_mem_lem_416] at mid
  refine convex_measure_prop_lem_398 hY.1 (convex_measure_eq_lem_2622 hq.eqv l) h_step_hyp_15132 ?_
  rw [convex_measure_eq_lem_5090 (Y _), convex_measure_eq_lem_5090 (Y E)]
  rw [dist_comm] at k₁
  linarith [dist_triangle4 (exp_le_of_measurable_lem W l q A ⊞₂ Y fun ω => E ω + A ω)
    (absDef_484 (mvpoly_poly_eq_lem_28 A E) ((q B ⊞₂ a) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W
        (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 fun ω => E ω + A ω)))))
    (absDef_484 (mvpoly_poly_eq_lem_28 A E) ((q B ⊞₂ a) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E)))))
    (exp_le_of_measurable_lem W l q A ⊞₂ Y E)]

end Arithmetic2.E.CoreArithmeticNs4020

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

namespace CombinatoricsGraphNs634

theorem zmod_eq_lem_532 {N n : ℕ} [NeZero N] {Δ : Type} {E : towerBound → Fin n → ZMod N} {Z : towerBound → Δ}
    (hE : MatrixLinearNs1134 E)
    (hi : Indep E Z) : ∃ E' : towerBound → Fin (n + 1) → ZMod N, MatrixLinearNs1134 E' ∧ Indep E' Z ∧
      ∀ ω (a : Fin n), E' ω a.castSucc = E ω a := by
  obtain ⟨F, hF, hFi⟩ := sum_eq_zero_of_submodule_card_lem (ZMod N) (hE.1.mvpoly_poly_eq_lem_28 hi.2.1)
  have hFE : Indep F E := hFi.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 F) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 E Z)
  have hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E F) := convex_measure_iff_lem_102.2 ⟨hE, hF, hFE.symm⟩
  have hEF : Indep (mvpoly_poly_eq_lem_28 E F) Z := (hFi.convex_measure_eq_lem_18 hi).1.mono
    (fun ω ω' h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z)
  let e : (Fin n → ZMod N) × ZMod N ≃ (Fin (n + 1) → ZMod N) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ZMod N) x.1 x.2
      invFun := fun f => (Fin.init f, f (Fin.last n))
      left_inv := fun x => by simp
      right_inv := fun f => by simp }
  refine ⟨fun ω => e (mvpoly_poly_eq_lem_28 E F ω), CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hu e,
    hEF.mono (fun ω ω' h => congrArg e h) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z), fun ω a => ?_⟩
  simp [e, mvpoly_poly_eq_lem_28]

end CombinatoricsGraphNs634

theorem combinatorics_graph_subset_lem_6 (h_step_hyp_18666 : CoreArithmeticNs3904) (h_step_hyp_8724 : CoreArithmeticNs2918) : CombinatoricsGraphNs634 := by
  intro p _ _ W _ n k l θ R t J η δ D L q _ c I u i v hN hP hq norm_le_lem_540 hη hI hu hA hk hlk core_arithmetic_eq_lem_15176 hinj
  have hsub : (c.box i).I ⊆ I := by
    intro x hx
    simp only [Box.I, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [(c.coreArithmeticDef_324 i).1]
      exact hI i (by omega)
    · rw [(c.coreArithmeticDef_324 i).2]
      exact hI (i + 1) (by omega)
  have label : ∀ a, ConvexMeasureConeNs2 (IsPrimeLePred116 I) ((c.box i).g (v a) • u) := fun a =>
    (hu.smul _).mono fun ω ω' e => ((((c.box i).core_arithmetic_eq_lem_22754 (v a)).mono hsub).core_arithmetic_eq_lem_90).2 ω ω' e
  have h_step_hyp_54798 : Function.Injective fun a => ((v a : ℤ) : ZMod p) :=
      fun a b h => hinj (by simpa using h)
  have h_le_hyp_15204 : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    h_step_hyp_54798 ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
            (by simpa only [map_intCast] using h))
  refine ⟨convex_measure_eq_lem_7566 (convex_measure_prop_of_inj_zmod_lem h_le_hyp_15204 label 0) _, fun E hE hi => ?_⟩
  obtain ⟨E', h_exp_le_hyp_114, hi', h_step_hyp_6646⟩ := CombinatoricsGraphNs634.zmod_eq_lem_532 hE hi
  have hf : IsConvexMeasureEqPred184 (fun ω (a : Fin (n + 1)) => matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X a)) ω) (IsPrimeLePred116 I) :=
      fun ω ω' e => funext fun a => by
    have h := congrFun e ⟨c.name a, hI a (Nat.lt_succ_iff.1 a.2)⟩
    simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206, Chain2.X, artinGaloisDef_50, IsPrimeLePred116] at h ⊢
    rw [h]
  have h_step_hyp_398 : MatrixLinearNs1134 (fun ω a => E' ω a + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X a)) ω) :=
      (ConvexMeasureNs506.shift h_exp_le_hyp_114 hi' hf).1
  have hi'' : Indep (fun ω a => E' ω a + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X a)) ω) (IsPrimeLePred116 I) :=
      (ConvexMeasureNs506.shift h_exp_le_hyp_114 hi' hf).2
  have s0 : zmodZmodDef_258 E' i 0 = E := by
    funext ω a
    simp [zmodZmodDef_258, h_step_hyp_6646]
  have h_step_hyp_57694 : zmodZmodDef_258 (fun ω a => E' ω a + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X a)) ω) i 0 =
      fun ω a => E ω a + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X a)) ω := by
    funext ω a
    simp [zmodZmodDef_258, h_step_hyp_6646]
  have ht : 0 < t := by linarith [hN.artinGaloisDef_934.2.1]
  have one := h_step_hyp_18666 L (c := fun a => (v a : ℤ))
      (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    h_step_hyp_54798 h_exp_le_hyp_114 hi' label
  have two := h_step_hyp_18666 L (c := fun a => (v a : ℤ))
      (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    h_step_hyp_54798 h_step_hyp_398 hi'' label
  rw [s0] at one
  rw [h_step_hyp_57694] at two
  have IsSumZmodLePred8 := sum_le_lem_792 p h_le_hyp_15204
    (fun a => IsConvexMeasureLePred18 L n (zmodZmodDef_258 (fun ω a => E' ω a + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X a)) ω) i (v a)) ⊞₂
        (c.box i).g (v a) • u)
    (fun a => IsConvexMeasureLePred18 L n (zmodZmodDef_258 E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0
  have sum := Finset.sum_le_card_nsmul Finset.univ _ (δ + 1 / 2) fun a _ =>
    h_step_hyp_8724 L c i (v a) hN hP hq norm_le_lem_540 hI hu hA (core_arithmetic_eq_lem_15176 a) h_exp_le_hyp_114 hi'
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have mid : dist ((k : ℝ≥0)⁻¹ • IsConvexMeasureExistsPred82 p (fun a => (v a : ℤ)) (fun a =>
        IsConvexMeasureLePred18 L n (zmodZmodDef_258 (fun ω a => E' ω a + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g
            (v a) • u) 0)
      ((k : ℝ≥0)⁻¹ • IsConvexMeasureExistsPred82 p (fun a => (v a : ℤ)) (fun a =>
        IsConvexMeasureLePred18 L n (zmodZmodDef_258 E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0) ≤ δ + 1 / 2 := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ core_arithmetic_exists_lem_758]
    exact IsSumZmodLePred8.trans sum
  have h2t : 2 / t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht (by norm_num)]
    linarith [hN.artinGaloisDef_934.2.1]
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ 2 / t + (δ + 1 / 2) + 2 / t := add_le_add
        (add_le_add (by rw [dist_comm]; exact two) mid) one
    _ ≤ δ + 2 := by linarith

end Arithmetic2.E.CoreArithmeticNs4020

end

end
