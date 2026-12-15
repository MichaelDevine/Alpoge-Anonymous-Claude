module
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart3
public import Proofs.CombinatoricsGraph.FieldAbsLe292
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ArtinGaloisNs1792

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

theorem convex_measure_eq_of_log_abs_lem (hT : IsTendstoEqPred20 sc) {q Q : ℕ} [NeZero q] [NeZero Q]
    (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) {a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc Q a) {Δ : Type} [Fintype Δ] {A : towerBound → ZMod Q} {X : towerBound → ZMod q} {β : towerBound → Δ}
    (hA : MatrixLinearNs1134 A) (hX : MatrixLinearNs1134 X) (hβ : Loc β) (h_step_hyp_59500 : Indep A (mvpoly_poly_eq_lem_28 X β)) (h_step_hyp_16986 : Indep X β) (κ : Δ → ℤ)
    (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ q) :
    dist (J.Y fun o => A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q))
      (J.Y fun o => A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q)) ≤ 2 * tendstoDef sc 1 := by
  classical
  have h_step_hyp_48100 : (100 : ℝ) ≤ 10 ^ 5000 := by
    calc (100 : ℝ) = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := le_trans h_step_hyp_48100 hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_ne_zero_hyp_2002 : MatrixLinearNs1134 (fun o => A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q)) := by
    have := (Indep.wittSubspaceDef_454 hA h_step_hyp_59500 fun c : ZMod q × Δ =>
      Equiv.addRight ((((c.1).val : ℕ) : ZMod Q) + ((κ c.2 : ℤ) : ZMod Q))).1
    simpa only [mvpoly_poly_eq_lem_28, Equiv.coe_addRight, add_assoc] using this
  have h_step_hyp_13554 : MatrixLinearNs1134 (fun o => A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q)) := by
    have := (Indep.wittSubspaceDef_454 hA h_step_hyp_59500 fun c : ZMod q × Δ =>
      Equiv.addRight ((((c.1 + ((κ c.2 : ℤ) : ZMod q)).val : ℕ) : ZMod Q))).1
    simpa only [mvpoly_poly_eq_lem_28, Equiv.coe_addRight] using this
  generalize h_step_hyp_21066 : (fun o => A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q)) = B at h_ne_zero_hyp_2002 ⊢
  generalize h_step_hyp_10286 : (fun o => A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q)) = B' at h_step_hyp_13554 ⊢
  have hno : ∀ o, (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ℤ) = ((X o).val : ℤ) + κ (β o) →
      B o = B' o := by
    intro o h
    have e1 : B o = A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q) := by rw [← h_step_hyp_21066]
    have e2 : B' o = A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q) := by rw [← h_step_hyp_10286]
    rw [e1, e2, add_assoc]
    congr 1
    rw [← Int.cast_natCast (R := ZMod Q) ((X o + ((κ (β o) : ℤ) : ZMod q)).val), h]
    push_cast
    ring
  have hmem : ∀ o, core_arithmetic_iff_lem_206 B o - core_arithmetic_iff_lem_206 B' o ∈ Finset.Ioo (-(Q : ℤ)) (Q : ℤ) := by
    intro o
    have h1 : (B o).val < Q := ZMod.val_lt _
    have h2 : (B' o).val < Q := ZMod.val_lt _
    simp only [Finset.mem_Ioo, core_arithmetic_iff_lem_206]
    constructor <;> omega
  let β' : towerBound → ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) := fun o => ⟨core_arithmetic_iff_lem_206 B o - core_arithmetic_iff_lem_206 B' o, hmem o⟩
  have h_mem_hyp_1634 : (0 : ℤ) ∈ Finset.Ioo (-(Q : ℤ)) (Q : ℤ) := by
    have : (0 : ℤ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    simp only [Finset.mem_Ioo]; constructor <;> omega
  let c₀ : ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) := ⟨0, h_mem_hyp_1634⟩
  have h_step_hyp_510 : Loc β' := by
    obtain ⟨I, hI⟩ := ConvexMeasureNs72.convex_measure_eq_lem_6678 h_ne_zero_hyp_2002.1 h_step_hyp_13554.1 fun b b' : ZMod Q => ((b.val : ℤ) - (b'.val : ℤ))
    refine ⟨I, ?_⟩
    intro x y hxy
    exact Subtype.ext (hI hxy)
  have h_step_hyp_51620 : ∀ d, card_abs_prod_le_lem (fun o => ((X o + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ d) ≤
      (sc.T ^ 4)⁻¹ := by
    intro d
    rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hX (fun x => ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d)]
    unfold ComplexAnalyticNs196.card_abs_prod_le_lem
    rw [ZMod.card, div_le_iff₀ polynomial_rings_eq_lem_1442]
    have hc := AnalyticZeroFree.Field.card_abs_zmod_ne_lem q (κ d)
    have hc' : ((Finset.univ.filter fun x : ZMod q =>
        ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d).card : ℝ) ≤ ((κ d).natAbs : ℝ) := by
      exact_mod_cast (by convert hc)
    have habs : ((κ d).natAbs : ℝ) = |(κ d : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hk := hκ d
    have val_fld_1524 : (0 : ℝ) < sc.T ^ 4 := by positivity
    have hfin : ((Finset.univ.filter fun x : ZMod q =>
        ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d).card : ℝ) ≤ (sc.T ^ 4)⁻¹ * q :=
      (hc'.trans habs.le).trans (by rw [le_inv_mul_iff₀ val_fld_1524, mul_comm]; exact hk)
    convert hfin
  have h_step_hyp_44948 : ∑ d, card_abs_prod_le_lem (fun o => β o = d) ≤ 1 := by
    have h := ConvexMeasureNs72.sum_mem_lem_1402 (A := fun _ => True) (W := β) (ConvexMeasureNs72.measurable_abs_eq_lem_2 True) hβ (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    simp only [true_and] at h
    rw [← h]
    exact ConvexMeasureNs72.convex_measure_le_lem_142 _
  have h_eq_hyp_636 : card_abs_prod_le_lem (fun o => ((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ (β o)) ≤
      (sc.T ^ 4)⁻¹ := by
    rw [ConvexMeasureNs72.sum_mem_lem_1402 (W := β) (ConvexMeasureNs72.convex_measure_eq_lem_6678 hX.1 hβ
      (fun x d => ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d)) hβ (s := Finset.univ)
      (fun _ => Finset.mem_univ _)]
    calc ∑ d, card_abs_prod_le_lem (fun o => (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ (β o)) ∧ β o = d)
        = ∑ d, card_abs_prod_le_lem (fun o => ((X o + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ d) *
            card_abs_prod_le_lem (fun o => β o = d) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← ConvexMeasureNs72.convex_measure_eq_lem_6438 h_step_hyp_16986 (fun x => ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d) d]
          congr 1
          funext o
          apply propext
          constructor
          · rintro ⟨h, h'⟩; subst h'; exact ⟨h, rfl⟩
          · rintro ⟨h, h'⟩; subst h'; exact ⟨h, rfl⟩
      _ ≤ ∑ d, (sc.T ^ 4)⁻¹ * card_abs_prod_le_lem (fun o => β o = d) := by
          refine Finset.sum_le_sum fun d _ => ?_
          exact mul_le_mul_of_nonneg_right (h_step_hyp_51620 d) (ConvexMeasureNs72.convex_measure_le_lem_3616 _)
      _ = (sc.T ^ 4)⁻¹ * ∑ d, card_abs_prod_le_lem (fun o => β o = d) := by rw [Finset.mul_sum]
      _ ≤ (sc.T ^ 4)⁻¹ * 1 := mul_le_mul_of_nonneg_left h_step_hyp_44948 (by positivity)
      _ = (sc.T ^ 4)⁻¹ := mul_one _
  have hp : card_abs_prod_le_lem (fun o => β' o ≠ c₀) ≤ (sc.T ^ 4)⁻¹ := by
    refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 fun o h => ?_) h_eq_hyp_636
    intro heq
    apply h
    apply Subtype.ext
    show core_arithmetic_iff_lem_206 B o - core_arithmetic_iff_lem_206 B' o = 0
    simp only [core_arithmetic_iff_lem_206, hno o heq, sub_self]
  have hH := log_card_ne_lem_2 h_step_hyp_510 c₀
  have hp0 : 0 ≤ card_abs_prod_le_lem (fun o => β' o ≠ c₀) := ConvexMeasureNs72.convex_measure_le_lem_3616 _
  set x : ℝ := (sc.T ^ 4)⁻¹ with hx
  have hx0 : 0 < x := by positivity
  clear_value x
  have h_step_hyp_20156 : sc.T * x = (sc.T ^ 3)⁻¹ := by
    rw [hx, show sc.T ^ 4 = sc.T * sc.T ^ 3 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ val_fld_2864.ne', one_mul]
  have hx12 : x ≤ 2⁻¹ := by
    rw [hx]
    have : (2 : ℝ) ≤ sc.T ^ 4 := by
      have := le_self_pow₀ val_fld_5822 (by norm_num : (4 : ℕ) ≠ 0); linarith
    have h2 : (sc.T ^ 4)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
    exact h2
  have h_step_hyp_27254 : Real.binEntropy (card_abs_prod_le_lem fun o => β' o ≠ c₀) ≤ Real.binEntropy x :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨hx0.le, hx12⟩ hp
  have h_le_hyp_12646 : Real.binEntropy x ≤ 4 * sc.T * x + x := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    show -x * Real.log x + -(1 - x) * Real.log (1 - x) ≤ 4 * sc.T * x + x
    have e1 : -x * Real.log x = x * Real.log x⁻¹ := by rw [Real.log_inv, mul_neg, neg_mul]
    have matrix_linear_eq_lem_9940 : -(1 - x) * Real.log (1 - x) = (1 - x) * Real.log (1 - x)⁻¹ := by
      rw [Real.log_inv, mul_neg, neg_mul]
    rw [e1, matrix_linear_eq_lem_9940]
    have val_fld_1682 : Real.log x⁻¹ ≤ 4 * sc.T := by
      rw [hx, inv_inv, Real.log_pow]
      have := Real.log_le_sub_one_of_pos val_fld_2864
      push_cast; linarith
    have h1x : 0 < 1 - x := by linarith
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have e2 : (1 - x) * ((1 - x)⁻¹ - 1) = x := by field_simp; ring
    have a1 : x * Real.log x⁻¹ ≤ 4 * sc.T * x :=
      calc x * Real.log x⁻¹ ≤ x * (4 * sc.T) := mul_le_mul_of_nonneg_left val_fld_1682 hx0.le
        _ = 4 * sc.T * x := by ring
    have a2 : (1 - x) * Real.log (1 - x)⁻¹ ≤ (1 - x) * ((1 - x)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 h1x.le
    linarith
  have hcard : Real.log (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ))) ≤ 2 * sc.T := by
    have norm_le_lem_26 : (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) : ℝ) ≤ 2 * Q := by
      rw [Fintype.card_coe, Int.card_Ioo]
      exact_mod_cast (by omega : (((Q : ℤ) - -(Q : ℤ) - 1).toNat) ≤ 2 * Q)
    have hcpos : (0 : ℝ) < Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨c₀⟩
    have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hl := Real.log_le_log hcpos norm_le_lem_26
    rw [Real.log_mul (by norm_num) h_ne_zero_hyp_604.ne'] at hl
    have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have h_le_hyp_5486 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      have := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    linarith
  have hcard0 : 0 ≤ Real.log (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨c₀⟩)
  have matrix_linear_eq_lem_8968 : (card_abs_prod_le_lem fun o => β' o ≠ c₀) * Real.log (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ))) ≤
      x * (2 * sc.T) := mul_le_mul hp hcard hcard0 hx0.le
  have h_step_hyp_45232 : H β' ≤ 7 * (sc.T ^ 3)⁻¹ := by
    have : H β' ≤ 6 * (sc.T * x) + x := by linarith
    have h_step_hyp_16180 : x ≤ sc.T * x := by nlinarith
    rw [h_step_hyp_20156] at this h_step_hyp_16180
    linarith
  set E : ℝ := tendstoDef sc 1 with hE
  have h_step_hyp_4904 : 0 < E := by rw [hE, tendstoDef]; exact Real.rpow_pos_of_pos val_fld_2864 _
  have val_fld_1674 : sc.T⁻¹ ≤ E ^ 2 := by
    rw [hE, tendstoDef, pow_one, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_47216 : 7 * (sc.T ^ 3)⁻¹ ≤ sc.T⁻¹ / 16 := by
    have h2 : (sc.T ^ 2)⁻¹ ≤ (112 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith [h_le_hyp_13692])
    have hTi : 0 < sc.T⁻¹ := inv_pos.mpr val_fld_2864
    have e : (sc.T ^ 3)⁻¹ = sc.T⁻¹ * (sc.T ^ 2)⁻¹ := by rw [← mul_inv]; ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left h2 hTi.le
    have h4 : (112 : ℝ)⁻¹ = 1 / 112 := by norm_num
    rw [h4] at h3
    linarith
  have h_le_hyp_12802 : H β' ≤ (E / 4) ^ 2 := by
    have : (E / 4) ^ 2 = E ^ 2 / 16 := by ring
    linarith
  have hsq : Real.sqrt (H β') ≤ E / 4 := by
    calc Real.sqrt (H β') ≤ Real.sqrt ((E / 4) ^ 2) := Real.sqrt_le_sqrt h_le_hyp_12802
      _ = E / 4 := Real.sqrt_sq (by positivity)
  have hHT : H β' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow val_fld_5822 (by norm_num)
    have h2 : 7 * (sc.T ^ 3)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos val_fld_2864 3)]; have := le_self_pow₀ val_fld_5822 (by norm_num : (3 : ℕ) ≠ 0); linarith
    linarith
  have key := convex_measure_le_of_log_zmod_lem_6 hT h_step_hyp_55370 J (β := β') (fun z => (z : ℤ)) h_ne_zero_hyp_2002 h_step_hyp_13554 h_step_hyp_510 hHT (fun o => rfl)
  linarith
end ArtinDedekindLSeries.ConvexMeasureNs1482.ArtinGaloisNs1792
