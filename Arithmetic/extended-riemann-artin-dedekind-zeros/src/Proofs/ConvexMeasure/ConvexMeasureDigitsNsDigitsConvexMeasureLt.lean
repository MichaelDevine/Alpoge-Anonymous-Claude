module

public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart10
import Proofs.ConvexMeasure.PolynomialRingsNs50CombinatoricsGraphLe
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureDigitsNs

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666

theorem convex_measure_lt_lem_144 {Q a b : ℕ} (hb : b < Q) : (a * Q + b) / Q = a ∧ (a * Q + b) % Q = b := by
  have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem convex_measure_lt_of_zmod_lem_4 {q₀ m k : ℕ} [NeZero q₀] (artin_galois_eq_lem_782 : m ≤ k) (c : ZMod (q₀ ^ k)) {x : ℕ} (hx : x < q₀ ^ m) :
    c.val / q₀ ^ m * q₀ ^ m + x < q₀ ^ k := by
  have hN : q₀ ^ k = q₀ ^ (k - m) * q₀ ^ m := by rw [← pow_add, Nat.sub_add_cancel artin_galois_eq_lem_782]
  have hV : c.val / q₀ ^ m < q₀ ^ (k - m) :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt c) (by rw [hN, mul_comm]))
  calc c.val / q₀ ^ m * q₀ ^ m + x < c.val / q₀ ^ m * q₀ ^ m + q₀ ^ m := Nat.add_lt_add_left hx _
    _ = (c.val / q₀ ^ m + 1) * q₀ ^ m := by ring
    _ ≤ q₀ ^ (k - m) * q₀ ^ m := Nat.mul_le_mul_right _ hV
    _ = q₀ ^ k := hN.symm

def low (q₀ m k : ℕ) (c : ZMod (q₀ ^ k)) : ZMod (q₀ ^ m) := (c.val : ZMod (q₀ ^ m))

def top (q₀ m k : ℕ) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) : ZMod (q₀ ^ k) :=
  ((c.val / q₀ ^ m * q₀ ^ m + x.val : ℕ) : ZMod (q₀ ^ k))

section Digits

variable {q₀ m k : ℕ} [NeZero q₀]

theorem zmod_le_lem_6 (c : ZMod (q₀ ^ k)) : (low q₀ m k c).val = c.val % q₀ ^ m := by
  unfold low; rw [ZMod.val_natCast]

theorem convex_measure_eq_of_zmod_lem_554 (artin_galois_eq_lem_782 : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val = c.val / q₀ ^ m * q₀ ^ m + x.val := by
  unfold top; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (convex_measure_lt_of_zmod_lem_4 artin_galois_eq_lem_782 c (ZMod.val_lt x))]

theorem artin_galois_eq_lem_2626 (artin_galois_eq_lem_782 : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val / q₀ ^ m = c.val / q₀ ^ m := by
  rw [convex_measure_eq_of_zmod_lem_554 artin_galois_eq_lem_782]; exact (convex_measure_lt_lem_144 (ZMod.val_lt x)).1

theorem convex_measure_eq_of_zmod_lem_560 (artin_galois_eq_lem_782 : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val % q₀ ^ m = x.val := by
  rw [convex_measure_eq_of_zmod_lem_554 artin_galois_eq_lem_782]; exact (convex_measure_lt_lem_144 (ZMod.val_lt x)).2

theorem zmod_eq_lem_208 (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    top q₀ m k c x + (((low q₀ m k c).val : ℤ) : ZMod (q₀ ^ k)) = c + (x.val : ZMod (q₀ ^ k)) := by
  rw [zmod_le_lem_6, Int.cast_natCast]
  unfold top
  rw [← Nat.cast_add]
  conv_rhs => rw [← ZMod.natCast_zmod_val c]
  rw [← Nat.cast_add]
  congr 1
  rw [Nat.add_right_comm, Nat.div_add_mod']

theorem zmod_eq_of_inj_lem_2 (artin_galois_eq_lem_782 : m ≤ k) :
    Function.Injective fun p : ZMod (q₀ ^ k) × ZMod (q₀ ^ m) => (top q₀ m k p.1 p.2, low q₀ m k p.1) := by
  rintro ⟨c, x⟩ ⟨c', x'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 := congrArg ZMod.val h1
  have e2 : c.val % q₀ ^ m = c'.val % q₀ ^ m := by
    rw [← zmod_le_lem_6, ← zmod_le_lem_6, h2]
  have log_height_le_lem_26 : c.val / q₀ ^ m = c'.val / q₀ ^ m := by
    rw [← artin_galois_eq_lem_2626 artin_galois_eq_lem_782 c x, ← artin_galois_eq_lem_2626 artin_galois_eq_lem_782 c' x', e1]
  have hc : c.val = c'.val :=
    calc c.val = c.val / q₀ ^ m * q₀ ^ m + c.val % q₀ ^ m := (Nat.div_add_mod' _ _).symm
      _ = c'.val / q₀ ^ m * q₀ ^ m + c'.val % q₀ ^ m := by rw [log_height_le_lem_26, e2]
      _ = c'.val := Nat.div_add_mod' _ _
  have hx : x.val = x'.val := by
    rw [← convex_measure_eq_of_zmod_lem_560 artin_galois_eq_lem_782 c x, ← convex_measure_eq_of_zmod_lem_560 artin_galois_eq_lem_782 c' x', e1]
  exact Prod.ext (ZMod.val_injective _ hc) (ZMod.val_injective _ hx)

end Digits

theorem convex_measure_prop_of_zmod_lem_140 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {q₀ m k : ℕ} [NeZero q₀] (artin_galois_eq_lem_782 : m ≤ k)
    {a η : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc (q₀ ^ k) a) (J' : w.ConvexMeasureNs1206 sc (q₀ ^ k) η)
    (hle : ∀ j μ, a j μ ≤ η j μ) (prod_prop_lem : 4 * (q₀ : ℝ) ^ m ≤ sc.τ * (q₀ : ℝ) ^ k) {ε₀ : ℝ}
    (h_step_hyp_22042 : ∀ X : towerBound → ZMod (q₀ ^ k), MatrixLinearNs1134 X →
      tensorLiouvilleDef_126 (J'.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (X o).val / q₀ ^ m) ≤ ε₀)
    {M : towerBound → ZMod (q₀ ^ k)} {X₀ : towerBound → ZMod (q₀ ^ m)} (val_fld_5182 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 M X₀)) :
    tensorLiouvilleDef_126 (J.Y fun o => M o + ((X₀ o).val : ZMod (q₀ ^ k))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 M) ≤
      ε₀ + 1000 * sc.e * sc.T + 50 * sc.e * Real.sqrt sc.T := by
  classical
  set L := fun o => M o + ((X₀ o).val : ZMod (q₀ ^ k))
  set r : towerBound → ZMod (q₀ ^ m) := fun o => low q₀ m k (M o)
  set L₀ : towerBound → ZMod (q₀ ^ k) := fun o => top q₀ m k (M o) (X₀ o)
  set V : towerBound → ℕ := fun o => (L₀ o).val / q₀ ^ m
  have h_det_hyp_42 : MatrixLinearNs1134 M := convex_measure_eq_lem_6298 val_fld_5182
  have hML : Loc M := h_det_hyp_42.1
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L₀ r) :=
    convex_measure_eq_lem_4042 val_fld_5182 (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (zmod_eq_of_inj_lem_2 artin_galois_eq_lem_782)))
  obtain ⟨h_step_hyp_34388, h_le_hyp_10134, hind⟩ := convex_measure_iff_lem_102.mp h_step_hyp_18170
  have h_finrank_lt_hyp_32 : Loc r := h_le_hyp_10134.1
  have hrM : IsConvexMeasureEqPred184 r M := fun ω ω' h => by
    show low q₀ m k (M ω) = low q₀ m k (M ω'); rw [h]
  have h_step_hyp_30046 : IsConvexMeasureEqPred184 V L₀ := fun ω ω' h => by
    show (L₀ ω).val / q₀ ^ m = (L₀ ω').val / q₀ ^ m; rw [h]
  have h_subset_hyp_122 : Loc V := Loc.convex_measure_eq_lem_7476 h_step_hyp_34388.1 h_step_hyp_30046
  have h_poly_mem_hyp : ∀ o, V o = (M o).val / q₀ ^ m := fun o => artin_galois_eq_lem_2626 artin_galois_eq_lem_782 (M o) (X₀ o)
  have hN : Real.log ((q₀ ^ k : ℕ) : ℝ) ≤ sc.T := J.log_le_fld_12
  have h_exp_hyp_84 : H M = Real.log ((q₀ ^ k : ℕ) : ℝ) := by rw [h_det_hyp_42.H, ZMod.card]
  have h_ne_zero_hyp_174 : H r ≤ sc.G := le_trans (log_card_sum_le_lem_82 hML hrM) (by rw [h_exp_hyp_84]; exact hN.trans sc.polynomial_rings_le_lem_1844)
  have val_fld_5230 : H V ≤ sc.T := le_trans (log_card_sum_le_lem_82 h_step_hyp_34388.1 h_step_hyp_30046) (by rw [h_step_hyp_34388.H, ZMod.card]; exact hN)
  have h_le_hyp_11278 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 M) ≤ √sc.T := by
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), convex_measure_eq_lem_5852 hML, h_exp_hyp_84]; exact Real.sqrt_le_sqrt hN
  have h1 := CoreArithmeticNs3666.convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 M) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 r) (J.Y L)
  have h2 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 M) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 r) = H r := convex_measure_eq_lem_470 hML hrM
  let inf_place_fld_8 : ZMod (q₀ ^ m) → ℤ := fun c => (c.val : ℤ)
  have hκ : ∀ c, |((inf_place_fld_8 c : ℤ) : ℝ)| ≤ sc.τ * ((q₀ ^ k : ℕ) : ℝ) / 4 := by
    intro c
    have hc : (c.val : ℝ) < (q₀ : ℝ) ^ m := by exact_mod_cast ZMod.val_lt c
    show |((c.val : ℤ) : ℝ)| ≤ _
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    linarith
  have h_coeff_eq_hyp_48 := CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_abs_zmod_lem w J h_step_hyp_34388 h_finrank_lt_hyp_32 hind h_ne_zero_hyp_174 inf_place_fld_8 hκ
  have h_scheme_hyp_4 : mvpolyPolyDef_12 L₀ (inf_place_fld_8 ∘ r) = L := by
    funext o; exact zmod_eq_lem_208 (M o) (X₀ o)
  rw [h_scheme_hyp_4] at h_coeff_eq_hyp_48
  have h3 := CoreArithmeticNs3666.abs_le_lem_896 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 M) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 r ⊞₂ J.Y L)
    (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 r ⊞₂ J.Y L₀)
  have h4 : dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 r ⊞₂ J.Y L) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 r ⊞₂ J.Y L₀) ≤ 50 * sc.e := by
    rw [convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 r), convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 r)]; exact h_coeff_eq_hyp_48
  have mvpoly_poly_tot_deg_le_lem_206 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 M) *
      dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 r ⊞₂ J.Y L) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 r ⊞₂ J.Y L₀) ≤ √sc.T * (50 * sc.e) :=
    mul_le_mul h_le_hyp_11278 h4 dist_nonneg (Real.sqrt_nonneg _)
  have h_step_hyp_27662 : Indep r V := hind.symm.mono (core_arithmetic_eq_lem_17244 r) h_step_hyp_30046
  have h_le_hyp_9956 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 M = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 r ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V := by
    rw [← (convex_measure_eq_zero_lem_1022 h_step_hyp_27662).1]
    refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h' : r ω = r ω' ∧ V ω = V ω' := Prod.mk.inj h
      have e1 : (M ω).val % q₀ ^ m = (M ω').val % q₀ ^ m :=
        (zmod_le_lem_6 (M ω)).symm.trans ((congrArg ZMod.val h'.1).trans (zmod_le_lem_6 (M ω')))
      have e2 : (M ω).val / q₀ ^ m = (M ω').val / q₀ ^ m := (h_poly_mem_hyp ω).symm.trans (h'.2.trans (h_poly_mem_hyp ω'))
      refine ZMod.val_injective _ ?_
      calc (M ω).val = (M ω).val / q₀ ^ m * q₀ ^ m + (M ω).val % q₀ ^ m := (Nat.div_add_mod' _ _).symm
        _ = (M ω').val / q₀ ^ m * q₀ ^ m + (M ω').val % q₀ ^ m := by rw [e1, e2]
        _ = (M ω').val := Nat.div_add_mod' _ _
    · show (r ω, V ω) = (r ω', V ω')
      rw [Prod.mk.injEq]
      exact ⟨by show low q₀ m k (M ω) = low q₀ m k (M ω'); rw [h], by rw [h_poly_mem_hyp, h_poly_mem_hyp, h]⟩
  have h_mem_hyp_3566 := (CombinatoricsGraphVarNs.convex_measure_eq_lem_2958 (W := w.A.toConvexMeasureNs210) hind.symm (convex_measure_eq_lem_3042 h_finrank_lt_hyp_32) (convex_measure_eq_lem_6708 h_finrank_lt_hyp_32)
    (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 h_subset_hyp_122) h_step_hyp_30046) (J.fix L₀ h_step_hyp_34388) 1 1).1
  simp only [one_smul, NNReal.coe_one, one_mul] at h_mem_hyp_3566
  rw [convex_measure_eq_lem_5852 h_finrank_lt_hyp_32] at h_mem_hyp_3566
  have h5 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 M) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 r ⊞₂ J.Y L₀) =
      H r + tensorLiouvilleDef_126 (J.Y L₀) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) := by
    rw [h_le_hyp_9956, convex_measure_eq_lem_500 (J.Y L₀)]
    linarith [h_mem_hyp_3566]
  have hmono := ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_le_of_zmod_lem_90 w J J' hle h_step_hyp_34388 h_subset_hyp_122 val_fld_5230
  have hf : tensorLiouvilleDef_126 (J'.Y L₀) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ≤ ε₀ := h_step_hyp_22042 L₀ h_step_hyp_34388
  rw [convex_measure_eq_lem_500]
  linarith [(abs_sub_le_iff.mp h3).1]

end ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureDigitsNs
