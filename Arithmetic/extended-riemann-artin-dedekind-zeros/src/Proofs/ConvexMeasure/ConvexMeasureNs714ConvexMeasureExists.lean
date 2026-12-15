module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasureLog
public import Proofs.ConvexMeasure.ConvexMeasureNs1052ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs666ConvexMeasurePrime
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs476ConvexMeasureMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs714

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

def IsConvexMeasureExistsPred158 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q Q₂ : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900 → h * sc.T ^ 2 * Q₂ ≤ Q → h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 →
    Real.log MatrixLinearNs900 ≤ US → 2 * Real.log MatrixLinearNs900 ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → h_step_hyp_43606 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
    ∀ J₂ : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc Q₂ ((convexMeasureDef_86 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
      Le IsZmodZmodEqPred20 (convexMeasureDef_618 h Q R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988)
        ((C * ConvexMeasureNs1482.tendstoDef sc 6 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)))

theorem convex_measure_eq_lem_3678 : IsConvexMeasureExistsPred158 := by
  obtain ⟨c₁, hK1⟩ := ConvexMeasureNs398.convex_measure_prop_of_log_lem_50
  obtain ⟨c₂, hK2⟩ := ConvexMeasureNs398.convex_measure_le_lem_1814
  obtain ⟨h_step_hyp_20200, C₅, h_card_le_hyp_196⟩ := ConvexMeasureNs398.prod_le_of_prime_lem
  refine ⟨max c₁ (max c₂ h_step_hyp_20200), |C₅| + 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q Q₂ _ _ _ R₀ hN hR h_le_hyp_8790 hQ h_lt_hyp_32 h_lt_hyp_1814 h_log_le_hyp_594 deriv_card_coeff_prop_lem h_step_hyp_49532 h_step_hyp_3594
    hY hR₁ hR₂ J J₂
  have hR1 := hR.mono (le_max_left c₁ (max c₂ h_step_hyp_20200))
  have h_le_hyp_668 := hR.mono ((le_max_left c₂ h_step_hyp_20200).trans (le_max_right c₁ (max c₂ h_step_hyp_20200)))
  have h_step_hyp_51218 := hR.mono ((le_max_right c₂ h_step_hyp_20200).trans (le_max_right c₁ (max c₂ h_step_hyp_20200)))
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_exp_le_hyp_48 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := Real.rpow_nonneg (by linarith) _
  have hΘ : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.val_fld_5334
  have h_le_hyp_2382 : 0 ≤ (r : ℝ) * Θ := mul_nonneg (Nat.cast_nonneg _) hΘ
  have hη : 0 ≤ η := hN.val_fld_6058.le
  by_cases prop_fld_1538 : Fintype.card (ArtinGaloisNs1314 Φ β r) = 0
  · haveI : IsEmpty (ArtinGaloisNs1314 Φ β r) := Fintype.card_eq_zero_iff.mp prop_fld_1538
    refine ⟨fun _ => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩, fun A X _ => ?_⟩
    rw [show (fun o => IsZmodZmodEqPred20 (A o) (X o)) = A from funext fun o => Subsingleton.elim _ _, dist_self]
    simp [prop_fld_1538]
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) :=
    Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr prop_fld_1538))
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ val_fld_5822) hR.env.polynomial_rings_le_lem_1844
  have h_mem_hyp_2814 : (1 : ℝ) ≤ h * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 (one_le_pow₀ val_fld_5822)
  have h_le_hyp_3110 : (Q₂ : ℝ) ≤ Q := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h_mem_hyp_2814) hQ
  have h_step_hyp_34450 : 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q := hY.trans (mul_le_mul_of_nonneg_left h_le_hyp_3110 sc.core_arithmetic_lt_lem_244.le)
  have hS : ConvexMeasureNs398.CoreArithmeticNs3722 β r sc h_step_hyp_43606 US MatrixLinearNs900 Q := ⟨h_le_hyp_8790, h_lt_hyp_32, h_lt_hyp_1814, h_log_le_hyp_594, h_step_hyp_34450⟩
  obtain ⟨val_fld_1388, h_step_hyp_40812⟩ := hK1 hN hR1 h_lt_hyp_32 h_lt_hyp_1814 J
  have hB := hK2 hN h_le_hyp_668 hS hR₁ hR₂ J val_fld_1388 h_step_hyp_40812
  have hL := fun α => h_card_le_hyp_196 hN h_step_hyp_51218 hS hQ deriv_card_coeff_prop_lem h_step_hyp_49532 h_step_hyp_3594 hY val_fld_1388 J₂ α
  have hc := PolynomialRingsNs52.convex_measure_eq_lem_4032 (PolynomialRingsNs52.convex_measure_eq_lem_6596 (PolynomialRingsNs52.sqrt_sum_eq_lem hL)
    (PolynomialRingsNs52.convex_measure_eq_lem_4216 (ConvexMeasureNs398.convexMeasureDef_834 β r Φ Q₂))) (ConvexMeasureNs398.convexMeasureDef_834 β r Φ Q)
  have hc' : Le IsZmodZmodEqPred20 (PolynomialRingsNs52.tensorLiouvilleDef_10 (ConvexMeasureNs398.convexMeasureDef_834 β r Φ Q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 (ConvexMeasureNs398.convexMeasureDef_834 β r Φ Q))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs398.core_arithmetic_eq_lem_17920 h η β r k₀ Q val_fld_1388 α))
      (PolynomialRingsNs52.tensorLiouvilleDef_10 (ConvexMeasureNs398.convexMeasureDef_834 β r Φ Q₂) (PolynomialRingsNs52.convex_measure_eq_lem_4216 (ConvexMeasureNs398.convexMeasureDef_834 β r Φ Q₂))
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.coreArithmeticDef_34 fun b : Unit × Fin (convexMeasureDef_68 β r + 1) => (J₂ (α, b.2)).toArtinGaloisNs814.toConvexMeasureNs1988)) _ := hc
  have hn1 : MatrixLinearExpansionNs (PolynomialRingsNs52.tensorLiouvilleDef_10 (ConvexMeasureNs398.convexMeasureDef_834 β r Φ Q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 (ConvexMeasureNs398.convexMeasureDef_834 β r Φ Q))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs398.core_arithmetic_eq_lem_17920 h η β r k₀ Q val_fld_1388 α))
      (convexMeasureDef_618 h Q R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)) (ConvexMeasureNs1482.tendstoDef sc 6) := fun X hX => by
    rw [dist_comm]; exact hB X hX
  have hn2 : MatrixLinearExpansionNs (PolynomialRingsNs52.tensorLiouvilleDef_10 (ConvexMeasureNs398.convexMeasureDef_834 β r Φ Q₂) (PolynomialRingsNs52.convex_measure_eq_lem_4216 (ConvexMeasureNs398.convexMeasureDef_834 β r Φ Q₂))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.coreArithmeticDef_34 fun b : Unit × Fin (convexMeasureDef_68 β r + 1) => (J₂ (α, b.2)).toArtinGaloisNs814.toConvexMeasureNs1988))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988) 0 := fun X hX => by
    rw [dist_comm]
    exact Full.ConvexMeasureNs476.convex_measure_eq_of_zmod_lem_132 (q := fun _ : ArtinGaloisNs1314 Φ β r => Q₂) (fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988) X hX
  have hfin := PolynomialRingsNs52.convex_measure_prop_lem_1752 (PolynomialRingsNs52.convex_measure_prop_lem_472 hc' hn1) hn2
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hfin ?_
  set h_step_hyp_58424 : ℝ := C₅ * ConvexMeasureNs1482.tendstoDef sc 6 + C₅ * η * Real.sqrt (r * Θ * (convexMeasureDef_68 β r + 1)) with h_step_hyp_21512
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN'
  have hMN : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) = (N : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) := by
    simp only [hN', Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hsum : Real.sqrt (∑ _α : Φ × Fin (r + 1), h_step_hyp_58424 ^ 2) = Real.sqrt N * |h_step_hyp_58424| := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs]
  rw [hsum]
  have hu1 : (1 : ℝ) ≤ Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) :=
    Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (convexMeasureDef_68 β r)]))
  have hsq : Real.sqrt (r * Θ * (convexMeasureDef_68 β r + 1)) = Real.sqrt (r * Θ) * Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) :=
    Real.sqrt_mul h_le_hyp_2382 _
  have h_step_hyp_40234 : Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) = Real.sqrt N * Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) := by
    rw [hMN, Real.sqrt_mul (Nat.cast_nonneg _)]
  have core_arithmetic_le_lem_1142 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hNM : Real.sqrt N ≤ Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
    rw [h_step_hyp_40234]; exact le_mul_of_one_le_right core_arithmetic_le_lem_1142 hu1
  have ha0 : 0 ≤ Real.sqrt ((r : ℝ) * Θ) := Real.sqrt_nonneg _
  have habs : |h_step_hyp_58424| ≤ |C₅| * ConvexMeasureNs1482.tendstoDef sc 6 + |C₅| * (η * (Real.sqrt (r * Θ) * Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1))) := by
    have hpos : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 + η * (Real.sqrt (r * Θ) * Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1)) := by positivity
    have : h_step_hyp_58424 = C₅ * (ConvexMeasureNs1482.tendstoDef sc 6 + η * (Real.sqrt (r * Θ) * Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1))) := by
      rw [h_step_hyp_21512, hsq]; ring
    rw [this, abs_mul, abs_of_nonneg hpos, mul_add]
  have f1 := mul_le_mul_of_nonneg_left habs core_arithmetic_le_lem_1142
  have f2 : Real.sqrt N * (|C₅| * ConvexMeasureNs1482.tendstoDef sc 6) ≤ Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) * (|C₅| * ConvexMeasureNs1482.tendstoDef sc 6) :=
    mul_le_mul_of_nonneg_right hNM (mul_nonneg (abs_nonneg _) h_exp_le_hyp_48)
  have linear_recurrence_eq_lem_228 : Real.sqrt N * (|C₅| * (η * (Real.sqrt (r * Θ) * Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1)))) =
      |C₅| * η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
    rw [h_step_hyp_40234]; ring
  have linear_recurrence_eq_lem_836 : ConvexMeasureNs1482.tendstoDef sc 6 ≤ ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := le_mul_of_one_le_right h_exp_le_hyp_48 hM1
  have linear_recurrence_eq_lem_360 : 0 ≤ η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by positivity
  have linear_recurrence_iff_lem_14 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by positivity
  nlinarith [f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, abs_nonneg C₅]

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs714
