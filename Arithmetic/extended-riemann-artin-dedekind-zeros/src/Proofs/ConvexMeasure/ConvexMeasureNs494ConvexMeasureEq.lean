module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasureLog
public import Proofs.ConvexMeasure.ConvexMeasureNs1052ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs322ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs494

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

theorem convex_measure_eq_zero_lem_270 {T : ℝ} (hT : 0 ≤ T) (a : ℝ) : (T ^ a) ^ 2 = T ^ (2 * a) := by
  rw [← Real.rpow_natCast (T ^ a) 2, ← Real.rpow_mul hT]
  congr 1
  push_cast
  ring

theorem convex_measure_le_lem_978 {T L : ℝ} (hT : 1 ≤ T) (h_le_hyp_4022 : 0 ≤ L) (hL : 2 * L ≤ T ^ (1 / 1000 : ℝ)) :
    (T ^ (-((1 / 3 : ℝ) ^ 6))) ^ 2 * L ≤ (T ^ (-((1 / 3 : ℝ) ^ 7))) ^ 2 := by
  have val_fld_2864 : 0 < T := lt_of_lt_of_le one_pos hT
  rw [convex_measure_eq_zero_lem_270 val_fld_2864.le, convex_measure_eq_zero_lem_270 val_fld_2864.le]
  have hL' : L ≤ T ^ (1 / 1000 : ℝ) := by
    have := Real.rpow_nonneg val_fld_2864.le (1 / 1000 : ℝ)
    linarith
  calc T ^ (2 * -((1 / 3 : ℝ) ^ 6)) * L ≤ T ^ (2 * -((1 / 3 : ℝ) ^ 6)) * T ^ (1 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_left hL' (Real.rpow_nonneg val_fld_2864.le _)
    _ = T ^ (2 * -((1 / 3 : ℝ) ^ 6) + 1 / 1000) := (Real.rpow_add val_fld_2864 _ _).symm
    _ ≤ T ^ (2 * -((1 / 3 : ℝ) ^ 7)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

def IsConvexMeasureExistsPred78 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q artinGaloisDef_686 : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] [NeZero artinGaloisDef_686] {R₀ : ℕ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900 → sc.T ^ C * artinGaloisDef_686 ≤ Q → zc ≤ Real.log artinGaloisDef_686 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 → Real.log MatrixLinearNs900 ≤ US → 2 * Real.log MatrixLinearNs900 ≤ sc.T ^ (1 / 1000 : ℝ) → h_step_hyp_43606 ≤ Real.log Q →
    convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
      ∀ (B' : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) (Z : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686),
        MatrixLinearNs1134 (fun o => (B' o, Z o)) →
          tensorLiouvilleDef_126 ((convexMeasureDef_618 h Q R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))
                   (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤
            C * ConvexMeasureNs1482.tendstoDef sc 7 * (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ)

theorem convex_measure_eq_lem_7188 : IsConvexMeasureExistsPred78 := by
  classical
  obtain ⟨c₁, hK1⟩ := ConvexMeasureNs398.convex_measure_prop_of_log_lem_50
  obtain ⟨c₂, hK2⟩ := ConvexMeasureNs398.convex_measure_le_lem_1814
  obtain ⟨c₃, C₃, h_mvpoly_poly_eq_hyp_2⟩ := ConvexMeasureNs398.log_le_lem_762
  refine ⟨max c₁ (max c₂ c₃), max C₃ 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q artinGaloisDef_686 _ _ _ R₀ hN hR h_le_hyp_8790 h_step_hyp_5396 deriv_card_coeff_prop_lem hY h_lt_hyp_32 h_lt_hyp_1814 h_log_le_hyp_594 h_le_hyp_12914
    hR₁ hR₂ J B' Z hu
  have hR1 := hR.mono (le_max_left c₁ (max c₂ c₃))
  have h_le_hyp_668 := hR.mono ((le_max_left c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have h_le_hyp_13582 := hR.mono ((le_max_right c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hS : ConvexMeasureNs398.CoreArithmeticNs3722 β r sc h_step_hyp_43606 US MatrixLinearNs900 Q := ⟨h_le_hyp_8790, h_lt_hyp_32, h_lt_hyp_1814, h_log_le_hyp_594, hY⟩
  have h_le_hyp_10668 : sc.T ^ C₃ * artinGaloisDef_686 ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (le_max_left _ _))
      (Nat.cast_nonneg _)) h_step_hyp_5396
  obtain ⟨val_fld_1388, h_step_hyp_40812⟩ := hK1 hN hR1 h_lt_hyp_32 h_lt_hyp_1814 J
  have hB := hK2 hN h_le_hyp_668 hS hR₁ hR₂ J val_fld_1388 h_step_hyp_40812
  set sQ := ConvexMeasureNs398.convexMeasureDef_834 β r Φ Q with h_le_hyp_532
  set sq := ConvexMeasureNs398.convexMeasureDef_834 β r Φ artinGaloisDef_686 with hsq
  have hpi : MatrixLinearNs1134 (fun o (α : Φ × Fin (r + 1)) => (sQ (B' o) α, sq (Z o) α)) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 ((sQ.prodCongr sq).trans
      (Equiv.arrowProdEquivProdArrow (Φ × Fin (r + 1)) (fun _ => CoreArithmeticNs2200.Box fun _ : Unit × Fin (convexMeasureDef_68 β r + 1) => Q)
        (fun _ => CoreArithmeticNs2200.Box fun _ : Unit × Fin (convexMeasureDef_68 β r + 1) => artinGaloisDef_686)).symm)) _ hu
  obtain ⟨h_nat_deg_hyp_74, hind⟩ := (convex_measure_iff_lem_316 (E := fun α o => (sQ (B' o) α, sq (Z o) α))).1 hpi
  obtain ⟨hB', -, -⟩ := convex_measure_iff_lem_102.1 hu
  have hsB : MatrixLinearNs1134 fun o => sQ (B' o) := PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 sQ) _ hB'
  obtain ⟨h_step_hyp_30050, h_step_hyp_39024⟩ := (convex_measure_iff_lem_316 (E := fun α o => sQ (B' o) α)).1 hsB
  have hX : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (B' o) (Z o) := PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs34.convex_measure_eq_lem_6780 _ hu
  set F := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B' with hF
  have h_eq_hyp_8116 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => sQ (B' o)) = F := by
    have hk : Setoid.ker (fun o => sQ (B' o)) = Setoid.ker B' :=
      Setoid.ext fun a b => by
        show sQ (B' a) = sQ (B' b) ↔ B' a = B' b
        exact sQ.injective.eq_iff
    rw [hF]
    unfold IsMvpolyPolyIdealEqZeroPred12
    rw [hk]
  have hFf : core_arithmetic_prop_lem_1546 Finset.univ (fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => sQ (B' o) α)) = F := by
    rw [AnalyticZeroFree.artin_galois_eq_lem_10080 w.A h_step_hyp_39024 fun α => (h_step_hyp_30050 α).1]
    exact h_eq_hyp_8116
  set x : Φ × Fin (r + 1) → w.A.M.F := fun α =>
    (ConvexMeasureNs398.core_arithmetic_eq_lem_17920 h η β r k₀ Q val_fld_1388 α).Y fun o => IsZmodZmodEqPred20 (sQ (B' o) α) (sq (Z o) α) with hx
  set f : Φ × Fin (r + 1) → w.A.M.F := fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => sQ (B' o) α) with hf
  have hxc : ∀ α, x α ∈ absDef_476 w.A (fun o => (sQ (B' o) α, sq (Z o) α)) := fun α => by
    have h_step_hyp_40784 : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (sQ (B' o) α) (sq (Z o) α) :=
      PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs34.convex_measure_eq_lem_6780 _ (h_nat_deg_hyp_74 α)
    exact ⟨((ConvexMeasureNs398.core_arithmetic_eq_lem_17920 h η β r k₀ Q val_fld_1388 α).fix _ h_step_hyp_40784).mono
        (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (fun o => (sQ (B' o) α, sq (Z o) α)) fun p => IsZmodZmodEqPred20 p.1 p.2),
      (ConvexMeasureNs398.core_arithmetic_eq_lem_17920 h η β r k₀ Q val_fld_1388 α).mean _ h_step_hyp_40784⟩
  have hfc : ∀ α, f α ∈ absDef_476 w.A (fun o => (sQ (B' o) α, sq (Z o) α)) := fun α =>
    ⟨(convex_measure_eq_lem_6708 (h_step_hyp_30050 α).1).mono (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (fun o => (sQ (B' o) α, sq (Z o) α)) Prod.fst),
      PolynomialRingsNs52.convex_measure_eq_zero_lem_636 _ (h_step_hyp_30050 α).1⟩
  have hsplit : tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ x) F = ∑ α, tensorLiouvilleDef_126 (x α) (f α) := by
    rw [← hFf]
    exact ConvexMeasureNs1482.ConvexMeasureNs1524.sum_eq_lem_1202 hind hxc hfc
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN'
  set M : ℕ := Fintype.card (ArtinGaloisNs1314 Φ β r) with hM
  have h_eq_hyp_7116 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 7 := Real.rpow_nonneg (by linarith) _
  have h_exp_le_hyp_48 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := Real.rpow_nonneg (by linarith) _
  have h_eq_hyp_4536 : tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ x) F ≤ N * ConvexMeasureNs1482.tendstoDef sc 7 := by
    rw [hsplit]
    calc ∑ α, tensorLiouvilleDef_126 (x α) (f α) ≤ ∑ _α : Φ × Fin (r + 1), ConvexMeasureNs1482.tendstoDef sc 7 :=
          Finset.sum_le_sum fun α _ => h_mvpoly_poly_eq_hyp_2 hN h_le_hyp_13582 hS h_le_hyp_12914 h_le_hyp_10668 deriv_card_coeff_prop_lem val_fld_1388 α (fun o => sQ (B' o) α)
            (fun o => sq (Z o) α) (h_nat_deg_hyp_74 α)
      _ = N * ConvexMeasureNs1482.tendstoDef sc 7 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG : (PolynomialRingsNs52.tensorLiouvilleDef_10 (ConvexMeasureNs398.convexMeasureDef_834 β r Φ Q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 (ConvexMeasureNs398.convexMeasureDef_834 β r Φ Q))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs398.core_arithmetic_eq_lem_17920 h η β r k₀ Q val_fld_1388 α)).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) = core_arithmetic_prop_lem_1546 Finset.univ x := rfl
  have hd := hB _ hX
  rw [hG] at hd
  have habs := abs_le.1 (CoreArithmeticNs3666.abs_le_lem_896 F
    ((convexMeasureDef_618 h Q R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))
    (core_arithmetic_prop_lem_1546 Finset.univ x))
  rw [convex_measure_eq_lem_500 F, convex_measure_eq_lem_500 F] at habs
  have h_lt_hyp_742 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have h_step_hyp_40362 : norm_integral_eq_of_measurable_lem F ^ 2 = (M : ℝ) * Real.log Q := by
    rw [hF, convex_measure_eq_lem_5852 (W := w.A.toConvexMeasureNs210) hB'.1, MatrixLinearNs1134.H hB', Fintype.card_pi]
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ]
    rw [Nat.cast_pow, Real.log_pow]
  have h_le_hyp_11248 : (Q : ℝ) ≤ MatrixLinearNs900 := by
    have a := one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := convexMeasureDef_68 β r)
    have b : (1 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (convexMeasureDef_68 β r) : (0 : ℝ) ≤ _)]
    have c := one_le_pow₀ val_fld_5822 (n := 10)
    exact le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) c)) h_le_hyp_8790
  have h_le_hyp_4022 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have hL : 2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by linarith [Real.log_le_log h_lt_hyp_742 h_le_hyp_11248]) h_log_le_hyp_594
  have hnum := convex_measure_le_lem_978 val_fld_5822 h_le_hyp_4022 hL
  have hM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ M := by exact_mod_cast h0
      nlinarith
  have h_step_hyp_16176 : ConvexMeasureNs1482.tendstoDef sc 6 * norm_integral_eq_of_measurable_lem F ≤ ConvexMeasureNs1482.tendstoDef sc 7 * M := by
    have ha : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 * norm_integral_eq_of_measurable_lem F := mul_nonneg h_exp_le_hyp_48 (convex_measure_eq_zero_lem_728 _)
    have hb : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 7 * M := mul_nonneg h_eq_hyp_7116 (Nat.cast_nonneg _)
    refine (pow_le_pow_iff_left₀ ha hb two_ne_zero).1 ?_
    rw [mul_pow, h_step_hyp_40362, mul_pow]
    have h7 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 7 ^ 2 := sq_nonneg _
    calc ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * ((M : ℝ) * Real.log Q) = (M : ℝ) * (ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * Real.log Q) := by ring
      _ ≤ (M : ℝ) * ConvexMeasureNs1482.tendstoDef sc 7 ^ 2 := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg _)
      _ ≤ ConvexMeasureNs1482.tendstoDef sc 7 ^ 2 * (M : ℝ) ^ 2 := by nlinarith
  have hNM : (N : ℝ) ≤ M := by
    have : N ≤ M := by
      simp only [hN', hM, Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact_mod_cast this
  have hdn : norm_integral_eq_of_measurable_lem F * dist ((convexMeasureDef_618 h Q R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))
      (core_arithmetic_prop_lem_1546 Finset.univ x) ≤ ConvexMeasureNs1482.tendstoDef sc 6 * norm_integral_eq_of_measurable_lem F := by
    rw [mul_comm (ConvexMeasureNs1482.tendstoDef sc 6)]
    exact mul_le_mul_of_nonneg_left hd (convex_measure_eq_zero_lem_728 _)
  have hC : 2 * (ConvexMeasureNs1482.tendstoDef sc 7 * M) ≤ max C₃ 2 * ConvexMeasureNs1482.tendstoDef sc 7 * M := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg h_eq_hyp_7116 (Nat.cast_nonneg _))
  have hNe : (N : ℝ) * ConvexMeasureNs1482.tendstoDef sc 7 ≤ ConvexMeasureNs1482.tendstoDef sc 7 * M := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hNM h_eq_hyp_7116
  linarith [habs.2]

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs494
