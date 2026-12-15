module

public import Proofs.ArtinGalois.ArtinGaloisNs2488ArtinGaloisExists
public import Proofs.ArtinGalois.ArtinGaloisNs2780ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs3024ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1480SumEqPrime
public import Proofs.ArtinGalois.ArtinGaloisNs1282ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1890CardZmodEq
public import Proofs.ArtinGalois.QuantitativeAbsLeZmodPart2
public import Proofs.ArtinGalois.ArtinGaloisNs1880ConvexMeasureMem

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs820
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs36 AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
  PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}
  (R : ArtinGaloisNs36 w sc c B)

theorem convex_measure_prop_of_matrix_sum_lem {m Q : ℕ} [NeZero Q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m Q) (P : Nat.Primes)
    (hP : P ∈ sc.ω.S) :
    (Fintype.card w.D : ℝ) * (((P : ℕ) ^ m : ℕ) : ℝ) / Q ≤ sc.τ / 4 ∧ (P : ℕ) ^ m ≤ Q := by
  obtain ⟨h_card_hyp_30, hIn, -⟩ := ArtinGaloisNs2488.core_arithmetic_eq_lem_24 ha
  obtain ⟨-, -, g, ⟨⟨⟨-, h_mem_hyp_2884⟩, ⟨-, -, h_step_hyp_55652, hlo, -⟩⟩, -, -, prop_fld_2202⟩, -, -⟩ := ha
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hT := sc.artin_galois_le_lem_1846
  have hτ := sc.core_arithmetic_lt_lem_244
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_mem_hyp_3552 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_le_hyp_10306 : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_mem_hyp_3552 (by omega)).trans hlo
  have h_le_hyp_15048 : 0 < sc.lo := by linarith
  have h_mem_hyp_2608 : 0 ≤ sc.Y := hP0.trans h_step_hyp_49020
  have h_step_hyp_1450 : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 h_step_hyp_49020 m
  have h_eq_hyp_1520 : ((P : ℕ) ^ m : ℕ) ≤ Q := by
    have h1 : (P : ℝ) ^ m ≤ Q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := by
        have h_le_hyp_3136 : 1 ≤ sc.lo := by linarith
        nlinarith [pow_nonneg h_mem_hyp_2608 m]
      linarith [hq.1]
    exact_mod_cast h1
  refine ⟨?_, h_eq_hyp_1520⟩
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have h_le_hyp_1674 : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.artinGaloisDef_1328 25 with h | h
    · linarith
    · have h2 : w.artinGaloisDef_1328 ^ 2 ≤ w.artinGaloisDef_1328 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_le_hyp_1534 : sc.Y ^ m * sc.lo ≤ Q := hq.1
  push_cast
  rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
  have h_val_hyp_2 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right h_mem_hyp_2884 (by linarith : (0 : ℝ) ≤ g.β)
    rwa [inv_mul_cancel₀ (by linarith)] at this
  have h_eq_hyp_322 : 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo := by
    have : sc.T ≤ sc.τ * (g.β * sc.T) := by nlinarith
    nlinarith
  have h_le_hyp_13416 : 0 ≤ sc.Y ^ m := pow_nonneg h_mem_hyp_2608 m
  calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
        mul_le_mul_of_nonneg_left h_step_hyp_1450 (by linarith)
    _ ≤ sc.τ / 4 * (sc.Y ^ m * sc.lo) := by nlinarith
    _ ≤ sc.τ / 4 * Q := mul_le_mul_of_nonneg_left h_le_hyp_1534 (by linarith)

theorem abs_le_lem_1800 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (norm_le_lem_26 : 2 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a)
    (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    |tensorLiouvilleDef_126 (R.matrix_linear_exists_lem_470 a q X) (IsMvpolyPolyIdealEqZeroPred12 w.W X) - sumDef_566 m a| ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨h_card_hyp_30, hIn, hn⟩ := ArtinGaloisNs2488.core_arithmetic_eq_lem_24 ha
  obtain ⟨h_sum_hyp_174, hsupp, -⟩ := ArtinGaloisNs2780.card_ne_zero_lem_40 norm_le_lem_26 ha
  have h_le_hyp_1674 := ArtinGaloisNs2780.card_le_lem_578 ha
  have h_eq_hyp_4280 := ArtinGaloisNs2780.card_le_lem_448 R hc norm_le_lem_26 ha hq hX
  obtain ⟨-, h_step_hyp_29688, val_fld_4070⟩ := ArtinGaloisNs2488.artin_galois_eq_lem_8284 R ha hq hX
  set x := R.matrix_linear_exists_lem_470 a q X with h_step_hyp_6264
  have h_eq_hyp_1068 : w.ConvexMeasureNs14 x sc.G sc.G sc.e := h_step_hyp_29688
  have hN : sc.ω.ConvexMeasureNs2124 (1 / 10) fun P => ∀ E : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n),
      w.IsPrimeZmodPropPred2 P (CoreArithmeticNs3364.depth sc m).n sc.τ E (fun _ => w.artinGaloisDef_1058 1 X) →
        dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P (CoreArithmeticNs3364.depth sc m).n (fun i => a i.2) E) ≤ sc.e := val_fld_4070
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), ConvexMeasureNs1910 (CoreArithmeticNs3364.depth sc m).n (a i.2) := fun i => by
    rw [hn]; exact h_sum_hyp_174 i.2
  have h_mem_hyp_3686 : ∀ P ∈ sc.ω.S, ∀ [Fact (P : ℕ).Prime],
      ∑ i : Unit × (L ≃ₐ[ℚ] L), AnalyticZeroFree.Cone.mass_2 (P : ℕ) (CoreArithmeticNs3364.depth sc m).n (a i.2) = sumDef_566 m a := by
    intro P hP _
    rw [ArtinGaloisNs2780.card_sum_eq_lem_16 (fun τ => AnalyticZeroFree.Cone.mass_2 (P : ℕ) (CoreArithmeticNs3364.depth sc m).n (a τ))]
    unfold sumDef_566
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hn]
    exact convex_measure_eq_of_measurable_prime_lem_4 w.matrix_linear_mem_lem_64 P (h_sum_hyp_174 τ).1 (hsupp τ) (sc.computable_exists_lem_38 P hP).1
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have he := sc.polynomial_rings_lt_lem_40
  have he1 := sc.tot_deg_le_lem_36
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_ideal_eq_hyp_18 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ val_fld_2864] at he1
  have h_le_hyp_7704 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ val_fld_2864 (by norm_num)]; linarith)
  have h_lt_hyp_1600 : sc.e ≤ 1 := by linarith
  have hτ := sc.core_arithmetic_lt_lem_244
  have h_le_hyp_3706 := sc.prop_fld_2020
  have h_step_hyp_17010 : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ val_fld_2864]; linarith
  have h_step_hyp_51420 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) h_step_hyp_17010 4
  have h_log_hyp_70 : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T := hq.2
  have hcard : Real.log (Fintype.card (convexMeasureDef_696 w.D q)) ≤ sc.T := by
    rw [w.card_le_lem_32]; push_cast; rw [Real.log_pow]; exact h_log_hyp_70
  have h_mem_hyp_4016 : ∀ P ∈ sc.ω.S, (∀ E : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n),
      w.IsPrimeZmodPropPred2 P (CoreArithmeticNs3364.depth sc m).n sc.τ E (fun _ => w.artinGaloisDef_1058 1 X) →
        dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P (CoreArithmeticNs3364.depth sc m).n (fun i => a i.2) E) ≤ sc.e) →
      ∃ E : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n),
        dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P (CoreArithmeticNs3364.depth sc m).n (fun i => a i.2) E) ≤ sc.e ∧
        |tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P (CoreArithmeticNs3364.depth sc m).n (fun i => a i.2) E) - sumDef_566 m a| ≤
          (norm_integral_eq_of_measurable_lem x + sc.e) * (4 * sc.e / sc.T) := by
    intro P hP hQ
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    haveI : NeZero ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
    have h_coeff_eq_hyp_48 := convex_measure_prop_of_matrix_sum_lem hc ha hq P hP
    have hm' : (P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n ≤ q := by rw [hn]; exact h_coeff_eq_hyp_48.2
    have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n : ℕ) : ℝ) / q ≤ sc.τ / 4 := by
      rw [hn]; exact h_coeff_eq_hyp_48.1
    obtain ⟨Θ, _, _, E, polyPrimeDef_2, dec, hinj, h_le_hyp_1350, h_ideal_hyp_78, h_step_hyp_37514⟩ := ArtinGaloisNs3024.InjCardZmodStruct w hSp hX hm'
    have h1 := hQ E (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1880.artin_galois_prop_of_prime_zmod_lem_10 w h_ideal_hyp_78 (hε.trans (by linarith)))
    refine ⟨E, h1, ?_⟩
    classical
    have h_step_hyp_8962 := ArtinGaloisNs1480.sum_eq_of_prime_zmod_lem_6 w P (sc.ω.prop_fld_2172 P hP) hA h_le_hyp_1350
    rw [h_mem_hyp_3686 P hP, ← artin_galois_eq_of_inj_lem_62 (w.A.res P) dec hinj (fun o i => E i o) polyPrimeDef_2] at h_step_hyp_8962
    have h_step_hyp_18210 : Loc (fun o => dec ((fun i => E i o), polyPrimeDef_2 o)) := h_le_hyp_1350.1.comp dec
    have hε0 : 0 ≤ (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n : ℕ) : ℝ) / q := by positivity
    have h_card_le_hyp_362 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n : ℕ) : ℝ) / q ≤ (sc.e / sc.T) ^ 4 := by
      linarith
    have hε2 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n : ℕ) : ℝ) / q ≤ 1 / 2 := by
      have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
      linarith
    have h_ne_zero_hyp_1272 := convex_measure_le_of_log_card_lem_4 (w.A.res P) hX.1 h_step_hyp_18210 h_step_hyp_37514 hε2 hcard
    have matrix_eq_lem_1888 := convex_measure_le_lem_2466 hT he he1 hε0 h_card_le_hyp_362
    obtain ⟨cc, hcc⟩ : ∃ cc : (w.A.res P).M.F, cc = w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P (CoreArithmeticNs3364.depth sc m).n (fun i => a i.2) E :=
      ⟨_, rfl⟩
    rw [← hcc]
    rw [← hcc] at h_step_hyp_8962 h1
    have hnc : norm_integral_eq_of_measurable_lem cc ≤ norm_integral_eq_of_measurable_lem x + sc.e := by
      have h_eq_hyp_6180 := dist_triangle cc (w.zmodZmodDef P x) 0
      have h_eq_hyp_8490 : dist cc (w.zmodZmodDef P x) ≤ sc.e := (dist_comm _ _).le.trans h1
      have hr : dist (w.zmodZmodDef P x) 0 = norm_integral_eq_of_measurable_lem x := (w.artin_galois_eq_lem_10470 hSp x).2
      calc norm_integral_eq_of_measurable_lem cc = dist cc 0 := rfl
        _ ≤ dist cc (w.zmodZmodDef P x) + dist (w.zmodZmodDef P x) 0 := h_eq_hyp_6180
        _ ≤ sc.e + norm_integral_eq_of_measurable_lem x := add_le_add h_eq_hyp_8490 hr.le
        _ = norm_integral_eq_of_measurable_lem x + sc.e := add_comm _ _
    have habs := PlacedTensorLiouville.CoreArithmeticNs3666.abs_le_lem_896 cc (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) fun o => dec ((fun i => E i o), polyPrimeDef_2 o))
    rw [convex_measure_eq_lem_500 cc, convex_measure_eq_lem_500 cc, h_step_hyp_8962] at habs
    have hdist : dist (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) fun o => dec ((fun i => E i o), polyPrimeDef_2 o)) ≤
        4 * sc.e / sc.T := by
      calc _ ≤ _ := h_ne_zero_hyp_1272
        _ ≤ 2 * (2 * sc.e / sc.T) := by linarith
        _ = 4 * sc.e / sc.T := by ring
    have h_step_hyp_12108 : 0 ≤ norm_integral_eq_of_measurable_lem x + sc.e := by have := convex_measure_eq_zero_lem_728 x; linarith
    calc _ ≤ norm_integral_eq_of_measurable_lem cc * dist (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) fun o => dec ((fun i => E i o), polyPrimeDef_2 o)) := habs
      _ ≤ (norm_integral_eq_of_measurable_lem x + sc.e) * (4 * sc.e / sc.T) := mul_le_mul hnc hdist dist_nonneg h_step_hyp_12108
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt val_fld_2864.le
  have h_ne_zero_hyp_1336 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_sum_hyp_338 : 1 ≤ √sc.T := by linarith
  have h_le_hyp_11436 : √sc.T ≤ sc.T / 10 := by nlinarith only [hsq, h_ne_zero_hyp_1336]
  have hH : H X = (Fintype.card w.D : ℝ) * Real.log q := by
    rw [MatrixLinearNs1134.H hX, w.card_le_lem_32, Nat.cast_pow, Real.log_pow]
  have val_fld_2760 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [convex_measure_eq_lem_5852 hX.1, hH]
  have h_log_le_hyp_608 : 0 ≤ (Fintype.card w.D : ℝ) * Real.log q := by rw [← val_fld_2760]; positivity
  have h_ne_zero_hyp_1368 : 0 ≤ norm_integral_eq_of_measurable_lem x := convex_measure_eq_zero_lem_728 _
  have hA : norm_integral_eq_of_measurable_lem x ≤ sc.T := by
    by_contra hlt
    push_neg at hlt
    nlinarith only [h_eq_hyp_4280, mul_le_mul_of_nonneg_right h_le_hyp_1674 val_fld_2864.le, mul_self_lt_mul_self val_fld_2864.le hlt]
  have prop_fld_1538 : 0 ≤ sumDef_566 m a := by
    unfold sumDef_566 IsPrimeSumIntegralNeZeroPred
    refine Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun k _ =>
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have h_le_hyp_11180 : (norm_integral_eq_of_measurable_lem x + sc.e) * (4 * sc.e / sc.T) ≤ 5 * sc.e := by
    have h1 : (norm_integral_eq_of_measurable_lem x + sc.e) * (4 * sc.e / sc.T) ≤ (sc.T + 1) * (4 * sc.e / sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (sc.T + 1) * (4 * sc.e / sc.T) ≤ 5 * sc.e := by
      rw [mul_div_assoc', div_le_iff₀ val_fld_2864]; nlinarith only [he, hT]
    linarith
  obtain ⟨P, hP, hQ⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists _ hN (by norm_num)
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
  obtain ⟨E, h1, hE⟩ := h_mem_hyp_4016 P hP hQ
  have h_step_hyp_52382 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [convex_measure_eq_lem_5852 hX.1, hH]
  have h_step_hyp_23358 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [h_step_hyp_52382]; exact h_log_hyp_70))
  have h_step_hyp_26672 : tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 w.W X) ≤ tensorLiouvilleDef_126 (w.zmodZmodDef P x) (w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W X)) := by
    rw [w.artin_galois_eq_of_prime_lem_52 hSp, w.artin_galois_eq_of_prime_lem_52 hSp]; exact AnalyticZeroFree.Field.CoreArithmeticNs2216.convex_measure_le_lem_922 _ _ _
  rw [w.artin_galois_eq_lem_9932 hSp hX.1, convex_measure_eq_lem_500 (w.zmodZmodDef P x)] at h_step_hyp_26672
  have matrix_linear_mem_of_ideal_lem_42 := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_le_lem_66 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) (w.zmodZmodDef P x)
    (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P (CoreArithmeticNs3364.depth sc m).n (fun i => a i.2) E)
  have mvpoly_poly_tot_deg_le_lem_206 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) * dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P (CoreArithmeticNs3364.depth sc m).n (fun i => a i.2) E) ≤
      √sc.T * sc.e := mul_le_mul h_step_hyp_23358 h1 dist_nonneg (by positivity)
  have h_eq_hyp_9718 := abs_le.mp hE
  have h_le_hyp_14844 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right h_le_hyp_11436 he.le
  have h_step_hyp_26376 : 40 * sc.T ≤ sc.T ^ 2 := by nlinarith only [hT]
  have hfin : 40 * sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left h_step_hyp_26376 he.le
    linarith
  have h_step_hyp_34224 : sc.e ≤ sc.e * sc.T := by nlinarith only [he, hT]
  have h_step_hyp_19300 : tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 w.W X) ≤ sumDef_566 m a + sc.e * sc.T ^ 2 := by
    linarith only [h_step_hyp_26672, matrix_linear_mem_of_ideal_lem_42, mvpoly_poly_tot_deg_le_lem_206, h_eq_hyp_9718.2, h_le_hyp_11180, h_le_hyp_14844, h_step_hyp_34224, hfin, he]
  have hcone : ∀ P ∈ sc.ω.S, (∀ E : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n),
      w.IsPrimeZmodPropPred2 P (CoreArithmeticNs3364.depth sc m).n sc.τ E (fun _ => w.artinGaloisDef_1058 1 X) →
        dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P (CoreArithmeticNs3364.depth sc m).n (fun i => a i.2) E) ≤ sc.e) →
      dist (w.zmodZmodDef P x) (w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W X)) ≤ sc.e +
        √((norm_integral_eq_of_measurable_lem x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * sumDef_566 m a +
          2 * ((norm_integral_eq_of_measurable_lem x + sc.e) * (4 * sc.e / sc.T))) ∧
      0 ≤ (norm_integral_eq_of_measurable_lem x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * sumDef_566 m a +
          2 * ((norm_integral_eq_of_measurable_lem x + sc.e) * (4 * sc.e / sc.T)) := by
    intro P hP hQ
    have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
    obtain ⟨E, h1, hE⟩ := h_mem_hyp_4016 P hP hQ
    rw [w.artin_galois_eq_lem_9932 hSp hX.1]
    set cc := w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P (CoreArithmeticNs3364.depth sc m).n (fun i => a i.2) E with hcc
    have h_step_hyp_13120 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [convex_measure_eq_lem_5852 hX.1, hH]
    have hnc : norm_integral_eq_of_measurable_lem cc ≤ norm_integral_eq_of_measurable_lem x + sc.e := by
      have h_eq_hyp_6180 := dist_triangle cc (w.zmodZmodDef P x) 0
      have hr : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P x) = norm_integral_eq_of_measurable_lem x := (w.artin_galois_eq_lem_10470 hSp x).2
      have h2 : dist cc (w.zmodZmodDef P x) + dist (w.zmodZmodDef P x) 0 ≤ sc.e + norm_integral_eq_of_measurable_lem x :=
        add_le_add ((dist_comm _ _).trans_le h1) hr.le
      have h3 : norm_integral_eq_of_measurable_lem cc ≤ sc.e + norm_integral_eq_of_measurable_lem x := h_eq_hyp_6180.trans h2
      linarith
    have hc0 := convex_measure_eq_zero_lem_728 cc
    have h_eq_hyp_9718 := abs_le.mp hE
    have hcomm : tensorLiouvilleDef_126 cc (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) = tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) cc := convex_measure_eq_lem_500 _ _
    have h_diff_hyp_96 : dist cc (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) ^ 2 = norm_integral_eq_of_measurable_lem cc ^ 2 + norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) ^ 2 -
        2 * tensorLiouvilleDef_126 cc (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) := abs_le_lem_16 _ _
    have h_le_hyp_7908 : dist cc (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) ^ 2 ≤ (norm_integral_eq_of_measurable_lem x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q -
        2 * sumDef_566 m a + 2 * ((norm_integral_eq_of_measurable_lem x + sc.e) * (4 * sc.e / sc.T)) := by
      rw [h_diff_hyp_96, h_step_hyp_13120, hcomm]
      have := pow_le_pow_left₀ hc0 hnc 2
      linarith [h_eq_hyp_9718.1]
    refine ⟨?_, le_trans (sq_nonneg _) h_le_hyp_7908⟩
    calc dist (w.zmodZmodDef P x) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X)
        ≤ dist (w.zmodZmodDef P x) cc + dist cc (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) := dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 (Real.le_sqrt_of_sq_le h_le_hyp_7908)
  have hM := ConvexMeasureNs10.ConvexMeasureNs2124.mono _ hN le_rfl fun P hP hQ => (hcone P hP hQ).1
  have h_step_hyp_14068 := (hcone P hP hQ).2
  have h_step_hyp_49376 : H X ≤ √sc.T ^ 2 := by rw [hsq, hH]; exact h_log_hyp_70
  have hFa := artin_galois_prop_lem_1498 w hX.1 h_sum_hyp_338 he h_lt_hyp_1600 h_step_hyp_49376
  rw [hsq] at hFa
  have h_step_hyp_32862 : 0 ≤ 10 * sc.T / sc.e := by positivity
  have h_le_hyp_13906 : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith only [hT]
  have h_step_hyp_60940 : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.finrank_card_le_lem_22 h_card_hyp_30
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ w.artinGaloisDef_1328 := le_trans core_arithmetic_exists_lem_828 w.finrank_card_le_lem_22
  have h_step_hyp_34028 := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs586.core_arithmetic_lt_lem_714 (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) (N := √sc.T) hT h_step_hyp_47444 he he1 sc.prop_fld_1558 h_step_hyp_32862 h_le_hyp_13906
    (Real.sqrt_nonneg _) (by linarith only [h_le_hyp_11436, hT]) hc0 h_card_hyp_30 core_arithmetic_exists_lem_828 h_step_hyp_60940 rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_step_hyp_32862, h_lt_hyp_1600]
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_lt_hyp_1600, h_step_hyp_47444, hT]
  have h_lt_hyp_2038 : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_step_hyp_32862, h_step_hyp_47444, hT]
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have key := w.convex_measure_le_lem_442 h_eq_hyp_1068 hFa he hS1 hS2 hK0 sc.ω hIn hM h_step_hyp_34028
  have h_dvd_hyp_98 : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have val_fld_3424 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ val_fld_3424]]
    exact Real.sqrt_sq he.le
  rw [h_dvd_hyp_98, val_fld_2760] at key
  set ρ := (norm_integral_eq_of_measurable_lem x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * sumDef_566 m a +
    2 * ((norm_integral_eq_of_measurable_lem x + sc.e) * (4 * sc.e / sc.T)) with hρ
  have det_eq_lem_132 := Real.sq_sqrt h_step_hyp_14068
  have hs0 := Real.sqrt_nonneg ρ
  have h_le_hyp_7730 : (norm_integral_eq_of_measurable_lem x + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h_eq_hyp_32 : ρ ≤ (2 * sc.T) ^ 2 := by
    rw [hρ]; nlinarith only [h_le_hyp_7730, h_log_hyp_70, prop_fld_1538, h_le_hyp_11180, h_lt_hyp_1600, hT]
  have h_le_hyp_13608 : √ρ ≤ 2 * sc.T := by
    rw [show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_eq_hyp_32
  have matrix_linear_eq_lem_5150 : (sc.e + √ρ + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √ρ ^ 2 + 28 * (√ρ * sc.e) + 196 * (sc.e * sc.e) := by ring
  have h_step_hyp_5602 : √ρ ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + 2 * (norm_integral_eq_of_measurable_lem x * sc.e) + sc.e * sc.e + (Fintype.card w.D : ℝ) * Real.log q -
      2 * sumDef_566 m a + 2 * ((norm_integral_eq_of_measurable_lem x + sc.e) * (4 * sc.e / sc.T)) := by rw [det_eq_lem_132, hρ]; ring
  have hb1 : norm_integral_eq_of_measurable_lem x * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have hb2 : √ρ * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right h_le_hyp_13608 he.le
  have h_step_hyp_38566 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_le_hyp_7704 he.le
  have h_step_hyp_51396 : sumDef_566 m a - sc.e * sc.T ^ 2 ≤ tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 w.W X) := by
    linarith only [key, matrix_linear_eq_lem_5150, h_step_hyp_5602, hb1, hb2, h_step_hyp_38566, h_le_hyp_11180, hfin, h_step_hyp_34224, he]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem artin_galois_le_lem_434 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q)
    {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) {Ω v : ℕ} (h_mem_hyp_2082 : q = Ω * v) (h_step_hyp_61992 : ConvexMeasureNs1540 w sc m Ω) :
    tensorLiouvilleDef_126 (R.matrix_linear_exists_lem_470 a q X) (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => injDef_126 Ω (X o)) ≤ sc.e * sc.T ^ 2 := by
  subst h_mem_hyp_2082
  haveI : NeZero Ω := ⟨left_ne_zero_of_mul (NeZero.ne (Ω * v))⟩
  haveI : NeZero v := ⟨right_ne_zero_of_mul (NeZero.ne (Ω * v))⟩
  obtain ⟨h_card_hyp_30, hIn, hn⟩ := ArtinGaloisNs2488.core_arithmetic_eq_lem_24 ha
  have h_sum_hyp_174 : ∀ τ, ConvexMeasureNs1910 m (a τ) := by
    obtain ⟨-, -, g, -, -, h_mem_hyp_1824⟩ := ha
    exact fun τ => (h_mem_hyp_1824 τ).1
  have hx := ArtinGaloisNs2488.artin_galois_eq_lem_8284 R ha hq hX
  obtain ⟨-, -, hM⟩ := hx
  have hT := sc.artin_galois_le_lem_1846
  have he := sc.polynomial_rings_lt_lem_40
  have val_fld_2864 : 0 < sc.T := by linarith
  obtain ⟨P, hP, hQ⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists _ hM (by norm_num)
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
  have h_step_hyp_8564 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
  haveI : NeZero ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h_coeff_eq_hyp_48 := convex_measure_prop_of_matrix_sum_lem hc ha h_step_hyp_61992 P hP
  obtain ⟨E, hE, h_le_hyp_11556⟩ := ArtinGaloisNs1890.card_zmod_eq_of_prime_lem_2 w hSp (n := (CoreArithmeticNs3364.depth sc m).n) hX
    (by rw [hn]; exact h_coeff_eq_hyp_48.2)
  have h_mem_hyp_1912 : w.IsPrimeZmodPropPred2 P (CoreArithmeticNs3364.depth sc m).n (CoreArithmeticNs3364.depth sc m).τ E (fun _ => w.artinGaloisDef_1058 1 X) :=
    AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1880.artin_galois_prop_of_prime_zmod_lem_10 w hE (by
      show _ ≤ sc.τ
      rw [hn]
      linarith [h_coeff_eq_hyp_48.1, sc.core_arithmetic_lt_lem_244])
  have h1 : dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a (Ω * v) X)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P (CoreArithmeticNs3364.depth sc m).n
      (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E) ≤ sc.e := hQ E h_mem_hyp_1912
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), ConvexMeasureNs1910 (CoreArithmeticNs3364.depth sc m).n (a i.2) := fun i => by
    rw [hn]; exact h_sum_hyp_174 i.2
  letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have witt_subspace_eq_zero_lem_174 := ArtinGaloisNs1282.artin_galois_eq_zero_of_prime_zmod_lem w P h_step_hyp_8564 hA hE.1 h_le_hyp_11556
  have h_integral_hyp_50 : IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => injDef_126 Ω (X o)) =
      IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω => (zmodDef_178 w.D Ω v (X ω)).2) :=
    convex_measure_eq_lem_5488 (fun ω ω' h => funext fun j => by
        rw [← artin_galois_eq_lem_410, ← artin_galois_eq_lem_410, h])
      (fun ω ω' h => funext fun j => Fin.ext (by
        rw [artin_galois_eq_lem_410, artin_galois_eq_lem_410]; exact congrFun h j))
  rw [h_integral_hyp_50]
  obtain ⟨-, hV, hUV⟩ := convex_measure_eq_of_zmod_lem_458 hX
  have h_step_hyp_52250 : Loc fun ω => (zmodDef_178 w.D Ω v (X ω)).2 := hUV.2.1
  have val_fld_2760 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) fun ω => (zmodDef_178 w.D Ω v (X ω)).2) ^ 2 =
      (Fintype.card w.D : ℝ) * Real.log v := by
    rw [convex_measure_eq_lem_5852 h_step_hyp_52250, MatrixLinearNs1134.H hV, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have h_step_hyp_10502 : (Fintype.card w.D : ℝ) * Real.log v ≤ sc.T := by
    have hv1 : (1 : ℝ) ≤ Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Ω)
    have abs_sum_le_lem_246 : (0 : ℝ) < v := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne v)
    have h_le_hyp_120 : (v : ℝ) ≤ ((Ω * v : ℕ) : ℝ) := by push_cast; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log abs_sum_le_lem_246 h_le_hyp_120) (Nat.cast_nonneg _)) hq.2
  have h_le_hyp_6994 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) fun ω => (zmodDef_178 w.D Ω v (X ω)).2) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [val_fld_2760]; exact h_step_hyp_10502))
  have h_sum_hyp_338 : √sc.T ≤ sc.T := by
    have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt val_fld_2864.le
    have : 1 ≤ √sc.T := by rw [Real.one_le_sqrt]; linarith
    nlinarith
  have matrix_linear_mem_of_ideal_lem_42 := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_le_lem_66 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) fun ω => (zmodDef_178 w.D Ω v (X ω)).2)
    (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a (Ω * v) X)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P (CoreArithmeticNs3364.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E)
  have h_step_hyp_26672 : tensorLiouvilleDef_126 (R.matrix_linear_exists_lem_470 a (Ω * v) X) (IsMvpolyPolyIdealEqZeroPred12 w.W fun ω => (zmodDef_178 w.D Ω v (X ω)).2) ≤
      tensorLiouvilleDef_126 (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a (Ω * v) X)) (w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W fun ω => (zmodDef_178 w.D Ω v (X ω)).2)) := by
    rw [w.artin_galois_eq_of_prime_lem_52 hSp, w.artin_galois_eq_of_prime_lem_52 hSp]
    exact AnalyticZeroFree.Field.CoreArithmeticNs2216.convex_measure_le_lem_922 _ _ _
  rw [w.artin_galois_eq_lem_9932 hSp h_step_hyp_52250, convex_measure_eq_lem_500 (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a (Ω * v) X))] at h_step_hyp_26672
  have core_arithmetic_exists_lem_828 := dist_nonneg (x := w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a (Ω * v) X))
    (y := w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P (CoreArithmeticNs3364.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E)
  have mvpoly_poly_tot_deg_le_lem_206 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) fun ω => (zmodDef_178 w.D Ω v (X ω)).2) *
      dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a (Ω * v) X)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P (CoreArithmeticNs3364.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E) ≤
        √sc.T * sc.e := mul_le_mul h_le_hyp_6994 h1 core_arithmetic_exists_lem_828 (by positivity)
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have hfin : √sc.T * sc.e ≤ sc.e * sc.T ^ 2 := by nlinarith
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs820
