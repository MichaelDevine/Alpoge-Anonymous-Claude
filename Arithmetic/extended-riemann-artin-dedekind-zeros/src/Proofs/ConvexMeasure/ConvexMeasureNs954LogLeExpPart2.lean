module
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureNs30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
public import Proofs.ConvexMeasure.ArtinGaloisNs1792ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureConeNs20ConeConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs866LogLeZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart31

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

namespace ConvexMeasureNs1470

theorem log_le_of_exp_lem_24 {T x : ℝ} (hT : 1 ≤ T)
    (exp_eventually_lem_18 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ))
    (hlo : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ x) (hhi : x ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) :
    T ^ (1 / 2000 : ℝ) ≤ Real.log x ∧ Real.log x ≤ T ^ (1 / 1000 : ℝ) := by
  have hE : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have val_fld_2864 : 0 < T := by linarith
  constructor
  · calc T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hE hlo
  · calc Real.log x ≤ Real.log (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) := Real.log_le_log (hE.trans_le hlo) hhi
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; ring
      _ ≤ _ := exp_eventually_lem_18

theorem log_le_lem_186 {T : ℝ} (hT : 4 ≤ T)
    (exp_eventually_lem_18 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (h_step_hyp_43328 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q Q₂ : ℕ, 0 < Q ∧ 0 < Q₂ ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ)) ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ)) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2826 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (by positivity)
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ val_fld_5822
  have h_le_hyp_7238 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 := one_le_mul_of_one_le_of_one_le val_fld_2826 h_ne_zero_hyp_2010
  have h_ne_zero_hyp_1862 : (q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := by
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast hq
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log polynomial_rings_eq_lem_1442).symm
      _ ≤ _ := Real.exp_le_exp.mpr h_step_hyp_43328
  have h2 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by
    have h4 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    calc Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 / 2 := by linarith
      _ ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T / 2 := by linarith
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by ring
  obtain ⟨Q, h_log_le_hyp_132, h_step_hyp_20778⟩ : ∃ Q : ℕ, (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 ∧
      Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 ≤ Q :=
    ⟨⌊Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2⌋₊, Nat.floor_le (by positivity), by
      have h1 := Nat.lt_floor_add_one (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2)
      linarith⟩
  obtain ⟨Q₂, h_lt_hyp_2098, h_le_hyp_14644⟩ : ∃ Q₂ : ℕ, (Q : ℝ) * T ^ 10 ≤ Q₂ ∧ (Q₂ : ℝ) < Q * T ^ 10 + 1 :=
    ⟨⌈(Q : ℝ) * T ^ 10⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hC : 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have h := mul_le_mul (mul_le_mul h_le_hyp_7238 h_ne_zero_hyp_2010 zero_le_one (by positivity)) hT (by norm_num) (by positivity)
    calc (4 : ℝ) = 1 * 1 * 4 := by norm_num
      _ ≤ _ := h
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by
    calc (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 * T ^ 10 :=
          mul_le_mul_of_nonneg_right h_log_le_hyp_132 (by positivity)
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by ring
  have h_le_hyp_1350 : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ Q := (le_mul_of_one_le_right (by positivity) h_ne_zero_hyp_2010).trans h_step_hyp_20778
  have h_step_hyp_2524 : (Q : ℝ) ≤ Q * T ^ 10 := le_mul_of_one_le_right (by positivity) h_ne_zero_hyp_2010
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) h_le_hyp_1350
  have h_step_hyp_13094 : T ^ 11 ≤ T ^ 21 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have hEpos : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have h_step_hyp_56302 : (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 :=
      mul_le_mul_of_nonneg_left h_step_hyp_13094 hEpos.le
    have : 0 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 := by positivity
    linarith
  refine ⟨Q, Q₂, by exact_mod_cast h_ne_zero_hyp_604, by exact_mod_cast (lt_of_lt_of_le h_ne_zero_hyp_604 (h_step_hyp_2524.trans h_lt_hyp_2098)), ?_, h_lt_hyp_2098,
    log_le_of_exp_lem_24 val_fld_5822 exp_eventually_lem_18 h_le_hyp_1350 h_step_hyp_56302, log_le_of_exp_lem_24 val_fld_5822 exp_eventually_lem_18 (h_le_hyp_1350.trans (h_step_hyp_2524.trans h_lt_hyp_2098)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right h_ne_zero_hyp_1862 (by positivity)).trans h_step_hyp_20778


theorem convex_measure_prop_lem_868 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (t : ℝ≥0) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem convex_measure_prop_lem_1800 {matrixLinearDef_1292 : CoreArithmeticNs2422} {a : ℕ → ℝ → ℝ≥0} (ha : matrixLinearDef_1292.CoreArithmeticNs2604 a) (t : ℝ≥0) :
    matrixLinearDef_1292.CoreArithmeticNs2604 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q q' : ℕ} [NeZero q] [NeZero q']

theorem zmod_eq_lem_834 : CoreArithmeticNs118 (fun a : ZMod q × ZMod q' => a.1 - ((a.2.val : ℕ) : ZMod q)) := by
  intro c
  have e : {a : ZMod q × ZMod q' // a.1 - ((a.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, h⟩
        simp only [Subtype.mk.injEq, Prod.mk.injEq, and_true]
        rw [← h]; ring
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

theorem zmod_eq_of_log_lem_2 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {Q : ℕ} [NeZero Q] (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) (hq' : (q' : ℝ) * sc.T ^ 4 ≤ q) {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc Q a)
    {y : ConvexMeasureNs1988 w (ZMod q × ZMod q')} {δ : ℝ}
    (h : Le (fun (B : ZMod Q) (d : ZMod q × ZMod q') =>
      B + (((d.1 - ((d.2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + ((d.2.val : ℕ) : ZMod Q)) J.toArtinGaloisNs814.toConvexMeasureNs1988 y δ) :
    Le (fun (B : ZMod Q) (d : ZMod q × ZMod q') => B + ((d.1.val : ℕ) : ZMod Q)) J.toArtinGaloisNs814.toConvexMeasureNs1988 y
      (δ + 2 * ConvexMeasureNs1482.tendstoDef sc 1) := by
  refine ⟨fun d => (Equiv.addRight _).bijective, fun A X h_log_hyp_334 => ?_⟩
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (v.1 - ((v.2.val : ℕ) : ZMod q), v.2)
      invFun := fun v => (v.1 + ((v.2.val : ℕ) : ZMod q), v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A fun o => e (X o)) :=
    convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 ((Equiv.refl (ZMod Q)).prodCongr e)) _ h_log_hyp_334
  obtain ⟨hA, h_step_hyp_42726, hIE⟩ := convex_measure_iff_lem_102.1 hE
  obtain ⟨hX1, hβ, hI1⟩ := convex_measure_iff_lem_102.1 (show MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (X o).1 - (((X o).2.val : ℕ) : ZMod q))
    (fun o => (X o).2)) from h_step_hyp_42726)
  have hκ : ∀ x : ZMod q', |(((x.val : ℕ) : ℤ) : ℝ)| * sc.T ^ 4 ≤ q := by
    intro x
    have hx : (x.val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt x).le
    have val_fld_1524 : (0 : ℝ) ≤ sc.T ^ 4 := by positivity
    calc |(((x.val : ℕ) : ℤ) : ℝ)| * sc.T ^ 4 = (x.val : ℝ) * sc.T ^ 4 := by
          rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
      _ ≤ q' * sc.T ^ 4 := mul_le_mul_of_nonneg_right hx val_fld_1524
      _ ≤ q := hq'
  have hw := ConvexMeasureNs1482.ArtinGaloisNs1792.convex_measure_eq_of_log_abs_lem hT h_step_hyp_55370 hq J (A := A) (X := fun o => (X o).1 - (((X o).2.val : ℕ) : ZMod q))
    (β := fun o => (X o).2) hA hX1 hβ.1 (show Indep A (mvpoly_poly_eq_lem_28 _ _) from hIE) hI1 (fun x : ZMod q' => ((x.val : ℕ) : ℤ)) hκ
  have h1 := h.2 A X h_log_hyp_334
  calc dist (J.toArtinGaloisNs814.toConvexMeasureNs1988.Y A ⊞₂ y.Y X)
        (J.toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => A o + (((X o).1.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
      ≤ dist (J.toArtinGaloisNs814.toConvexMeasureNs1988.Y A ⊞₂ y.Y X) (J.toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o =>
            A o + ((((X o).1 - (((X o).2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + (((X o).2.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
        + dist (J.toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o =>
            A o + ((((X o).1 - (((X o).2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + (((X o).2.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
          (J.toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => A o + (((X o).1.val : ℕ) : ZMod Q)) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ δ + 2 * ConvexMeasureNs1482.tendstoDef sc 1 := by
        refine add_le_add h1 ((convex_measure_le_lem_2710 _ _ _).trans ?_)
        have hw' := hw
        simp only [Int.cast_natCast, sub_add_cancel] at hw'
        exact hw'


theorem convex_measure_le_lem_2502 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) :
    ConvexMeasureNs1482.tendstoDef sc 1 + 10 * (ConvexMeasureNs1482.tendstoDef sc 1 + ConvexMeasureNs1482.tendstoDef sc 1 + 2 * ConvexMeasureNs1482.tendstoDef sc 1) * sc.T ^ (1 / 1000 : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 2 ∧
    ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) → x ≤ sc.T ^ (1 / 2 : ℝ) / 2 := by
  have h_le_hyp_6742 : (2 : ℝ) ^ 9000 ≤ (10 : ℝ) ^ 5000 := by
    calc (2 : ℝ) ^ 9000 = 8 ^ 3000 := by rw [show (9000 : ℕ) = 3 * 3000 from rfl, pow_mul]; norm_num
      _ ≤ 10 ^ 3000 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  set r := sc.T ^ (1 / 9000 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos val_fld_2864 _
  have h_le_hyp_5486 : ∀ x : ℝ, sc.T ^ x = r ^ (9000 * x) := fun x => by
    rw [hr, ← Real.rpow_mul val_fld_2864.le]; ring_nf
  have norm_le_lem_480 : (2 : ℝ) ≤ r := by
    have h : ((2 : ℝ) ^ (9000 : ℕ) : ℝ) ≤ sc.T := h_le_hyp_6742.trans hT.1
    calc (2 : ℝ) = ((2 : ℝ) ^ (9000 : ℕ)) ^ (1 / 9000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ r := Real.rpow_le_rpow (by positivity) h (by norm_num)
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have e1 : ConvexMeasureNs1482.tendstoDef sc 1 = r ^ (-3000 : ℝ) := by unfold ConvexMeasureNs1482.tendstoDef; rw [h_le_hyp_5486]; norm_num
  have e2 : ConvexMeasureNs1482.tendstoDef sc 2 = r ^ (-1000 : ℝ) := by unfold ConvexMeasureNs1482.tendstoDef; rw [h_le_hyp_5486]; norm_num
  have matrix_linear_eq_lem_9940 : sc.T ^ (1 / 1000 : ℝ) = r ^ (9 : ℕ) := by rw [h_le_hyp_5486, ← Real.rpow_natCast]; norm_num
  have matrix_linear_eq_lem_662 : sc.T ^ (1 / 2 : ℝ) = r ^ (4500 : ℕ) := by rw [h_le_hyp_5486, ← Real.rpow_natCast]; norm_num
  have core_arithmetic_eq_lem_23628 : (64 : ℝ) ≤ r ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num) norm_le_lem_480 6; norm_num at this; linarith
  have h_eq_hyp_32 : (1 : ℝ) ≤ r ^ 9 := one_le_pow₀ hr1
  refine ⟨?_, fun x hx0 hx => ?_⟩
  · have key : 1 + 40 * r ^ 9 ≤ r ^ (2000 : ℝ) := by
      rw [show (2000 : ℝ) = ((2000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc 1 + 40 * r ^ 9 ≤ 64 * r ^ 9 := by linarith
        _ ≤ r ^ 6 * r ^ 9 := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 (by positivity)
        _ = r ^ 15 := by ring
        _ ≤ r ^ 2000 := pow_le_pow_right₀ hr1 (by norm_num)
    rw [e1, e2, matrix_linear_eq_lem_9940]
    calc r ^ (-3000 : ℝ) + 10 * (r ^ (-3000 : ℝ) + r ^ (-3000 : ℝ) + 2 * r ^ (-3000 : ℝ)) * r ^ 9
        = r ^ (-3000 : ℝ) * (1 + 40 * r ^ 9) := by ring
      _ ≤ r ^ (-3000 : ℝ) * r ^ (2000 : ℝ) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = r ^ (-1000 : ℝ) := by rw [← Real.rpow_add hr0]; norm_num
  · rw [matrix_linear_eq_lem_9940] at hx
    rw [matrix_linear_eq_lem_662]
    have h_eq_hyp_6070 : 2 * r ^ 9 ≤ (r ^ 4500 / 2) ^ 2 := by
      have h1 : r ^ 15 ≤ r ^ 9000 := pow_le_pow_right₀ hr1 (by norm_num)
      have h2 : 8 * r ^ 9 ≤ r ^ 15 := by
        calc 8 * r ^ 9 ≤ r ^ 6 * r ^ 9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = r ^ 15 := by ring
      calc 2 * r ^ 9 ≤ r ^ 9000 / 4 := by linarith
        _ = (r ^ 4500 / 2) ^ 2 := by ring
    by_contra hc
    push_neg at hc
    have := pow_lt_pow_left₀ hc (by positivity) (two_ne_zero)
    linarith

end ConvexMeasureNs1470

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {matrixLinearDef_1292 : CoreArithmeticNs2422} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem convex_measure_prop_of_zmod_lem_236 (H : ConvexMeasureNs30 w sc matrixLinearDef_1292 q q' p g g' top lam)
    {h_step_hyp_18402 : ZmodLogZmodStruct w sc q ((1 - lam) • g')} {h_step_hyp_2982 : ZmodLogZmodStruct w sc q' ((1 - lam) • g)} (h_step_hyp_7588 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_18402)
    (h_step_hyp_26596 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_2982) {d : ℕ → ℝ → ℝ≥0} (hd : AnalyticZeroFree.ConvexMeasureNs1910 sc.n d) (hdt : matrixLinearDef_1292.CoreArithmeticNs2604 d)
    (h_le_hyp_9804 : ∀ j μ, d j μ ≤ top j μ) {h_step_hyp_198 : ZmodLogZmodStruct w sc q d} (h_diff_hyp_8 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_198)
    {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    AnalyticZeroFree.sumIntegralDef sc.n ((1 - lam) • g) d - ConvexMeasureNs1482.tendstoDef sc 2 ≤
      tensorLiouvilleDef_126 (h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_hyp_2982.Y X') (h_step_hyp_198.Y Z) := by
  classical
  have h_le_hyp_11764 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) H.polynomial_rings_exists_lem_300.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_1524 : (4 : ℝ) ≤ sc.T := by linarith
  have h_mem_hyp_2086 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, h_ne_zero_hyp_604, h_lt_hyp_440, h_step_hyp_4534, h_le_hyp_12978, ⟨h_step_hyp_20778, h_log_le_hyp_132⟩, ⟨h_lt_hyp_2098, h_le_hyp_14644⟩⟩ :=
    ConvexMeasureNs1470.log_le_lem_186 val_fld_1524 H.exp_eventually_lem_18 h_mem_hyp_2086 H.polynomialRingsDef_220
  haveI : NeZero Q := ⟨h_ne_zero_hyp_604.ne'⟩
  haveI : NeZero Q₂ := ⟨h_lt_hyp_440.ne'⟩
  obtain ⟨-, sg, h_eq_hyp_4306, -⟩ := H.convex_measure_eq_lem_2594
  obtain ⟨-, tg, tg', -⟩ := H.tiles
  have hg' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)
  have hgg : ∀ j μ, ((1 - lam) • g) j μ ≤ ((1 - lam) • g') j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (H.core_arithmetic_le_lem_1050 j μ) (by positivity)
  have hg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => (hgg j μ).trans (hg' j μ)
  have MatrixLinearNs2200 := H.abelian_heights_eq_lem_2442 _ (ConvexMeasureNs1470.convex_measure_prop_lem_868 h_eq_hyp_4306 (1 - lam)) (ConvexMeasureNs1470.convex_measure_prop_lem_1800 tg' (1 - lam)) hg'
  have MatrixLinearNs1520 := H.abelian_heights_eq_lem_2442 _ (ConvexMeasureNs1470.convex_measure_prop_lem_868 sg (1 - lam)) (ConvexMeasureNs1470.convex_measure_prop_lem_1800 tg (1 - lam)) hg
  have ArtinGaloisNs818 := H.abelian_heights_eq_lem_2442 d hd hdt h_le_hyp_9804
  have CoreArithmeticNs896 : w.ConvexMeasureNs1206 sc Q ((1 - lam) • g') := (MatrixLinearNs2200.1 Q h_step_hyp_20778 h_log_le_hyp_132).some
  have IsAnalyticDetDerivLePred : w.ConvexMeasureNs1206 sc Q ((1 - lam) • g) := (MatrixLinearNs1520.1 Q h_step_hyp_20778 h_log_le_hyp_132).some
  have h_step_hyp_61554 : w.ConvexMeasureNs1206 sc Q₂ ((1 - lam) • g) := (MatrixLinearNs1520.1 Q₂ h_lt_hyp_2098 h_le_hyp_14644).some
  have absDef_316 : w.ConvexMeasureNs1206 sc Q d := (ArtinGaloisNs818.1 Q h_step_hyp_20778 h_log_le_hyp_132).some
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (by positivity)).trans H.qq
  have h_le_hyp_12102 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ val_fld_5822)).trans h_step_hyp_4534
  have h_le_hyp_12938 : (q' : ℝ) * sc.T ^ 10 ≤ Q := H.qq.trans h_le_hyp_12102
  have L1 := ConvexMeasureNs1482.convex_measure_prop_of_log_lem_58 hgg IsAnalyticDetDerivLePred CoreArithmeticNs896 h_le_hyp_12978 h_le_hyp_14644 h_step_hyp_61554 h_step_hyp_7588 h_step_hyp_4534 h_log_le_hyp_132 H.polynomial_rings_exists_lem_300
  have L2 := ConvexMeasureNs1482.convex_measure_prop_of_log_lem_58 (fun _ _ => le_rfl) IsAnalyticDetDerivLePred IsAnalyticDetDerivLePred h_le_hyp_12978 h_le_hyp_14644 h_step_hyp_61554 h_step_hyp_26596 h_le_hyp_12938 h_log_le_hyp_132 H.polynomial_rings_exists_lem_300
  have h_step_hyp_51702 := convex_measure_eq_lem_6596 L1 (ConvexMeasureNs1470.zmod_eq_lem_834 (q := q) (q' := q'))
  have h_le_hyp_1088 := convex_measure_eq_lem_6596 L2 (matrix_linear_eq_lem_9380 (Φ := ZMod q) (Γ := ZMod q'))
  set u := tensorLiouvilleDef_10 _ (ConvexMeasureNs1470.zmod_eq_lem_834 (q := q) (q' := q')) h_step_hyp_18402.toConvexMeasureNs1988 with hu
  set v := tensorLiouvilleDef_10 _ (matrix_linear_eq_lem_9380 (Φ := ZMod q) (Γ := ZMod q')) h_step_hyp_2982.toConvexMeasureNs1988 with core_arithmetic_eq_lem_15176
  have MatrixLinearNs328 := convex_measure_prop_lem_6 h_step_hyp_51702 v
  have M2 := convex_measure_prop_lem_1752 (convex_measure_prop_lem_6 h_le_hyp_1088 u) (y' := add u v) (e := 0) (fun X _ => by
    rw [dist_le_zero]; exact convex_measure_eq_lem_5090 _ _)
  have M := combinatorics_graph_eq_lem_1052 MatrixLinearNs328 M2
  have M' := ConvexMeasureNs1470.zmod_eq_of_log_lem_2 H.polynomial_rings_exists_lem_300 h_log_le_hyp_132 h_step_hyp_4534 hq IsAnalyticDetDerivLePred (y := add u v) (δ := ConvexMeasureNs1482.tendstoDef sc 1 + (ConvexMeasureNs1482.tendstoDef sc 1 + 2 * 0)) M
  obtain ⟨E, hE, -⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (ZMod Q) h_eq_hyp_4346.1
  have h_le_hyp_12162 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow val_fld_5822 (by norm_num)
  have hsq : sc.T ^ (1 / 1000 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 := by nlinarith
  have hga : sumIntegralDef sc.n ((1 - lam) • g) ((1 - lam) • g) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 :=
    ((ConvexMeasureNs1482.ConvexMeasureConeNs20.log_le_of_zmod_lem_12 IsAnalyticDetDerivLePred hE).trans H.polynomial_rings_exists_lem_300.2.1).trans hsq
  have hgd : sumIntegralDef sc.n d d ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 :=
    ((ConvexMeasureNs1482.ConvexMeasureConeNs20.log_le_of_zmod_lem_12 absDef_316 hE).trans H.polynomial_rings_exists_lem_300.2.1).trans hsq
  obtain ⟨hfin, hnb⟩ := ConvexMeasureNs1470.convex_measure_le_lem_2502 H.polynomial_rings_exists_lem_300
  have hy : ∀ X : towerBound → ZMod q × ZMod q', MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem ((add u v).Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    have h1 := ConvexMeasureNs1482.ConvexMeasureNs866.convex_measure_le_of_zmod_lem_156 H.polynomial_rings_exists_lem_300 CoreArithmeticNs896 h_step_hyp_7588
      (convex_measure_eq_lem_5558 (ConvexMeasureNs1470.zmod_eq_lem_834 (q := q) (q' := q')) X hX)
    have h2 := ConvexMeasureNs1482.ConvexMeasureNs866.convex_measure_le_of_zmod_lem_156 H.polynomial_rings_exists_lem_300 IsAnalyticDetDerivLePred h_step_hyp_26596 (convex_measure_eq_lem_5558 matrix_linear_eq_lem_9380 X hX)
    have n1 := hnb _ (convex_measure_eq_zero_lem_728 _) h1
    have polynomial_rings_not_lem_24 := hnb _ (convex_measure_eq_zero_lem_728 _) h2
    calc norm_integral_eq_of_measurable_lem ((add u v).Y X) ≤ norm_integral_eq_of_measurable_lem (u.Y X) + norm_integral_eq_of_measurable_lem (v.Y X) := ConvexMeasureNs1482.ConvexMeasureNs1524.convex_measure_le_lem_1508 _ _
      _ ≤ sc.T ^ (1 / 2 : ℝ) / 2 + sc.T ^ (1 / 2 : ℝ) / 2 := add_le_add n1 polynomial_rings_not_lem_24
      _ = sc.T ^ (1 / 2 : ℝ) := by ring
  have hip := ConvexMeasureNs1482.convex_measure_prop_of_zmod_lem_196 H.polynomial_rings_exists_lem_300 h_le_hyp_12162 le_rfl hga hgd (χ := Prod.fst) matrix_linear_eq_lem_9628 IsAnalyticDetDerivLePred (add u v) hy M' h_step_hyp_4534 h_log_le_hyp_132 absDef_316
    h_diff_hyp_8 h_eq_hyp_4346
  have h_zmod_eq_hyp_14 : (add u v).Y (fun o => (Z o, X' o)) = h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_hyp_2982.Y X' := rfl
  rw [h_zmod_eq_hyp_14] at hip
  linarith

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954
