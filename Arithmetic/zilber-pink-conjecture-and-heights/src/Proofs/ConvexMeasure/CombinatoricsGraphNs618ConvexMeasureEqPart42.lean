module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod178
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72

variable (w : CombinatoricsGraphNs232)

theorem convex_measure_eq_of_measurable_prime_lem_4 (hW : IsConvexMeasureIffPred8) (P : Nat.Primes) [Fact (P : ℕ).Prime] {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} {lo : ℝ} (hmeas : ∀ m, Measurable (a m)) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hlo : lo ≤ P) :
    AnalyticZeroFree.Cone.mass_2 P n a = IsPrimeSumIntegralNeZeroPred n a := by
  unfold AnalyticZeroFree.Cone.mass_2 IsPrimeSumIntegralNeZeroPred
  refine Finset.sum_congr rfl fun i _ => ?_
  have h_eq_hyp_4572 : AnalyticZeroFree.core_arithmetic_prop_lem_2 P (a i) = a i := by
    funext μ
    unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
    rw [hW.1 P]
    by_cases h : a i μ = 0
    · simp [h]
    · have hμ := hsupp i μ h
      exact Set.indicator_of_mem (show μ ∈ Set.Ioo 1 (P : ℝ) from ⟨hμ.1, lt_of_lt_of_le hμ.2 hlo⟩) _
  rw [h_eq_hyp_4572]
  show ∫ μ, (a i μ : ℝ) ∂((volume.restrict (Set.Ico (1 : ℝ) P)).withDensity
      fun μ => (((μ⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul (measurable_inv.real_toNNReal)]
  have witt_subspace_eq_zero_lem_174 : ∀ μ, (a i μ : ℝ) ≠ 0 → 1 < μ ∧ μ < P := fun μ h => by
    have hμ := hsupp i μ (by exact_mod_cast h)
    exact ⟨hμ.1, lt_of_lt_of_le hμ.2 hlo⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    by_cases h : (a i μ : ℝ) = 0
    · simp [h]
    · have hμ := witt_subspace_eq_zero_lem_174 μ h
      simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.mpr (by linarith))]
      rw [div_eq_inv_mul]
  · intro μ hμ
    by_contra h
    exact hμ (lt_trans zero_lt_one (witt_subspace_eq_zero_lem_174 μ (by intro h0; simp [h0] at h)).1)
  · intro μ hμ
    by_contra h
    have := witt_subspace_eq_zero_lem_174 μ (by intro h0; simp [h0] at h)
    exact hμ ⟨this.1.le, this.2⟩

theorem InjZmodPrimeStruct {q : ℕ} [NeZero q] {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) {m : ℕ} [NeZero m] (hm : m ≤ q) :
    ∃ (E : towerBound → ZMod m) (Q : towerBound → Fin (q / m)), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E Q) ∧ ConvexMeasureNs634 ((m : ℝ) / q) E (core_arithmetic_iff_lem_206 X) ∧
      card_abs_prod_le_lem (fun ω => X ω ≠ (((E ω).val + m * (Q ω : ℕ) : ℕ) : ZMod q)) ≤ m / q := by
  obtain ⟨E, Q, h_le_hyp_1350, -, hpr⟩ := supp_abs_exists_lem hm hX (convex_measure_eq_lem_6748 hX.1)
  refine ⟨E, Q, h_le_hyp_1350, ⟨convex_measure_eq_lem_6298 h_le_hyp_1350, le_trans (convex_measure_iff_lem_124 ?_) hpr⟩, le_trans (convex_measure_iff_lem_124 ?_) hpr⟩
  · intro ω coeff_ne_zero_of_val_lem
    contrapose! coeff_ne_zero_of_val_lem
    show E ω = ((core_arithmetic_iff_lem_206 X ω : ℤ) : ZMod m)
    rw [coeff_ne_zero_of_val_lem]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
    show E ω = ((((E ω).val : ℕ) : ℤ) : ZMod m)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · intro ω coeff_ne_zero_of_val_lem
    contrapose! coeff_ne_zero_of_val_lem
    have core_arithmetic_eq_lem_15176 : ((X ω).val : ℤ) = ((E ω).val : ℤ) + m * ((Q ω : ℕ) : ℤ) := coeff_ne_zero_of_val_lem
    rw [← ZMod.natCast_zmod_val (X ω)]
    congr 1
    exact_mod_cast core_arithmetic_eq_lem_15176

theorem zmod_eq_lem_700 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {q m : ℕ} [NeZero q] [NeZero m] (E : towerBound → ZMod m)
    (Q : towerBound → Fin (q / m)) :
    IsMvpolyPolyIdealEqZeroPred12 W (fun ω => (((E ω).val + m * (Q ω : ℕ) : ℕ) : ZMod q)) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 E Q) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : ∀ ω, (E ω).val + m * (Q ω : ℕ) < q := fun ω => by
    have h1 : (E ω).val < m := ZMod.val_lt _
    have h2 : (Q ω : ℕ) + 1 ≤ q / m := (Q ω).isLt
    have h3 : m * (q / m) ≤ q := Nat.mul_div_le q m
    nlinarith
  refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    rw [h.1, h.2]
  · have core_arithmetic_eq_lem_15176 := congrArg ZMod.val h
    simp only [ZMod.val_cast_of_lt (hlt ω), ZMod.val_cast_of_lt (hlt ω')] at core_arithmetic_eq_lem_15176
    have hE : (E ω).val = (E ω').val := by
      have := congrArg (· % m) core_arithmetic_eq_lem_15176
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
      exact this
    have hQ : (Q ω : ℕ) = Q ω' := by
      have := congrArg (· / m) core_arithmetic_eq_lem_15176
      simp only [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
      exact this
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]
    exact ⟨ZMod.val_injective _ hE, Fin.ext hQ⟩

theorem CombinatoricsGraphNs232.artin_galois_eq_of_prime_zmod_lem_50 (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) {Δ : Type} {Z : towerBound → Δ}
    (h_step_hyp_30520 : Indep E Z) : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) (mvpoly_poly_eq_lem_28 E Z)) (w.cone_2 P n a E) = AnalyticZeroFree.Cone.mass_2 P n a := by
  unfold CombinatoricsGraphNs232.cone_2
  rw [dif_pos hP]
  have hL : Loc (mvpoly_poly_eq_lem_28 E Z) := Loc.mvpoly_poly_eq_lem_28 h_step_hyp_30520.1 h_step_hyp_30520.2.1
  rw [← (w.core P).convex_measure_iff_lem_276 hL, ((w.core P).convex_measure_eq_lem_6734 _ _).1]
  exact AnalyticZeroFree.Cone.convex_measure_eq_lem_1614 (w.sys P hP) ha hE h_step_hyp_30520

theorem convex_measure_le_lem_2466 {τ₀ T e : ℝ} (hT : 100 ≤ T) (he : 0 < e) (he1 : e ≤ 1 / T) (h0 : 0 ≤ τ₀)
    (hτ : τ₀ ≤ (e / T) ^ 4) : coreArithmeticDef_620 τ₀ T ≤ 2 * e / T := by
  have val_fld_2864 : 0 < T := by linarith
  have h_ideal_eq_hyp_18 : e * T ≤ 1 := by rwa [le_div_iff₀ val_fld_2864] at he1
  have hr0 : 0 ≤ e / T := by positivity
  have hr1 : e / T ≤ 1 / 100 := by
    rw [div_le_iff₀ val_fld_2864]
    nlinarith
  have hτ2 : τ₀ ≤ 1 / 2 := by
    have : (e / T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ hr0 hr1 4
    linarith
  have hsq : √τ₀ ≤ (e / T) ^ 2 := by
    rw [show (e / T) ^ 2 = √(((e / T) ^ 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hτ)
  have hb := abs_le_lem_310 h0 hτ2
  have h_step_hyp_60502 : τ₀ * T ≤ (e / T) ^ 2 := by
    have h1 : τ₀ * T ≤ (e / T) ^ 4 * T := mul_le_mul_of_nonneg_right hτ val_fld_2864.le
    have h2 : (e / T) ^ 4 * T = (e / T) ^ 2 * (e * (e / T)) := by field_simp
    have h3 : e * (e / T) ≤ 1 := by
      have : e / T ≤ 1 := by linarith
      nlinarith
    have h4 : (e / T) ^ 2 * (e * (e / T)) ≤ (e / T) ^ 2 := by
      have : 0 ≤ (e / T) ^ 2 := by positivity
      nlinarith
    linarith
  unfold coreArithmeticDef_620
  rw [show 2 * e / T = √((2 * e / T) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
  apply Real.sqrt_le_sqrt
  have : (2 * e / T) ^ 2 = 4 * (e / T) ^ 2 := by ring
  rw [this]
  linarith

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_zmod_le_of_prime_lem {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a)
    {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (hQ : ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), ConvexMeasureNs634 sc.τ E (core_arithmetic_iff_lem_206 X) →
      dist (w.A.primeDef_126 P (J.Y X)) (w.cone_2 P sc.n a E) ≤ sc.e) :
    ∃ E : towerBound → ZMod ((P : ℕ) ^ sc.n), dist (w.A.primeDef_126 P (J.Y X)) (w.cone_2 P sc.n a E) ≤ sc.e ∧
      |tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) (w.cone_2 P sc.n a E) - IsPrimeSumIntegralNeZeroPred sc.n a| ≤
        (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) * (4 * sc.e / sc.T) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hT := sc.artin_galois_le_lem_1846
  have he := sc.polynomial_rings_lt_lem_40
  have he1 := sc.tot_deg_le_lem_36
  have val_fld_2864 : 0 < sc.T := by linarith
  have hτ := sc.core_arithmetic_lt_lem_244
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have h_le_hyp_84 : sc.lo ≤ P := (sc.computable_exists_lem_38 P hP).1
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_step_hyp_49020 _
  have prod_prop_lem := J.hat
  have h_le_hyp_3706 := sc.prop_fld_2020
  have h_ideal_eq_hyp_18 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ val_fld_2864] at he1
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; nlinarith
    have h2 : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  have matrix_linear_iff_lem_194 : (P : ℕ) ^ sc.n ≤ q := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this
  obtain ⟨E, polyPrimeDef_2, h_le_hyp_1350, h_ideal_hyp_78, h_step_hyp_37514⟩ := InjZmodPrimeStruct hX matrix_linear_iff_lem_194
  have h_le_hyp_8702 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
    rw [div_le_iff₀ hq]; push_cast; nlinarith
  refine ⟨E, hQ E (h_ideal_hyp_78.mono h_le_hyp_8702), ?_⟩
  have h_step_hyp_8564 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
  have h_step_hyp_10636 : Indep E polyPrimeDef_2 := (convex_measure_iff_lem_102.mp h_le_hyp_1350).2.2
  have h_step_hyp_8962 := w.artin_galois_eq_of_prime_zmod_lem_50 P h_step_hyp_8564 J.convex_measure_eq_lem_2594 (convex_measure_eq_lem_6298 h_le_hyp_1350) h_step_hyp_10636
  rw [convex_measure_eq_of_measurable_prime_lem_4 w.matrix_linear_mem_lem_64 P J.convex_measure_eq_lem_2594.1 J.supp h_le_hyp_84, ← zmod_eq_lem_700 (w.A.res P) E polyPrimeDef_2] at h_step_hyp_8962
  have h_step_hyp_18210 : Loc (fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (polyPrimeDef_2 ω : ℕ) : ℕ) : ZMod q)) :=
    h_le_hyp_1350.1.comp fun p : ZMod ((P : ℕ) ^ sc.n) × Fin (q / (P : ℕ) ^ sc.n) =>
      (((p.1.val + (P : ℕ) ^ sc.n * (p.2 : ℕ) : ℕ)) : ZMod q)
  have hcard : Real.log (Fintype.card (ZMod q)) ≤ sc.T := by rw [ZMod.card]; exact J.log_le_fld_12
  have h_step_hyp_17010 : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ val_fld_2864]; nlinarith
  have h_step_hyp_51420 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) h_step_hyp_17010 4
  have h_le_hyp_7740 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 1 / 2 := by
    have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
    linarith
  have h_ne_zero_hyp_1272 := convex_measure_le_of_log_card_lem_4 (w.A.res P) hX.1 h_step_hyp_18210 h_step_hyp_37514 h_le_hyp_7740 hcard
  have matrix_eq_lem_1888 := convex_measure_le_lem_2466 hT he he1 (by positivity) (le_trans h_le_hyp_8702 h_le_hyp_3706)
  have hnc : norm_integral_eq_of_measurable_lem (w.cone_2 P sc.n a E) ≤ norm_integral_eq_of_measurable_lem (J.Y X) + sc.e := by
    have h_eq_hyp_6180 := dist_triangle (w.cone_2 P sc.n a E) (w.A.primeDef_126 P (J.Y X)) 0
    have h_eq_hyp_8490 : dist (w.cone_2 P sc.n a E) (w.A.primeDef_126 P (J.Y X)) ≤ sc.e := by
      rw [dist_comm]; exact hQ E (h_ideal_hyp_78.mono h_le_hyp_8702)
    have hr : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P (J.Y X)) = norm_integral_eq_of_measurable_lem (J.Y X) := MatrixLinearNs110.convex_measure_eq_lem_3584 P _
    have hc0 : norm_integral_eq_of_measurable_lem (w.cone_2 P sc.n a E) = dist (w.cone_2 P sc.n a E) 0 := rfl
    have hr0 : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P (J.Y X)) = dist (w.A.primeDef_126 P (J.Y X)) 0 := rfl
    linarith
  have habs := PlacedTensorLiouville.CoreArithmeticNs3666.abs_le_lem_896 (w.cone_2 P sc.n a E) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X)
    (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (polyPrimeDef_2 ω : ℕ) : ℕ) : ZMod q))
  rw [convex_measure_eq_lem_500 (w.cone_2 P sc.n a E), convex_measure_eq_lem_500 (w.cone_2 P sc.n a E), h_step_hyp_8962] at habs
  have hd : dist (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X)
      (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (polyPrimeDef_2 ω : ℕ) : ℕ) : ZMod q)) ≤ 4 * sc.e / sc.T := by
    have : 2 * coreArithmeticDef_620 ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q) sc.T ≤ 2 * (2 * sc.e / sc.T) := by linarith
    calc _ ≤ _ := h_ne_zero_hyp_1272
      _ ≤ 2 * (2 * sc.e / sc.T) := this
      _ = 4 * sc.e / sc.T := by ring
  have h_step_hyp_12108 : 0 ≤ norm_integral_eq_of_measurable_lem (J.Y X) + sc.e := by have := convex_measure_eq_zero_lem_728 (J.Y X); linarith
  calc _ ≤ norm_integral_eq_of_measurable_lem (w.cone_2 P sc.n a E) * dist (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X)
        (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (polyPrimeDef_2 ω : ℕ) : ℕ) : ZMod q)) := habs
    _ ≤ (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) * (4 * sc.e / sc.T) :=
      mul_le_mul hnc hd dist_nonneg h_step_hyp_12108

end AnalyticZeroFree
