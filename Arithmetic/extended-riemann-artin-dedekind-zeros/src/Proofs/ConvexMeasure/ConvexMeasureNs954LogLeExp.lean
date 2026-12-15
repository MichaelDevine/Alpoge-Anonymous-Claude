module
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureNs30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesSplitConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure74

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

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

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {matrixLinearDef_1292 : CoreArithmeticNs2422} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem zmod_eq_lem_176 (H : ConvexMeasureNs30 w sc matrixLinearDef_1292 q q' p g g' top lam)
    {h_step_hyp_56660 : ZmodLogZmodStruct w sc q p} (h_step_hyp_40630 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_56660)
    {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 2 (h_step_hyp_56660.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' ⊞₂
        (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂ (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X'))
      (h_step_hyp_56660.Y Z ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') ≤ ConvexMeasureNs1482.tendstoDef sc 2 := by
  classical
  have h_le_hyp_11764 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) H.polynomial_rings_exists_lem_300.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_1524 : (4 : ℝ) ≤ sc.T := by linarith
  have h_mem_hyp_2086 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, h_ne_zero_hyp_604, h_lt_hyp_440, h_step_hyp_4534, h_le_hyp_12978, ⟨h_step_hyp_20778, h_log_le_hyp_132⟩, ⟨h_lt_hyp_2098, h_le_hyp_14644⟩⟩ :=
    log_le_lem_186 val_fld_1524 H.exp_eventually_lem_18 h_mem_hyp_2086 H.polynomialRingsDef_220
  haveI : NeZero Q := ⟨h_ne_zero_hyp_604.ne'⟩
  haveI : NeZero Q₂ := ⟨h_lt_hyp_440.ne'⟩
  have h_le_hyp_14498 : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_self_add.trans (H.le_top j μ)
  have hsup := H.abelian_heights_eq_lem_2442 p H.convex_measure_eq_lem_2594.1 H.tiles.1 h_le_hyp_14498
  have J : w.ConvexMeasureNs1206 sc Q p := (hsup.1 Q h_step_hyp_20778 h_log_le_hyp_132).some
  have J₂ : w.ConvexMeasureNs1206 sc Q₂ p := (hsup.1 Q₂ h_lt_hyp_2098 h_le_hyp_14644).some
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := MatrixLinearNs1134.computable_eq_lem_10 (E' := X') h_eq_hyp_4346
  have hX' : MatrixLinearNs1134 X' := MatrixLinearNs1134.snd (E := Z) h_eq_hyp_4346
  have hI : Indep Z X' := MatrixLinearNs1134.mvpoly_poly_val_le_lem h_eq_hyp_4346
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (by positivity)).trans H.qq
  have h_step_hyp_62604 : (q' : ℝ) ≤ q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ val_fld_5822)).trans hq
  have h_le_hyp_12102 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ val_fld_5822)).trans h_step_hyp_4534
  have h_le_hyp_7746 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hf1 : ∀ V : towerBound → ZMod q × ZMod q', MatrixLinearNs1134 V →
      MatrixLinearNs1134 fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) := by
    intro V hV
    have h := MatrixLinearNs1134.computable_eq_lem_10 (MatrixLinearNs1134.matrix_linear_eq_lem_2346 (E := fun o => (V o).1) (E' := fun o => (V o).2) hV
      (fun d : ZMod q' => -((d.val : ℕ) : ZMod q)))
    simpa only [sub_eq_add_neg] using h
  have hf2 : ∀ V : towerBound → ZMod q × ZMod q', MatrixLinearNs1134 V → MatrixLinearNs1134 fun o => (fun v : ZMod q × ZMod q' => v.1) (V o) :=
    fun V hV => MatrixLinearNs1134.computable_eq_lem_10 (E' := fun o => (V o).2) hV
  let polynomial_rings_eq_lem_4506 : ConvexMeasureNs1988 w (ZMod q × ZMod q') :=
    convex_measure_prop_lem_130 lam Prod.snd (h_step_hyp_56660.toConvexMeasureNs1988.tensorLiouvilleDef_10 (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) hf1)
  let sumDef_200 : ConvexMeasureNs1988 w (ZMod q × ZMod q') := convex_measure_prop_lem_130 lam Prod.snd (h_step_hyp_56660.toConvexMeasureNs1988.tensorLiouvilleDef_10 (fun v : ZMod q × ZMod q' => v.1) hf2)
  have h_step_hyp_47996 : MatrixLinearExpansionNs polynomial_rings_eq_lem_4506 sumDef_200 (ConvexMeasureNs1482.tendstoDef sc 2) := by
    intro V hV
    have val_fld_4958 : MatrixLinearNs1134 fun o => (V o).1 := hf2 V hV
    have polynomial_rings_le_lem_644 : MatrixLinearNs1134 fun o => (V o).2 := MatrixLinearNs1134.snd (E := fun o => (V o).1) hV
    have key := ConvexMeasureNs1482.convex_measure_prop_of_log_zmod_lem_14 (a := p) (θ := lam) H.finrank_submodule_le_lem_18 H.exp_le_lem_62 h_step_hyp_4534 h_log_le_hyp_132 H.polynomial_rings_exists_lem_300 J h_le_hyp_12978 h_le_hyp_14644 J₂ h_step_hyp_40630
      (β := fun o => (V o).2) polynomial_rings_le_lem_644.1 polynomial_rings_le_lem_644
      (by
        rw [polynomial_rings_le_lem_644.H, ZMod.card]
        exact (Real.log_le_log h_le_hyp_7746 (h_step_hyp_62604.trans h_le_hyp_12102)).trans h_log_le_hyp_132)
      val_fld_4958 (MatrixLinearNs1134.mvpoly_poly_val_le_lem (E := fun o => (V o).1) (E' := fun o => (V o).2) hV)
      (fun d : ZMod q' => -((d.val : ℕ) : ℤ)) (fun d => by
        have core_arithmetic_eq_lem_15176 : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
        have habs : |((-((d.val : ℕ) : ℤ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by
          push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
        rw [habs]
        calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
              mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_15176 (by positivity)
          _ ≤ (q : ℝ) := hq)
    have h_coeff_eq_hyp_48 : mvpolyPolyDef_12 (fun o => (V o).1) ((fun d : ZMod q' => -((d.val : ℕ) : ℤ)) ∘ fun o => (V o).2) =
        fun o => (V o).1 - (((V o).2.val : ℕ) : ZMod q) := by
      funext o; simp [mvpolyPolyDef_12, sub_eq_add_neg]
    rw [h_coeff_eq_hyp_48] at key
    exact key
  have h1 := MatrixLinearExpansionNs.ideal_exists_lem 2 Prod.fst Prod.snd h_step_hyp_47996 (mvpoly_poly_eq_lem_28 Z X') h_eq_hyp_4346
  have hx : ConvexMeasureConeNs2 Z (h_step_hyp_56660.Y Z) := h_step_hyp_56660.fix Z IsConvexMeasureExistsPred82
  have hx' : ConvexMeasureConeNs2 X' (lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') := ConvexMeasureNs1988.convex_measure_eq_lem_5764 (w := w) lam X' hX'
  have h2 := convex_measure_eq_of_inj_lem_46 (w := w) 2 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) sumDef_200 (mvpoly_poly_eq_lem_28 Z X')
    h_eq_hyp_4346 hI hx hx' (h_step_hyp_56660.mean Z IsConvexMeasureExistsPred82) (ConvexMeasureNs1988.convex_measure_eq_zero_lem_238 (w := w) lam X' hX') rfl
  have e1 : (ideal_exists_lem 2 Prod.fst Prod.snd polynomial_rings_eq_lem_4506).Y (mvpoly_poly_eq_lem_28 Z X') =
      core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 2 (h_step_hyp_56660.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' ⊞₂
        (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂ (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') := rfl
  have e2 : sumDef_200.Y (mvpoly_poly_eq_lem_28 Z X') = h_step_hyp_56660.Y Z ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' := rfl
  rw [← e1, ← e2, ← h2]
  exact h1

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954
