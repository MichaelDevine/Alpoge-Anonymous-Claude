module

public import Proofs.CoreArithmetic.CoreArithmeticNs3632GenCoreArithmetic936

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632.CoreArithmeticNs1950

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810

variable {σ Pl h_step_hyp_49496 : Type} (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
  {Q' : σ → ℕ}

theorem zmod_eq_lem_154 (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    mvpolyPolyDef_248 e 0 c b (e.up π) = b (e.up π) + ((c π : ℤ) : ZMod (Q' (e.up π))) := by
  simp [mvpolyPolyDef_248, CombinatoricsGraphPairNs.up]

theorem core_arithmetic_eq_lem_7076 (c : Pl → ℤ) (b : Box Q') (π : Pl) : mvpolyPolyDef_248 e 0 c b (e.lo π) = b (e.lo π) := by
  simp [mvpolyPolyDef_248, CombinatoricsGraphPairNs.lo]

theorem core_arithmetic_eq_lem_22846 (c : Pl → ℤ) (b : Box Q') (i : h_step_hyp_49496) :
    mvpolyPolyDef_248 e 0 c b (e (Sum.inr i)) = b (e (Sum.inr i)) := by
  simp [mvpolyPolyDef_248]

theorem core_arithmetic_eq_lem_11986 (c c' : Pl → ℤ) (b : Box Q') :
    mvpolyPolyDef_248 e 0 c (mvpolyPolyDef_248 e 0 c' b) = mvpolyPolyDef_248 e 0 (c + c') b := by
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, j⟩ | i
  · fin_cases j
    · show mvpolyPolyDef_248 e 0 c (mvpolyPolyDef_248 e 0 c' b) (e.up π) = mvpolyPolyDef_248 e 0 (c + c') b (e.up π)
      rw [zmod_eq_lem_154, zmod_eq_lem_154, zmod_eq_lem_154, Pi.add_apply, Int.cast_add]
      abel
    · show mvpolyPolyDef_248 e 0 c (mvpolyPolyDef_248 e 0 c' b) (e.lo π) = mvpolyPolyDef_248 e 0 (c + c') b (e.lo π)
      rw [core_arithmetic_eq_lem_7076, core_arithmetic_eq_lem_7076, core_arithmetic_eq_lem_7076]
  · rw [core_arithmetic_eq_lem_22846, core_arithmetic_eq_lem_22846, core_arithmetic_eq_lem_22846]

theorem bij_lt_lem (b : Box Q') : mvpolyPolyDef_248 e 0 (0 : Pl → ℤ) b = b := by
  funext α
  simp only [mvpolyPolyDef_248]
  split <;> simp

theorem bij_zmod_dvd_lem (c : Pl → ℤ) : Function.Bijective (mvpolyPolyDef_248 (Q' := Q') e 0 c) := by
  refine Function.bijective_iff_has_inverse.2 ⟨mvpolyPolyDef_248 e 0 (-c), fun b => ?_, fun b => ?_⟩
  · rw [core_arithmetic_eq_lem_11986, neg_add_cancel, bij_lt_lem]
  · rw [core_arithmetic_eq_lem_11986, add_neg_cancel, bij_lt_lem]

theorem zmod_eq_lem_304 {M a : ℕ} [NeZero M] (hM : a ∣ M) (x : ZMod M) {k : ℤ} (hk : (a : ℤ) ∣ k) :
    (x + (k : ZMod M)).val % a = x.val % a := by
  have h1 : (((x + (k : ZMod M)).val : ℕ) : ZMod a) = ((x.val : ℕ) : ZMod a) := by
    rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_add hM, ZMod.cast_intCast hM,
      (ZMod.intCast_zmod_eq_zero_iff_dvd k a).2 hk, add_zero]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1

section IsMvpolyPolyExistsPred170
variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem core_arithmetic_dvd_lem_128 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.matrix_linear_prop_lem_860 a q (e.up π) = a * q (e.up π) := by
  simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, CombinatoricsGraphPairNs.up]

theorem core_arithmetic_eq_lem_24520 {Q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (c : Pl → ℤ) (hc : ∀ π, (a : ℤ) ∣ c π)
    (b : Box (e.matrix_linear_prop_lem_860 a Q)) (π : Pl) : e.convexMeasureDef_160 a (mvpolyPolyDef_248 e 0 c b) π = e.convexMeasureDef_160 a b π := by
  unfold CombinatoricsGraphPairNs.convexMeasureDef_160
  rw [core_arithmetic_eq_lem_7076, zmod_eq_lem_154, zmod_eq_lem_304 ⟨Q (e.up π), core_arithmetic_dvd_lem_128 e a Q π⟩ _ (hc π)]

def IsCoreArithmeticLePred450 : Fin 3 → ℤ := ![0, 1, -1]

theorem core_arithmetic_le_lem_2810 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (polynomial_rings_lt_lem_106 : 1 ≤ a)
    (matrix_linear_eq_lem_2406 : a ≤ 2) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (h_le_hyp_10888 : 1 ≤ Hn)
    (val_fld_2332 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (matrix_eq_zero_lem_168 : 4 ≤ J) (c : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) :
    -1 ≤ e.convexMeasureDef_838 a wi c π ∧ e.convexMeasureDef_838 a wi c π ≤ 1 := by
  unfold CombinatoricsGraphPairNs.convexMeasureDef_838
  set Y : ℤ := ((e.ex a wi c (e.up π)).val : ℤ) with h_tot_deg_le_hyp_96
  set X : ℤ := ((e.ex a wi c (e.lo π)).val : ℤ) with h_mem_hyp_2866
  set L : ℤ := ((c (e.up π)).val : ℤ) with h_eq_hyp_5348
  have hY : Y < q (e.up π) := by rw [h_tot_deg_le_hyp_96]; exact_mod_cast ZMod.val_lt _
  have hX : X < q (e.lo π) := by rw [h_mem_hyp_2866]; exact_mod_cast ZMod.val_lt _
  have hL : L < (a : ℤ) * q (e.up π) := by
    have h1 := lt_of_lt_of_eq (ZMod.val_lt (c (e.up π))) (core_arithmetic_dvd_lem_128 e a q π)
    rw [h_eq_hyp_5348]; exact_mod_cast h1
  have h_mem_hyp_2608 : 0 ≤ Y := by rw [h_tot_deg_le_hyp_96]; positivity
  have h_step_hyp_61424 : 0 ≤ X := by rw [h_mem_hyp_2866]; positivity
  have h_le_hyp_4022 : 0 ≤ L := by rw [h_eq_hyp_5348]; positivity
  have h_eq_hyp_3954 : (1 : ℤ) ≤ q (e.up π) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_eq_hyp_6764 : ((a : ℝ) * wi + 1) * X < (a : ℝ) * q (e.up π) := by
    have h_step_hyp_62182 : (X : ℝ) ≤ q (e.lo π) := by exact_mod_cast hX.le
    have h_le_hyp_10580 : (0 : ℝ) ≤ X := by exact_mod_cast h_step_hyp_61424
    have h_le_hyp_13708 : (a : ℝ) ≤ 2 := by exact_mod_cast matrix_linear_eq_lem_2406
    have h_le_hyp_14770 : (1 : ℝ) ≤ a := by exact_mod_cast polynomial_rings_lt_lem_106
    have h_le_hyp_1682 : (0 : ℝ) ≤ wi := by exact_mod_cast hw
    have h_le_hyp_14724 : (1 : ℝ) ≤ q (e.up π) := by exact_mod_cast h_eq_hyp_3954
    have h_le_hyp_9164 : (0 : ℝ) ≤ q (e.lo π) := by positivity
    have h1 : (a : ℝ) * wi + 1 ≤ 3 * Hn := by nlinarith
    have h2 : ((a : ℝ) * wi + 1) * X ≤ 3 * Hn * q (e.lo π) := by
      calc ((a : ℝ) * wi + 1) * X ≤ 3 * Hn * X := by nlinarith
        _ ≤ 3 * Hn * q (e.lo π) := by nlinarith
    have h3 : 4 * (Hn * q (e.lo π)) ≤ q (e.up π) := by
      have := val_fld_2332 π
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Hn) h_le_hyp_9164]
    nlinarith
  have hint : ((a : ℤ) * wi + 1) * X < (a : ℤ) * q (e.up π) := by exact_mod_cast h_eq_hyp_6764
  have hD : (0 : ℤ) < (a : ℤ) * q (e.up π) := by
    have : (1 : ℤ) ≤ a := by exact_mod_cast polynomial_rings_lt_lem_106
    nlinarith
  set D : ℤ := (a : ℤ) * q (e.up π) with h_le_hyp_4568
  set N : ℤ := (a : ℤ) * (Y + wi * X) + X - L with h_tot_deg_le_hyp_6
  have hN1 : N < 2 * D := by
    have : (a : ℤ) * Y < D := by
      rw [h_le_hyp_4568]; exact mul_lt_mul_of_pos_left hY (by exact_mod_cast polynomial_rings_lt_lem_106)
    rw [h_tot_deg_le_hyp_6]; nlinarith
  have hN2 : -D < N := by
    have : 0 ≤ (a : ℤ) * (Y + wi * X) + X := by positivity
    rw [h_tot_deg_le_hyp_6]; linarith
  have h1 := Int.ediv_mul_le N hD.ne'
  have h2 := Int.lt_ediv_add_one_mul_self N hD
  constructor
  · by_contra hc
    push_neg at hc
    have : N / D + 1 ≤ -1 := by omega
    nlinarith
  · by_contra hc
    push_neg at hc
    have : 2 ≤ N / D := by omega
    nlinarith

theorem core_arithmetic_eq_lem_3344 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (polynomial_rings_lt_lem_106 : 1 ≤ a)
    (matrix_linear_eq_lem_2406 : a ≤ 2) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (h_le_hyp_10888 : 1 ≤ Hn)
    (val_fld_2332 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (matrix_eq_zero_lem_168 : 4 ≤ J) (c : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) :
    e.convexMeasureDef_838 a wi c π = IsCoreArithmeticLePred450 (e.convexMeasureDef_816 a wi c π) := by
  obtain ⟨h1, h2⟩ := core_arithmetic_le_lem_2810 e polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 hw hwH h_le_hyp_10888 val_fld_2332 matrix_eq_zero_lem_168 c π
  unfold CombinatoricsGraphPairNs.convexMeasureDef_816
  split_ifs with h0 h_eq_hyp_8490
  · simp [IsCoreArithmeticLePred450, h0]
  · simp [IsCoreArithmeticLePred450, h_eq_hyp_8490]
  · simp [IsCoreArithmeticLePred450]; omega

end IsMvpolyPolyExistsPred170

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632.CoreArithmeticNs1950
