import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2
import Proofs.CoreArithmetic.GFramesAbsLt332

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem combinatorics_graph_eq_of_zmod_lem_48 (hH : SurjZmodStruct2) {dep : ι → ℕ} (N : ℕ) [NeZero N] (z : ι → ℤ) (F : MatrixLinearNs1586 dep → convexMeasureDef_52)
    (E : MatrixLinearNs1586 dep → towerBound → ZMod N) (p : ℝ) (hE : IsZmodZmodExistsPred4 N F E p) :
    IsZmodZmodExistsPred4 N (G.matrix_linear_exists_lem dep z F) (fun α ω => G.coreArithmeticDef_638 (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α) p :=
  hH N F E p (G.matrix_linear_exists_lem dep z F) (G.coreArithmeticDef_638 fun l => (z l : ZMod N)) hE (G.surj_iff_lem_34 _) fun ω => by
    funext ⟨β, b⟩
    cases b <;> simp [G.coreArithmeticDef_638, G.matrix_linear_exists_lem]

theorem zmod_eq_lem_636 {dep : ι → ℕ} {N q : ℕ} (hq : IsUnit (q : ZMod N)) (CombinatoricsGraphNs978 : ι → ℕ) (z : ι → ℤ)
    (E : MatrixLinearNs1586 dep → towerBound → ZMod N) :
    absZmodZmodDef_6 q CombinatoricsGraphNs978 z E = fun α ω => ((if α.2 then hq.unit ^ CombinatoricsGraphNs978 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 α.1) else 1 : (ZMod N)ˣ) : ZMod N) *
      G.coreArithmeticDef_638 (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [absZmodZmodDef_6, G.coreArithmeticDef_638, G.matrix_linear_exists_lem]

theorem sum_le_lem_1342 {n : ℕ} {dep : ι → ℕ} (h_lin_indep_not_hyp : ∀ l, dep l ≤ n) (κ : ℝ) (hκ : 0 ≤ κ)
    (s t : WittSubspaceNs122 dep → ℝ≥0) (β : WittSubspaceNs122 dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x y := by
      unfold matrixMatrixDef_4
      split_ifs <;> positivity
    positivity
  have hj : G.WittSubspaceNs122.coreArithmeticDef_96 β < n := G.abs_lt_lem_466 h_lin_indep_not_hyp β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) →
      κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x y * G.wt dep s t y := by
    intro b u hu combinatoricsGraphDef_132
    set x₀ : MatrixLinearNs1586 dep × Fin n := ((β, b), ⟨G.WittSubspaceNs122.coreArithmeticDef_96 β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, combinatoricsGraphDef_132]
    have hg : matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x₀ x₀ = ((G.WittSubspaceNs122.coreArithmeticDef_96 β : ℕ) + 1) * κ := by
      simp [matrixMatrixDef_4, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    calc κ / 4 ≤ (u : ℝ) * (((G.WittSubspaceNs122.coreArithmeticDef_96 β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.WittSubspaceNs122.coreArithmeticDef_96 β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.WittSubspaceNs122.coreArithmeticDef_96 β : ℕ))])
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x₀ x₀ * G.wt dep s t x₀ := by rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) * matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x y *
            G.wt dep s t y) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y) (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

theorem abs_le_lem_332 {L : Type*} [CoreArithmeticExtendNs4 L] (w : FilteredRingGrading L) (x x' : ℝ) :
    ConvexMeasureNs2062.convexMeasureDef_34 (w.step x) (w.step x') ≤ |ConvexMeasureNs2062.val (w.step x) - ConvexMeasureNs2062.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [ConvexMeasureNs2062.convex_measure_le_lem_2826, ConvexMeasureNs2062.convex_measure_eq_lem_1834 (w.anti h)]
    exact le_abs_self _
  · rw [ConvexMeasureNs2062.convex_measure_eq_lem_1834 (w.anti h), abs_sub_comm]
    exact le_abs_self _

theorem combinatorics_graph_eq_lem_3978 : IsCoreArithmeticEqPred1146 := by
  intro core_arithmetic_prop_lem_3032 prod_eq_lem_372 h_step_hyp_52946 zmodDef_262 A d n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := core_arithmetic_prop_lem_3032.var
  obtain ⟨-, -, -, -, -, -, -, -, -, h_step_hyp_44056, h_step_hyp_50254, -, h_le_hyp_11796⟩ := core_arithmetic_prop_lem_3032.steps
  have hM := h_step_hyp_52946 K hK
  have hG := prod_eq_lem_372 K dep τ hK hS
  obtain ⟨h_step_hyp_32352, B, hB, hT⟩ := hy
  obtain ⟨h_nat_deg_eq_hyp, IsPolyCoeffNatDegLePred6⟩ := hM.step c y l h_step_hyp_32352
  have val_fld_4140 := hK.tendsto_eventually_lem_46
  have hQ := hK.core_arithmetic_le_lem_6550
  unfold CoreArithmeticLawsNs2.MatrixLinearNs310 ConvexMeasureNs412.ConvexMeasureNs2124
  refine ⟨h_nat_deg_eq_hyp, ?_, insert a.q B, ?_, fun P hP h_le_hyp_15198 => ?_⟩
  · have h_le_hyp_11280 : (100 : ℝ) ≤ K.D₀ := by
      have := hK.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.combinatorics_graph_le_lem_480.trans hK.low.2.2.1)
    push_cast
    linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c * K.μ + 1 := by linarith
      _ ≤ ((c + 2 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [hK.card_le_lem_364]
  rw [Finset.mem_insert, not_or] at h_le_hyp_15198
  refine ⟨h_le_hyp_15198.1, fun E hE => ?_⟩
  set E' : MatrixLinearNs1586 dep → towerBound → ZMod ((P : ℕ) ^ n) := fun α ω => G.coreArithmeticDef_638 (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ n))) (fun α => E α ω) α with h_step_hyp_41954
  have h_exp_le_hyp_114 : IsZmodZmodExistsPred4 ((P : ℕ) ^ n) (G.matrix_linear_exists_lem dep z a.F) E' (90 * K.π) := combinatorics_graph_eq_of_zmod_lem_48 hH _ z a.F E _ hE
  have hdy : dist (A.primeDef_126 P y) (K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t)) ≤ N * K.coreArithmeticDef_1504 52 :=
    hT P hP h_le_hyp_15198.2 E' (by exact_mod_cast h_exp_le_hyp_114)
  have coeff_ne_zero_of_val_lem : (a.q : ℕ) ≠ (P : ℕ) := fun e => h_le_hyp_15198.1 (Subtype.ext e.symm)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 coeff_ne_zero_of_val_lem))
  have h_step_hyp_3952 : MatrixLinearNs1134 fun ω α => absZmodZmodDef_6 (a.q : ℕ) a.CombinatoricsGraphNs978 z E α ω := (zmodDef_262 _ _ a.CombinatoricsGraphNs978 z E hq).1 hE.1
  have hunit : K.S.ζ P (absZmodZmodDef_6 (a.q : ℕ) a.CombinatoricsGraphNs978 z E) (G.wt dep s t) = K.S.ζ P E' (G.wt dep s t) := by
    rw [zmod_eq_lem_636 hq]
    exact K.S.unit P hP E' _ _ h_exp_le_hyp_114.1
  set w := K.S.ζ' P (absZmodZmodDef_6 (a.q : ℕ) a.CombinatoricsGraphNs978 z E) (G.wt dep s t) with h_step_hyp_24272
  have h_step_hyp_47996 : dist w (K.S.ζ P E' (G.wt dep s t)) ≤ K.S.zmodDef_180 * ∑ x, (G.wt (n := n) dep s t x : ℝ) := by
    rw [← hunit]
    exact K.S.sum_ne_zero_of_abs_lem P hP _ _ h_step_hyp_3952
  have h_le_hyp_1950 : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with h_step_hyp_8376
  have hzs : K.S.ζ P E' (G.wt dep s t) = (N : ℝ≥0)⁻¹ • K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t) := by
    rw [← (K.S.convex_measure_prop_lem_1608 P hP).smul E' _ _ h_exp_le_hyp_114.1, inv_smul_smul₀ h_le_hyp_1950.ne']
  have core_arithmetic_eq_lem_3242 : dist (A.primeDef_126 P y') (K.S.ζ P E' (G.wt dep s t)) ≤ K.coreArithmeticDef_1504 52 := by
    rw [hzs, h_step_hyp_8376, MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (A.primeDef_126 P y) (K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t))
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.coreArithmeticDef_1504 52) := mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.coreArithmeticDef_1504 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  set e := K.coreArithmeticDef_1504 52 + K.S.zmodDef_180 * ∑ x, (G.wt (n := n) dep s t x : ℝ) with h_step_hyp_48986
  have has_deriv_eq_lem_62 : dist (A.primeDef_126 P y') w ≤ e := by
    calc dist (A.primeDef_126 P y') w ≤ dist (A.primeDef_126 P y') (K.S.ζ P E' (G.wt dep s t)) + dist (K.S.ζ P E' (G.wt dep s t)) w :=
          dist_triangle _ _ _
      _ ≤ e := by rw [dist_comm] at h_step_hyp_47996; linarith
  have hex := K.S.exact P hP
  have hnorm : w.schemes_curves_eq_lem_2 = ProbabilityTheory.gaussianReal 0 (norm_integral_eq_of_measurable_lem w ^ 2).toNNReal := hex.normal _ _ h_step_hyp_3952
  set v : ℝ≥0 := (norm_integral_eq_of_measurable_lem w ^ 2).toNNReal with h_step_hyp_52626
  have core_arithmetic_eq_lem_15176 : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have h_step_hyp_9926 : norm_integral_eq_of_measurable_lem w ^ 2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * matrixMatrixDef_4 (MatrixLinearNs1586 dep) n K.S.κ' x y * G.wt dep s t y := by
      rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266]
      exact hz.gram _ _ _ h_step_hyp_3952
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := sum_le_lem_1342 (fun l => (hS.prop_fld_1332 l).2) K.S.κ' (K.S.prop_fld_2326.trans hK.ackermannBound.2.1) s t β hβ
    rw [h_step_hyp_52626, Real.coe_toNNReal _ (sq_nonneg _), h_step_hyp_9926]
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := hK.ackermannBound
    linarith
  have abs_sum_le_lem_246 : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) core_arithmetic_eq_lem_15176
  have h_lt_hyp_1372 : 0 < v := by exact_mod_cast abs_sum_le_lem_246
  have hsq : K.lam / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul abs_sum_le_lem_246.le]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have h_sqrt_le_hyp_24 : K.lam / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul abs_sum_le_lem_246.le]
    exact hsq
  have core_arithmetic_exists_lem_630 : y'.step ((l : ℝ) / N) = y.step l := by
    rw [h_step_hyp_8376, FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero h_le_hyp_1950.ne')]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
  have hr := hK.convex_measure_lt_lem_126 35
  have hR := h_le_hyp_11796 A P y' w v e (K.coreArithmeticDef_1504 35) ((l : ℝ) / N) h_lt_hyp_1372 hr hnorm has_deriv_eq_lem_62
  rw [core_arithmetic_exists_lem_630] at hR
  have hshift : ConvexMeasureNs2062.convexMeasureDef_34 (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (abs_le_lem_332 w _ _).trans ?_
    rw [h_step_hyp_50254 _ w v h_lt_hyp_1372 hnorm, h_step_hyp_50254 _ w v h_lt_hyp_1372 hnorm]
    refine (h_step_hyp_44056 _ _ _ (Real.sqrt_pos.2 abs_sum_le_lem_246)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) val_fld_4140]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl val_fld_4140.le]
  have he : e ≤ 2 * K.coreArithmeticDef_1504 52 := by
    have hs := (hG.prop_fld_1080 1 s t hw.1).2
    have h_le_hyp_4054 : 100 * K.coreArithmeticDef_1504 60 ≤ K.coreArithmeticDef_1504 52 := hK.core_arithmetic_le_lem_574 (by norm_num)
    have h_step_hyp_9322 := hK.core_arithmetic_le_lem_3718
    have hX : K.S.zmodDef_180 * (K.Q : ℝ) ≤ K.coreArithmeticDef_1504 60 := by
      refine le_trans ?_ hK.zmodDef_180.2
      have : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this hK.zmodDef_180.1
    have : K.S.zmodDef_180 * ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ K.S.zmodDef_180 * (2 * K.Q) := mul_le_mul_of_nonneg_left hs hK.zmodDef_180.1
    rw [h_step_hyp_48986]
    linarith [(hK.convex_measure_lt_lem_126 60).le]
  have h_eq_hyp_4880 : e / K.coreArithmeticDef_1504 35 ≤ 2 / (K.Q : ℝ) ^ 17 := by
    rw [div_le_div_iff₀ hr (hK.core_arithmetic_le_lem_4584 17)]
    have := hK.core_arithmetic_eq_lem_15244 (a := 17) (i := 35) (j := 52) rfl
    have h2 := mul_le_mul_of_nonneg_right he (hK.core_arithmetic_le_lem_4584 17).le
    linarith
  have h_step_hyp_56404 : 2 * (e / K.coreArithmeticDef_1504 35) ^ 2 ≤ 8 / (K.Q : ℝ) ^ 34 := by
    have he0 : 0 ≤ e / K.coreArithmeticDef_1504 35 := div_nonneg (le_trans dist_nonneg has_deriv_eq_lem_62) hr.le
    have h1 := pow_le_pow_left₀ he0 h_eq_hyp_4880 2
    have h2 : (2 / (K.Q : ℝ) ^ 17) ^ 2 = 4 / (K.Q : ℝ) ^ 34 := by rw [div_pow, ← pow_mul]; norm_num
    rw [h2] at h1
    have h3 : 8 / (K.Q : ℝ) ^ 34 = 2 * (4 / (K.Q : ℝ) ^ 34) := by ring
    rw [h3]
    linarith
  have h_integral_hyp_2 : 2 * K.coreArithmeticDef_1504 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h_sqrt_le_hyp_24) (hK.core_arithmetic_le_lem_4584 35)]
    have h1 := hK.core_arithmetic_eq_lem_15244 (a := 35) (i := 0) (j := 35) rfl
    rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878] at h1
    linarith
  have h_step_hyp_47216 : 8 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.core_arithmetic_le_lem_4584 32
    have h_eq_hyp_1734 : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have h_eq_hyp_7240 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have h_le_hyp_5894 : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.core_arithmetic_le_lem_2252 hK.core_arithmetic_le_lem_2252 (by norm_num) hQ.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have h_le_hyp_13352 : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul h_le_hyp_5894 hK.core_arithmetic_le_lem_2252 (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [h_eq_hyp_1734, h_eq_hyp_7240, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 8 / (K.Q : ℝ) ^ 2 ≤ 8 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_le_hyp_5894
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_le_hyp_13352
    linarith
  show ConvexMeasureNs2062.convexMeasureDef_34 (A.red P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc ConvexMeasureNs2062.convexMeasureDef_34 (A.red P (y.step l)) (w.step b)
      ≤ ConvexMeasureNs2062.convexMeasureDef_34 (A.red P (y.step l)) (w.step ((l : ℝ) / N)) + ConvexMeasureNs2062.convexMeasureDef_34 (w.step ((l : ℝ) / N)) (w.step b) :=
        ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end Arithmetic2.E.CoreArithmeticNs3364
