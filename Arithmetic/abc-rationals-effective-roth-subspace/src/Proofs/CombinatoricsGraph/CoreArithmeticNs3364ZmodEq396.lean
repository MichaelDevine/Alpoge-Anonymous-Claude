import Proofs.CombinatoricsGraph.CoreArithmeticNs3364WeightsAbsLe1072Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3364ConvexMeasureIff
import Proofs.CombinatoricsGraph.CoreArithmeticNs3364FrameZmodPrime
import Proofs.CoreArithmetic.GFramesCoreArithmetic638
import Proofs.CoreArithmetic.CoreArithmeticNs2860CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

private theorem zmod_eq_lem_396 {ι : Type} {dep : ι → ℕ} {N q : ℕ}
    (hq : IsUnit (q : ZMod N)) (CombinatoricsGraphNs978 : ι → ℕ) (z : ι → ℤ) (E : MatrixLinearNs1586 dep → towerBound → ZMod N) :
    absZmodZmodDef_8 q CombinatoricsGraphNs978 z E = fun α ω =>
      ((if α.2 then hq.unit ^ CombinatoricsGraphNs978 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 α.1) else 1 : (ZMod N)ˣ) : ZMod N) *
        G.coreArithmeticDef_638 (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [absZmodZmodDef_8, G.coreArithmeticDef_638, G.matrix_linear_exists_lem]

private theorem abs_le_lem_332 {L : Type*} [CoreArithmeticExtendNs4 L] (w : FilteredRingGrading L) (x x' : ℝ) :
    ConvexMeasureNs2062.convexMeasureDef_34 (w.step x) (w.step x') ≤ |ConvexMeasureNs2062.val (w.step x) - ConvexMeasureNs2062.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [ConvexMeasureNs2062.convex_measure_le_lem_2826, ConvexMeasureNs2062.convex_measure_eq_lem_1834 (w.anti h)]
    exact le_abs_self _
  · rw [ConvexMeasureNs2062.convex_measure_eq_lem_1834 (w.anti h), abs_sub_comm]
    exact le_abs_self _

private theorem combinatorics_graph_le_lem_692 (Q : ℝ) (hQ : 100 ≤ Q) :
    8 / Q ^ 34 + 4 / Q ^ 35 ≤ 1 / Q ^ 32 := by
  have h0 : 0 < Q := by linarith
  have h_le_hyp_13352 : 8 * Q + 4 ≤ Q ^ 3 := by nlinarith [mul_le_mul hQ hQ (by norm_num) h0.le]
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  calc (8 * Q ^ 35 + Q ^ 34 * 4) * Q ^ 32 = (8 * Q + 4) * Q ^ 66 := by ring
    _ ≤ Q ^ 3 * Q ^ 66 := by gcongr
    _ = 1 * (Q ^ 34 * Q ^ 35) := by ring

namespace CoreArithmeticLawsNs2
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : CoreArithmeticLawsNs2 K dep τ)

private theorem sum_le_lem_1342 (hs : CardStruct94 K dep τ) {κ : ℝ} (hκ : 0 ≤ κ)
    {s t : WittSubspaceNs122 dep → ℝ≥0} (hw : IsCoreArithmeticExistsPred78 s t) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x y * G.wt dep s t y :=
    fun x y => by
      have : 0 ≤ matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x y := by unfold matrixMatrixDef_4; split_ifs <;> positivity
      positivity
  obtain ⟨β, hβ⟩ := hw.2
  have hj := G.abs_lt_lem_466 (fun l => (hs.prop_fld_90 l).2) β
  obtain ⟨x₀, hx₀, hg⟩ : ∃ x₀ : MatrixLinearNs1586 dep × Fin n, 1 / 2 ≤ G.wt (n := n) dep s t x₀ ∧
      κ ≤ matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x₀ x₀ := by
    have hg : ∀ b, κ ≤ matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ ((β, b), ⟨_, hj⟩) ((β, b), ⟨_, hj⟩) := fun b => by
      simp [matrixMatrixDef_4]; nlinarith
    rcases hβ with hβ | hβ
    exacts [⟨((β, false), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩,
      ⟨((β, true), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩]
  have hdiag := (Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ x₀)).trans
    (Finset.single_le_sum (f := fun x => ∑ y, _) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
      (Finset.mem_univ x₀))
  have hx : (1 / 2 : ℝ) ≤ G.wt (n := n) dep s t x₀ := by exact_mod_cast hx₀
  nlinarith [mul_le_mul hx hx (by norm_num) (by linarith)]

theorem combinatorics_graph_prop_of_abs_lem_40 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (N c : ℕ) (z : ι → ℤ)
    (s t : WittSubspaceNs122 dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b δ : ℝ) (hN : 0 < N) (hw : IsCoreArithmeticExistsPred78 s t)
    (hy : K.CoreArithmeticNs3568 (G.matrix_linear_exists_lem dep z a.frame) ((N : ℝ≥0) • G.wt dep s t) y (N * K.mvpolyPolyFinrankDef 52) 90 c)
    (hl : |(l : ℝ) / N - b| ≤ δ) :
    a.CombinatoricsGraphNs180 (y.step l) (a.coreArithmeticDef_2120 z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * δ / K.coreArithmeticDef_152)
      (c + 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := core_arithmetic_eq_lem_20226
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_step_hyp_44056, h_step_hyp_50254, -, h_le_hyp_11796⟩ := CoreArithmeticNs2860.core_arithmetic_eq_lem_17328
  obtain ⟨h_step_hyp_32352, B, hB, hT⟩ := hy
  obtain ⟨h_nat_deg_eq_hyp, IsPolyCoeffNatDegLePred6⟩ := h_step_hyp_32352.matrix_linear_eq_lem_192 h l
  have val_fld_4140 := h.core_arithmetic_le_lem_2562
  refine ⟨h_nat_deg_eq_hyp, ?_, insert a.q B, ?_, fun P hP h_le_hyp_15198 => ?_⟩
  · have h_le_hyp_11280 : (100 : ℝ) ≤ K.D₀ := by
      have := h.core_arithmetic_le_lem_3370 (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (h.combinatorics_graph_le_lem_480.trans h.low.2.2.1)
    push_cast
    linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c * K.μ + 1 := by linarith
      _ ≤ ((c + 2 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [h.card_le_lem_364]
  rw [Finset.mem_insert, not_or] at h_le_hyp_15198
  refine ⟨h_le_hyp_15198.1, fun E hE => ?_⟩
  set E' : MatrixLinearNs1586 dep → towerBound → ZMod ((P : ℕ) ^ n) :=
    fun α ω => G.coreArithmeticDef_638 (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ n))) (fun α => E α ω) α
  have h_exp_le_hyp_114 : ConvexMeasureNs634 ((P : ℕ) ^ n) (G.matrix_linear_exists_lem dep z a.frame) E' (90 * K.π) :=
    hH _ a.frame E _ (G.matrix_linear_exists_lem dep z a.frame) (G.coreArithmeticDef_638 fun l => (z l : ZMod ((P : ℕ) ^ n))) hE
      (G.surj_iff_lem_34 _) fun ω => by
        funext ⟨β, b⟩
        cases b <;> simp [G.coreArithmeticDef_638, G.matrix_linear_exists_lem]
  have hdy :
      dist (A.primeDef_126 P y) (K.level.IsAbsExistsPred204 P E' ((N : ℝ≥0) • G.wt dep s t)) ≤ N * K.mvpolyPolyFinrankDef 52 :=
    hT P hP h_le_hyp_15198.2 E' (by exact_mod_cast h_exp_le_hyp_114)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun e => h_le_hyp_15198.1 (Subtype.ext e.symm)
  have h_step_hyp_3952 : MatrixLinearNs1134 fun ω α => absZmodZmodDef_8 (a.q : ℕ) a.val_fld_5054 z E α ω :=
    combinatorics_graph_eq_of_zmod_lem_92 _ z E hq hE.1
  have hunit : K.level.IsAbsExistsPred204 P (absZmodZmodDef_8 (a.q : ℕ) a.val_fld_5054 z E) (G.wt dep s t) =
      K.level.IsAbsExistsPred204 P E' (G.wt dep s t) := by
    rw [zmod_eq_lem_396 hq]
    exact K.level.prop_fld_2242 P hP E' _ _ h_exp_le_hyp_114.1
  set w := K.level.prime_eq_fld P (absZmodZmodDef_8 (a.q : ℕ) a.val_fld_5054 z E) (G.wt dep s t)
  have h_step_hyp_47996 : dist w (K.level.IsAbsExistsPred204 P E' (G.wt dep s t)) ≤
      K.level.coreArithmeticDef_684 * ∑ x, (G.wt (n := n) dep s t x : ℝ) := by
    rw [← hunit]
    exact K.level.prop_fld_1700 P hP _ _ h_step_hyp_3952
  have val_fld_4070 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h_le_hyp_1950 : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with h_step_hyp_8376
  have hzs : K.level.IsAbsExistsPred204 P E' (G.wt dep s t) =
      (N : ℝ≥0)⁻¹ • K.level.IsAbsExistsPred204 P E' ((N : ℝ≥0) • G.wt dep s t) := by
    rw [← (K.level.prop_fld_56 P hP).smul E' _ _ h_exp_le_hyp_114.1, inv_smul_smul₀ h_le_hyp_1950.ne']
  have core_arithmetic_eq_lem_3242 : dist (A.primeDef_126 P y') (K.level.IsAbsExistsPred204 P E' (G.wt dep s t)) ≤ K.mvpolyPolyFinrankDef 52 := by
    rw [hzs, h_step_hyp_8376, MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (A.primeDef_126 P y) (K.level.IsAbsExistsPred204 P E' ((N : ℝ≥0) • G.wt dep s
        t))
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.mvpolyPolyFinrankDef 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.mvpolyPolyFinrankDef 52 := by push_cast; field_simp
  set e := K.mvpolyPolyFinrankDef 52 + K.level.coreArithmeticDef_684 * ∑ x, (G.wt (n := n) dep s t x : ℝ) with h_step_hyp_48986
  have has_deriv_eq_lem_62 : dist (A.primeDef_126 P y') w ≤ e := by
    linarith [dist_triangle (A.primeDef_126 P y') (K.level.IsAbsExistsPred204 P E' (G.wt dep s t)) w, dist_comm w
      (K.level.IsAbsExistsPred204 P E' (G.wt dep s t))]
  have hex := K.level.isExact P hP
  have hnorm : w.schemes_curves_eq_lem_2 = ProbabilityTheory.gaussianReal 0 (norm_integral_eq_of_measurable_lem w ^ 2).toNNReal :=
    hex.normal _ _ h_step_hyp_3952
  set v : ℝ≥0 := (norm_integral_eq_of_measurable_lem w ^ 2).toNNReal with h_step_hyp_52626
  obtain ⟨hκ₁, hκ₂, -⟩ := h.artinGaloisDef_72
  have core_arithmetic_eq_lem_15176 : K.coreArithmeticDef_152 ^ 2 / 12 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have h_step_hyp_9926 : norm_integral_eq_of_measurable_lem w ^ 2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) *
        matrixMatrixDef_4 (MatrixLinearNs1586 dep) n K.level.κ' x y * G.wt dep s t y := by
      rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266]
      exact hz.gram _ _ _ h_step_hyp_3952
    rw [h_step_hyp_52626, Real.coe_toNNReal _ (sq_nonneg _), h_step_hyp_9926]
    linarith [sum_le_lem_1342 hs (K.level.prop_fld_2326.trans hκ₂) hw]
  have abs_sum_le_lem_246 : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) core_arithmetic_eq_lem_15176
  have h_lt_hyp_1372 : 0 < v := by exact_mod_cast abs_sum_le_lem_246
  have hsq : K.coreArithmeticDef_152 / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul abs_sum_le_lem_246.le]
    exact Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
  have h_sqrt_le_hyp_24 : K.coreArithmeticDef_152 / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rwa [mul_comm (2 * Real.pi), Real.sqrt_mul abs_sum_le_lem_246.le]
  have core_arithmetic_exists_lem_630 : y'.step ((l : ℝ) / N) = y.step l := by
    rw [h_step_hyp_8376, FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero h_le_hyp_1950.ne')]
    congr 1
    push_cast
    field_simp
  have hr := h.core_arithmetic_le_lem_6698 35
  have hR := h_le_hyp_11796 A P y' w v e (K.mvpolyPolyFinrankDef 35) ((l : ℝ) / N) h_lt_hyp_1372 hr hnorm has_deriv_eq_lem_62
  rw [core_arithmetic_exists_lem_630] at hR
  have hshift : ConvexMeasureNs2062.convexMeasureDef_34 (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * δ / K.coreArithmeticDef_152 := by
    refine (abs_le_lem_332 w _ _).trans ?_
    rw [h_step_hyp_50254 _ w v h_lt_hyp_1372 hnorm, h_step_hyp_50254 _ w v h_lt_hyp_1372 hnorm]
    refine (h_step_hyp_44056 _ _ _ (Real.sqrt_pos.2 abs_sum_le_lem_246)).trans ?_
    have hδ : 0 ≤ δ := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) val_fld_4140]
    nlinarith [mul_le_mul_of_nonneg_left hsq hδ, mul_le_mul_of_nonneg_right hl val_fld_4140.le]
  have he : e ≤ 2 * K.mvpolyPolyFinrankDef 52 := by
    have h_sum_hyp_258 := (sum_le_lem_398 h hs 1 s t hw.1).2
    have h_le_hyp_4054 : 100 * K.mvpolyPolyFinrankDef 60 ≤ K.mvpolyPolyFinrankDef 52 := h.core_arithmetic_le_lem_548 (by norm_num)
    have hX : K.level.coreArithmeticDef_684 * (K.Q : ℝ) ≤ K.mvpolyPolyFinrankDef 60 :=
      le_trans (mul_le_mul_of_nonneg_left (by nlinarith [h.core_arithmetic_le_lem_3718]) h.prop_fld_1426.1) h.prop_fld_1426.2
    have := mul_le_mul_of_nonneg_left h_sum_hyp_258 h.prop_fld_1426.1
    rw [h_step_hyp_48986]
    linarith [(h.core_arithmetic_le_lem_6698 60).le]
  have h_eq_hyp_4880 : e / K.mvpolyPolyFinrankDef 35 ≤ 2 / (K.Q : ℝ) ^ 17 := by
    rw [div_le_div_iff₀ hr (h.core_arithmetic_le_lem_914 17)]
    have := h.core_arithmetic_eq_lem_7064 (a := 17) (i := 35) (j := 52) rfl
    linarith [mul_le_mul_of_nonneg_right he (h.core_arithmetic_le_lem_914 17).le]
  have h_step_hyp_56404 : 2 * (e / K.mvpolyPolyFinrankDef 35) ^ 2 ≤ 8 / (K.Q : ℝ) ^ 34 := by
    have he0 : 0 ≤ e / K.mvpolyPolyFinrankDef 35 := div_nonneg (dist_nonneg.trans has_deriv_eq_lem_62) hr.le
    have h1 := pow_le_pow_left₀ he0 h_eq_hyp_4880 2
    rw [show (2 / (K.Q : ℝ) ^ 17) ^ 2 = 4 / (K.Q : ℝ) ^ 34 by rw [div_pow, ← pow_mul]; norm_num]
      at h1
    rw [show 8 / (K.Q : ℝ) ^ 34 = 2 * (4 / (K.Q : ℝ) ^ 34) by ring]
    linarith
  have h_integral_hyp_2 : 2 * K.mvpolyPolyFinrankDef 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h_sqrt_le_hyp_24) (h.core_arithmetic_le_lem_914 35)]
    have := h.core_arithmetic_eq_lem_7064 (a := 35) (i := 0) (j := 35) rfl
    rw [CombinatoricsGraphNs514.core_arithmetic_eq_lem_9314] at this
    linarith
  have h_step_hyp_47216 := combinatorics_graph_le_lem_692 (K.Q : ℝ) h.core_arithmetic_le_lem_5358
  calc ConvexMeasureNs2062.convexMeasureDef_34 (A.red P (y.step l)) (w.step b)
      ≤ ConvexMeasureNs2062.convexMeasureDef_34 (A.red P (y.step l)) (w.step ((l : ℝ) / N)) +
          ConvexMeasureNs2062.convexMeasureDef_34 (w.step ((l : ℝ) / N)) (w.step b) := ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * δ / K.coreArithmeticDef_152 := by linarith

end CoreArithmeticLawsNs2

end ExplicitBounds.CoreArithmeticNs3364
