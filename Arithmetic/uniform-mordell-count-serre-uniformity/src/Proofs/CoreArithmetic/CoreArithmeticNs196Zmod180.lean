module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs196ZmodPrime12
import all Proofs.ConvexMeasure.ConvexMeasureNs450ConvexMeasureMem
import all Proofs.ConvexMeasure.ConvexMeasureNs450PolynomialRingsNs2238

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs196
open CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 ConvexMeasureNs450
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j} [W.IsDense]
  {O : ConvexMeasureNs1798 D η l G} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) {c : ℝ≥0} {γ : ℝ → ℝ≥0} {q : ConvexMeasureNs1340 W (j + 1)}

abbrev zmodDef_180 (p j : ℕ) : towerBound → ZMod (p ^ (j + 1)) := artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 0)
abbrev zmodDef_270 (p j : ℕ) : towerBound → ZMod (p ^ (j + 1)) := artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 1)

theorem zmod_eq_lem_962 (X Y : towerBound → ZMod (p ^ (j + 1))) : absZmodDef_14 X Y ((0 : ZMod p) : OnePoint (ZMod p)) = X := by
  simp [absZmodDef_14]
theorem zmod_eq_lem_728 (X Y : towerBound → ZMod (p ^ (j + 1))) :
    absZmodDef_14 X Y ((1 : ZMod p) : OnePoint (ZMod p)) = fun ω => X ω + Y ω := by
  simp [absZmodDef_14, ZMod.val_one]
theorem core_arithmetic_eventually_lem_72 : IsConvexMeasureEqPred148 j ((0 : ZMod p) : OnePoint (ZMod p)) = zmodZmodDef_66 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 0) := by simp [IsConvexMeasureEqPred148, ConvexMeasureNs450.matrixDef_2, absZmodDef_44]

include h hG
theorem core_arithmetic_prop_lem_2046 (hq : O.Lift c γ q) {s : OnePoint (AlgClosureLoc6 p)} (hs : s ∉ primeDef_168 p ∨ ∃ t, linear_recurrence_le_lem p t = s) :
    let z := primeDef_210 (q (zmodDef_180 p j)) (q (fun ω => zmodDef_180 p j ω + zmodDef_270 p j ω) ⊞₂ c • G.up (j + 1) (zmodDef_270 p j)) (q (zmodDef_270 p j))
    convexMeasureDef_844 p (primeDef_168 p) z s ∈ IsAbsExistsPred384 G 1 ∧ O.matrixLinearDef_1292 (convexMeasureDef_844 p (primeDef_168 p) z s) = zmodDef_154 O γ s ⊞₂ (c + c) • V' O 1 := by
  have mid := combinatorics_graph_eq_lem_2814 h hG hq (g := 1) rfl (1 : ZMod p)
  rw [zmodDef_82, convexMeasureDef_462, zmod_eq_lem_728] at mid
  exact polynomial_rings_mem_of_has_deriv_deriv_lem h hG hq.convex_measure_ne_zero_lem_166 rfl (core_arithmetic_eventually_lem_72 (p := p) ▸ combinatorics_graph_eq_lem_484 h hG hq 1) mid (combinatorics_graph_eq_lem_1062 h hG hq 1) (add_zero _)
    (by rw [zero_add]) hs

theorem core_arithmetic_prop_lem_1914 (hq : O.Lift c γ q) {s : OnePoint (AlgClosureLoc6 p)} (hs : s ∉ primeDef_168 p ∨ ∃ t, linear_recurrence_le_lem p t = s) :
    let z := primeDef_210 (q (zmodDef_180 p j) ⊞₂ c • G.up (j + 1) (zmodDef_270 p j)) (q fun ω => zmodDef_180 p j ω + zmodDef_270 p j ω) (q (zmodDef_270 p j))
    convexMeasureDef_844 p (primeDef_168 p) z s ∈ IsAbsExistsPred384 G 1 ∧ O.matrixLinearDef_1292 (convexMeasureDef_844 p (primeDef_168 p) z s) = zmodDef_154 O γ s ⊞₂ (c + c) • V' O 1 := by
  obtain ⟨g, f⟩ := matrix_linear_exists_of_zmod_lem_2 (1 : MatrixLinearNs806 p j) (1 : ZMod p)
  have mid := combinatorics_graph_eq_lem_2814 h hG hq (g := g) f.span (0 : ZMod p)
  have fst := combinatorics_graph_eq_lem_484 h hG hq g
  have snd := combinatorics_graph_eq_lem_1062 h hG hq g
  rw [zmodDef_82, convexMeasureDef_462, zmod_eq_lem_962] at mid
  rw [f.line, f.prop_fld_2072, zmod_eq_lem_728] at fst
  rw [f.prop_fld_490, f.prop_fld_2012] at snd
  exact polynomial_rings_mem_of_has_deriv_deriv_lem h hG hq.convex_measure_ne_zero_lem_166 f.span mid fst snd (add_zero _) (by rw [add_zero]) hs

theorem core_arithmetic_prop_of_zmod_lem_62 (hq : O.Lift c γ q) (s : ZMod p) :
    let u := (q (zmodDef_180 p j) ⊞₂ q (zmodDef_270 p j)) ⊞₂ zmodDef_82 q (fun E => c • G.up (j + 1) E) 1 s
    u ∈ IsAbsExistsPred384 G 1 ∧
      O.matrixLinearDef_1292 u = O.Z.F (γ + γ) (IsConvexMeasureEqPred148 j s) ⊞₂ O.Z.F γ (IsConvexMeasureEqPred148 j OnePoint.infty) ⊞₂ (c + c) • V' O 1 := by
  have flat : zmodDef_82 q q 1 (s : OnePoint (ZMod p)) = q (zmodDef_180 p j) ⊞₂ q (zmodDef_270 p j) := by
    simpa only [nsmul_eq_mul, zmodDef_82, convexMeasureDef_462, absZmodDef_14, absZmodDef_26] using
      (hq.mono h hG hq le_rfl fun _ _ => le_rfl).polynomial_rings_eq_zero_lem_4 hq.convex_measure_eq_lem_1910.eqv hq.convex_measure_eq_lem_1910.eqv s.val (lin_indep_zmod_exists_lem 1)
  obtain ⟨mem, matrixLinearDef_1292⟩ := convex_measure_eq_lem_6912 h hG hq hq 1 (s : OnePoint (ZMod p))
  obtain ⟨mem', h_step_hyp_50778⟩ := convex_measure_eq_lem_6490 h hG hq 1 (s : OnePoint (ZMod p))
  have ind := lin_indep_zmod_prop_lem_2 (lin_indep_zmod_eq_lem_8 (1 : MatrixLinearNs806 p j)) (s : OnePoint (ZMod p))
  have d₀ := ind.ne_zero 0
  have d₁ := ind.ne_zero 1
  have F₀ := O.abs_eq_lem_1128 h hG 1 hq.convex_measure_ne_zero_lem_166 d₀
  have convex_measure_nonempty_lem_14 := (convex_measure_eq_lem_2002 (abs_exists_lem_500 O.Z d₀) (abs_exists_lem_500 O.Z d₁)
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact O.Z.integral_ne_zero_of_lin_indep_zmod_lem ha hb ind)
    ⟨γ, hq.convex_measure_ne_zero_lem_166, rfl⟩ ⟨γ, hq.convex_measure_ne_zero_lem_166, rfl⟩ ⟨γ, hq.convex_measure_ne_zero_lem_166, rfl⟩ (abs_exists_lem_500 O.Z d₁).zero).2.2
  have prod := (O.convex_measure_prop_lem_998 h hG ((O.abs_prop_lem_60 h hG 1).box _ F₀ _ (O.abs_eq_lem_1128 h hG 1 hq.convex_measure_ne_zero_lem_166 d₁)) F₀ c c c c).2
  rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2852, ← O.Z.convex_measure_eq_lem_6122 hq.convex_measure_ne_zero_lem_166 hq.convex_measure_ne_zero_lem_166 d₀] at convex_measure_nonempty_lem_14
  rw [← convex_measure_eq_lem_5054, convex_measure_mem_lem_142] at prod
  rw [← flat]
  refine ⟨MatrixLinearNs606.convex_measure_mem_lem_182 (mem.box h hG mem'), ?_⟩
  rw [O.convex_measure_eq_lem_3826 h hG (MatrixLinearNs606.convex_measure_mem_lem_182 mem) (MatrixLinearNs606.convex_measure_mem_lem_182 mem'), matrixLinearDef_1292, h_step_hyp_50778, convex_measure_eq_lem_5090 _ (c • V' O 1), convex_measure_eq_lem_5090 _ (c • V' O 1)]
  exact prod.trans ((convex_measure_eq_lem_5090 _ _).trans (congrArg (· ⊞₂ _) convex_measure_nonempty_lem_14))

theorem core_arithmetic_prop_of_zmod_lem_58 (s : ZMod p) :
    let γ := (lo η l).toNNReal • convexMeasureDef_566 η l
    dist (polynomial_rings_prop_of_mvpoly_poly_lem_412 O γ 1 (zmodPrimeDef_12 p) s) (O.Z.F (γ + γ) (IsConvexMeasureEqPred148 j s) ⊞₂ O.Z.F γ (IsConvexMeasureEqPred148 j OnePoint.infty)) ^ 2 ≤
      2 * (η * l) ^ 2 * absDef_16 η := by
  intro γ
  have hγ : ConvexMeasureNs1140 p γ := (convex_measure_eq_lem_6614 η l).smul _
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * (1 : ℝ≥0) * convexMeasureDef_566 η l μ := fun μ => by
    simp [γ, Real.coe_toNNReal _ (convex_measure_le_lem_4258 h).le]
  have three : 2 * Real.exp (absDef_16 η) ≤ (zmodPrimeDef_12 p).card * ((1 : ℝ≥0) : ℝ) := by
    rw [card_sum_mem_lem_6]
    push_cast
    linarith [h.core_arithmetic_le_lem_3084.2.2, h.val_fld_1200]
  have convex_measure_ne_zero_lem_166 := convex_measure_eq_zero_of_exp_lem_2 h le_rfl three eγ
  have ind := lin_indep_zmod_prop_lem_2 (lin_indep_zmod_eq_lem_8 (1 : MatrixLinearNs806 p j)) (s : OnePoint (ZMod p))
  have on := convex_measure_eq_lem_1260 hγ (zmodPrimeDef_12 p).card
  have off := convex_measure_eq_zero_lem_422 hγ
  have size : 0 ≤ η * l := mul_nonneg h.val_fld_3528.le (by linarith [h.sqrtNormIntegralDef])
  have polynomial_rings_lt_lem_158 : 0 ≤ absDef_16 η := by linarith [h.core_arithmetic_le_lem_3084.1, h.val_fld_3528]
  have sum_ne_zero_of_abs_lem : ∀ μ, |(μ - lo η l) * convexMeasureDef_566 η l μ| ≤ η * l * convexMeasureDef_566 η l μ := fun μ => by
    by_cases hw : μ ∈ coreArithmeticDef_804 η l
    · rw [convex_measure_eq_zero_lem_594 hw, NNReal.coe_one, mul_one, mul_one, abs_of_nonneg (sub_nonneg.2 hw.1.le)]
      have := hw.2
      rw [polynomial_rings_prop_lem_12] at this
      rw [lo]
      linarith
    · simp [prime_eq_zero_lem_66 hw]
  have b₀ := convex_measure_le_of_abs_lem O.Z (O.schemes_curves_eq_lem_2 h hG) h (ind.ne_zero 0) on (hγ.add hγ) size fun μ _ => by
    refine (sum_ne_zero_of_abs_lem μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    rw [(convex_measure_ne_zero_lem_166 μ).2.1, Pi.add_apply, NNReal.coe_add, eγ, card_sum_mem_lem_6]
    push_cast
    ring
  have b₁ := convex_measure_le_of_abs_lem O.Z (O.schemes_curves_eq_lem_2 h hG) h (ind.ne_zero 1) off hγ size fun μ _ => by
    refine (sum_ne_zero_of_abs_lem μ).trans_eq' (congrArg _ ?_)
    rw [(convex_measure_ne_zero_lem_166 μ).2.2, eγ]
    push_cast
    ring
  rw [polynomial_rings_eq_of_sum_lem_6 hγ 1 _ (fun μ _ => (convex_measure_ne_zero_lem_166 μ).1)]
  refine (convex_measure_eq_of_lin_indep_zmod_lem_4 O.Z ind on off (hγ.add hγ) hγ).trans_le
    ((add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt polynomial_rings_lt_lem_158]
  ring

theorem core_arithmetic_prop_of_zmod_lem_4 (hq : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • convexMeasureDef_566 η l) q) (s : ZMod p) :
    let y : ConvexMeasureNs1340 W (j + 1) := fun E => (lo η l).toNNReal • G.up (j + 1) E
    dist (convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 (q (zmodDef_180 p j)) (q (fun ω => zmodDef_180 p j ω + zmodDef_270 p j ω) ⊞₂ y (zmodDef_270 p j)) (q (zmodDef_270 p j)))
      (linear_recurrence_le_lem p s)) ((q (zmodDef_180 p j) ⊞₂ q (zmodDef_270 p j)) ⊞₂ zmodDef_82 q y 1 s) ^ 2 ≤ 2 * (η * l) ^ 2 * absDef_16 η := by
  obtain ⟨mem, matrixLinearDef_1292⟩ := core_arithmetic_prop_lem_2046 h hG hq (.inr ⟨(s : OnePoint (ZMod p)), rfl⟩)
  obtain ⟨mem', h_step_hyp_50778⟩ := core_arithmetic_prop_of_zmod_lem_62 h hG hq s
  have T := IsCoreArithmeticEqPred2 O h hG 1
  intro y
  rw [← O.convex_measure_eq_lem_1738 h hG mem mem', matrixLinearDef_1292, h_step_hyp_50778, abs_eq_of_zmod_lem_6, T.convex_measure_eq_lem_7224 (card_zmod_mem_lem h hG hq.convex_measure_ne_zero_lem_166 1 _ _)
    (T.zmod_mem_lem_10 (convex_measure_eq_lem_7208 O h hG 1 (hq.convex_measure_ne_zero_lem_166.add hq.convex_measure_ne_zero_lem_166) (convex_measure_ne_zero_lem_134 _ _)) (convex_measure_eq_lem_7208 O h hG 1 hq.convex_measure_ne_zero_lem_166 (convex_measure_ne_zero_lem_134 _ _)))]
  exact core_arithmetic_prop_of_zmod_lem_58 h hG s

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs196
