import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part4

section

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace CoreArithmeticConeNs4

section Cone
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem convex_measure_eq_lem_5946 (x y : X) : tensorLiouvilleDef_126 x (x ⊞₂ y) = norm_integral_eq_of_measurable_lem x ^ 2 + tensorLiouvilleDef_126 x y := by
  rw [tensorLiouvilleDef_126, convex_measure_le_lem_3988, convex_measure_le_lem_3588, tensorLiouvilleDef_126]; ring

theorem core_arithmetic_mem_lem_438 (x y : X) : dist (x ⊞₂ y) ((2 : ℝ≥0) • x) ^ 2 = dist x y ^ 2 := by
  rw [abs_le_lem_16, abs_le_lem_16 x y, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 (x ⊞₂ y) x,
      convex_measure_eq_lem_5946]
  push_cast; ring
end Cone

section Span
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {Γ Δ : Type}

theorem mvpoly_poly_sum_eq_lem {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {a b : W.M.F} (ha : ConvexMeasureConeNs14 a)
    (hb : ConvexMeasureConeNs14 b)
    (hab : ConvexMeasureConeNs14 (a ⊞₂ b)) (fa : ConvexMeasureConeNs2 Z a) (fb : ConvexMeasureConeNs2 Z b) {x x' y y' : W.M.F}
    (hx : x ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hx' : x' ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hy : ConvexMeasureConeNs2 Z' y) (hy' : ConvexMeasureConeNs2 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ tensorLiouvilleDef_126 (x ⊞₂ y) (x' ⊞₂ y') =
        tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 y y' := by
  obtain ⟨B, hB, hB'⟩ := h.core_arithmetic_ne_zero_lem_424
  have flat := abs_exists_lem_396 a b
  refine (convex_measure_eq_lem_2246 (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ hx hx' (hy.IsTensorLiouvilleLtPred hB')
      (hy'.IsTensorLiouvilleLtPred hB')).imp_right And.left
  rintro _ ⟨c, d, rfl⟩
  exact ⟨convex_measure_prop_lem_88 ha hb hab (fun q hq =>
      ⟨ha.convex_measure_eq_zero_lem_634 (fa.convex_measure_eq_lem_4508 h.1) hq, hb.convex_measure_eq_zero_lem_634 (fb.convex_measure_eq_lem_4508 h.1) hq⟩) c d,
    (closed_abs_eq_lem_8 B).1.box _ ((closed_abs_eq_lem_8 B).1.smul c _ (fa.on hB)) _ ((closed_abs_eq_lem_8 B).1.smul d _ (fb.on hB))⟩
end Span

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n j : ℕ} {η l : ℝ}

omit [Fact p.Prime] in
theorem core_arithmetic_eq_of_zmod_lem_196 {E₁ E₂ : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => -E₂ ω) (mvpolyPolyDef_42 E₁ E₂ 0)) := by
  have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h
    { toFun := fun q => (-q.2, q.1), invFun := fun q => (q.2, -q.1),
      left_inv := fun q => by simp, right_inv := fun q => by simp }
  convert this using 1
  funext ω
  simp [mvpolyPolyDef_42, mvpoly_poly_eq_lem_28]

theorem core_arithmetic_prop_of_zmod_lem_76 {E₁ E₂ : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₂ (mvpolyPolyDef_42 E₁ E₂ (-1))) ∧ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 E₁ E₂ 0) (mvpolyPolyDef_42 E₁ E₂ (-1))) := by
  obtain ⟨h_eq_hyp_9048, tensorLiouvilleDef_56, ind⟩ := convex_measure_iff_lem_102.1 (CoreArithmeticNs2200.convex_measure_eq_lem_7176 h (-1))
  obtain ⟨core_arithmetic_mem_lem_1174, indA⟩ := CoreArithmeticNs3634.shift tensorLiouvilleDef_56 ind.symm fun c => c
  have e : (fun ω => E₂ ω + mvpolyPolyDef_42 E₁ E₂ (-1) ω) = mvpolyPolyDef_42 E₁ E₂ 0 := funext fun ω => by simp [mvpolyPolyDef_42]
  rw [e] at core_arithmetic_mem_lem_1174 indA
  exact ⟨convex_measure_iff_lem_102.2 ⟨tensorLiouvilleDef_56, h_eq_hyp_9048, ind.symm⟩, convex_measure_iff_lem_102.2 ⟨core_arithmetic_mem_lem_1174, h_eq_hyp_9048, indA⟩⟩

variable (T : TowerConstants W n l η)

theorem core_arithmetic_eq_of_zmod_lem_246 (hj : j < n) (hle : Le (T.G j) (T.G (j + 1)))
    (hU : ConvexMeasureStruct116 fun E => T.G (j + 1) E ⊞₂ T.G j E)
    (h_step_hyp_31472 : Le (fun E => T.G (j + 1) E ⊞₂ T.G j E) fun E => T.G (j + 1) E ⊞₂ T.G j E)
    {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (σ : ℤ) :
    poly_eq_lem_2 T j E₁ E₂ 0 ⊞₂ poly_eq_lem_2 T j E₁ E₂ (-1) =
      zmodDef_76 η l • ((T.G (j + 1) (mvpolyPolyDef_42 E₁ E₂ σ) ⊞₂ T.G j (mvpolyPolyDef_42 E₁ E₂ σ)) ⊞₂
              (T.G (j + 1) E₂ ⊞₂ T.G j E₂)) := by
  set U : (towerBound → ZMod (p ^ n)) → W.M.F := fun E => T.G (j + 1) E ⊞₂ T.G j E
  set A := mvpolyPolyDef_42 E₁ E₂ 0
  set B := mvpolyPolyDef_42 E₁ E₂ (-1)
  obtain ⟨h_eq_hyp_3718, hAB⟩ := core_arithmetic_prop_of_zmod_lem_76 hE
  obtain ⟨u₁, tensorLiouvilleDef_56, -⟩ := convex_measure_iff_lem_102.1 hE
  obtain ⟨core_arithmetic_mem_lem_1174, h_eq_hyp_9048, h_eq_hyp_7604⟩ := convex_measure_iff_lem_102.1 hAB
  have h₀ : T.G (j + 1) A ⊞₂ T.G j E₂ = T.G (j + 1) A ⊞₂ T.G j B := by
    have := hle _ _ (core_arithmetic_eq_of_zmod_lem_196 hE)
    rw [T.prop_fld_650 j hj.le E₂ tensorLiouvilleDef_56] at this
    rw [convex_measure_eq_lem_5090, ← this, convex_measure_eq_lem_5090]
    congr 2
    funext ω
    simp [B, mvpolyPolyDef_42]; ring
  have h₁ : T.G (j + 1) B ⊞₂ T.G j E₂ = T.G (j + 1) B ⊞₂ T.G j A := by
    have := hle _ _ h_eq_hyp_3718
    rw [convex_measure_eq_lem_5090, ← this, convex_measure_eq_lem_5090]
    congr 2
    funext ω
    simp [A, mvpolyPolyDef_42]
  have h₂ := (convex_measure_eq_lem_7626 h_eq_hyp_7604 ((T.convex_measure_le_lem_3974 (j + 1) hj).coreArithmeticDef_824 A core_arithmetic_mem_lem_1174) ((T.convex_measure_le_lem_3974 j hj.le).coreArithmeticDef_824 A core_arithmetic_mem_lem_1174)
      (hU.coreArithmeticDef_824 A core_arithmetic_mem_lem_1174)
    ((T.convex_measure_le_lem_3974 (j + 1) hj).eqv.polynomial_rings_exists_lem core_arithmetic_mem_lem_1174) ((T.convex_measure_le_lem_3974 j hj.le).eqv.polynomial_rings_exists_lem core_arithmetic_mem_lem_1174) ((T.convex_measure_le_lem_3974 j hj.le).eqv.polynomial_rings_exists_lem h_eq_hyp_9048)
    ((T.convex_measure_le_lem_3974 (j + 1) hj).eqv.polynomial_rings_exists_lem h_eq_hyp_9048)).2.2
  have h₃ : U A ⊞₂ U B = U E₂ ⊞₂ U B := by
    rw [← h_step_hyp_31472 _ _ h_eq_hyp_3718]
    congr 2
    funext ω
    simp [A, mvpolyPolyDef_42]
  have step : ∀ t : ℤ, U (mvpolyPolyDef_42 E₁ E₂ (t + 1)) ⊞₂ U E₂ = U (mvpolyPolyDef_42 E₁ E₂ t) ⊞₂ U E₂ := fun t => by
    rw [← h_step_hyp_31472 _ _ (CoreArithmeticNs2200.convex_measure_eq_lem_7176 hE t)]
    congr 2
    funext ω
    simp [mvpolyPolyDef_42]; ring
  have shift : ∀ m : ℤ, U (mvpolyPolyDef_42 E₁ E₂ (σ + m)) ⊞₂ U E₂ = U (mvpolyPolyDef_42 E₁ E₂ σ) ⊞₂ U E₂ := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [← add_assoc, step, ih]
    | pred m ih => rw [← ih, ← step, show σ + (-(m : ℤ) - 1) + 1 = σ + -(m : ℤ) by ring]
  have hσ := shift (-1 - σ)
  rw [add_sub_cancel] at hσ
  simp only [poly_eq_lem_2, ConvexMeasureNs64.convexMeasureDef_462, ConvexMeasureNs64.convex_measure_lt_lem_374]
  rw [← convex_measure_eq_lem_5054, h₀, h₁, convex_measure_eq_lem_5090 (T.G (j + 1) B), h₂, convex_measure_eq_lem_5090 (T.G j B)]
  change zmodDef_76 η l • (U A ⊞₂ U B) = zmodDef_76 η l • (U (mvpolyPolyDef_42 E₁ E₂ σ) ⊞₂ U E₂)
  rw [h₃, convex_measure_eq_lem_5090, hσ]
end Tower

end CoreArithmeticConeNs4

theorem core_arithmetic_eq_lem_24268 : CoreArithmeticConeNs4 := by
  unfold CoreArithmeticConeNs4 IsPrimeZmodLtPred2
  intro cons p _ _ CoreArithmeticNs632 n j η l S E₁ E₂ σ coreArithmeticDef_1500 h_step_hyp_46182 hj hE
  obtain ⟨hle, hU, h_step_hyp_31472⟩ := cons S coreArithmeticDef_1500 h_step_hyp_46182 hj
  obtain ⟨h_step_hyp_62058, tensorLiouvilleDef_56, iL⟩ := convex_measure_iff_lem_102.1 (CoreArithmeticNs2200.convex_measure_eq_lem_7176 hE σ)
  rw [CoreArithmeticConeNs4.core_arithmetic_eq_of_zmod_lem_246 S.T hj hle hU h_step_hyp_31472 hE σ]
  simp only [poly_eq_lem_2, ConvexMeasureNs64.convexMeasureDef_462, ConvexMeasureNs64.convex_measure_lt_lem_374]
  have hlo : 0 ≤ lo η l := by
    rw [lo]; nlinarith [coreArithmeticDef_1500.val_fld_1200, coreArithmeticDef_1500.sqrtNormIntegralDef, coreArithmeticDef_1500.val_fld_3528]
  have hw : 0 ≤ absDef_16 η := by linarith [coreArithmeticDef_1500.core_arithmetic_le_lem_3084.1, coreArithmeticDef_1500.val_fld_3528]
  have hN : ((zmodDef_76 η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ hlo
  have sum_le_lem_288 := (S.T.prop_fld_1926 (j + 1) hj _ h_step_hyp_62058).1
  have nb := (S.T.prop_fld_1926 j hj.le _ h_step_hyp_62058).1
  have n₀ := (S.T.prop_fld_1926 j hj.le _ tensorLiouvilleDef_56).1
  have n₁ := (S.T.prop_fld_1926 (j + 1) hj _ tensorLiouvilleDef_56).1
  have h_eq_hyp_5724 : dist (S.T.G j (mvpolyPolyDef_42 E₁ E₂ σ)) (S.T.G (j + 1) (mvpolyPolyDef_42 E₁ E₂ σ)) ^ 2 = absDef_16 η := by
    simpa [primeDef_64] using (S.T.core_arithmetic_le_of_zmod_lem_14 j hj 0 ⟨le_rfl, zero_le_one⟩ _ h_step_hyp_62058).2.2
  have d₀ : dist (S.T.G j E₂) (S.T.G (j + 1) E₂) ^ 2 = absDef_16 η := by
    simpa [primeDef_64] using (S.T.core_arithmetic_le_of_zmod_lem_14 j hj 0 ⟨le_rfl, zero_le_one⟩ _ tensorLiouvilleDef_56).2.2
  have span := fun x x' y y' : S.W.M.F => CoreArithmeticConeNs4.mvpoly_poly_sum_eq_lem (x := x) (x' := x') (y := y)
      (y' := y') iL ((S.T.convex_measure_le_lem_3974 (j + 1) hj).coreArithmeticDef_824 _ h_step_hyp_62058) ((S.T.convex_measure_le_lem_3974 j hj.le).coreArithmeticDef_824 _ h_step_hyp_62058)
    (hU.coreArithmeticDef_824 _ h_step_hyp_62058) ((S.T.convex_measure_le_lem_3974 (j + 1) hj).eqv.polynomial_rings_exists_lem h_step_hyp_62058) ((S.T.convex_measure_le_lem_3974 j hj.le).eqv.polynomial_rings_exists_lem h_step_hyp_62058)
  have f₀ := (S.T.convex_measure_le_lem_3974 j hj.le).eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56
  have fU := hU.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56
  have hq : coreArithmeticDef_2300 η l j ^ 2 = lo η l ^ 2 * ((2 * j + 1) * absDef_16 η) := by
    rw [coreArithmeticDef_2300, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [convex_measure_le_lem_1476, (span _ _ _ _ ⟨1, 0, by simp⟩ ⟨1, 1, by simp⟩ f₀ fU).2, CoreArithmeticConeNs4.convex_measure_eq_lem_5946,
      convex_measure_eq_lem_5090 (S.T.G (j + 1) E₂), CoreArithmeticConeNs4.convex_measure_eq_lem_5946, tensorLiouvilleDef_126, tensorLiouvilleDef_126, hN, hq, sum_le_lem_288, nb, n₀, n₁, dist_comm,
          h_eq_hyp_5724, d₀]
    push_cast
    ring
  · rw [smul_smul (2 : ℝ≥0) (zmodDef_76 η l), mul_comm (2 : ℝ≥0), ← smul_smul, CoreArithmeticNs3666.convex_measure_eq_zero_lem, convex_measure_eq_lem_5054,
        mul_pow,
      (span _ _ _ _ ⟨1, 1, by simp⟩ ⟨2, 0, by simp⟩ fU ((closed_abs_eq_lem_2 E₂).1.smul 2 _ f₀)).1,
          CoreArithmeticConeNs4.core_arithmetic_mem_lem_438,
      convex_measure_eq_lem_5090 (S.T.G (j + 1) E₂), CoreArithmeticConeNs4.core_arithmetic_mem_lem_438, hN, dist_comm, h_eq_hyp_5724, d₀]
    ring
end Arithmetic2.E.CoreArithmeticNs3914

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64 (coreArithmeticDef_22)

namespace CombinatoricsGraphConeNs

section Cone
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X]

theorem combinatorics_graph_le_lem_1850 (x y : X) : norm_integral_eq_of_measurable_lem x ≤ norm_integral_eq_of_measurable_lem y + dist x y := by
  unfold norm_integral_eq_of_measurable_lem
  linarith [dist_triangle x y 0]

variable [CoreArithmeticNs176 X]

theorem combinatorics_graph_le_lem_898 (h q V : X) (W : ℝ≥0) :
    dist h (W • q ⊞₂ V) ^ 2 ≤ dist h V ^ 2 - 2 * W * tensorLiouvilleDef_126 h q + W ^ 2 * norm_integral_eq_of_measurable_lem q ^ 2 + 2 * W * tensorLiouvilleDef_126
        q V := by
  have h₁ := convex_measure_le_lem_3684 h (W • q) V
  rw [convex_measure_eq_lem_5064] at h₁
  have h₂ := convex_measure_le_lem_3988 (W • q) V
  rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_1146, mul_pow] at h₂
  rw [abs_le_lem_16, abs_le_lem_16, h₂]
  linarith

theorem convex_measure_le_lem_1508 (x y : X) {ν : ℝ} (hν : 0 ≤ ν) (hx : norm_integral_eq_of_measurable_lem x = ν) (hy : norm_integral_eq_of_measurable_lem y = ν) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤
    2 * ν := by
  have h₁ := convex_measure_le_lem_3988 x y
  have h₂ := (le_abs_self _).trans (abs_le_lem_606 x y)
  rw [hx, hy] at h₁ h₂
  nlinarith [convex_measure_eq_zero_lem_728 (x ⊞₂ y)]

end Cone

theorem combinatorics_graph_le_lem_3158 {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem core_arithmetic_le_lem_104 {t u L K : ℝ} (ht : 10 ^ 6 ≤ t) (htu : t * u = 1) (hK : t ^ 7 ≤ K)
    (hK' : K ≤ t ^ 7 + 1)
    (hL : t ^ 20 / 2 ≤ L) : 0 < u ∧ u ≤ 1 ∧ 1 ≤ K * u ^ 7 ∧ 10 ^ 6 ≤ K ∧ 44 * K ≤ L * u ^ 3 ∧
        44 * K ≤ L * u := by
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := by linarith
  have hu0 : 0 < u := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have h7 : t ≤ t ^ 7 := by simpa using pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (show 1 ≤ 7 by norm_num)
  have h_step_hyp_48100 : t ≤ t ^ 10 := by simpa using pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (show 1 ≤ 10 by norm_num)
  have hKu : 1 ≤ K * u ^ 7 := by
    have := mul_le_mul_of_nonneg_right hK (pow_nonneg hu0.le 7)
    rwa [← mul_pow, htu, one_pow] at this
  have val_fld_4420 : 44 * K ≤ L * u ^ 3 := by
    have e : t ^ 20 * u ^ 3 = t ^ 7 * t ^ 10 := by
      rw [show t ^ 20 = t ^ 7 * t ^ 10 * t ^ 3 by ring, mul_assoc, ← mul_pow, htu, one_pow, mul_one]
    have := mul_le_mul_of_nonneg_right hL (pow_nonneg hu0.le 3)
    have h_le_hyp_4630 : 88 * t ^ 7 ≤ t ^ 7 * t ^ 10 / 2 := by nlinarith
    nlinarith
  have hu3 : u ^ 3 ≤ u := by nlinarith [pow_pos hu0 2]
  have h_le_hyp_4022 : 0 ≤ L := by nlinarith [pow_pos hu0 3]
  exact ⟨hu0, hu1, hKu, by linarith, val_fld_4420, val_fld_4420.trans (mul_le_mul_of_nonneg_left hu3 h_le_hyp_4022)⟩

theorem combinatorics_graph_le_lem_3170 {u L K ν D μ S h_step_hyp_11358 PolynomialRingsNs512 combinatorics_graph_mem_lem_360 : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hK : 10 ^ 6 ≤ K)
    (hM3 : 44 * K ≤ L * u ^ 3) (hM : 44 * K ≤ L * u) (h_le_hyp_4720 : L * u / 2 ≤ ν) (h_le_hyp_15288 : ν ≤ L)
    (hD0 : 0 ≤ D)
    (hD : D ≤ 2 * (L * u) ^ 2) (hμ : ν - 3 * u ≤ μ) (hS : (2 + K / 2) * ν - (K + 2) * (6 * u) ≤ S)
    (hγ : μ * (S - D / (ν - 1)) ≤ h_step_hyp_11358) (hq : h_step_hyp_11358 - PolynomialRingsNs512 ≤ combinatorics_graph_mem_lem_360 * (3 * u)) (h_eq_hyp_2362 : combinatorics_graph_mem_lem_360 ≤ (2 + K / 2) * ν) :
    (2 + K / 2) * ν ^ 2 - D - L ^ 2 * u ^ 4 ≤ PolynomialRingsNs512 := by
  set M := L * u with h_step_hyp_22732
  set δ := D / (ν - 1) with hδ
  have h_le_hyp_10708 : 2 ≤ ν := by nlinarith
  have h_step_hyp_33046 : ν * δ = D + δ := by
    rw [hδ]
    field_simp [show ν - 1 ≠ 0 by linarith]
    ring
  have prop_fld_1244 : 0 ≤ δ := div_nonneg hD0 (by linarith)
  have h_le_hyp_9014 : δ ≤ 8 * M := by
    rw [hδ, div_le_iff₀ (by linarith)]
    nlinarith
  set k := 2 + K / 2 with hk
  set B := k * ν - (K + 2) * (6 * u) - δ with hB
  have hB0 : 0 ≤ B := by
    have h1 : K * M / 4 ≤ k * ν := by nlinarith
    have h2 : (K + 2) * (6 * u) ≤ 18 * K := by nlinarith
    nlinarith
  have h_sum_hyp_130 : B ≤ k * ν := by nlinarith
  have hμ0 : 0 ≤ μ := by nlinarith
  have e1 : μ * B ≤ h_step_hyp_11358 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hμ0) hγ
  have e2 : (ν - 3 * u) * B ≤ μ * B := mul_le_mul_of_nonneg_right hμ hB0
  have matrix_linear_eq_lem_9940 : 3 * u * B ≤ 3 * u * (k * ν) := mul_le_mul_of_nonneg_left h_sum_hyp_130 (by linarith)
  have matrix_linear_eq_lem_662 : combinatorics_graph_mem_lem_360 * (3 * u) ≤ k * ν * (3 * u) := mul_le_mul_of_nonneg_right h_eq_hyp_2362 (by linarith)
  have matrix_linear_eq_lem_8308 : (K + 2) * (6 * u) * ν ≤ (K + 2) * (6 * u) * L :=
      mul_le_mul_of_nonneg_left h_le_hyp_15288 (by positivity)
  have core_arithmetic_eq_lem_18972 : 6 * u * k * ν ≤ 6 * u * k * L := mul_le_mul_of_nonneg_left h_le_hyp_15288 (by positivity)
  have h_eq_hyp_5750 : 44 * K * M ≤ L * u ^ 3 * M := mul_le_mul_of_nonneg_right hM3 (by linarith)
  have witt_subspace_eq_lem_2668 : L * u ^ 3 * M = L ^ 2 * u ^ 4 := by rw [h_step_hyp_22732]; ring
  have core_arithmetic_eq_lem_2660 : (K + 2) * (6 * u) * L + 8 * M + 6 * u * k * L ≤ 44 * K * M := by
    rw [hk, h_step_hyp_22732]
    nlinarith [mul_pos hu0 (show 0 < L by nlinarith)]
  have expand : (ν - 3 * u) * B = k * ν ^ 2 - (K + 2) * (6 * u) * ν - (D + δ) - 3 * u * B := by
    rw [← h_step_hyp_33046, hB]; ring
  nlinarith

theorem exp_le_lem_402 {t u L K A B : ℝ} (ht : 0 < t) (hu : u = t⁻¹) (hKu : 1 ≤ K * u ^ 7) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hA : A ^ 2 ≤ 2 * (K / 2) * (2 * L ^ 2 * u ^ 4)) 
    (hB : B ^ 2 ≤ 2 * L ^ 2 * u ^ 2) :
    (2 + K / 2)⁻¹ * (A + B) ≤ 3 * L * (u ^ 5 / √t + u ^ 8) := by
  have hu0 : 0 < u := hu ▸ inv_pos.2 ht
  have hs : (u ^ 5 / √t) ^ 2 = u ^ 11 := by
    rw [div_pow, Real.sq_sqrt ht.le, div_eq_mul_inv, ← hu]; ring
  have hs0 : 0 ≤ u ^ 5 / √t := by positivity
  set W := K / 2 with hW
  have h_le_hyp_8298 : 1 / 2 ≤ W * u ^ 7 := by rw [hW]; linarith
  have h_prod_ne_zero_hyp_6 : 0 ≤ W := by positivity
  have hA' : A ≤ (2 + W) * (3 * L * (u ^ 5 / √t)) := by
    refine combinatorics_graph_le_lem_3158 (by positivity) (hA.trans ?_)
    rw [mul_pow, mul_pow, hs]
    have h1 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h2 : 2 * W * (2 * L ^ 2 * u ^ 4) ≤ 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) := by
      have := mul_le_mul_of_nonneg_left h_le_hyp_8298 (show 0 ≤ 9 * L ^ 2 * u ^ 4 * W by positivity)
      nlinarith [sq_nonneg L, pow_pos hu0 4]
    have h3 : 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) = W ^ 2 * (3 * L) ^ 2 * u ^ 11 := by ring
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (3 * L) ^ 2 * u ^ 11 by positivity)
    nlinarith
  have hB' : B ≤ (2 + W) * (3 * L * u ^ 8) := by
    refine combinatorics_graph_le_lem_3158 (by positivity) (hB.trans ?_)
    have h1 : 1 / 4 ≤ (W * u ^ 7) ^ 2 := by nlinarith
    have h2 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 9 * L ^ 2 * u ^ 2 by positivity)
    have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 9 * L ^ 2 * u ^ 16 by positivity)
    nlinarith [sq_nonneg L, pow_pos hu0 2]
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem tensorLiouvilleDef_6 {p n j : ℕ} {t η l : ℝ} (hR : ConvexMeasureNs326 p n t η l) (hj : j < n) :
    0 < t⁻¹ ∧ t⁻¹ ≤ 1 / 2 ∧ 1 ≤ (sum_exists_lem_32 t : ℝ) * t⁻¹ ^ 7 ∧ 10 ^ 6 ≤ (sum_exists_lem_32 t : ℝ) ∧
    44 * (sum_exists_lem_32 t : ℝ) ≤ lo η l * t⁻¹ ^ 3 ∧ 44 * (sum_exists_lem_32 t : ℝ) ≤ lo η l * t⁻¹ ∧ 0 ≤ lo η l ∧
    lo η l * t⁻¹ / 2 ≤ coreArithmeticDef_2300 η l j ∧ coreArithmeticDef_2300 η l j ≤ lo η l ∧ 0 ≤ coreArithmeticDef_1446 η l ∧
    coreArithmeticDef_1446 η l ≤ lo η l ^ 2 * absDef_16 η + lo η l ^ 2 * t⁻¹ ^ 4 ∧ coreArithmeticDef_1446 η l ≤
        2 * (lo η l * t⁻¹) ^ 2 ∧
    absDef_16 η ≤ t⁻¹ ^ 2 ∧ sum_exists_lem_32 t + 2 ≤ p := by
  have coreArithmeticDef_804 : ConvexMeasureNs64.ConvexMeasureNs1968 η l := ConvexMeasureNs64.coreArithmeticDef_804 hR.par.val_fld_3528 hR.par.val_fld_1200 (by linarith [hR.par.sqrtNormIntegralDef])
  have h_lt_hyp_462 : (0 : ℝ) < t := by linarith [hR.matrix_linear_mem_of_mvpoly_poly_lem_134]
  have htu : t * t⁻¹ = 1 := mul_inv_cancel₀ h_lt_hyp_462.ne'
  have h_le_hyp_10722 : t ^ 7 ≤ (sum_exists_lem_32 t : ℝ) := Nat.le_ceil _
  have h_le_hyp_8878 : (sum_exists_lem_32 t : ℝ) ≤ t ^ 7 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_le_hyp_606 : t ^ 20 / 2 ≤ lo η l := le_trans (by linarith [hR.pow]) coreArithmeticDef_804.convex_measure_le_lem_1784
  obtain ⟨hu0, hu1, hKu, hK, hM3, hM⟩ := core_arithmetic_le_lem_104 hR.matrix_linear_mem_of_mvpoly_poly_lem_134 htu h_le_hyp_10722 h_le_hyp_8878 h_le_hyp_606
  have hu2 : t⁻¹ ≤ 1 / 2 := by nlinarith [hR.matrix_linear_mem_of_mvpoly_poly_lem_134]
  have hw0 : t⁻¹ ^ 2 / 2 ≤ absDef_16 η := by
    calc t⁻¹ ^ 2 / 2 = η / 2 := by rw [hR.width]
      _ ≤ absDef_16 η := coreArithmeticDef_804.prop_fld_1486
  have hw1 : absDef_16 η ≤ t⁻¹ ^ 2 := by
    calc absDef_16 η ≤ η := coreArithmeticDef_804.core_arithmetic_le_lem_3084
      _ = t⁻¹ ^ 2 := hR.width
  have h_le_hyp_4022 : 0 ≤ lo η l := by nlinarith [pow_pos hu0 3]
  have h_le_hyp_13710 : t⁻¹ / 2 ≤ √((2 * j + 1) * absDef_16 η) :=
      Real.le_sqrt_of_sq_le (by nlinarith [pow_pos hu0 2])
  have h_step_hyp_46898 : √((2 * j + 1) * absDef_16 η) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have h_step_hyp_17044 : 2 * (j : ℝ) + 1 ≤ 2 * t := by linarith [hR.order]
    have := mul_le_mul h_step_hyp_17044 hw1 (by linarith) (by linarith)
    nlinarith
  have h_le_hyp_4720 : lo η l * t⁻¹ / 2 ≤ coreArithmeticDef_2300 η l j := by
    have := mul_le_mul_of_nonneg_left h_le_hyp_13710 h_le_hyp_4022
    rw [coreArithmeticDef_2300]
    linarith
  have h_le_hyp_15288 : coreArithmeticDef_2300 η l j ≤ lo η l := by
    have := mul_le_mul_of_nonneg_left h_step_hyp_46898 h_le_hyp_4022
    rw [coreArithmeticDef_2300]
    linarith
  have hD0 : 0 ≤ coreArithmeticDef_1446 η l := by
    have : 0 ≤ polynomial_rings_prop_lem_12 η l - lo η l := by unfold polynomial_rings_prop_lem_12 lo; nlinarith [hR.par.val_fld_3528, hR.par.sqrtNormIntegralDef]
    exact mul_nonneg h_le_hyp_4022 this
  have h_le_hyp_2874 : coreArithmeticDef_1446 η l ≤ lo η l ^ 2 * absDef_16 η + lo η l ^ 2 * t⁻¹ ^ 4 := by
    have h₁ := mul_le_mul_of_nonneg_left coreArithmeticDef_804.len h_le_hyp_4022
    have h₂ : η * absDef_16 η ≤ t⁻¹ ^ 4 := by
      have e : η * absDef_16 η = t⁻¹ ^ 2 * absDef_16 η := congrArg (· * absDef_16 η) hR.width
      rw [e]
      nlinarith [pow_pos hu0 2]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (lo η l))
    rw [coreArithmeticDef_1446]
    nlinarith
  have hD : coreArithmeticDef_1446 η l ≤ 2 * (lo η l * t⁻¹) ^ 2 := by
    have : lo η l ^ 2 * absDef_16 η ≤ lo η l ^ 2 * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hw1 (sq_nonneg _)
    have : lo η l ^ 2 * t⁻¹ ^ 4 ≤ lo η l ^ 2 * t⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hu0 2]) (sq_nonneg _)
    nlinarith
  have h_eq_hyp_3408 : sum_exists_lem_32 t + 2 ≤ p := by
    have h_le_hyp_11598 : t ^ 7 ≤ t ^ 20 := pow_le_pow_right₀ (by linarith [hR.matrix_linear_mem_of_mvpoly_poly_lem_134]) (by norm_num)
    have h3 : (3 : ℝ) ≤ t ^ 7 := by linarith
    have : (sum_exists_lem_32 t : ℝ) + 2 ≤ p := by linarith [hR.pow, hR.par.lp]
    exact_mod_cast this
  exact ⟨hu0, hu2, hKu, hK, hM3, hM, h_le_hyp_4022, h_le_hyp_4720, h_le_hyp_15288, hD0, h_le_hyp_2874, hD, hw1, h_eq_hyp_3408⟩

end CombinatoricsGraphConeNs

open CombinatoricsGraphConeNs in
theorem combinatorics_graph_eq_lem_2776 : CombinatoricsGraphConeNs := by
  intro hT hH polynomialRingsDef_310 h_step_hyp_5610 h_step_hyp_16184 p _ _ CoreArithmeticNs632 n j t η l S E₁ E₂ σ hR hF hj hE
  obtain ⟨hu0, hu2, hKu, hK, hM3, hM, h_le_hyp_4022, h_le_hyp_4720, h_le_hyp_15288, hD0, h_le_hyp_2874, hD, hw1, h_eq_hyp_3408⟩ := tensorLiouvilleDef_6 hR hj
  have h_lt_hyp_462 : (0 : ℝ) < t := by linarith [hR.matrix_linear_mem_of_mvpoly_poly_lem_134]
  have hu1 : t⁻¹ ≤ 1 := by linarith
  set ν := coreArithmeticDef_2300 η l j with hν
  have h_le_hyp_10708 : 2 ≤ ν := by nlinarith
  set q := poly_eq_lem_2 S.T j E₁ E₂ with hq
  have lin_indep_exists_lem := (h_step_hyp_5610 S hR hj hE).1
  obtain ⟨γ, μ, hγ⟩ := hT hR h_le_hyp_10708 lin_indep_exists_lem
  have h_step_hyp_30752 : 3 / t = 3 * t⁻¹ := div_eq_mul_inv _ _
  have hμ : ν - 3 * t⁻¹ ≤ μ := by
    have := combinatorics_graph_le_lem_1850 (q σ) (γ σ)
    rw [(lin_indep_exists_lem σ).1, (hγ σ).1, dist_comm] at this
    linarith [(hγ σ).2.1]
  set a : Fin (sum_exists_lem_32 t + 2) → S.W.M.F := fun v => tendstoCardNcardDef v • q (coreArithmeticDef_22 _ v) with ha
  have h_eq_hyp_8354 : ∀ v, (a v).integrable_integral_eq_of_tendsto_lem = 0 := fun v => by
    simp only [ha]
    rw [FilteredRingGrading.integral_le_lem_12, (lin_indep_exists_lem _).2.1, mul_zero]
  have h_abs_hyp_36 : ∀ v : Fin (sum_exists_lem_32 t + 2),
      (if (v : ℕ) < 2 then ν - 6 * t⁻¹ else ν / 2 - 6 * t⁻¹) ≤ μ - dist (a v) (γ (coreArithmeticDef_22 _ v)) := by
    intro v
    have h_eq_hyp_6162 := hγ (coreArithmeticDef_22 _ v)
    have hqv := (lin_indep_exists_lem (coreArithmeticDef_22 _ v)).1
    simp only [ha, tendstoCardNcardDef]
    split_ifs with core_arithmetic_eq_lem_15176
    · rw [one_smul, dist_comm]
      linarith [h_eq_hyp_6162.2.1]
    · have hh := hH (γ (coreArithmeticDef_22 _ v)) (q (coreArithmeticDef_22 _ v)) (3 / t) ν (by rw [dist_comm]; exact h_eq_hyp_6162.2.1)
          (by linarith)
        (by rw [h_eq_hyp_6162.1]; linarith)
      rw [hqv, h_eq_hyp_6162.1] at hh
      have : (3 / t) ^ 2 / ν ≤ 6 * t⁻¹ := by
        rw [div_le_iff₀ (by linarith), h_step_hyp_30752]
        nlinarith
      linarith
  have hsum : (2 + (sum_exists_lem_32 t : ℝ) / 2) * ν - ((sum_exists_lem_32 t : ℝ) + 2) * (6 * t⁻¹) ≤
      ∑ v, (μ - dist (a v) (γ (coreArithmeticDef_22 _ v))) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun v _ => h_abs_hyp_36 v)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have two := polynomialRingsDef_310 a (ν / 2) σ h_eq_hyp_3408 fun v core_arithmetic_eq_lem_15176 => by
    simp only [ha, tendstoCardNcardDef, show ¬ (v : ℕ) < 2 by omega, ite_false]
    rw [convex_measure_eq_lem_6884, (lin_indep_exists_lem _).1]
    norm_num
    linarith
  have hV : a 0 ⊞₂ a 1 = q 0 ⊞₂ q (-1) := by simp [ha, tendstoCardNcardDef, coreArithmeticDef_22]
  rw [hV] at two
  set V := q 0 ⊞₂ q (-1) with h_step_hyp_56340
  obtain ⟨h_step_hyp_10226, h_mem_hyp_2414⟩ := h_step_hyp_16184 S σ hR.par hF hj hE
  have h_supp_subset_hyp_32 : norm_integral_eq_of_measurable_lem V ≤ 2 * ν := convex_measure_le_lem_1508 _ _ (by linarith) (lin_indep_exists_lem 0).1 (lin_indep_exists_lem (-1)).1
  obtain ⟨h, hh⟩ : ∃ h, h = IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 (sum_exists_lem_32 t + 2)) a σ := ⟨_, rfl⟩
  rw [← hh] at two
  rw [← hh]
  have h_eq_hyp_2362 : norm_integral_eq_of_measurable_lem h ≤ (2 + (sum_exists_lem_32 t : ℝ) / 2) * ν := by
    have := combinatorics_graph_le_lem_1850 h V
    linarith
  have hIq : tensorLiouvilleDef_126 h (γ σ) - tensorLiouvilleDef_126 h (q σ) ≤ norm_integral_eq_of_measurable_lem h * (3 * t⁻¹) :=
    (convex_measure_le_lem_66 h (γ σ) (q σ)).trans (mul_le_mul_of_nonneg_left (h_step_hyp_30752 ▸ (hγ σ).2.1) (convex_measure_eq_zero_lem_728 h))
  have h_eq_hyp_1274 := (hγ σ).2.2 a h_eq_hyp_8354
  rw [← hh] at h_eq_hyp_1274
  have hip := combinatorics_graph_le_lem_3170 hu0 hu1 hK hM3 hM h_le_hyp_4720 h_le_hyp_15288 hD0 hD hμ hsum h_eq_hyp_1274 hIq h_eq_hyp_2362
  obtain ⟨W, hW⟩ : ∃ W : ℝ≥0, W = (sum_exists_lem_32 t : ℝ≥0) / 2 := ⟨_, rfl⟩
  have hWr : (W : ℝ) = (sum_exists_lem_32 t : ℝ) / 2 := by rw [hW]; push_cast; ring
  have h_eq_hyp_5894 : matrix_linear_eq_lem_60 t = W + 2 := by rw [hW, matrix_linear_eq_lem_60, add_comm]
  have hA := combinatorics_graph_le_lem_898 h (q σ) V W
  rw [(lin_indep_exists_lem σ).1, h_step_hyp_10226, hWr] at hA
  have hA' : dist h (W • q σ ⊞₂ V) ^ 2 ≤ 2 * ((sum_exists_lem_32 t : ℝ) / 2) * (2 * lo η l ^ 2 * t⁻¹ ^ 4) := by
    have e1 := mul_le_mul_of_nonneg_left hip (show 0 ≤ (sum_exists_lem_32 t : ℝ) / 2 by positivity)
    have e2 : dist h V ^ 2 ≤ ((sum_exists_lem_32 t : ℝ) / 2 * ν) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (by linarith) 2
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left h_le_hyp_2874 (show 0 ≤ (sum_exists_lem_32 t : ℝ) / 2 by positivity)
    linarith
  have hB : dist V ((2 : ℝ≥0) • q σ) ^ 2 ≤ 2 * lo η l ^ 2 * t⁻¹ ^ 2 := by
    rw [h_mem_hyp_2414]
    linarith [mul_le_mul_of_nonneg_left hw1 (sq_nonneg (lo η l))]
  have val_fld_2864 : (0 : ℝ) < matrix_linear_eq_lem_60 t := by rw [h_eq_hyp_5894]; push_cast; positivity
  have h_mem_hyp_1064 : ((matrix_linear_eq_lem_60 t : ℝ≥0) : ℝ) = 2 + (sum_exists_lem_32 t : ℝ) / 2 := by
    rw [h_eq_hyp_5894]; push_cast; rw [hWr]; ring
  have hdist : dist h (matrix_linear_eq_lem_60 t • q σ) ≤ dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ) := by
    rw [h_eq_hyp_5894, ← convex_measure_mem_lem_142]
    refine (dist_triangle _ (W • q σ ⊞₂ V) _).trans (add_le_add le_rfl ?_)
    simpa using convex_measure_eq_lem_7224 (W • q σ) V (W • q σ) ((2 : ℝ≥0) • q σ)
  calc dist ((matrix_linear_eq_lem_60 t)⁻¹ • h) (q σ) = ((matrix_linear_eq_lem_60 t)⁻¹ : ℝ≥0) * dist h (matrix_linear_eq_lem_60 t • q σ) := by
        conv_lhs => rw [← inv_smul_smul₀ (NNReal.coe_pos.1 val_fld_2864).ne' (q σ)]
        rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    _ ≤ ((matrix_linear_eq_lem_60 t)⁻¹ : ℝ≥0) * (dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ)) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
    _ ≤ 3 * lo η l * (coreArithmeticDef_1102 t + t⁻¹ ^ 8) := by
        rw [NNReal.coe_inv, h_mem_hyp_1064, coreArithmeticDef_1102]
        exact exp_le_lem_402 h_lt_hyp_462 rfl hKu (by positivity) h_le_hyp_4022 hA' hB

end Arithmetic2.E.CoreArithmeticNs3914

end

end
