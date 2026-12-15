import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part3
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEq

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
  rw [abs_le_lem_16, abs_le_lem_16 x y, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 (x ⊞₂ y) x, convex_measure_eq_lem_5946]
  push_cast; ring
end Cone

section Span
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {Γ Δ : Type}

theorem mvpoly_poly_sum_eq_lem {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {a b : W.M.F} (ha : ConvexMeasureConeNs14 a) (hb : ConvexMeasureConeNs14 b)
    (hab : ConvexMeasureConeNs14 (a ⊞₂ b)) (fa : ConvexMeasureConeNs2 Z a) (fb : ConvexMeasureConeNs2 Z b) {x x' y y' : W.M.F}
    (hx : x ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b}) (hx' : x' ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hy : ConvexMeasureConeNs2 Z' y) (hy' : ConvexMeasureConeNs2 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ tensorLiouvilleDef_126 (x ⊞₂ y) (x' ⊞₂ y') = tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 y y' := by
  obtain ⟨B, hB, hB'⟩ := h.core_arithmetic_ne_zero_lem_424
  have flat := abs_exists_lem_396 a b
  refine (convex_measure_eq_lem_2246 (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ hx hx' (hy.IsTensorLiouvilleLtPred hB') (hy'.IsTensorLiouvilleLtPred hB')).imp_right And.left
  rintro _ ⟨c, d, rfl⟩
  exact ⟨convex_measure_prop_lem_88 ha hb hab (fun q hq => ⟨ha.convex_measure_eq_zero_lem_634 (fa.convex_measure_eq_lem_4508 h.1) hq, hb.convex_measure_eq_zero_lem_634 (fb.convex_measure_eq_lem_4508 h.1) hq⟩) c d,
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
      zmodDef_76 η l • ((T.G (j + 1) (mvpolyPolyDef_42 E₁ E₂ σ) ⊞₂ T.G j (mvpolyPolyDef_42 E₁ E₂ σ)) ⊞₂ (T.G (j + 1) E₂ ⊞₂ T.G j E₂)) := by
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
  have h₂ := (convex_measure_eq_lem_7626 h_eq_hyp_7604 ((T.convex_measure_le_lem_3974 (j + 1) hj).coreArithmeticDef_824 A core_arithmetic_mem_lem_1174) ((T.convex_measure_le_lem_3974 j hj.le).coreArithmeticDef_824 A core_arithmetic_mem_lem_1174) (hU.coreArithmeticDef_824 A core_arithmetic_mem_lem_1174)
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
  have span := fun x x' y y' : S.W.M.F => CoreArithmeticConeNs4.mvpoly_poly_sum_eq_lem (x := x) (x' := x') (y := y) (y' := y') iL ((S.T.convex_measure_le_lem_3974 (j + 1) hj).coreArithmeticDef_824 _ h_step_hyp_62058) ((S.T.convex_measure_le_lem_3974 j hj.le).coreArithmeticDef_824 _ h_step_hyp_62058)
    (hU.coreArithmeticDef_824 _ h_step_hyp_62058) ((S.T.convex_measure_le_lem_3974 (j + 1) hj).eqv.polynomial_rings_exists_lem h_step_hyp_62058) ((S.T.convex_measure_le_lem_3974 j hj.le).eqv.polynomial_rings_exists_lem h_step_hyp_62058)
  have f₀ := (S.T.convex_measure_le_lem_3974 j hj.le).eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56
  have fU := hU.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56
  have hq : coreArithmeticDef_2300 η l j ^ 2 = lo η l ^ 2 * ((2 * j + 1) * absDef_16 η) := by
    rw [coreArithmeticDef_2300, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [convex_measure_le_lem_1476, (span _ _ _ _ ⟨1, 0, by simp⟩ ⟨1, 1, by simp⟩ f₀ fU).2, CoreArithmeticConeNs4.convex_measure_eq_lem_5946,
      convex_measure_eq_lem_5090 (S.T.G (j + 1) E₂), CoreArithmeticConeNs4.convex_measure_eq_lem_5946, tensorLiouvilleDef_126, tensorLiouvilleDef_126, hN, hq, sum_le_lem_288, nb, n₀, n₁, dist_comm, h_eq_hyp_5724, d₀]
    push_cast
    ring
  · rw [smul_smul (2 : ℝ≥0) (zmodDef_76 η l), mul_comm (2 : ℝ≥0), ← smul_smul, CoreArithmeticNs3666.convex_measure_eq_zero_lem, convex_measure_eq_lem_5054, mul_pow,
      (span _ _ _ _ ⟨1, 1, by simp⟩ ⟨2, 0, by simp⟩ fU ((closed_abs_eq_lem_2 E₂).1.smul 2 _ f₀)).1, CoreArithmeticConeNs4.core_arithmetic_mem_lem_438,
      convex_measure_eq_lem_5090 (S.T.G (j + 1) E₂), CoreArithmeticConeNs4.core_arithmetic_mem_lem_438, hN, dist_comm, h_eq_hyp_5724, d₀]
    ring
end Arithmetic2.E.CoreArithmeticNs3914
