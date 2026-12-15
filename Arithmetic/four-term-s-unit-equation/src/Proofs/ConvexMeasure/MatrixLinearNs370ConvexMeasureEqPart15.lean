module

public import Proofs.MatrixLinear.MatrixLinearNs370FramesLinIndepZmod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

private theorem convex_measure_eq_lem_7194 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {n n' a b : X} (h : n ⊞₂ n' = 0)
    (ha : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' a) (hb : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' b) :
    dist (a ⊞₂ n) b ^ 2 = dist a b ^ 2 + norm_integral_eq_of_measurable_lem n ^ 2 + 2 * (tensorLiouvilleDef_126 n a - tensorLiouvilleDef_126 n b) := by
  rw [abs_le_lem_16, abs_le_lem_16, convex_measure_le_lem_3988, convex_measure_eq_lem_500 _ b, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 h ha hb, convex_measure_eq_lem_500 b a, convex_measure_eq_lem_500 n, convex_measure_eq_lem_500 n]
  ring

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ}

private theorem convex_measure_eq_lem_1292 (η l : ℝ) (_ : ℕ) : ConvexMeasureNs1140 p (convexMeasureDef_566 η l) := convex_measure_eq_lem_6614 η l
private theorem zmod_eq_zero_lem_12 (η l : ℝ) (_ : ℕ) : ConvexMeasureNs1140 p (1 - convexMeasureDef_566 η l) := (ConvexMeasureNs1140.const 1).core_arithmetic_prop_lem_12 (convex_measure_eq_lem_6614 (p := p) η l).1

private theorem convex_measure_eq_zero_of_zmod_lem_38 {j : ℕ} {L : towerBound → ZMod (p ^ j)} (hL : MatrixLinearNs1134 L) :
    MatrixLinearNs1998 D η l j L ⊞₂ convexMeasureDef_670 D η l j L = IsMvpolyPolyIdealEqZeroPred12 W L ∧ tensorLiouvilleDef_126 (MatrixLinearNs1998 D η l j L) (convexMeasureDef_670 D η l j L) = 0 := by
  have cases : ∀ μ, convexMeasureDef_566 η l μ = 0 ∨ convexMeasureDef_566 η l μ = 1 := fun μ => by by_cases h : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, h]
  obtain ⟨add, -, prod⟩ := sum_integral_mem_of_zmod_lem_6 (D := D) (zmod_eq_zero_lem_12 η l) (convex_measure_eq_lem_1292 η l) 0 hL
  refine ⟨add.symm.trans ?_, prod.trans (Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_))⟩
  · rw [← convex_measure_eq_of_zmod_lem_620 (D := D) hL]
    refine congrArg (convexMeasureDef_818 D j · L) (funext fun _ => funext fun μ => ?_)
    rcases cases μ with e | e <;> simp [e]
  · rcases cases μ with e | e <;> simp [e]

variable {n : ℕ} {E E' : towerBound → ZMod (p ^ (n + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E'))
private def zmodZmodDef_68 (E E' : towerBound → ZMod (p ^ (n + 1))) : towerBound → ZMod (p ^ (n + 1)) := primeZmodZmodDef_4 E E' (1 : ZMod p)

omit [W.IsDense] in
private theorem convex_measure_eq_of_zmod_lem_176 (E E' : towerBound → ZMod (p ^ (n + 1))) : zmodZmodDef_68 E E' = zmodZmodDef_68 E' E := by
  refine funext fun ω => (bij_zmod_eq_lem_2 _).1 (funext fun i => ?_)
  refine (congrFun (matrix_linear_eq_lem_1040 E E' _ i.2) ω).trans (.trans ?_ (congrFun (matrix_linear_eq_lem_1040 E' E _ i.2) ω).symm)
  simp [absZmodDef_14, add_comm]

include hE
omit [W.IsDense] in
private theorem convex_measure_eq_lem_4560 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_68 E E') E') ∧ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_68 E E') E) := by
  obtain ⟨h₁, h₂, ind⟩ := convex_measure_iff_lem_102.1 hE
  exact ⟨matrix_linear_lt_lem_194 _ hE, convex_measure_eq_of_zmod_lem_176 E E' ▸ matrix_linear_lt_lem_194 _ (convex_measure_iff_lem_102.2 ⟨h₂, h₁, ind.symm⟩)⟩

private theorem convex_measure_eq_lem_2160 : zmodDef_30 W _ ![E, E'] = zmodDef_30 W _ ![zmodZmodDef_68 E E', E] := by
  obtain ⟨h₁, h₂, ind⟩ := convex_measure_iff_lem_102.1 hE
  rw [convex_measure_eq_of_zmod_lem_176]
  refine .trans ?_ ((matrix_linear_eq_lem_7986 E' E (1 : ZMod p)).mvpolyPolyDef_418 (prime_integral_eq_lem.2 (convex_measure_iff_lem_102.2 ⟨h₂, h₁, ind.symm⟩))).symm
  rw [zmodDef_30, zmodDef_30, core_arithmetic_eq_lem_11726, core_arithmetic_eq_lem_11726, convex_measure_eq_lem_5090]
  rfl

private theorem convex_measure_exists_lem_502 {𝒦 : Set W.M.F} (h_step_hyp_13302 : ConvexMeasureNs612 D ![E, E'] 𝒦) : ∃ Y', convexMeasureDef_670 D η l _ E' ⊞₂ Y' = 0 ∧
    (∀ x, ConvexMeasureConeNs2 E x → CoreArithmeticNs3666.ConvexMeasureNs1122 (convexMeasureDef_670 D η l _ E') Y' x) ∧ (∀ x ∈ 𝒦, CoreArithmeticNs3666.ConvexMeasureNs1122 (convexMeasureDef_670 D η l _ E') Y' x) ∧
    CoreArithmeticNs3666.ConvexMeasureNs1122 (convexMeasureDef_670 D η l _ E') Y' (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) := by
  obtain ⟨T, -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.core_arithmetic_ne_zero_lem_424 ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := convex_measure_iff_lem_102.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_4560 hE).1
  have h₃₁ := (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_4560 hE).2).2.2
  have coreArithmeticDef_1150 : ConvexMeasureStruct116 (convexMeasureDef_670 D η l (n + 1)) := convex_measure_eq_lem_2480 (convex_measure_eq_lem_1292 η l)
  have matrix_linear_le_lem_2276 : ConvexMeasureStruct116 (MatrixLinearNs1998 D η l (n + 1)) := convex_measure_eq_lem_2480 (zmod_eq_zero_lem_12 η l)
  have ker : ∀ ω ω', mvpoly_poly_eq_lem_28 E E' ω = mvpoly_poly_eq_lem_28 E E' ω' ↔ mvpoly_poly_eq_lem_28 (zmodZmodDef_68 E E') E' ω = mvpoly_poly_eq_lem_28 (zmodZmodDef_68 E E') E' ω' := fun ω ω' => by
    have := (matrix_linear_eq_lem_7986 E E' (1 : ZMod p)).card_eq_lem_12 ω ω'
    simp only [funext_iff, Fin.forall_fin_two] at this
    rw [Prod.ext_iff, Prod.ext_iff]
    exact this
  have on : ∀ z ∈ 𝒦, ConvexMeasureConeNs14 z ∧ B.ArtinGaloisNs2186 z := fun z hz => ⟨h_step_hyp_13302.coreArithmeticDef_824 z hz, ((h_step_hyp_13302.fix z hz).mono (Z' := mvpoly_poly_eq_lem_28 E E')
    fun ω ω' e => funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)).on hB.ge⟩
  have sumDef_106 : convexMeasureDef_670 D η l _ E ∈ 𝒦 ∧ convexMeasureDef_670 D η l _ E' ∈ 𝒦 := ⟨h_step_hyp_13302.convexMeasureDef_818 (convex_measure_eq_lem_1292 η l) 0, h_step_hyp_13302.convexMeasureDef_818 (convex_measure_eq_lem_1292 η l) 1⟩
  have polynomialRingsDef_1172 : MatrixLinearNs1998 D η l _ E ∈ 𝒦 ∧ MatrixLinearNs1998 D η l _ E' ∈ 𝒦 := ⟨h_step_hyp_13302.convexMeasureDef_818 (zmod_eq_zero_lem_12 η l) 0, h_step_hyp_13302.convexMeasureDef_818 (zmod_eq_zero_lem_12 η l) 1⟩
  have mF : IsMvpolyPolyIdealEqZeroPred12 W E ∈ 𝒦 := (convex_measure_eq_zero_of_zmod_lem_38 (D := D) (η := η) (l := l) h₁).1 ▸ h_step_hyp_13302.flat.box _ polynomialRingsDef_1172.1 _ sumDef_106.1
  have polynomial_rings_eq_of_matrix_lem_166 := h_step_hyp_13302.flat.box _ mF _ polynomialRingsDef_1172.2
  have sum : convexMeasureDef_670 D η l _ E' ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W E ⊞₂ MatrixLinearNs1998 D η l _ E') = B.top W := by
    rw [convex_measure_eq_lem_5090, h_step_hyp_13302.flat.convex_measure_eq_lem_18 mF polynomialRingsDef_1172.2 sumDef_106.2, (convex_measure_eq_zero_of_zmod_lem_38 h₂).1, hB.top, (convex_measure_eq_zero_lem_1022 h₁₂).1]
  obtain ⟨matrix_linear_eq_lem_3368, -, -, polynomial_rings_prop_lem_2038⟩ := val_mem_lem (on _ sumDef_106.2) (on _ polynomial_rings_eq_of_matrix_lem_166) sum
  simp only [matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330] at polynomial_rings_prop_lem_2038
  refine ⟨_, matrix_linear_eq_lem_3368, fun x hx => (polynomial_rings_prop_lem_2038 x ((hx.mono fun _ _ => congrArg Prod.fst).on hB.ge)).2 ?_,
    fun x hx => (polynomial_rings_prop_lem_2038 x (on x hx).2).2 ?_, (polynomial_rings_prop_lem_2038 _ (((matrix_linear_le_lem_2276.eqv.polynomial_rings_exists_lem h₃).mono fun ω ω' e =>
      congrArg Prod.fst ((ker ω ω').1 e)).on hB.ge)).2 ?_⟩
  · have := convex_measure_le_lem_3684 x (IsMvpolyPolyIdealEqZeroPred12 W E) (MatrixLinearNs1998 D η l _ E')
    rw [convex_measure_eq_lem_500 x (MatrixLinearNs1998 ..), convex_measure_eq_zero_lem_192 h₁₂.symm (matrix_linear_le_lem_2276.coreArithmeticDef_824 _ h₂) (matrix_linear_le_lem_2276.eqv.polynomial_rings_exists_lem h₂) hx] at this
    rw [hB.top, (convex_measure_eq_zero_lem_106 h₁₂ hx).1, convex_measure_eq_lem_500 x (convexMeasureDef_670 ..), convex_measure_eq_zero_lem_192 h₁₂.symm (coreArithmeticDef_1150.coreArithmeticDef_824 _ h₂) (coreArithmeticDef_1150.eqv.polynomial_rings_exists_lem h₂) hx]
    linarith
  · rw [← sum, h_step_hyp_13302.flat.add _ sumDef_106.2 _ polynomial_rings_eq_of_matrix_lem_166 _ hx]
  ·
    obtain ⟨h_step_hyp_57072, h'⟩ := convex_measure_exists_lem_508 D (prime_integral_eq_lem.2 (convex_measure_eq_lem_4560 hE).1)
    have matrix_linear_eq_zero_lem_1342 : ∀ {Z : towerBound → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep (zmodZmodDef_68 E E') Z → ConvexMeasureConeNs2 Z y →
        tensorLiouvilleDef_126 (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) y = 0 := fun h => convex_measure_eq_zero_lem_192 h (matrix_linear_le_lem_2276.coreArithmeticDef_824 _ h₃) (matrix_linear_le_lem_2276.eqv.polynomial_rings_exists_lem h₃)
    have CombinatoricsGraphNs350 : MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E') ⊞₂ MatrixLinearNs1998 D η l _ E' = MatrixLinearNs1998 D η l _ E ⊞₂ MatrixLinearNs1998 D η l _ E' := by
      rw [MatrixLinearNs1998, zmodZmodDef_68]
      exact matrix_linear_eq_lem_5434 _ hE (zmod_eq_zero_lem_12 η l)
    have e₁ : tensorLiouvilleDef_126 (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) (B.top W) = norm_integral_eq_of_measurable_lem (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) ^ 2 := by
      have h_eq_hyp_714 : MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E') ∈ h_step_hyp_57072 := h'.convexMeasureDef_818 (zmod_eq_zero_lem_12 η l) 0
      have mY' : convexMeasureDef_670 D η l _ (zmodZmodDef_68 E E') ∈ h_step_hyp_57072 := h'.convexMeasureDef_818 (convex_measure_eq_lem_1292 η l) 0
      have top : B.top W = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_68 E E') E') :=
        hB.top.trans (convex_measure_eq_lem_5488 (fun ω ω' => (ker ω ω').2) fun ω ω' => (ker ω ω').1)
      rw [top, (convex_measure_eq_zero_lem_106 h₃₂ (matrix_linear_le_lem_2276.eqv.polynomial_rings_exists_lem h₃)).1,
        ← (convex_measure_eq_zero_of_zmod_lem_38 (D := D) (η := η) (l := l) h₃).1, h'.flat.add _ h_eq_hyp_714 _ mY' _ h_eq_hyp_714, convex_measure_eq_zero_lem_266,
        (convex_measure_eq_zero_of_zmod_lem_38 h₃).2, add_zero]
    have e₂ := convex_measure_le_lem_3684 (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) (convexMeasureDef_670 D η l _ E) (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E') ⊞₂ MatrixLinearNs1998 D η l _ E')
    have e₃ := convex_measure_le_lem_3684 (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) (MatrixLinearNs1998 D η l _ E')
    rw [convex_measure_eq_zero_lem_266, matrix_linear_eq_zero_lem_1342 h₃₂ (matrix_linear_le_lem_2276.eqv.polynomial_rings_exists_lem h₂)] at e₃
    rw [matrix_linear_eq_zero_lem_1342 h₃₁ (coreArithmeticDef_1150.eqv.polynomial_rings_exists_lem h₁)] at e₂
    rw [e₁, matrix_linear_eq_zero_lem_1342 h₃₂ (coreArithmeticDef_1150.eqv.polynomial_rings_exists_lem h₂), ← (convex_measure_eq_zero_of_zmod_lem_38 (D := D) (η := η) (l := l) h₁).1, convex_measure_eq_lem_5090 (MatrixLinearNs1998 D η l _ E),
      h_step_hyp_13302.flat.convex_measure_eq_lem_18 sumDef_106.1 polynomialRingsDef_1172.1 polynomialRingsDef_1172.2, ← CombinatoricsGraphNs350]
    linarith

private theorem convex_measure_le_lem_4134 (c ϱ t : ℝ≥0) {x : W.M.F} (hx : ConvexMeasureConeNs2 E x) :
    (norm_integral_eq_of_measurable_lem (c • convexMeasureDef_670 D η l _ E) - norm_integral_eq_of_measurable_lem x) ^ 2 + norm_integral_eq_of_measurable_lem (c • MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) ^ 2 + norm_integral_eq_of_measurable_lem (ϱ • convexMeasureDef_670 D η l _ E') ^ 2 ≤
      dist ((c • MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E') ⊞₂ (c • convexMeasureDef_670 D η l _ E ⊞₂ ϱ • convexMeasureDef_670 D η l _ E')) ⊞₂ t • zmodDef_30 W _ ![E, E'])
        (x ⊞₂ t • zmodDef_30 W _ ![E, E']) ^ 2 := by
  obtain ⟨h₁, h₂, h₁₂⟩ := convex_measure_iff_lem_102.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_4560 hE).1
  have h₃₁ := (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_4560 hE).2).2.2
  have coreArithmeticDef_1150 : ConvexMeasureStruct116 (convexMeasureDef_670 D η l (n + 1)) := convex_measure_eq_lem_2480 (convex_measure_eq_lem_1292 η l)
  have matrix_linear_le_lem_2276 : ConvexMeasureStruct116 (MatrixLinearNs1998 D η l (n + 1)) := convex_measure_eq_lem_2480 (zmod_eq_zero_lem_12 η l)
  obtain ⟨𝒦, h_step_hyp_13302⟩ := convex_measure_exists_lem_508 D (prime_integral_eq_lem.2 hE)
  obtain ⟨Y', matrix_linear_eq_lem_3368, convex_measure_eq_lem_3410, h_step_hyp_35826, h_step_hyp_43030⟩ := convex_measure_exists_lem_502 (η := η) (l := l) hE h_step_hyp_13302
  have matrix_linear_eq_lem_3368 := convex_measure_eq_zero_lem_706 matrix_linear_eq_lem_3368 ϱ
  have abelianHeightsDef_792 := (h_step_hyp_43030.smul c).abs_eq_lem_10 ϱ
  have polynomial_rings_eq_lem_6492 := ((convex_measure_eq_lem_3410 _ (coreArithmeticDef_1150.eqv.polynomial_rings_exists_lem h₁)).smul c).abs_eq_lem_10 ϱ
  have h_eq_hyp_9662 := ((h_step_hyp_35826 _ h_step_hyp_13302.mvpolyPolyDef_418).smul t).abs_eq_lem_10 ϱ
  have polynomialRingsDef_452 := (convex_measure_eq_lem_3410 x hx).abs_eq_lem_10 ϱ
  have core_arithmetic_eq_zero_lem_70 := abelianHeightsDef_792.box matrix_linear_eq_lem_3368 polynomial_rings_eq_lem_6492
  have matrix_linear_eq_zero_lem_1342 : ∀ {Z : towerBound → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep Z E' → ConvexMeasureConeNs2 Z y → tensorLiouvilleDef_126 (ϱ • convexMeasureDef_670 D η l _ E') y = 0 :=
    fun h hy => by rw [convex_measure_eq_lem_1146, convex_measure_eq_zero_lem_192 h.symm (coreArithmeticDef_1150.coreArithmeticDef_824 _ h₂) (coreArithmeticDef_1150.eqv.polynomial_rings_exists_lem h₂) hy, mul_zero]
  have polynomial_rings_eq_lem_3538 := (closed_abs_eq_lem_2 _).1.smul c _ (matrix_linear_le_lem_2276.eqv.polynomial_rings_exists_lem h₃)
  have artinGaloisDef_670 := (closed_abs_eq_lem_2 _).1.smul c _ (coreArithmeticDef_1150.eqv.polynomial_rings_exists_lem h₁)
  rw [← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 matrix_linear_eq_lem_3368 abelianHeightsDef_792 polynomial_rings_eq_lem_6492, convex_measure_eq_lem_5090 _ (t • _), ← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 matrix_linear_eq_lem_3368 h_eq_hyp_9662 core_arithmetic_eq_zero_lem_70, convex_measure_eq_lem_5090 (t • _),
    convex_measure_eq_lem_7194 matrix_linear_eq_lem_3368 (core_arithmetic_eq_zero_lem_70.box matrix_linear_eq_lem_3368 h_eq_hyp_9662) (polynomialRingsDef_452.box matrix_linear_eq_lem_3368 h_eq_hyp_9662), core_arithmetic_eq_zero_lem_70.convex_measure_eq_lem_5946 matrix_linear_eq_lem_3368 h_eq_hyp_9662, polynomialRingsDef_452.convex_measure_eq_lem_5946 matrix_linear_eq_lem_3368 h_eq_hyp_9662,
    abelianHeightsDef_792.convex_measure_eq_lem_5946 matrix_linear_eq_lem_3368 polynomial_rings_eq_lem_6492, matrix_linear_eq_zero_lem_1342 h₃₂ polynomial_rings_eq_lem_3538, matrix_linear_eq_zero_lem_1342 h₁₂ artinGaloisDef_670, matrix_linear_eq_zero_lem_1342 h₁₂ hx, add_zero, sub_self, mul_zero, add_zero,
    add_le_add_iff_right]
  obtain ⟨h_step_hyp_57072, h'⟩ := convex_measure_exists_lem_508 D (prime_integral_eq_lem.2 (convex_measure_eq_lem_4560 hE).2)
  have polynomialRingsDef_1172 : c • MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E') ∈ h_step_hyp_57072 := h'.flat.smul c _ (h'.convexMeasureDef_818 (zmod_eq_zero_lem_12 η l) 0)
  have sumDef_106 : c • convexMeasureDef_670 D η l _ E ∈ h_step_hyp_57072 := h'.flat.smul c _ (h'.convexMeasureDef_818 (convex_measure_eq_lem_1292 η l) 1)
  have mQ : t • matrixDerivDef_4 W _ (zmodZmodDef_68 E E') ∈ h_step_hyp_57072 := h'.flat.smul t _ (h'.IsMvpolyPolyMvpolyLePred2 0)
  have matrix_linear_mem_lem_2048 : t • matrixDerivDef_4 W _ E ∈ h_step_hyp_57072 := h'.flat.smul t _ (h'.IsMvpolyPolyMvpolyLePred2 1)
  have mvpolyPolyProdDef_12 := (closed_abs_eq_lem_2 _).1.smul t _ (convex_measure_eq_of_zmod_lem_14 (W := W) h₃).2
  have IsCombinatoricsGraphLePred42 := (closed_abs_eq_lem_2 _).1.smul t _ (convex_measure_eq_of_zmod_lem_14 (W := W) h₁).2
  have split : t • zmodDef_30 W _ ![E, E'] = t • matrixDerivDef_4 W _ (zmodZmodDef_68 E E') ⊞₂ t • matrixDerivDef_4 W _ E := by
    rw [convex_measure_eq_lem_2160 hE, zmodDef_30, core_arithmetic_eq_lem_11726, convex_measure_eq_lem_5054]
    rfl
  have h_eq_hyp_4876 := h'.flat.box _ polynomialRingsDef_1172 _ mQ
  rw [split, h'.flat.convex_measure_eq_lem_4540 polynomialRingsDef_1172 sumDef_106 mQ matrix_linear_mem_lem_2048, convex_measure_eq_lem_5090 x, ← (convex_measure_eq_lem_3186 h₃₁ (h'.coreArithmeticDef_824 _ mQ) mvpolyPolyProdDef_12 IsCombinatoricsGraphLePred42 hx).2,
    (convex_measure_eq_lem_7626 h₃₁ (h'.coreArithmeticDef_824 _ h_eq_hyp_4876) (h'.coreArithmeticDef_824 _ mQ) (h'.coreArithmeticDef_824 _ (h'.flat.box _ h_eq_hyp_4876 _ mQ)) ((closed_abs_eq_lem_2 _).1.box _ polynomial_rings_eq_lem_3538 _ mvpolyPolyProdDef_12) mvpolyPolyProdDef_12
      ((closed_abs_eq_lem_2 _).1.box _ artinGaloisDef_670 _ IsCombinatoricsGraphLePred42) ((closed_abs_eq_lem_2 _).1.box _ IsCombinatoricsGraphLePred42 _ hx)).1, convex_measure_eq_lem_5090 (c • MatrixLinearNs1998 ..), dist_comm,
    convex_measure_le_lem_3588, add_comm, add_le_add_iff_left, convex_measure_eq_lem_5090, ← convex_measure_le_lem_3588 (t • matrixDerivDef_4 W _ E) x,
    ← convex_measure_le_lem_3588 (t • matrixDerivDef_4 W _ E) (c • convexMeasureDef_670 ..), dist_comm (t • _), dist_comm (t • _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) 2

variable (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W (n + 1)} (hG : CoreArithmeticNs3170 D η l (n + 1) G) {c ϱ : ℝ≥0} (h_lt_hyp_82 : c ≤ ϱ)
include h hG h_lt_hyp_82
private theorem convex_measure_eq_lem_1606 : MatrixLinearExpansionNs (zmodDef_30 W _ ![E, E']) (c • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E')
    (c • MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E') ⊞₂ (c • convexMeasureDef_670 D η l _ E ⊞₂ ϱ • convexMeasureDef_670 D η l _ E')) := by
  obtain ⟨h₁, h₂, -⟩ := convex_measure_iff_lem_102.1 hE
  have h₃ := (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_4560 hE).1).1
  have line : absZmodDef_14 (p := p) E E' (1 : ZMod p) = fun ω => E ω + E' ω := by
    have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    simp [absZmodDef_14, ZMod.val_one]
  have hL : MatrixLinearNs1134 fun ω => E ω + E' ω := line ▸ (convex_measure_iff_lem_102.1 (matrix_linear_prop_of_zmod_lem_22 (p := p) hE (1 : ZMod p)).1).1
  have one : ∀ _ : ℕ, ConvexMeasureNs1140 p 1 := fun _ => ConvexMeasureNs1140.const 1
  have IsArtinGaloisLtPred82 : ∀ L, MatrixLinearNs1134 L → convexMeasureDef_818 D (n + 1) (c • fun _ => 1) L = c • IsMvpolyPolyIdealEqZeroPred12 W L := fun L hL => by
    rw [(sum_integral_mem_of_zmod_lem_6 one one c hL).2.1, convex_measure_eq_of_zmod_lem_620 hL]
  have zmodDef_270 : convexMeasureDef_818 D (n + 1) (ϱ • fun _ => convexMeasureDef_566 η l) E' = ϱ • convexMeasureDef_670 D η l _ E' :=
    (sum_integral_mem_of_zmod_lem_6 (convex_measure_eq_lem_1292 η l) (convex_measure_eq_lem_1292 η l) ϱ h₂).2.1
  have smul : ∀ (a : ℝ≥0) {γ}, ConvexMeasureNs1140 p γ → ∀ i, ConvexMeasureNs1140 p ((a • fun _ : ℕ => γ) i) := fun a _ hγ _ => hγ.smul a
  have hp : 3 ≤ p := le_trans (by norm_num) h.val_fld_5902
  have artin_galois_eq_lem_7100 := fun x y => matrix_linear_prop_lem_2094 (D := D) (1 : ZMod p) hE hp (smul c (one 0)) (smul ϱ (convex_measure_eq_lem_1292 η l 0))
    (x := x) (y := y)
  specialize artin_galois_eq_lem_7100 (c • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω) (ϱ • G E')
  rw [line, show absZmodDef_26 (p := p) E E' (1 : ZMod p) = E' from rfl, IsArtinGaloisLtPred82 _ hL, zmodDef_270, ← zmodZmodDef_68, IsArtinGaloisLtPred82 _ h₃] at artin_galois_eq_lem_7100
  have sum_ne_zero_of_abs_lem := artin_galois_eq_lem_7100 ((closed_abs_eq_lem_2 _).1.smul c _ (convex_measure_eq_lem_6708 hL.1)) ((closed_abs_eq_lem_2 _).1.smul ϱ _ (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h₂))
    (MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ _) ((hG.sum_ne_zero_of_abs_lem E' h₂).smul ϱ)
  obtain ⟨𝒦, h_step_hyp_13302⟩ := convex_measure_exists_lem_508 D (prime_integral_eq_lem.2 (convex_measure_eq_lem_4560 hE).1)
  have sumDef_106 : convexMeasureDef_670 D η l _ (zmodZmodDef_68 E E') ∈ 𝒦 ∧ convexMeasureDef_670 D η l _ E' ∈ 𝒦 := h_step_hyp_13302.matrix_linear_mem_of_zmod_lem_22 (convex_measure_eq_lem_1292 η l)
  have polynomialRingsDef_1172 : MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E') ∈ 𝒦 := (h_step_hyp_13302.matrix_linear_mem_of_zmod_lem_22 (zmod_eq_zero_lem_12 η l)).1
  have CombinatoricsGraphNs350 : convexMeasureDef_670 D η l _ (zmodZmodDef_68 E E') ⊞₂ convexMeasureDef_670 D η l _ E' = convexMeasureDef_670 D η l _ E ⊞₂ convexMeasureDef_670 D η l _ E' := by
    rw [convexMeasureDef_670, zmodZmodDef_68]
    exact matrix_linear_eq_lem_5434 _ hE (convex_measure_eq_lem_1292 η l)
  have flat : c • convexMeasureDef_670 D η l _ E ⊞₂ ϱ • convexMeasureDef_670 D η l _ E' = c • convexMeasureDef_670 D η l _ (zmodZmodDef_68 E E') ⊞₂ ϱ • convexMeasureDef_670 D η l _ E' := by
    rw [← add_tsub_cancel_of_le h_lt_hyp_82, ← convex_measure_eq_zero_lem_602, ← convex_measure_eq_zero_lem_602, ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, CombinatoricsGraphNs350]
  rw [flat, ← h_step_hyp_13302.flat.convex_measure_eq_lem_18 (h_step_hyp_13302.flat.smul c _ polynomialRingsDef_1172) (h_step_hyp_13302.flat.smul c _ sumDef_106.1) (h_step_hyp_13302.flat.smul ϱ _ sumDef_106.2), ← convex_measure_eq_lem_5054,
    (convex_measure_eq_zero_of_zmod_lem_38 h₃).1]
  exact sum_ne_zero_of_abs_lem

theorem CoreArithmeticNs3170.convex_measure_le_lem_4298 {x : W.M.F} (hx : ConvexMeasureConeNs2 E x) :
    tensorLiouvilleDef_126 (c • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E') x ≤ norm_integral_eq_of_measurable_lem (c • G E) * norm_integral_eq_of_measurable_lem x := by
  obtain ⟨h₁, h₂, h₁₂⟩ := convex_measure_iff_lem_102.1 hE
  have h₃ := (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_4560 hE).1).1
  obtain ⟨hL, ind⟩ := h₁₂.wittSubspaceDef_454 h₁ fun a => Equiv.addRight a
  have log_eventually_lem_8 := ge_of_tendsto' ((tendsto_eq_lem_194 _ _ _).pow 2) fun t => convex_measure_le_lem_4134 (D := D) (η := η) (l := l) hE c ϱ t hx
  rw [← (convex_measure_eq_lem_1606 hE h hG h_lt_hyp_82).core_arithmetic_eq_lem_7428] at log_eventually_lem_8
  replace log_eventually_lem_8 := log_eventually_lem_8.trans (pow_le_pow_left₀ (convex_measure_le_lem_3508 _ _ _) (convex_measure_le_lem_3152 _ _ _) 2)
  have coreArithmeticDef_1150 : ∀ L, MatrixLinearNs1134 L → norm_integral_eq_of_measurable_lem (convexMeasureDef_670 D η l _ L) = norm_integral_eq_of_measurable_lem (G E) := fun L hL => by
    rw [← (hG.sum_ne_zero_of_abs_lem L hL).schemes_curves_eq_lem_2.2.1, ← sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _), hG.finrank_abs_zmod_eq_lem h hL, hG.finrank_abs_zmod_eq_lem h h₁]
  have h_step_hyp_52440 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω) ^ 2 = norm_integral_eq_of_measurable_lem (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) ^ 2 + norm_integral_eq_of_measurable_lem (G E) ^ 2 := by
    have := convex_measure_le_lem_3988 (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) (convexMeasureDef_670 D η l _ (zmodZmodDef_68 E E'))
    rw [(convex_measure_eq_zero_of_zmod_lem_38 h₃).1, (convex_measure_eq_zero_of_zmod_lem_38 h₃).2, coreArithmeticDef_1150 _ h₃, convex_measure_eq_lem_5852 h₃.1, h₃.H, mul_zero, add_zero] at this
    exact (convex_measure_eq_lem_5852 hL.1).trans (hL.H.trans this)
  have matrix_linear_eq_zero_lem_1342 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω) (G E') = 0 :=
    convex_measure_eq_zero_lem_192 ind (convex_measure_eq_lem_3042 hL.1) (convex_measure_eq_lem_6708 hL.1) (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h₂)
  rw [abs_le_lem_16, convex_measure_le_lem_3988, convex_measure_le_lem_1476, matrix_linear_eq_zero_lem_1342] at log_eventually_lem_8
  simp only [convex_measure_eq_lem_6884, mul_pow, h_step_hyp_52440, coreArithmeticDef_1150 _ h₁, coreArithmeticDef_1150 _ h₂, (hG.sum_ne_zero_of_abs_lem E' h₂).schemes_curves_eq_lem_2.2.1] at log_eventually_lem_8 ⊢
  nlinarith

end PlacedTensorLiouville.MatrixLinearNs370
