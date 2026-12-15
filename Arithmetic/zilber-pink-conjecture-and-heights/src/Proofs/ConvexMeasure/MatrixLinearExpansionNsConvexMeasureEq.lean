module

public import Proofs.MatrixLinear.CombinatoricsGraphNs104FramesAbsZmodNe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearExpansionNs
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearExpansionNs (core_arithmetic_eq_lem_114)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearExpansionNs
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_le_lem_3152 sum_eq_zero_of_submodule_card_lem propIndicator)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

private theorem convex_measure_eq_lem_7194 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]
    {n n' a b : X} (h : n ⊞₂ n' = 0)
    (ha : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' a) (hb : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' b) :
    dist (a ⊞₂ n) b ^ 2 = dist a b ^ 2 + norm_integral_eq_of_measurable_lem n ^ 2 + 2 * (tensorLiouvilleDef_126 n a - tensorLiouvilleDef_126 n b) := by
  rw [abs_le_lem_16, abs_le_lem_16, convex_measure_le_lem_3988, convex_measure_eq_lem_500 (a ⊞₂ n) b, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 h ha hb, convex_measure_eq_lem_500 b a,
    convex_measure_eq_lem_500 b n, convex_measure_eq_lem_500 a n]
  ring
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ}

private theorem convex_measure_eq_lem_1292 (η l : ℝ) (_ : ℕ) : ConvexMeasureNs1140 p (convexMeasureDef_566 η l) := by
  exact convex_measure_eq_lem_6614 η l
private theorem zmod_eq_zero_lem_12 (η l : ℝ) (_ : ℕ) : ConvexMeasureNs1140 p (1 - convexMeasureDef_566 η l) := by
  exact (ConvexMeasureNs1140.const (p := p) 1).core_arithmetic_prop_lem_12 (convex_measure_eq_lem_6614 (p := p) η l).1
private theorem convex_measure_eq_zero_of_zmod_lem_38 {j : ℕ} {L : towerBound → ZMod (p ^ j)} (hL : MatrixLinearNs1134 L) :
    MatrixLinearNs1998 D η l j L ⊞₂ convexMeasureDef_670 D η l j L = IsMvpolyPolyIdealEqZeroPred12 W L ∧ tensorLiouvilleDef_126 (MatrixLinearNs1998 D η l j L) (convexMeasureDef_670 D η l j L) = 0 := by
  have matrix_linear_le_lem_662 : ∀ μ, convexMeasureDef_566 η l μ = 0 ∨ convexMeasureDef_566 η l μ = 1 := fun μ => by
    by_cases hμ : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, hμ]
  have hs := sum_integral_mem_of_zmod_lem_6 (D := D) (zmod_eq_zero_lem_12 η l) (convex_measure_eq_lem_1292 η l) 1 hL
  rw [MatrixLinearNs1998, convexMeasureDef_670, ← hs.1, hs.2.2, ← convex_measure_eq_of_zmod_lem_620 hL]
  constructor
  · congr 1
    funext i μ
    rcases matrix_linear_le_lem_662 μ with h0 | h0 <;> simp [h0]
  · exact Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (ae_of_all _ fun μ => by
      rcases matrix_linear_le_lem_662 μ with h0 | h0 <;> simp [h0])
variable {n : ℕ} {E E' : towerBound → ZMod (p ^ (n + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E'))
private def zmodZmodDef_68 (E E' : towerBound → ZMod (p ^ (n + 1))) : towerBound → ZMod (p ^ (n + 1)) :=
  primeZmodZmodDef_4 E E' (1 : ZMod p)

omit [W.IsDense] in
private theorem convex_measure_eq_of_zmod_lem_176 (E E' : towerBound → ZMod (p ^ (n + 1))) : zmodZmodDef_68 E E' = zmodZmodDef_68 E' E := by
  funext ω
  simp [zmodZmodDef_68, primeZmodZmodDef_4, IsBijZmodZmodLtPred, zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, zmodMatrixAbsDef, ZMod.val_one, add_comm]
include hE
omit [W.IsDense] in
private theorem convex_measure_eq_lem_4560 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_68 E E') E') ∧ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_68 E E') E) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := convex_measure_iff_lem_102.1 hE
  refine ⟨matrix_linear_lt_lem_194 ((1 : ZMod p) : OnePoint (ZMod p)) hE, ?_⟩
  rw [convex_measure_eq_of_zmod_lem_176]
  exact matrix_linear_lt_lem_194 ((1 : ZMod p) : OnePoint (ZMod p)) (convex_measure_iff_lem_102.2 ⟨h₂, h₁, h₁₂.symm⟩)
private theorem convex_measure_eq_lem_2160 : zmodDef_30 W _ ![E, E'] = zmodDef_30 W _ ![zmodZmodDef_68 E E', E] := by
  obtain ⟨h₁, h₂, h₁₂⟩ := convex_measure_iff_lem_102.1 hE
  rw [convex_measure_eq_of_zmod_lem_176]
  refine Eq.trans ?_ (ConvexMeasureFramesNs2.mvpolyPolyDef_418 (W := W)
    (matrix_linear_eq_lem_7986 E' E ((1 : ZMod p) : OnePoint (ZMod p)))
    (prime_integral_eq_lem.2 (convex_measure_iff_lem_102.2 ⟨h₂, h₁, h₁₂.symm⟩))).symm
  unfold zmodDef_30
  rw [core_arithmetic_eq_lem_11726, core_arithmetic_eq_lem_11726]
  exact convex_measure_eq_lem_5090 _ _
private theorem convex_measure_exists_lem_502 {𝒦 : Set W.M.F} (h_step_hyp_13302 : ConvexMeasureNs612 D ![E, E'] 𝒦) :
    ∃ Y', convexMeasureDef_670 D η l _ E' ⊞₂ Y' = 0 ∧
    (∀ x, ConvexMeasureConeNs2 E x → CoreArithmeticNs3666.ConvexMeasureNs1122 (convexMeasureDef_670 D η l _ E') Y' x) ∧ (∀ x ∈ 𝒦, CoreArithmeticNs3666.ConvexMeasureNs1122 (convexMeasureDef_670 D η l _ E') Y' x) ∧
    CoreArithmeticNs3666.ConvexMeasureNs1122 (convexMeasureDef_670 D η l _ E') Y' (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) := by
  obtain ⟨T, -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.core_arithmetic_ne_zero_lem_424 ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := convex_measure_iff_lem_102.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_4560 hE).1
  have coreArithmeticDef_1150 : ConvexMeasureStruct116 (convexMeasureDef_670 D η l (n + 1)) := convex_measure_eq_lem_2480 (convex_measure_eq_lem_1292 η l)
  have matrix_linear_le_lem_2276 : ConvexMeasureStruct116 (MatrixLinearNs1998 D η l (n + 1)) := convex_measure_eq_lem_2480 (zmod_eq_zero_lem_12 η l)
  have ker : ∀ ω ω', mvpoly_poly_eq_lem_28 E E' ω = mvpoly_poly_eq_lem_28 E E' ω' ↔
      mvpoly_poly_eq_lem_28 (zmodZmodDef_68 E E') E' ω = mvpoly_poly_eq_lem_28 (zmodZmodDef_68 E E') E' ω' := fun ω ω' => by
    have := (matrix_linear_eq_lem_7986 E E' (1 : ZMod p)).card_eq_lem_12 ω ω'
    simp only [funext_iff, Fin.forall_fin_two] at this
    rw [Prod.ext_iff, Prod.ext_iff]
    exact this
  have on : ∀ z ∈ 𝒦, ConvexMeasureConeNs14 z ∧ B.ArtinGaloisNs2186 z := fun z hz => ⟨h_step_hyp_13302.coreArithmeticDef_824 z hz,
    ((h_step_hyp_13302.fix z hz).mono (Z' := mvpoly_poly_eq_lem_28 E E') fun ω ω' e =>
      funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)).on hB.ge⟩
  have norm_le_lem_508 : convexMeasureDef_670 D η l _ E ∈ 𝒦 := h_step_hyp_13302.convexMeasureDef_818 (convex_measure_eq_lem_1292 η l) 0
  have h_mem_hyp_2156 : convexMeasureDef_670 D η l _ E' ∈ 𝒦 := h_step_hyp_13302.convexMeasureDef_818 (convex_measure_eq_lem_1292 η l) 1
  have IsSumEqPred54 : MatrixLinearNs1998 D η l _ E ∈ 𝒦 := h_step_hyp_13302.convexMeasureDef_818 (zmod_eq_zero_lem_12 η l) 0
  have h_eq_hyp_5552 : MatrixLinearNs1998 D η l _ E' ∈ 𝒦 := h_step_hyp_13302.convexMeasureDef_818 (zmod_eq_zero_lem_12 η l) 1
  have mF : IsMvpolyPolyIdealEqZeroPred12 W E ∈ 𝒦 := (convex_measure_eq_zero_of_zmod_lem_38 (D := D) (η := η) (l := l) h₁).1 ▸ h_step_hyp_13302.flat.box _ IsSumEqPred54 _ norm_le_lem_508
  have polynomial_rings_eq_of_matrix_lem_166 := h_step_hyp_13302.flat.box _ mF _ h_eq_hyp_5552
  have sum : convexMeasureDef_670 D η l _ E' ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W E ⊞₂ MatrixLinearNs1998 D η l _ E') = B.top W := by
    rw [convex_measure_eq_lem_5090, h_step_hyp_13302.flat.convex_measure_eq_lem_18 mF h_eq_hyp_5552 h_mem_hyp_2156, (convex_measure_eq_zero_of_zmod_lem_38 h₂).1, hB.top, (convex_measure_eq_zero_lem_1022 h₁₂).1]
  obtain ⟨matrix_linear_eq_lem_3368, -, -, polynomial_rings_prop_lem_2038⟩ := val_mem_lem (on _ h_mem_hyp_2156) (on _ polynomial_rings_eq_of_matrix_lem_166) sum
  simp only [matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330] at polynomial_rings_prop_lem_2038
  have IsCoreArithmeticEqPred1338 : B.ArtinGaloisNs2186 (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) :=
    ((matrix_linear_le_lem_2276.eqv.polynomial_rings_exists_lem h₃).mono fun ω ω' e => congrArg Prod.fst ((ker ω ω').1 e)).on hB.ge
  refine ⟨_, matrix_linear_eq_lem_3368, fun x hx => (polynomial_rings_prop_lem_2038 x ((hx.mono fun _ _ => congrArg Prod.fst).on hB.ge)).2 ?_,
    fun x hx => (polynomial_rings_prop_lem_2038 x (on x hx).2).2 ?_, (polynomial_rings_prop_lem_2038 _ IsCoreArithmeticEqPred1338).2 ?_⟩
  · have := convex_measure_le_lem_3684 x (IsMvpolyPolyIdealEqZeroPred12 W E) (MatrixLinearNs1998 D η l _ E')
    rw [convex_measure_eq_lem_500 x (MatrixLinearNs1998 ..), convex_measure_eq_zero_lem_192 h₁₂.symm (matrix_linear_le_lem_2276.coreArithmeticDef_824 _ h₂) (matrix_linear_le_lem_2276.eqv.polynomial_rings_exists_lem h₂) hx] at this
    rw [hB.top, (convex_measure_eq_zero_lem_106 h₁₂ hx).1, convex_measure_eq_lem_500 x (convexMeasureDef_670 ..),
      convex_measure_eq_zero_lem_192 h₁₂.symm (coreArithmeticDef_1150.coreArithmeticDef_824 _ h₂) (coreArithmeticDef_1150.eqv.polynomial_rings_exists_lem h₂) hx]
    linarith
  · rw [← sum, h_step_hyp_13302.flat.add _ h_mem_hyp_2156 _ polynomial_rings_eq_of_matrix_lem_166 _ hx]
  · obtain ⟨h_step_hyp_57072, h'⟩ := convex_measure_exists_lem_508 D (prime_integral_eq_lem.2 (convex_measure_eq_lem_4560 hE).1)
    have matrix_linear_eq_zero_lem_1342 : ∀ {Z : towerBound → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep (zmodZmodDef_68 E E') Z → ConvexMeasureConeNs2 Z y →
        tensorLiouvilleDef_126 (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) y = 0 := fun h => convex_measure_eq_zero_lem_192 h (matrix_linear_le_lem_2276.coreArithmeticDef_824 _ h₃) (matrix_linear_le_lem_2276.eqv.polynomial_rings_exists_lem h₃)
    have CombinatoricsGraphNs350 : MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E') ⊞₂ MatrixLinearNs1998 D η l _ E' = MatrixLinearNs1998 D η l _ E ⊞₂ MatrixLinearNs1998 D η l _ E' :=
      matrix_linear_eq_lem_5434 _ hE (zmod_eq_zero_lem_12 η l)
    have cS : MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E') ∈ h_step_hyp_57072 := h'.convexMeasureDef_818 (zmod_eq_zero_lem_12 η l) 0
    have polynomial_rings_eq_lem_4506 : convexMeasureDef_670 D η l _ (zmodZmodDef_68 E E') ∈ h_step_hyp_57072 := h'.convexMeasureDef_818 (convex_measure_eq_lem_1292 η l) 0
    have top : B.top W = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_68 E E') E') :=
      hB.top.trans (convex_measure_eq_lem_5488 (fun ω ω' => (ker ω ω').2) fun ω ω' => (ker ω ω').1)
    have e₁ : tensorLiouvilleDef_126 (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) (B.top W) = norm_integral_eq_of_measurable_lem (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) ^ 2 := by
      rw [top, (convex_measure_eq_zero_lem_106 h₃₂ (matrix_linear_le_lem_2276.eqv.polynomial_rings_exists_lem h₃)).1, ← (convex_measure_eq_zero_of_zmod_lem_38 (D := D) (η := η) (l := l) h₃).1,
        h'.flat.add _ cS _ polynomial_rings_eq_lem_4506 _ cS, convex_measure_eq_zero_lem_266, (convex_measure_eq_zero_of_zmod_lem_38 h₃).2, add_zero]
    have e₂ := convex_measure_le_lem_3684 (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) (convexMeasureDef_670 D η l _ E)
      (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E') ⊞₂ MatrixLinearNs1998 D η l _ E')
    have e₃ := convex_measure_le_lem_3684 (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) (MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) (MatrixLinearNs1998 D η l _ E')
    rw [convex_measure_eq_zero_lem_266, matrix_linear_eq_zero_lem_1342 h₃₂ (matrix_linear_le_lem_2276.eqv.polynomial_rings_exists_lem h₂)] at e₃
    rw [matrix_linear_eq_zero_lem_1342 (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_4560 hE).2).2.2 (coreArithmeticDef_1150.eqv.polynomial_rings_exists_lem h₁)] at e₂
    rw [e₁, matrix_linear_eq_zero_lem_1342 h₃₂ (coreArithmeticDef_1150.eqv.polynomial_rings_exists_lem h₂), ← (convex_measure_eq_zero_of_zmod_lem_38 (D := D) (η := η) (l := l) h₁).1,
      convex_measure_eq_lem_5090 (MatrixLinearNs1998 D η l _ E), h_step_hyp_13302.flat.convex_measure_eq_lem_18 norm_le_lem_508 IsSumEqPred54 h_eq_hyp_5552, ← CombinatoricsGraphNs350]
    linarith
private theorem convex_measure_le_lem_4134 (c ϱ t : ℝ≥0) {x : W.M.F} (hx : ConvexMeasureConeNs2 E x) :
    (norm_integral_eq_of_measurable_lem (c • convexMeasureDef_670 D η l _ E) - norm_integral_eq_of_measurable_lem x) ^ 2 + norm_integral_eq_of_measurable_lem (c • MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E')) ^ 2 +
      norm_integral_eq_of_measurable_lem (ϱ • convexMeasureDef_670 D η l _ E') ^ 2 ≤
      dist ((c • MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E') ⊞₂ (c • convexMeasureDef_670 D η l _ E ⊞₂ ϱ • convexMeasureDef_670 D η l _ E'))
        ⊞₂ t • zmodDef_30 W _ ![E, E'])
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
  have matrix_linear_eq_zero_lem_1342 : ∀ {Z : towerBound → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep Z E' → ConvexMeasureConeNs2 Z y →
      tensorLiouvilleDef_126 (ϱ • convexMeasureDef_670 D η l _ E') y = 0 := fun h hy => by
    rw [convex_measure_eq_lem_1146, convex_measure_eq_zero_lem_192 h.symm (coreArithmeticDef_1150.coreArithmeticDef_824 _ h₂) (coreArithmeticDef_1150.eqv.polynomial_rings_exists_lem h₂) hy, mul_zero]
  have polynomial_rings_eq_lem_3538 := (closed_abs_eq_lem_2 _).1.smul c _ (matrix_linear_le_lem_2276.eqv.polynomial_rings_exists_lem h₃)
  have artinGaloisDef_670 := (closed_abs_eq_lem_2 _).1.smul c _ (coreArithmeticDef_1150.eqv.polynomial_rings_exists_lem h₁)
  rw [← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 matrix_linear_eq_lem_3368 abelianHeightsDef_792 polynomial_rings_eq_lem_6492, convex_measure_eq_lem_5090 _ (t • _), ← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 matrix_linear_eq_lem_3368 h_eq_hyp_9662 core_arithmetic_eq_zero_lem_70,
    convex_measure_eq_lem_5090 (t • _), convex_measure_eq_lem_7194 matrix_linear_eq_lem_3368 (core_arithmetic_eq_zero_lem_70.box matrix_linear_eq_lem_3368 h_eq_hyp_9662) (polynomialRingsDef_452.box matrix_linear_eq_lem_3368 h_eq_hyp_9662),
    core_arithmetic_eq_zero_lem_70.convex_measure_eq_lem_5946 matrix_linear_eq_lem_3368 h_eq_hyp_9662, polynomialRingsDef_452.convex_measure_eq_lem_5946 matrix_linear_eq_lem_3368 h_eq_hyp_9662, abelianHeightsDef_792.convex_measure_eq_lem_5946 matrix_linear_eq_lem_3368 polynomial_rings_eq_lem_6492, matrix_linear_eq_zero_lem_1342 h₃₂ polynomial_rings_eq_lem_3538, matrix_linear_eq_zero_lem_1342 h₁₂ artinGaloisDef_670,
    matrix_linear_eq_zero_lem_1342 h₁₂ hx, add_zero, sub_self, mul_zero, add_zero, add_le_add_iff_right]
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
  rw [split, h'.flat.convex_measure_eq_lem_4540 polynomialRingsDef_1172 sumDef_106 mQ matrix_linear_mem_lem_2048, convex_measure_eq_lem_5090 x,
    ← (convex_measure_eq_lem_3186 h₃₁ (h'.coreArithmeticDef_824 _ mQ) mvpolyPolyProdDef_12 IsCombinatoricsGraphLePred42 hx).2,
    (convex_measure_eq_lem_7626 h₃₁ (h'.coreArithmeticDef_824 _ h_eq_hyp_4876) (h'.coreArithmeticDef_824 _ mQ) (h'.coreArithmeticDef_824 _ (h'.flat.box _ h_eq_hyp_4876 _ mQ))
      ((closed_abs_eq_lem_2 _).1.box _ polynomial_rings_eq_lem_3538 _ mvpolyPolyProdDef_12) mvpolyPolyProdDef_12 ((closed_abs_eq_lem_2 _).1.box _ artinGaloisDef_670 _ IsCombinatoricsGraphLePred42)
      ((closed_abs_eq_lem_2 _).1.box _ IsCombinatoricsGraphLePred42 _ hx)).1,
    convex_measure_eq_lem_5090 (c • MatrixLinearNs1998 ..), dist_comm, convex_measure_le_lem_3588, add_comm, add_le_add_iff_left, convex_measure_eq_lem_5090,
    ← convex_measure_le_lem_3588 (t • matrixDerivDef_4 W _ E) x, ← convex_measure_le_lem_3588 (t • matrixDerivDef_4 W _ E) (c • convexMeasureDef_670 ..),
    dist_comm (t • _), dist_comm (t • _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) 2
variable (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W (n + 1)} (hG : CoreArithmeticNs3170 D η l (n + 1) G) {c ϱ : ℝ≥0} (h_lt_hyp_82 : c ≤ ϱ)
include h hG h_lt_hyp_82
private theorem convex_measure_eq_lem_1606 : MatrixLinearExpansionNs (zmodDef_30 W _ ![E, E']) (c • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E')
    (c • MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E') ⊞₂ (c • convexMeasureDef_670 D η l _ E ⊞₂ ϱ • convexMeasureDef_670 D η l _ E')) := by
  have h_exp_le_hyp_114 := (convex_measure_iff_lem_102.1 hE).2.1
  have h_mvpoly_poly_hyp_42 := (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_4560 hE).1).1
  set s1 : OnePoint (ZMod p) := ((1 : ZMod p) : OnePoint (ZMod p)) with hs1
  have hL := (convex_measure_iff_lem_102.1 (matrix_linear_prop_of_zmod_lem_22 hE s1).1).1
  have one : ∀ i, ConvexMeasureNs1140 p ((fun _ => 1 : ℕ → ℝ → ℝ≥0) i) := fun _ => ConvexMeasureNs1140.const 1
  have hc := matrix_linear_prop_lem_2094 (D := D) (s := s1) (γ := c • (fun _ => 1 : ℕ → ℝ → ℝ≥0))
    (γ' := ϱ • (fun _ => convexMeasureDef_566 η l : ℕ → ℝ → ℝ≥0)) (x := c • IsMvpolyPolyIdealEqZeroPred12 W (absZmodDef_14 E E' s1))
    (y := ϱ • G E') hE (le_trans (by norm_num) h.val_fld_5902) (fun i => (one i).smul c)
    (fun i => (convex_measure_eq_lem_1292 η l i).smul ϱ) ((closed_abs_eq_lem_2 _).1.smul c _ (convex_measure_eq_lem_6708 hL.1))
    ((closed_abs_eq_lem_2 E').1.smul ϱ _ (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h_exp_le_hyp_114))
    (by rw [(sum_integral_mem_of_zmod_lem_6 one one c hL).2.1, convex_measure_eq_of_zmod_lem_620 hL]; exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ _)
    (by
      change MatrixLinearExpansionNs (matrixDerivDef_4 W _ E') _ (convexMeasureDef_818 D _ _ E')
      rw [(sum_integral_mem_of_zmod_lem_6 (convex_measure_eq_lem_1292 η l) (convex_measure_eq_lem_1292 η l) ϱ h_exp_le_hyp_114).2.1]
      exact (hG.sum_ne_zero_of_abs_lem E' h_exp_le_hyp_114).smul ϱ)
  have h_step_hyp_45128 : absZmodDef_14 E E' s1 = fun ω => E ω + E' ω :=
    funext fun ω => by simp [hs1, absZmodDef_14, ZMod.val_one]
  change MatrixLinearExpansionNs _ _ (convexMeasureDef_818 D _ _ (zmodZmodDef_68 E E') ⊞₂ convexMeasureDef_818 D _ _ E') at hc
  rw [(sum_integral_mem_of_zmod_lem_6 one one c h_mvpoly_poly_hyp_42).2.1, convex_measure_eq_of_zmod_lem_620 h_mvpoly_poly_hyp_42,
    (sum_integral_mem_of_zmod_lem_6 (convex_measure_eq_lem_1292 η l) (convex_measure_eq_lem_1292 η l) ϱ h_exp_le_hyp_114).2.1,
    ← (convex_measure_eq_zero_of_zmod_lem_38 (D := D) (η := η) (l := l) h_mvpoly_poly_hyp_42).1, h_step_hyp_45128] at hc
  refine hc.trans (convex_measure_iff_lem_332 (t := 0) ?_)
  congr 1
  change _ ⊞₂ ϱ • convexMeasureDef_670 D η l _ E' = _
  set Y := convexMeasureDef_670 D η l (n + 1)
  obtain ⟨K₁, hK₁⟩ := convex_measure_exists_lem_508 D (prime_integral_eq_lem.2 (convex_measure_eq_lem_4560 hE).1)
  obtain ⟨K₂, hK₂⟩ := convex_measure_exists_lem_508 D (prime_integral_eq_lem.2 hE)
  have c₁ : MatrixLinearNs1998 D η l _ (zmodZmodDef_68 E E') ∈ K₁ := (hK₁.matrix_linear_mem_of_zmod_lem_22 (zmod_eq_zero_lem_12 η l)).1
  have y₁ : Y (zmodZmodDef_68 E E') ∈ K₁ ∧ Y E' ∈ K₁ := hK₁.matrix_linear_mem_of_zmod_lem_22 (convex_measure_eq_lem_1292 η l)
  have y₂ : Y E ∈ K₂ ∧ Y E' ∈ K₂ := hK₂.matrix_linear_mem_of_zmod_lem_22 (convex_measure_eq_lem_1292 η l)
  have CombinatoricsGraphNs350 : Y (zmodZmodDef_68 E E') ⊞₂ Y E' = Y E ⊞₂ Y E' := matrix_linear_eq_lem_5434 s1 hE (convex_measure_eq_lem_1292 η l)
  have split : ϱ • Y E' = c • Y E' ⊞₂ (ϱ - c) • Y E' := by
    rw [convex_measure_mem_lem_142, add_tsub_cancel_of_le h_lt_hyp_82]
  have k₁ := hK₁.flat
  have k₂ := hK₂.flat
  rw [split, convex_measure_eq_lem_5054, k₁.convex_measure_eq_lem_18 (k₁.smul c _ c₁) (k₁.smul c _ y₁.1)
      (k₁.box _ (k₁.smul c _ y₁.2) _ (k₁.smul _ _ y₁.2)),
    ← k₁.convex_measure_eq_lem_18 (k₁.smul c _ y₁.1) (k₁.smul c _ y₁.2) (k₁.smul _ _ y₁.2), ← convex_measure_eq_lem_5054 c, CombinatoricsGraphNs350,
    convex_measure_eq_lem_5054 c, k₂.convex_measure_eq_lem_18 (k₂.smul c _ y₂.1) (k₂.smul c _ y₂.2) (k₂.smul _ _ y₂.2)]
theorem CoreArithmeticNs3170.convex_measure_le_lem_4298 {x : W.M.F} (hx : ConvexMeasureConeNs2 E x) :
    tensorLiouvilleDef_126 (c • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E') x ≤ norm_integral_eq_of_measurable_lem (c • G E) * norm_integral_eq_of_measurable_lem x := by
  obtain ⟨u, hu⟩ : ∃ u, u = c • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E' := ⟨_, rfl⟩
  have hN := convex_measure_eq_lem_1606 hE h hG h_lt_hyp_82
  rw [← hu] at hN ⊢
  rw [convex_measure_eq_lem_6884 c, (hG.sum_ne_zero_of_abs_lem E (convex_measure_iff_lem_102.1 hE).1).schemes_curves_eq_lem_2.2.1, ← convex_measure_eq_lem_6884 c]
  set a := norm_integral_eq_of_measurable_lem (c • convexMeasureDef_670 D η l _ E)
  have key : ∀ y, ConvexMeasureConeNs2 E y → (a - norm_integral_eq_of_measurable_lem y) ^ 2 ≤ dist u y ^ 2 :=
    fun y hy => (Real.sq_sqrt (sq_nonneg _)).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((le_ciInf fun t => (Real.sqrt_le_sqrt ((convex_measure_le_lem_4134 hE c ϱ t hy).trans'
        (le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)))).trans
        (Real.sqrt_sq dist_nonneg).le).trans ((hN.core_arithmetic_eq_lem_7428 y).symm.le.trans (convex_measure_le_lem_3152 _ _ _))) 2)
  by_contra! hlt
  have hδ : 0 < 2 * (tensorLiouvilleDef_126 u x - a * norm_integral_eq_of_measurable_lem x) := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) * (2 * (tensorLiouvilleDef_126 u x - a * norm_integral_eq_of_measurable_lem x)) = norm_integral_eq_of_measurable_lem u ^ 2 + 1 :=
    ⟨⟨_, div_nonneg (by positivity) hδ.le⟩, div_mul_cancel₀ _ hδ.ne'⟩
  have k := key (s • x) ((closed_abs_eq_lem_2 E).1.smul s x hx)
  rw [abs_le_lem_16, convex_measure_eq_lem_6884 s x, convex_measure_eq_lem_5064 s u x] at k
  nlinarith [k, hs, sq_nonneg a]
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
