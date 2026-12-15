module

public import Proofs.MatrixLinear.ConvexMeasureNs878ShiftZmodEq748Part3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878 (convex_measure_eq_zero_lem_12)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (core_arithmetic_prop_lem_2 abs_le_lem_1736)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {η l : ℝ} {D : ConvexMeasureNs90 W} {G : ConvexMeasureNs1340 W j}

section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {u : ℕ → X} {x z : X} {c : ℝ}
theorem tendsto_card_le_lem (h : ∀ i, c ≤ tensorLiouvilleDef_126 (u i) z) (N : ℕ) : c ≤ tensorLiouvilleDef_126 (IsPolynomialRingsExistsPred102 u N) z := by
  refine le_trans ?_ ((convex_measure_le_of_sum_lem_12 u N).1 z)
  rw [le_div_iff₀ (by positivity)]
  calc c * (N + 1) = ∑ _i ∈ Finset.range (N + 1), c := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i
omit [CoreArithmeticNs176 X] in
theorem convex_measure_le_of_tendsto_lem_38 (lim : Tendsto u atTop (𝓝 x)) (h : ∀ i, c ≤ tensorLiouvilleDef_126 (u i) z) : c ≤ tensorLiouvilleDef_126 x z := by
  have hc : Continuous fun y : X => tensorLiouvilleDef_126 y z := by unfold tensorLiouvilleDef_126 norm_integral_eq_of_measurable_lem; fun_prop
  exact ge_of_tendsto ((hc.tendsto x).comp lim) (Eventually.of_forall h)
end Cone

def convexMeasureDef_500 (O : ConvexMeasureNs1798 D η l G) (a b : IsSubmoduleIffPred42 p j) : O.T.N.F :=
  PolynomialRingsNs1156 η l • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (IsSuppAbsLePred η l) (zmodZmodDef_66 a)
def IsConvexMeasureLePred150 (D : ConvexMeasureNs90 W) (η l : ℝ) (j : ℕ) : W.M.F :=
  matrix_linear_le_lem_12 D η l j (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) (zmodDef_278 p j 0) ⊞₂ matrix_linear_le_lem_12 D η l j (PolynomialRingsNs1156 η l) 0 (zmodDef_278 p j 1)

theorem convex_measure_le_lem_2178 (O : ConvexMeasureNs1798 D η l G) (u u' : W.M.F) : tensorLiouvilleDef_126 u u' ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 u) (O.matrixLinearDef_1292 u') :=
  O.T.matrixLinearDef_1292.convex_measure_iff_lem_230 u u'
theorem convex_measure_eq_lem_6682 (O : ConvexMeasureNs1798 D η l G) (u : W.M.F) : norm_integral_eq_of_measurable_lem (O.matrixLinearDef_1292 u) = norm_integral_eq_of_measurable_lem u :=
  O.T.matrixLinearDef_1292.convex_measure_eq_lem_6048 u
variable [W.IsDense] (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
include h hG
theorem convex_measure_ne_lem_26 : ConvexMeasureStruct116 (G.up (j + 1)) :=
  (hG.zmod_lt_lem_36 h j.le_succ).1
theorem convex_measure_eq_lem_784 {a b : ℕ} (hab : a ≠ b) :
    O.G' (convexMeasureDef_40 a) ⊞₂ O.G' (convexMeasureDef_40 b) = O.matrixLinearDef_1292 (G.up (j + 1) (zmodDef_278 p j a) ⊞₂ G.up (j + 1) (zmodDef_278 p j b)) := by
  have e := measurable_eq_lem_178 O h hG 1 hab
  rw [convexMeasureDef_164, convex_measure_eq_lem_6586 hab] at e
  exact e
theorem zmod_eq_lem_130 {a b : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) (hb : zmodZmodDef_66 b ≠ 0) : O.Z.ConvexMeasureNs1268
    (O.G' a ⊞₂ O.G' b) := by
  exact O.Z.abs_ne_zero_lem_122.cone.box _ (O.matrix_linear_eq_lem_3346 h hG ha) _ (O.matrix_linear_eq_lem_3346 h hG hb)
theorem zmod_eq_zero_lem_18 {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) : norm_integral_eq_of_measurable_lem (G.up (j + 1) L) ^ 2 = j * absDef_16 η :=
    by
  rw [ConvexMeasureNs1340.up]
  exact hG.finrank_abs_zmod_eq_lem h (hL.comp (inj_zmod_eq_lem_18 j.le_succ))
theorem convex_measure_eq_zero_of_zmod_lem_48 {L L' : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    tensorLiouvilleDef_126 (G.up (j + 1) L) (G.up (j + 1) L') = 0 := by
  obtain ⟨u₁, tensorLiouvilleDef_56, ind⟩ := convex_measure_iff_lem_102.1 hL
  have n := convex_measure_ne_lem_26 h hG
  exact convex_measure_eq_zero_lem_192 ind (n.coreArithmeticDef_824 _ u₁) (n.eqv.polynomial_rings_exists_lem u₁) (n.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56)
theorem integral_eq_lem_196 : norm_integral_eq_of_measurable_lem (O.G' (convexMeasureDef_40 0) ⊞₂ O.G' (convexMeasureDef_40 1)) ^ 2 = 2 * (j * absDef_16 η) := by
  have u := (prime_disjoint_ne_lem_2 (p := p) (j := j) zero_ne_one).deriv_norm_eventually_lem
  rw [convex_measure_eq_lem_784 O h hG zero_ne_one, convex_measure_eq_lem_6682, convex_measure_le_lem_3988, zmod_eq_zero_lem_18 h hG (convex_measure_iff_lem_102.1 u).1,
      zmod_eq_zero_lem_18 h hG (convex_measure_iff_lem_102.1 u).2.1,
    convex_measure_eq_zero_of_zmod_lem_48 h hG u]
  ring
theorem integral_eq_lem_208 : norm_integral_eq_of_measurable_lem (convexMeasureDef_500 O (convexMeasureDef_40 0) (convexMeasureDef_40 1)) ^ 2 =
    PolynomialRingsNs1156 η l ^ 2 * (2 * (j * absDef_16 η)) + ∫ μ, (IsSuppAbsLePred η l μ * IsSuppAbsLePred η l μ : ℝ) ∂zmodDef_38 p := by
  have hψ := integral_eq_lem_66 (p := p) η l
  have k := ((O.Z.abs_ne_zero_lem_122.cone.smul (PolynomialRingsNs1156 η l) _
    (zmod_eq_lem_130 O h hG (matrix_linear_ne_zero_lem_162 (p := p) (j := j) 0) (matrix_linear_ne_zero_lem_162 (p := p) (j :=
        j) 1))).convex_measure_ne_zero_lem_166 hψ).1 _ (matrix_linear_ne_zero_lem_162 (p := p) (j := j) 0)
  rw [convexMeasureDef_500, convex_measure_le_lem_3988, k, convex_measure_eq_lem_6884, mul_pow, integral_eq_lem_196 O h hG, ← convex_measure_eq_zero_lem_266,
      O.Z.lin_indep_integral_zmod_eq_zero_lem_2 hψ hψ (matrix_linear_ne_zero_lem_162 (p := p) (j := j) 0), O.schemes_curves_eq_lem_2 h hG]
  ring
omit hG in
theorem integral_eq_lem_406 : norm_integral_eq_of_measurable_lem (IsConvexMeasureLePred150 D η l j) ^ 2 =
    PolynomialRingsNs1156 η l ^ 2 * (2 * (j * absDef_16 η)) + ∫ μ, (IsSuppAbsLePred η l μ * IsSuppAbsLePred η l μ : ℝ) ∂zmodDef_38 p := by
  obtain ⟨u₀, u₁, ind⟩ := convex_measure_iff_lem_102.1 (prime_disjoint_ne_lem_2 (p := p) (j := j) zero_ne_one).deriv_norm_eventually_lem
  have hψ := integral_eq_lem_66 (p := p) η l
  have h0 : ConvexMeasureNs1140 p (0 : ℝ → ℝ≥0) := ConvexMeasureNs1140.const 0
  have norm_le_lem : ConvexMeasureStruct116 (matrix_linear_le_lem_12 D η l j (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l)) := convex_measure_eq_lem_2480 fun i => convex_measure_eq_lem_7244 hψ i
  have matrix_linear_le_lem_1332 : ConvexMeasureStruct116 (matrix_linear_le_lem_12 D η l j (PolynomialRingsNs1156 η l) 0) := convex_measure_eq_lem_2480 fun i => convex_measure_eq_lem_7244 h0 i
  rw [IsConvexMeasureLePred150, convex_measure_le_lem_3988, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, integral_eq_of_zmod_lem_4 h hψ hψ u₀, integral_eq_of_zmod_lem_4 h h0 h0 u₁,
    convex_measure_eq_zero_lem_192 ind (norm_le_lem.coreArithmeticDef_824 _ u₀) (norm_le_lem.eqv.polynomial_rings_exists_lem u₀) (matrix_linear_le_lem_1332.eqv.polynomial_rings_exists_lem u₁)]
  simp only [Pi.zero_apply, NNReal.coe_zero, mul_zero, MeasureTheory.integral_zero]
  ring
theorem convex_measure_eq_lem_362 (g : MatrixLinearNs806 p j) (a : ℕ) : MatrixLinearNs606 G g (Finsupp.single a (-1)) ((convexMeasureDef_594 convexMeasureDef_470 g a).mvpoly_poly_eq_lem_14 W) := by
  have e := matrix_linear_eq_lem_7606 h hG g (Finsupp.single a (-((1 : ℝ≥0) : ℝ)))
  rw [supp_mem_lem_8, one_smul] at e
  simpa using e
omit [Fact p.Prime] [W.IsDense] h hG in
theorem convex_measure_eq_lem_4364 (i : ℕ) : IsMultiplicativeSpectrumPoint (matrixLinearDef_408 p j i) {0, 1} = IsMultiplicativeSpectrumPoint 1 {0, 1} := by
  have e := (matrix_linear_ne_lem_46 (p := p) (j := j) i).2.2
  exact matrix_linear_eq_lem_7228 (e 0 (by omega) (by omega)) (e 1 (by omega) (by omega))
theorem convex_measure_prop_lem_832 (i : ℕ) : MatrixLinearNs606 G (matrixLinearDef_408 p j i) (Finsupp.single 0 (-1) + Finsupp.single 1 (-1))
    (convexMeasureDef_128 W j (2 * i + 2) (2 * i + 3)) := by
  rw [← matrix_linear_eq_lem_5982, matrix_linear_eq_lem_11472 _ zero_ne_one]
  exact (convex_measure_eq_lem_362 h hG _ 0).box h hG (convex_measure_eq_lem_362 h hG _ 1)
variable {O} {h_step_hyp_14298 h_step_hyp_30060 : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
theorem convex_measure_prop_lem_1578 (hu : MatrixLinearNs606 G 1 (sumDef_346 {0, 1} (primeCardDef p l)) u) (i : ℕ) :
    MatrixLinearNs606 G 1 (sumDef_346 {0, 1} (PolynomialRingsNs1156 η l)) (convexMeasureDef_874 j (matrixLinearDef_20 η l) u i) := by
  have hb := (matrix_linear_mem_lem_2004 h hG (convex_measure_eq_lem_4364 i).symm hu).box h hG ((convex_measure_prop_lem_832 h hG i).smul h hG (matrixLinearDef_20 η l))
  unfold convexMeasureDef_874
  refine matrix_linear_mem_lem_2004 h hG (convex_measure_eq_lem_4364 i) ?_
  convert hb using 1
  rw [matrix_linear_eq_lem_12558 zero_ne_one, matrix_linear_eq_lem_12558 zero_ne_one, prime_eq_lem_186 h]
  ext k
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      NNReal.coe_add]
  split_ifs <;> ring
theorem sum_le_lem_4 (hb : ConvexMeasureNs684 p η l h_step_hyp_14298 h_step_hyp_30060) (hS : MeasurableSet S) (hA : coreArithmeticDef_804 η l ⊆ S)
    (hu : CoreArithmeticNs2430 O (primeCardDef p l) (S.indicator h_step_hyp_14298) (S.indicator h_step_hyp_30060) u) (i : ℕ) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_500 O (convexMeasureDef_40 0) (convexMeasureDef_40 1)) ^ 2 ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 (convexMeasureDef_874 j (matrixLinearDef_20 η l) u i)) (convexMeasureDef_500 O (convexMeasureDef_40 0) (convexMeasureDef_40 1)) := by
  set g := matrixLinearDef_408 p j i
  set n : ℕ → W.M.F := fun k => (convexMeasureDef_594 convexMeasureDef_470 g k).mvpoly_poly_eq_lem_14 W
  set θ := matrixLinearDef_20 η l
  have hψ := integral_eq_lem_66 (p := p) η l
  have ha := hb.hp.convex_measure_prop_of_measurable_lem_4 hS
  have ha' := hb.hm.convex_measure_prop_of_measurable_lem_4 hS
  have e0 := matrix_linear_ne_zero_lem_162 (p := p) (j := j) 0
  have e1 := matrix_linear_ne_zero_lem_162 (p := p) (j := j) 1
  have sup : ∀ x y z : O.T.N.F, tensorLiouvilleDef_126 x z + tensorLiouvilleDef_126 y z ≤ tensorLiouvilleDef_126 (x ⊞₂ y) z := fun x y z => by
    simpa only [convex_measure_eq_lem_500 _ z] using convex_measure_le_lem_3684 z x y
  have core_arithmetic_mem_lem_184 : ∀ k, n k ∈ IsAbsExistsPred384 G g := fun k => matrix_linear_mem_lem_1918 (convex_measure_eq_lem_362 h hG g k)
  have matrix_linear_mem_lem_962 : O.matrixLinearDef_1292 (convexMeasureDef_874 j θ u i) = O.matrixLinearDef_1292 u ⊞₂ θ • (O.matrixLinearDef_1292 (n 0) ⊞₂ O.matrixLinearDef_1292 (n 1)) := by
    have a : O.matrixLinearDef_1292 (convexMeasureDef_874 j θ u i) = O.matrixLinearDef_1292 u ⊞₂ O.matrixLinearDef_1292 (θ • convexMeasureDef_128 W j (2 * i + 2) (2 * i + 3)) :=
      (matrix_linear_eq_lem_7658 h hG O.T (matrix_linear_mem_lem_1918 (matrix_linear_mem_lem_2004 h hG (convex_measure_eq_lem_4364 i).symm hu.integral_eq_lem_192))
        (matrix_linear_mem_lem_1918 ((convex_measure_prop_lem_832 h hG i).smul h hG θ))).2.1
    have b : O.matrixLinearDef_1292 (convexMeasureDef_128 W j (2 * i + 2) (2 * i + 3)) = O.matrixLinearDef_1292 (n 0) ⊞₂ O.matrixLinearDef_1292 (n 1) := by
      rw [← matrix_linear_eq_lem_5982, matrix_linear_eq_lem_11472 _ zero_ne_one]; exact (matrix_linear_eq_lem_7658 h hG O.T (core_arithmetic_mem_lem_184 0) (core_arithmetic_mem_lem_184 1)).2.1
    rw [a, ← b]; exact congrArg _ (O.T.matrixLinearDef_1292.core_arithmetic_eq_lem_14476 _ _)
  have h_lt_hyp_8 : ∀ k m, m < 2 → tensorLiouvilleDef_126 (O.matrixLinearDef_1292 (n k)) (O.G' (convexMeasureDef_40 m)) = if k = m then -(j * absDef_16 η) else 0 := by
    intro k m hm
    have mvpoly_poly_le_lem_86 := matrix_linear_ne_zero_lem_426 g m
    have on : ∀ {x : W.M.F},
        ConvexMeasureConeNs2 (artinGaloisDef_1418 (matrix_linear_exists_lem g m)) x → (convexMeasureDef_594 convexMeasureDef_470 g m).ArtinGaloisNs2186 x := fun hx => hx.on (matrix_linear_ne_zero_lem_40 g m).ge
    have h_le_hyp_5400 := on ((convex_measure_ne_lem_26 h hG).eqv.polynomial_rings_exists_lem (submodule_zmod_eq_lem_20 mvpoly_poly_le_lem_86))
    rw [← (matrix_linear_ne_lem_46 i).2.2 m (by omega) (by omega), convex_measure_eq_lem_500]
    refine ((matrix_linear_eq_lem_7658 h hG O.T (matrix_linear_mem_lem_1918 (ConvexMeasureNs1798.convex_measure_eq_lem_5916 h hG g m)) (core_arithmetic_mem_lem_184 k)).2.2).trans ?_
    split_ifs with artin_galois_eq_lem_8704
    · subst artin_galois_eq_lem_8704
      have e := MatrixLinearNs580.convex_measure_eq_lem_4154 h hG g k
      rw [(MatrixLinearNs580.convex_measure_eq_zero_lem_354 (on ((hG.convex_measure_eq_lem_7404 h).eqv.polynomial_rings_exists_lem (submodule_zmod_eq_lem_20 mvpoly_poly_le_lem_86)))).convex_measure_le_lem_3684 (MatrixLinearNs580.matrix_linear_eq_zero_lem_628 _)
        (MatrixLinearNs580.convex_measure_eq_zero_lem_354 h_le_hyp_5400), convex_measure_eq_lem_500 _ (LinearRecurrenceNatNs8 _ _ _ _ _), (hG.convex_measure_prop_lem_636 h (submodule_zmod_eq_lem_20 mvpoly_poly_le_lem_86)).2.1] at e
      linarith
    refine disjoint_eq_zero_lem_6 ((convex_measure_ne_lem_26 h hG).coreArithmeticDef_824 _ (submodule_zmod_eq_lem_20 mvpoly_poly_le_lem_86)) h_le_hyp_5400 ?_
    simp only [WittSubspaceNs122.MatrixLinearNs2764, n, convexMeasureDef_594, WittSubspaceNs122.mvpoly_poly_eq_lem_14, inv_smul_smul]
    refine (convex_measure_exists_lem_350 (ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top) : ConvexMeasureConeNs26 _ (convexMeasureDef_424 W _)).IsTensorLiouvilleLtPred
        (Finset.disjoint_singleton.2 fun e => ?_)
    exact artin_galois_eq_lem_8704 (convexMeasureDef_470.injective (congrArg Prod.snd e : convexMeasureDef_470 m = convexMeasureDef_470 k)).symm
  have ms : ∀ k, tensorLiouvilleDef_126 (O.matrixLinearDef_1292 (n k)) (O.Z.F (IsSuppAbsLePred η l) (zmodZmodDef_66 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j))) =
      -(if k = 0 then ∫ μ, (IsSuppAbsLePred η l μ : ℝ) ∂O.Z.m else 0) := fun k => by
    rw [← (matrix_linear_ne_lem_46 i).2.2 0 (by omega) (by omega)]; exact (O.mass_2 h hG hψ _ k 0).2
  have matrix_linear_eventually_lem_148 := zmod_eq_lem_130 O h hG e0 e1
  have polynomial_rings_eq_lem_934 : ∀ {γ}, ConvexMeasureNs1140 p γ → ∀ {d : ArtinGaloisStruct14 p},
      d ≠ 0 → tensorLiouvilleDef_126 (O.Z.F γ d) (O.G' (convexMeasureDef_40 0) ⊞₂ O.G' (convexMeasureDef_40 1)) = 0 :=
    fun hγ _ hd => (convex_measure_eq_lem_500 _ _).trans ((matrix_linear_eventually_lem_148.convex_measure_ne_zero_lem_166 hγ).1 _ hd)
  have det_eq_lem_344 := hu.matrixLinearDef_1292
  rw [← zmod_eq_lem_800, ← zmod_eq_lem_800] at det_eq_lem_344
  have ind := lin_indep_zmod_prop_lem_8 (p := p) (one_ne_zero : (1 : ℕ) ≠ 0)
  rw [← zmod_eq_lem_800 (p := p) (j := j) 0, ← zmod_eq_lem_800 (p := p) (j := j) 1] at ind
  have bV : primeCardDef p l * PolynomialRingsNs1156 η l * (2 * (j * absDef_16 η)) ≤
      tensorLiouvilleDef_126 (O.matrixLinearDef_1292 u) (PolynomialRingsNs1156 η l • (O.G' (convexMeasureDef_40 0) ⊞₂ O.G' (convexMeasureDef_40 1))) := by
    rw [det_eq_lem_344]
    refine le_trans ?_ (sup _ _ _)
    refine le_trans ?_ (add_le_add le_rfl (sup _ _ _))
    rw [convex_measure_le_lem_1476, convex_measure_eq_zero_lem_266, integral_eq_lem_196 O h hG, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, polynomial_rings_eq_lem_934 ha e0, polynomial_rings_eq_lem_934 ha' e1]
    simp
  have polynomial_rings_eq_lem_4016 : ∫ μ, (S.indicator h_step_hyp_14298 μ * IsSuppAbsLePred η l μ : ℝ) ∂O.Z.m ≤
      tensorLiouvilleDef_126 (O.matrixLinearDef_1292 u) (O.Z.F (IsSuppAbsLePred η l) (zmodZmodDef_66 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j))) := by
    rw [det_eq_lem_344]
    refine le_trans ?_ (sup _ _ _)
    refine le_trans ?_ (add_le_add le_rfl (sup _ _ _))
    rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_500 _ (O.Z.F (IsSuppAbsLePred η l) _), polynomial_rings_eq_lem_934 hψ e0, O.Z.lin_indep_integral_zmod_eq_zero_lem_2 ha hψ e0,
        O.Z.integral_ne_zero_of_lin_indep_zmod_lem ha' hψ ind]
    simp
  have bN : ∀ k, PolynomialRingsNs1156 η l * ((if k = 0 then -(j * absDef_16 η) else 0) + if k = 1 then -(j * absDef_16 η) else 0) -
      (if k = 0 then ∫ μ,
          (IsSuppAbsLePred η l μ : ℝ) ∂O.Z.m else 0) ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 (n k)) (convexMeasureDef_500 O (convexMeasureDef_40 0) (convexMeasureDef_40 1)) := fun k => by
    refine le_trans ?_ (convex_measure_le_lem_3684 _ _ _)
    rw [convex_measure_eq_lem_5064, ms k, ← h_lt_hyp_8 k 0 (by norm_num), ← h_lt_hyp_8 k 1 (by norm_num)]
    have := convex_measure_le_lem_3684 (O.matrixLinearDef_1292 (n k)) (O.G' (convexMeasureDef_40 0)) (O.G' (convexMeasureDef_40 1))
    have := (PolynomialRingsNs1156 η l).coe_nonneg
    nlinarith
  have hm : O.Z.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := O.Z.convex_measure_eq_zero_lem_168
  have hint : ∫ μ, (S.indicator h_step_hyp_14298 μ * IsSuppAbsLePred η l μ : ℝ) ∂O.Z.m =
      ∫ μ, (IsSuppAbsLePred η l μ * IsSuppAbsLePred η l μ : ℝ) ∂O.Z.m + θ * ∫ μ, (IsSuppAbsLePred η l μ : ℝ) ∂O.Z.m := by
    rw [← integral_const_mul, ← integral_add (by simpa using (hψ.mul hψ).integrable_supp_eq_lem hm)
      ((hψ.integrable_supp_eq_lem hm).const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [show ∀ᵐ μ ∂O.Z.m, μ ∈ Set.Ico 1 (p : ℝ) by rw [ae_iff]; exact hm] with μ hμ
    exact hb.convex_measure_eq_lem_150 h hA hμ
  have h_step_hyp_53830 := integral_eq_lem_208 O h hG
  rw [← O.schemes_curves_eq_lem_2 h hG] at h_step_hyp_53830
  have matrix_linear_eq_lem_4104 := bN 0
  have mvpoly_poly_eq_lem_1986 := bN 1
  simp only [if_true, if_false, one_ne_zero, zero_ne_one, zero_add, add_zero] at matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986
  have h_step_hyp_1236 := mul_le_mul_of_nonneg_left (le_trans (add_le_add matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986) (sup _ _ _)) θ.coe_nonneg
  rw [matrix_linear_mem_lem_962]
  refine le_trans ?_ (sup _ _ _)
  rw [convex_measure_eq_lem_1146]
  have bu : _ ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 u) (convexMeasureDef_500 O (convexMeasureDef_40 0) (convexMeasureDef_40 1)) := le_trans (add_le_add bV polynomial_rings_eq_lem_4016) (convex_measure_le_lem_3684 _ _ _)
  rw [show ((primeCardDef p l : ℝ≥0) : ℝ) = PolynomialRingsNs1156 η l + θ by rw [prime_eq_lem_186 h, NNReal.coe_add], hint] at bu
  rw [h_step_hyp_53830]
  ring_nf at bu h_step_hyp_1236 ⊢
  linarith
structure MatrixLinearNs2860 (O : ConvexMeasureNs1798 D η l G) (u Φ : W.M.F) : Prop where
  matrix_linear_eq_lem_2250 : Φ ∈ MatrixLinearFramesNs G 1 {0, 1} (PolynomialRingsNs1156 η l)
  matrixLinearDef_1292 : O.matrixLinearDef_1292 Φ = convexMeasureDef_500 O (convexMeasureDef_40 0) (convexMeasureDef_40 1)
  on : ConvexMeasureConeNs26 (IsPrimeIffPred4 p j 0 1) Φ
  sum_ne_zero_of_abs_lem : MatrixLinearExpansionNs (convexMeasureDef_122 W j) Φ (IsConvexMeasureLePred150 D η l j)
  cut : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) Φ → core_arithmetic_prop_lem_2 W (matrixLinearDef_20 η l) u = Φ

theorem tendsto_eq_lem_416 (hb : ConvexMeasureNs684 p η l h_step_hyp_14298 h_step_hyp_30060) (hS : MeasurableSet S) (hA : coreArithmeticDef_804 η l ⊆ S)
    (hu : CoreArithmeticNs2430 O (primeCardDef p l) (S.indicator h_step_hyp_14298) (S.indicator h_step_hyp_30060) u) : ∃ Φ, MatrixLinearNs2860 O u Φ := by
  have hψ := integral_eq_lem_66 (p := p) η l
  have ha := hb.hp.convex_measure_prop_of_measurable_lem_4 hS
  have ha' := hb.hm.convex_measure_prop_of_measurable_lem_4 hS
  obtain ⟨u₀, u₁, -⟩ := convex_measure_iff_lem_102.1 (prime_disjoint_ne_lem_2 (p := p) (j := j) zero_ne_one).deriv_norm_eventually_lem
  obtain ⟨C,
      hC⟩ := IsAbsPropPred D (by linarith [h.val_fld_5902]) (convex_measure_eq_lem_7244 ha) (convex_measure_eq_lem_7244 ha')
          (matrixLinearDef_20 η l) hu.fix
    hu.sum_ne_zero_of_abs_lem (ξ := IsConvexMeasureLePred150 D η l j) (by
      rw [IsConvexMeasureLePred150, matrix_linear_le_lem_12, matrix_linear_le_lem_12]
      congr 1
      · exact convex_measure_eq_lem_604 D (convex_measure_eq_lem_7244 hψ) (fun i =>
          (convex_measure_eq_lem_7244 ha i).core_arithmetic_prop_lem_12 measurable_const)
          (fun i hi μ hμ => (hb.nat_deg_exists_lem_2 h hA hi hμ).1.symm) u₀
      · exact convex_measure_eq_lem_604 D (convex_measure_eq_lem_7244 (ConvexMeasureNs1140.const 0)) (fun i => (convex_measure_eq_lem_7244 ha' i).core_arithmetic_prop_lem_12
          measurable_const) (fun i hi μ hμ => (hb.nat_deg_exists_lem_2 h hA hi hμ).2.symm) u₁)
  set ξ := convexMeasureDef_500 O (convexMeasureDef_40 0) (convexMeasureDef_40 1)
  set v := convexMeasureDef_874 j (matrixLinearDef_20 η l) u with core_arithmetic_eq_lem_15176
  set b : ℕ → ℕ → W.M.F := fun m N => IsPolynomialRingsExistsPred102 (fun i => v (m + i)) N
  set δ : ℕ → ℝ := fun N => √(C / (N + 1))
  have coreArithmeticDef_2492 : ∀ m N, MatrixLinearNs606 G 1 (sumDef_346 {0, 1} (PolynomialRingsNs1156 η l)) (b m N) :=
    fun m N => MatrixLinearNs606.convex_measure_le_lem_2116 h hG (fun i => convex_measure_prop_lem_1578 h hG hu.integral_eq_lem_192 (m + i)) N
  have e : ∀ {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] (x y : X),
      dist x y ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 - 2 * tensorLiouvilleDef_126 x y :=
    fun x y => by unfold tensorLiouvilleDef_126; ring
  have key : ∀ m N, dist (O.matrixLinearDef_1292 (b m N)) ξ ≤ δ N ∧
      ∀ z, ConvexMeasureConeNs26 (IsPrimeIffPred4 p j 0 1) z → convexMeasureDef_746 (convexMeasureDef_122 W j) z (IsConvexMeasureLePred150 D η l j) ≤ dist (b m N) z + 2 * δ N :=
          by
    intro m N
    obtain ⟨r, -, hr, hx⟩ := hC m N
    have lo : norm_integral_eq_of_measurable_lem ξ ^ 2 ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 (b m N)) ξ := by
      show _ ≤ tensorLiouvilleDef_126 (O.T.matrixLinearDef_1292.convexMeasureDef_370 (IsPolynomialRingsExistsPred102 (fun i => convexMeasureDef_874 j (matrixLinearDef_20 η l) u (m + i)) N)) _
      rw [matrix_linear_eq_lem_6708 h hG O.T (fun i => matrix_linear_mem_lem_1918 (convex_measure_prop_lem_1578 h hG hu.integral_eq_lem_192 (m + i)))]
      exact tendsto_card_le_lem (fun i => sum_le_lem_4 h hG hb hS hA hu (m + i)) N
    have c := (le_abs_self _).trans (abs_le_lem_606 (O.matrixLinearDef_1292 (b m N)) ξ)
    rw [convex_measure_eq_lem_6682] at c
    have n := integral_eq_lem_406 (D := D) (j := j) h
    rw [← integral_eq_lem_208 O h hG] at n
    have := convex_measure_eq_zero_lem_728 ξ
    have := convex_measure_eq_zero_lem_728 (b m N)
    have : norm_integral_eq_of_measurable_lem ξ ≤ norm_integral_eq_of_measurable_lem (b m N) := by nlinarith
    have := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 ξ) this 2
    refine ⟨Real.le_sqrt_of_sq_le (by rw [e, convex_measure_eq_lem_6682]; linarith [sq_nonneg r]),
        fun z hz => (hx z hz).trans ?_⟩
    have : r ≤ δ N := (le_abs_self r).trans (Real.abs_le_sqrt (by linarith))
    rw [dist_comm]
    linarith
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have t := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) : Tendsto
        (fun N : ℕ => C / ((N : ℝ) + 1)) atTop (𝓝 0))
    rwa [Real.sqrt_zero] at t
  have tg : ∀ m, Tendsto (fun N => O.matrixLinearDef_1292 (b m N)) atTop (𝓝 ξ) := fun m =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun N => (key m N).1) hδ)
  have iso : ∀ m m' N N', dist (b m N) (b m' N') = dist (O.matrixLinearDef_1292 (b m N)) (O.matrixLinearDef_1292 (b m' N')) :=
    fun m m' N N' => (matrix_linear_eq_lem_7658 h hG O.T (matrix_linear_mem_lem_1918 (coreArithmeticDef_2492 m N)) (matrix_linear_mem_lem_1918 (coreArithmeticDef_2492 m' N'))).1.symm
  obtain ⟨Φ, hΦ⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε =>
    (Metric.cauchySeq_iff.1
        (tg 0).cauchySeq ε hε).imp fun K hK a ha c hc => iso 0 0 a c ▸ hK a ha c hc)
  have all : ∀ m, Tendsto (b m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun N => (dist_triangle _ (b 0 N) _).trans (add_le_add
      ((iso m 0 N N).trans_le ((dist_triangle_right _ _ ξ).trans (add_le_add (key m N).1
          (key 0 N).1))) le_rfl))
      (by have := (hδ.add hδ).add (tendsto_iff_dist_tendsto_zero.1 hΦ); rwa [add_zero,
          add_zero] at this)
  have h_step_hyp_7066 : O.matrixLinearDef_1292 Φ = ξ :=
      tendsto_nhds_unique ((O.T.matrixLinearDef_1292.convex_measure_le_lem_844.continuous.tendsto Φ).comp hΦ) (tg 0)
  have h_step_hyp_9146 : ConvexMeasureConeNs26 (IsPrimeIffPred4 p j 0 1) Φ := by
    intro g I' hg hd
    obtain ⟨m, hm⟩ := matrix_linear_eventually_of_zmod_lem (p := p) (j := j) I'
    have cone := closed_abs_mem_lem_4 (X := W.M.F) {g}
    have fix : ∀ N, b m N = g • b m N := fun N => by
      have e := (convex_measure_le_of_sum_lem_12 (fun i => v (m + i)) N).2.2.2 _ (cone.1.convex_measure_eq_of_closed_lem cone.2) fun i _ => by
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq]
        exact convex_measure_prop_lem_536 hu.fix _ (m + i) g I' hg (Finset.disjoint_union_left.2 ⟨hd,
            hm _ (by omega)⟩)
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq] at e
      exact e.symm
    exact tendsto_nhds_unique (((continuous_const_smul g).tendsto Φ).comp (all m))
        ((all m).congr fix)
  refine ⟨Φ, ⟨mem_closure_of_tendsto hΦ (Eventually.of_forall (coreArithmeticDef_2492 0)), h_step_hyp_7066, h_step_hyp_9146,
      le_antisymm (ge_of_tendsto'
    (by have := (tendsto_iff_dist_tendsto_zero.1 hΦ).add (hδ.const_mul 2); rwa [mul_zero,
        add_zero] at this)
      fun N => (key 0 N).2 Φ h_step_hyp_9146) (convex_measure_le_lem_3508 _ _ _), fun h_eq_hyp_8304 => ?_⟩⟩
  have IsTensorLiouvilleLePred := closed_abs_eq_lem_2 (X := W.M.F) (coreArithmeticDef_2466 p j 0 1)
  have core_arithmetic_eq_lem_2052 : ∀ i, (matrixLinearDef_534 (matrixLinearDef_408 p j i) 0 1).top W = (matrixLinearDef_534 (matrixLinearDef_408 p j 0) 0 1).top W := fun i => by
    simp only [WittSubspaceNs122.top]; rw [← matrix_linear_eq_lem_11112 i, ← matrix_linear_eq_lem_11112 0]
  have par : ∀ {y} i, ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) y →
      CoreArithmeticNs3666.ConvexMeasureNs1122 ((matrixLinearDef_534 (matrixLinearDef_408 p j i) 0 1).top W) ((matrixLinearDef_534 (matrixLinearDef_408 p j i) 0 1).mvpoly_poly_eq_lem_14 W) y :=
    fun i hy => convex_measure_eq_zero_lem_62 (hy.on (le_of_eq (matrix_linear_eq_lem_11112 i).symm))
  have cardDef_58 : ∀ y, ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) y → ∀ i, tensorLiouvilleDef_126 (v i) y = tensorLiouvilleDef_126 (v 0) y := by
    suffices ∀ y, ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) y → ∀ i,
        tensorLiouvilleDef_126 (v i) y = tensorLiouvilleDef_126 y u - matrixLinearDef_20 η l * tensorLiouvilleDef_126 y ((matrixLinearDef_534 (matrixLinearDef_408 p j 0) 0 1).top W)
      from fun y hy i => by rw [this y hy, this y hy]
    intro y hy i
    have polynomial_rings_eq_of_mvpoly_poly_lem_1356 := par i hy
    unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at polynomial_rings_eq_of_mvpoly_poly_lem_1356
    rw [convex_measure_eq_lem_500, ← core_arithmetic_eq_lem_2052 i, core_arithmetic_eq_lem_15176, convexMeasureDef_874, ← matrix_linear_eq_lem_5982, ((par i hu.fix).symm.abs_eq_lem_10 (matrixLinearDef_20 η l)).convex_measure_le_lem_3684
      (convex_measure_eq_zero_lem_706 (convex_measure_eq_zero_lem_12 _) _) ((par i hy).symm.abs_eq_lem_10 _), convex_measure_eq_lem_5064]
    linear_combination (matrixLinearDef_20 η l : ℝ) * polynomial_rings_eq_of_mvpoly_poly_lem_1356
  have nb : ∀ i, norm_integral_eq_of_measurable_lem (v i) ≤ norm_integral_eq_of_measurable_lem u + matrixLinearDef_20 η l * norm_integral_eq_of_measurable_lem ((matrixLinearDef_534 (matrixLinearDef_408 p j 0) 0 1).top W) := fun i => by
    rw [core_arithmetic_eq_lem_15176, convexMeasureDef_874, ← matrix_linear_eq_lem_5982, ← core_arithmetic_eq_lem_2052 i, (convex_measure_eq_lem_916 (convex_measure_eq_zero_lem_12 _)).1, ← convex_measure_eq_lem_6884]
    simpa [norm_integral_eq_of_measurable_lem] using convex_measure_eq_lem_7224 u (matrixLinearDef_20 η l • (matrixLinearDef_534 (matrixLinearDef_408 p j i) 0 1).mvpoly_poly_eq_lem_14 W) 0 0
  have pc := convex_measure_le_of_closed_lem IsTensorLiouvilleLePred.1 IsTensorLiouvilleLePred.2 (v 0)
  set P := proj {y : W.M.F | ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) y} (v 0)
  have h_step_hyp_26514 : ∀ z : W.M.F, Continuous fun y => tensorLiouvilleDef_126 y z := fun z => by unfold tensorLiouvilleDef_126 norm_integral_eq_of_measurable_lem; fun_prop
  have IsConvexMeasureLtPred50 : norm_integral_eq_of_measurable_lem P ^ 2 ≤ tensorLiouvilleDef_126 Φ P :=
    ge_of_tendsto ((h_step_hyp_26514 _).continuousAt.tendsto.comp hΦ) (Eventually.of_forall fun N => le_trans
        (le_of_eq (by
      rw [Finset.sum_congr rfl fun i _ => cardDef_58 P pc.1 (0 + i), Finset.sum_const, Finset.card_range,
          nsmul_eq_mul,
        pc.2.1]
      push_cast; field_simp)) ((convex_measure_le_of_sum_lem_12 (fun i => v (0 + i)) N).1 _))
  have h_step_hyp_33662 : ∀ N,
      norm_integral_eq_of_measurable_lem (b 0 N) ^ 2 ≤ tensorLiouvilleDef_126 (v 0) Φ + (norm_integral_eq_of_measurable_lem u + matrixLinearDef_20 η l * norm_integral_eq_of_measurable_lem ((matrixLinearDef_534 (matrixLinearDef_408 p j 0) 0 1).top W)) *
      dist (b 0 N) Φ := by
    intro N
    have s := (convex_measure_le_of_sum_lem_12 (fun i => v (0 + i)) N).2.1
    rw [Finset.sum_congr rfl fun i _ => (show dist (b 0 N) (v (0 + i)) ^ 2 =
        norm_integral_eq_of_measurable_lem (b 0 N) ^ 2 + norm_integral_eq_of_measurable_lem (v (0 + i)) ^ 2 -
      2 * tensorLiouvilleDef_126 (v (0 + i)) (b 0 N) by rw [e, convex_measure_eq_lem_500]), Finset.sum_sub_distrib,
          Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at s
    have t : ∑ i ∈ Finset.range (N + 1), tensorLiouvilleDef_126 (v (0 + i)) (b 0 N) ≤ ∑ i ∈ Finset.range (N + 1),
        (tensorLiouvilleDef_126 (v 0) Φ + (norm_integral_eq_of_measurable_lem u + matrixLinearDef_20 η l * norm_integral_eq_of_measurable_lem ((matrixLinearDef_534 (matrixLinearDef_408 p j 0) 0 1).top W)) * dist (b 0 N) Φ) :=
      Finset.sum_le_sum fun i _ => by
        have := convex_measure_le_lem_66 (v (0 + i)) (b 0 N) Φ
        rw [cardDef_58 Φ h_eq_hyp_8304] at this
        nlinarith [nb (0 + i), dist_nonneg (x := b 0 N) (y := Φ)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at t
    push_cast at s t
    have hN : (0 : ℝ) < N + 1 := by positivity
    field_simp at s
    refine le_of_mul_le_mul_left ?_ hN
    linarith
  have cn : Continuous (norm_integral_eq_of_measurable_lem : W.M.F → ℝ) := by unfold norm_integral_eq_of_measurable_lem; fun_prop
  have t := tendsto_const_nhds (x := tensorLiouvilleDef_126 (v 0) Φ) |>.add
    ((tendsto_const_nhds (x := norm_integral_eq_of_measurable_lem u + matrixLinearDef_20 η l * norm_integral_eq_of_measurable_lem ((matrixLinearDef_534 (matrixLinearDef_408 p j 0) 0 1).top W))).mul
      (tendsto_iff_dist_tendsto_zero.1 hΦ))
  rw [mul_zero, add_zero] at t
  have := le_of_tendsto_of_tendsto' (((cn.tendsto Φ).comp hΦ).pow 2) t h_step_hyp_33662
  have := pc.2.2.2.2 Φ h_eq_hyp_8304
  have := e Φ P
  rw [abs_le_lem_1736 (matrix_linear_eq_lem_11112 0) hu.fix (matrixLinearDef_20 η l), matrix_linear_eq_lem_5982]
  show P = Φ
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith)
      (sq_nonneg _)))).symm
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
