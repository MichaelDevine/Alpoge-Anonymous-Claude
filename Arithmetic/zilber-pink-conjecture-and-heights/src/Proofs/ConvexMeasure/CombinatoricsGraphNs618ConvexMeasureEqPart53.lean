module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart28
public import Proofs.ConvexMeasure.ConvexMeasureNs878CoreArithmetic2466Part3
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
import Proofs.ConvexMeasure.IndepFramesSurjective
import Proofs.ConvexMeasure.CombinatoricsGraphNs104ProductsConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : towerBound → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}


private theorem convex_measure_eq_of_zmod_lem_532 {E E' : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω + E' ω) E') ∧ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E fun ω => -(E ω + E' ω)) := by
  refine ⟨ConvexMeasureNs878.convex_measure_eq_lem_792 hE, ?_⟩
  have hf : Function.Involutive (fun x : ZMod (p ^ n) × ZMod (p ^ n) => (x.1, -(x.1 + x.2))) := by
    intro x
    ext <;> simp
  have h := ConvexMeasureNs878.convex_measure_prop_of_bij_lem_18 hE hf.bijective
  convert h using 1
  funext ω
  rfl

private theorem convex_measure_eq_lem_3088 (ha : ConvexMeasureNs1910 n a) (θ : ℝ≥0) : ConvexMeasureNs1910 n (fun i μ => min (a i μ) θ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨B, fun m μ => (min_le_left _ _).trans (hB m μ)⟩,
    fun m μ => min_le_min_right _ (hd m μ), fun m hm' => ?_⟩
  funext μ
  simp [hz m hm']

private theorem convex_measure_eq_lem_2222 (ha : ConvexMeasureNs1910 n a) (θ : ℝ≥0) : ConvexMeasureNs1910 n (fun i μ => a i μ - θ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hd m μ) θ, fun m hm' => ?_⟩
  funext μ
  simp [hz m hm']

private theorem convex_measure_eq_lem_5466 (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    ((fun i μ => min (a i μ) θ) + fun i μ => a i μ - θ) = a := by
  funext i μ
  simp only [Pi.add_apply]
  rcases le_total (a i μ) θ with h | h
  · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

private theorem convex_measure_eq_lem_1240 (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    matrixMatrixDef_4 p n (fun i μ => min (a i μ) θ) (fun i μ => a i μ - θ) =
      (θ : ℝ) * mass_2 p n (fun i μ => a i μ - θ) := by
  simp only [matrixMatrixDef_4, mass_2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef, PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef_2]
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator]
  split_ifs
  · rcases le_total (a i μ) θ with h | h
    · simp [tsub_eq_zero_of_le h]
    · simp [min_eq_right h]
  · simp

omit [W.IsDense] in
private theorem convex_measure_eq_of_zmod_lem_508 (E E' : towerBound → ZMod (p ^ n)) :
    IsMvpolyPolyIdealEqZeroPred12 W (fun ω => E ω + -(E ω + E' ω)) = IsMvpolyPolyIdealEqZeroPred12 W E' := by
  have h : (fun ω => E ω + -(E ω + E' ω)) = fun ω => -E' ω := funext fun ω => by abel
  rw [h]
  exact convex_measure_eq_lem_5488 (fun ω ω' hω => by simp [hω]) (fun ω ω' hω => by simpa using hω)

private theorem combinatorics_graph_prop_of_card_sum_lem_4 {A B C CoreArithmeticNs1746 convexMeasureDef_464 gy IsMatrixLinearLePred76 my f f' t u : ℝ} (h1 : A + t * (IsMatrixLinearLePred76 + t * f) ≤ B)
    (h2 : convexMeasureDef_464 + t * IsMatrixLinearLePred76 + (u ^ 2 * f' + u * my) + C ≤ A) (h3 : u * my + CoreArithmeticNs1746 ≤ C) (h4 : gy ≤ CoreArithmeticNs1746) :
    convexMeasureDef_464 + t ^ 2 * f + 2 * t * IsMatrixLinearLePred76 + (gy + u ^ 2 * f' + 2 * u * my) ≤ B := by
  nlinarith

private theorem zmod_exists_lem_10 {l r d : ℝ} (_hd : 0 ≤ d) (h1 : l ≤ r) (h2 : r ≤ (l + r - d ^ 2) / 2) : d ≤ 0 := by
  nlinarith

private theorem convex_measure_eq_zero_of_zmod_lem_10 {τ : Type} [Fintype τ] [DecidableEq τ] {G : towerBound → τ → ZMod (p ^ n)} (hG : MatrixLinearNs1134 G) :
    ∃ ℒ : Set W.M.F, CoreArithmeticNs488 ℒ ∧ (∀ α x, Cone (S.complex_analytic_eq_lem_98 n (fun ω => G ω α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 G x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.complex_analytic_eq_lem_98 n (fun ω => G ω α)) x → Cone (S.complex_analytic_eq_lem_98 n (fun ω => G ω α')) x' →
        tensorLiouvilleDef_126 x x' = 0 :=
  S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun α ω => G ω α) hG

omit [W.IsDense] in
private theorem convex_measure_eq_of_zmod_lem_614 {τ : Type} [Fintype τ] [DecidableEq τ] {G : towerBound → τ → ZMod (p ^ n)} (hG : MatrixLinearNs1134 G)
    (α : τ) : MatrixLinearNs1134 fun ω => G ω α :=
  ((convex_measure_iff_lem_316 (E := fun α ω => G ω α)).1 hG).1 α

private def zmodDef_68 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) where
  toFun q := Sum.elim (q.1 + q.2) q.2
  invFun f := (fun α => f (Sum.inl α) - f (Sum.inr α), fun α => f (Sum.inr α))
  left_inv q := by ext <;> simp
  right_inv f := by ext (_ | _) <;> simp

private def zmodZmodDef_70 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) :=
  (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm

private def zmodDef_120 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n) × ZMod (p ^ n)) where
  toFun q α := (q.1 α, q.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [W.IsDense] in
private theorem convex_measure_eq_of_zmod_lem_530 {E E' : towerBound → σ → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) (α : σ) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω α) fun ω => E' ω α) :=
  h.comp (convex_measure_prop_of_surj_lem_8 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

theorem polynomialRingsDef_610 (ha : ConvexMeasureNs1910 n a) {θ T : ℝ≥0} (hT : ∀ μ ∈ matrix_linear_eq_lem_80 p, a 0 μ ≤ T) {E' : towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    (primeZmodDef_20 S n a (fun ω => E ω + E' ω) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E =
      (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) ⊞₂
        (primeZmodDef_20 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') := by
  obtain ⟨hpX, h_dvd_hyp_62⟩ := convex_measure_eq_of_zmod_lem_532 hE
  have h_eq_hyp_2330 := convex_measure_eq_lem_3088 ha θ
  have h_eq_hyp_3404 := convex_measure_eq_lem_2222 ha θ
  have submoduleDef_44 : MatrixLinearNs1134 E := hE.computable_eq_lem_10
  have h_step_hyp_9118 : MatrixLinearNs1134 E' := hE.snd
  have h_step_hyp_17554 : MatrixLinearNs1134 (fun ω => E ω + E' ω) := hpX.computable_eq_lem_10
  have h_step_hyp_34392 : Indep E E' := hE.mvpoly_poly_val_le_lem
  have h_step_hyp_60212 : Indep (fun ω => E ω + E' ω) E' := hpX.mvpoly_poly_val_le_lem
  have h_step_hyp_52440 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 W E) := convex_measure_eq_lem_3042 submoduleDef_44.1
  have IsArtinGaloisExistsPred252 : ConvexMeasureConeNs2 E (IsMvpolyPolyIdealEqZeroPred12 W E) := convex_measure_eq_lem_6708 submoduleDef_44.1
  have h_step_hyp_3900 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 W E') := convex_measure_eq_lem_3042 h_step_hyp_9118.1
  have h_step_hyp_28630 : ConvexMeasureConeNs2 E' (IsMvpolyPolyIdealEqZeroPred12 W E') := convex_measure_eq_lem_6708 h_step_hyp_9118.1
  have mvpoly_poly_coeff_le_lem_128 := closed_abs_eq_lem_2 (X := W.M.F) (fun ω => E ω + E' ω)
  have IsSumEqPred54 := closed_abs_eq_lem_2 (X := W.M.F) E
  have h_eq_hyp_5552 := closed_abs_eq_lem_2 (X := W.M.F) E'
  have h_step_hyp_8894 : ConvexMeasureConeNs2 E (T • IsMvpolyPolyIdealEqZeroPred12 W E) := IsSumEqPred54.1.smul T _ IsArtinGaloisExistsPred252
  have h_step_hyp_53904 : ConvexMeasureConeNs2 E' (θ • IsMvpolyPolyIdealEqZeroPred12 W E') := h_eq_hyp_5552.1.smul θ _ h_step_hyp_28630
  have hxE := And.intro ((convex_measure_eq_lem_180 S h_eq_hyp_2330).coreArithmeticDef_824 E submoduleDef_44) ((convex_measure_eq_lem_180 S h_eq_hyp_2330).eqv.polynomial_rings_exists_lem submoduleDef_44)
  have h_step_hyp_58126 := And.intro ((convex_measure_eq_lem_180 S h_eq_hyp_2330).coreArithmeticDef_824 _ h_step_hyp_17554) ((convex_measure_eq_lem_180 S h_eq_hyp_2330).eqv.polynomial_rings_exists_lem h_step_hyp_17554)
  have h_step_hyp_50516 := And.intro ((convex_measure_eq_lem_180 S h_eq_hyp_3404).coreArithmeticDef_824 _ h_step_hyp_17554) ((convex_measure_eq_lem_180 S h_eq_hyp_3404).eqv.polynomial_rings_exists_lem h_step_hyp_17554)
  have h_step_hyp_57100 := And.intro ((convex_measure_eq_lem_180 S h_eq_hyp_3404).coreArithmeticDef_824 E' h_step_hyp_9118) ((convex_measure_eq_lem_180 S h_eq_hyp_3404).eqv.polynomial_rings_exists_lem h_step_hyp_9118)
  have h_lt_hyp_2120 : ConvexMeasureConeNs14 (primeZmodDef_20 S n a fun ω => E ω + E' ω) := (convex_measure_eq_lem_180 S ha).coreArithmeticDef_824 _ h_step_hyp_17554
  have diffOnDiffProdDef : PlacedTensorLiouville.MatrixLinearNs1650.Cone (S.complex_analytic_eq_lem_98 n E) (IsMvpolyPolyIdealEqZeroPred12 W E) := PlacedTensorLiouville.MatrixLinearNs1650.Cone.gen (Or.inr (Or.inr rfl))
  have h_step_hyp_27296 : PlacedTensorLiouville.MatrixLinearNs1650.Cone (S.complex_analytic_eq_lem_98 n E') (IsMvpolyPolyIdealEqZeroPred12 W E') := PlacedTensorLiouville.MatrixLinearNs1650.Cone.gen (Or.inr (Or.inr rfl))
  have h_eq_hyp_2624 := (S.abs_prop_lem_10 submoduleDef_44).2 _ (PlacedTensorLiouville.MatrixLinearNs1650.Cone.box (abs_mem_lem_258 S h_eq_hyp_2330) (PlacedTensorLiouville.MatrixLinearNs1650.Cone.smul T diffOnDiffProdDef))
  have h_eq_hyp_756 := (S.abs_prop_lem_10 submoduleDef_44).2 _
    (PlacedTensorLiouville.MatrixLinearNs1650.Cone.box (PlacedTensorLiouville.MatrixLinearNs1650.Cone.box (abs_mem_lem_258 S h_eq_hyp_2330) (PlacedTensorLiouville.MatrixLinearNs1650.Cone.smul T diffOnDiffProdDef)) (abs_mem_lem_258 S h_eq_hyp_2330))
  have h_eq_hyp_7580 := (S.abs_prop_lem_10 h_step_hyp_9118).2 _
    (PlacedTensorLiouville.MatrixLinearNs1650.Cone.box (abs_mem_lem_258 S h_eq_hyp_3404 (E := E')) (PlacedTensorLiouville.MatrixLinearNs1650.Cone.smul θ h_step_hyp_27296))
  have PolynomialRingsNs1186 : primeZmodDef_20 S n a (fun ω => E ω + E' ω) =
      primeZmodDef_20 S n (fun i μ => min (a i μ) θ) (fun ω => E ω + E' ω) ⊞₂
        primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) := by
    have h := convex_measure_eq_lem_6886 S h_eq_hyp_2330 h_eq_hyp_3404 h_step_hyp_17554
    rwa [convex_measure_eq_lem_5466] at h
  have MatrixLinearNs1124 : primeZmodDef_20 S n (fun i μ => min (a i μ) θ) (fun ω => E ω + E' ω) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E' =
      primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E' :=
    convex_measure_eq_of_zmod_lem_312 S id h_eq_hyp_2330 (fun μ _ => min_le_right _ _) submoduleDef_44 h_step_hyp_34392
  have PolynomialRingsNs2176 : primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E =
      primeZmodDef_20 S n (fun i μ => a i μ - θ) E' ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E := by
    have h := convex_measure_eq_of_zmod_lem_312 S id h_eq_hyp_3404 (ϱ := T) (fun μ hμ => tsub_le_self.trans (hT μ hμ)) h_step_hyp_9118 h_step_hyp_34392.symm
    have hX : (fun ω => E' ω + id (E ω)) = fun ω => E ω + E' ω := funext fun ω => add_comm _ _
    rwa [hX] at h
  have MatrixLinearNs1284 : absDef_484 E (primeZmodDef_20 S n a (fun ω => E ω + E' ω) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') =
      primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E := by
    have h := convex_measure_eq_lem_2370 (W := W) (convex_measure_eq_lem_180 S ha).eqv θ h_dvd_hyp_62
    rw [convex_measure_eq_lem_4006 S ha θ submoduleDef_44, convex_measure_eq_lem_1510 S ha h_step_hyp_17554, convex_measure_eq_of_zmod_lem_508] at h
    exact h.symm
  have PolynomialRingsNs692 : tensorLiouvilleDef_126 (primeZmodDef_20 S n a (fun ω => E ω + E' ω) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') (IsMvpolyPolyIdealEqZeroPred12 W E) ≤
      tensorLiouvilleDef_126 (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E) (IsMvpolyPolyIdealEqZeroPred12 W E) := by
    rw [← MatrixLinearNs1284]
    exact (convex_measure_le_of_closed_lem IsSumEqPred54.1 IsSumEqPred54.2 _).2.2.1 _ IsArtinGaloisExistsPred252
  have Hp : primeZmodDef_20 S n a (fun ω => E ω + E' ω) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E' =
      (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') ⊞₂
        primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) := by
    have h := (convex_measure_eq_lem_7626 h_step_hyp_60212 h_step_hyp_58126.1 h_step_hyp_50516.1 (by rw [← PolynomialRingsNs1186]; exact h_lt_hyp_2120) h_step_hyp_58126.2 h_step_hyp_50516.2 h_step_hyp_53904 h_eq_hyp_5552.1.zero).2.2
    rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2852] at h
    rw [PolynomialRingsNs1186, ← h, MatrixLinearNs1124]
  have IsCombinatoricsGraphPropPred20 : (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) ⊞₂
        (primeZmodDef_20 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') =
      (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') ⊞₂
        (primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) := by
    have h := (convex_measure_eq_lem_7626 h_step_hyp_34392 hxE.1 (h_step_hyp_52440.smul T) h_eq_hyp_2624.1 hxE.2 h_step_hyp_8894 h_step_hyp_53904 h_step_hyp_57100.2).2.2
    rw [convex_measure_eq_lem_5090 (primeZmodDef_20 S n (fun i μ => a i μ - θ) E'), ← h, convex_measure_eq_lem_5090 (T • IsMvpolyPolyIdealEqZeroPred12 W E), PolynomialRingsNs2176]

  have h_eq_hyp_6516 := (S.abs_prop_lem_10 submoduleDef_44).1
  have h_eq_hyp_1336 := (S.abs_prop_lem_10 h_step_hyp_9118).1
  have h_step_hyp_19138 : primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ∈ {z | PlacedTensorLiouville.MatrixLinearNs1650.Cone (S.complex_analytic_eq_lem_98 n E) z} := abs_mem_lem_258 S h_eq_hyp_2330
  have h_mem_hyp_1282 : T • IsMvpolyPolyIdealEqZeroPred12 W E ∈ {z | PlacedTensorLiouville.MatrixLinearNs1650.Cone (S.complex_analytic_eq_lem_98 n E) z} := PlacedTensorLiouville.MatrixLinearNs1650.Cone.smul T diffOnDiffProdDef
  have mF : IsMvpolyPolyIdealEqZeroPred12 W E ∈ {z | PlacedTensorLiouville.MatrixLinearNs1650.Cone (S.complex_analytic_eq_lem_98 n E) z} := diffOnDiffProdDef
  have h_step_hyp_60866 : primeZmodDef_20 S n (fun i μ => a i μ - θ) E' ∈ {z | PlacedTensorLiouville.MatrixLinearNs1650.Cone (S.complex_analytic_eq_lem_98 n E') z} := abs_mem_lem_258 S h_eq_hyp_3404 (E := E')
  have h_mem_hyp_1566 : θ • IsMvpolyPolyIdealEqZeroPred12 W E' ∈ {z | PlacedTensorLiouville.MatrixLinearNs1650.Cone (S.complex_analytic_eq_lem_98 n E') z} := PlacedTensorLiouville.MatrixLinearNs1650.Cone.smul θ h_step_hyp_27296
  have e1 : norm_integral_eq_of_measurable_lem (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E) ^ 2 = matrixMatrixDef_4 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) := by rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_6076 S h_eq_hyp_2330 h_eq_hyp_2330 submoduleDef_44]
  have e2 : norm_integral_eq_of_measurable_lem (primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ^ 2 = matrixMatrixDef_4 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_6076 S h_eq_hyp_3404 h_eq_hyp_3404 h_step_hyp_17554]
  have h_finrank_eq_hyp_16 : norm_integral_eq_of_measurable_lem (primeZmodDef_20 S n (fun i μ => a i μ - θ) E') ^ 2 = matrixMatrixDef_4 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_6076 S h_eq_hyp_3404 h_eq_hyp_3404 h_step_hyp_9118]
  have matrix_linear_eq_lem_9940 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E) = mass_2 p n (fun i μ => min (a i μ) θ) := convex_measure_eq_lem_4676 S h_eq_hyp_2330 submoduleDef_44
  have matrix_linear_eq_lem_662 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E') (primeZmodDef_20 S n (fun i μ => a i μ - θ) E') = mass_2 p n (fun i μ => a i μ - θ) := convex_measure_eq_lem_4676 S h_eq_hyp_3404 h_step_hyp_9118
  have matrix_linear_eq_lem_8308 : tensorLiouvilleDef_126 (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E) (IsMvpolyPolyIdealEqZeroPred12 W E') = 0 := by
    simpa using ConvexMeasureNs878.convex_measure_eq_lem_3396 h_step_hyp_34392 hxE.1 hxE.2 h_eq_hyp_5552.1.zero h_step_hyp_28630
  have core_arithmetic_eq_lem_18972 : tensorLiouvilleDef_126 (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') (primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) = (θ : ℝ) * mass_2 p n (fun i μ => a i μ - θ) := by
    rw [← MatrixLinearNs1124, convex_measure_eq_lem_5090, ConvexMeasureNs878.convex_measure_eq_lem_3396 h_step_hyp_60212.symm (h_step_hyp_3900.smul θ) h_step_hyp_53904 h_step_hyp_58126.2 h_step_hyp_50516.2, convex_measure_eq_lem_6076 S h_eq_hyp_2330 h_eq_hyp_3404 h_step_hyp_17554,
      convex_measure_eq_lem_1240]
  have h_eq_hyp_5750 : tensorLiouvilleDef_126 (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) (primeZmodDef_20 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') = 0 := by
    simpa using ConvexMeasureNs878.convex_measure_eq_lem_3396 h_step_hyp_34392 h_eq_hyp_2624.1 h_eq_hyp_2624.2 h_eq_hyp_5552.1.zero h_eq_hyp_7580.2
  have witt_subspace_eq_lem_2668 : tensorLiouvilleDef_126 ((primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) ⊞₂ (primeZmodDef_20 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E')) (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') = tensorLiouvilleDef_126 (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E) + tensorLiouvilleDef_126 (primeZmodDef_20 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') (θ • IsMvpolyPolyIdealEqZeroPred12 W E') :=
    (convex_measure_eq_lem_7626 h_step_hyp_34392 h_eq_hyp_2624.1 hxE.1 h_eq_hyp_756.1 h_eq_hyp_2624.2 hxE.2 h_eq_hyp_7580.2 h_step_hyp_53904).2.1
  have core_arithmetic_eq_lem_2660 : tensorLiouvilleDef_126 (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E) = matrixMatrixDef_4 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) * mass_2 p n (fun i μ => min (a i μ) θ) := by
    rw [convex_measure_eq_lem_500, h_eq_hyp_6516.add _ h_step_hyp_19138 _ h_mem_hyp_1282 _ h_step_hyp_19138, convex_measure_eq_zero_lem_266, e1, convex_measure_eq_lem_5064, convex_measure_eq_lem_500, matrix_linear_eq_lem_9940]
  have artin_galois_ne_zero_lem_828 : tensorLiouvilleDef_126 (primeZmodDef_20 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') (θ • IsMvpolyPolyIdealEqZeroPred12 W E') = (θ : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E') ^ 2 + (θ : ℝ) * mass_2 p n (fun i μ => a i μ - θ) := by
    rw [convex_measure_eq_lem_500, h_eq_hyp_1336.add _ h_step_hyp_60866 _ h_mem_hyp_1566 _ h_mem_hyp_1566, convex_measure_eq_lem_1146, matrix_linear_eq_lem_662, convex_measure_le_lem_1476, convex_measure_eq_zero_lem_266]
    ring
  have h_eq_hyp_3380 : matrixMatrixDef_4 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) ≤ tensorLiouvilleDef_126 (primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) := by
    have h1 := convex_measure_le_lem_3684 (primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • IsMvpolyPolyIdealEqZeroPred12 W E)
    have h2 : 0 ≤ tensorLiouvilleDef_126 (primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • IsMvpolyPolyIdealEqZeroPred12 W E) := by
      rw [convex_measure_eq_lem_5064]
      exact mul_nonneg T.2 (core_arithmetic_lt_lem_72 S h_eq_hyp_3404 h_step_hyp_17554 (ConvexMeasureConeNs2.convex_measure_eq_lem_7594 IsArtinGaloisExistsPred252 submoduleDef_44.1))
    rw [convex_measure_eq_zero_lem_266, e2] at h1
    linarith
  have h_eq_hyp_8098 : tensorLiouvilleDef_126 ((primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) ⊞₂ (primeZmodDef_20 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E')) (IsMvpolyPolyIdealEqZeroPred12 W E) = mass_2 p n (fun i μ => min (a i μ) θ) + (T : ℝ) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E) ^ 2 := by
    rw [convex_measure_eq_lem_5090, ConvexMeasureNs878.convex_measure_eq_lem_3396 h_step_hyp_34392.symm h_eq_hyp_7580.1 h_eq_hyp_7580.2 h_eq_hyp_2624.2 IsArtinGaloisExistsPred252, convex_measure_eq_lem_500, h_eq_hyp_6516.add _ h_step_hyp_19138 _ h_mem_hyp_1282 _ mF, matrix_linear_eq_lem_9940,
      convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266]
  have n1 : norm_integral_eq_of_measurable_lem (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) ^ 2 = matrixMatrixDef_4 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E) ^ 2 + 2 * (T : ℝ) * mass_2 p n (fun i μ => min (a i μ) θ) := by
    rw [convex_measure_le_lem_3988, e1, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500, matrix_linear_eq_lem_9940]
    ring
  have polynomial_rings_not_lem_24 : norm_integral_eq_of_measurable_lem (primeZmodDef_20 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') ^ 2 = matrixMatrixDef_4 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + (θ : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E') ^ 2 + 2 * (θ : ℝ) * mass_2 p n (fun i μ => a i μ - θ) := by
    rw [convex_measure_le_lem_3988, h_finrank_eq_hyp_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500, matrix_linear_eq_lem_662]
    ring
  have nR : norm_integral_eq_of_measurable_lem ((primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) ⊞₂ (primeZmodDef_20 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E')) ^ 2 = matrixMatrixDef_4 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E) ^ 2 + 2 * (T : ℝ) * mass_2 p n (fun i μ => min (a i μ) θ) +
      (matrixMatrixDef_4 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + (θ : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E') ^ 2 + 2 * (θ : ℝ) * mass_2 p n (fun i μ => a i μ - θ)) := by
    rw [convex_measure_le_lem_3988, n1, polynomial_rings_not_lem_24, h_eq_hyp_5750]
    ring
  have polynomial_rings_le_lem_1608 : norm_integral_eq_of_measurable_lem (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') ^ 2 = matrixMatrixDef_4 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (θ : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E') ^ 2 := by
    rw [convex_measure_le_lem_3988, e1, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, matrix_linear_eq_lem_8308]
    ring
  have convexMeasureDef_106 : norm_integral_eq_of_measurable_lem ((primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') ⊞₂ primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ^ 2 = matrixMatrixDef_4 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (θ : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E') ^ 2 + matrixMatrixDef_4 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + 2 * ((θ : ℝ) * mass_2 p n (fun i μ => a i μ - θ)) := by
    rw [convex_measure_le_lem_3988, polynomial_rings_le_lem_1608, e2, core_arithmetic_eq_lem_18972]
  have h_step_hyp_46108 : tensorLiouvilleDef_126 ((primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') ⊞₂ primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (IsMvpolyPolyIdealEqZeroPred12 W E) ≤ mass_2 p n (fun i μ => min (a i μ) θ) := by
    rw [← Hp]
    exact PolynomialRingsNs692.trans (by rw [convex_measure_eq_lem_500, matrix_linear_eq_lem_9940])
  have idealDef_218 : norm_integral_eq_of_measurable_lem (((primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') ⊞₂ primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) ^ 2 ≤ norm_integral_eq_of_measurable_lem ((primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) ⊞₂ (primeZmodDef_20 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E')) ^ 2 := by
    rw [convex_measure_le_lem_3988, convexMeasureDef_106, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, nR]
    nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_46108 T.2]
  have h_step_hyp_814 : norm_integral_eq_of_measurable_lem ((primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) ⊞₂ (primeZmodDef_20 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E')) ^ 2 ≤ tensorLiouvilleDef_126 (((primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') ⊞₂ primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) ((primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) ⊞₂ (primeZmodDef_20 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E')) := by
    have h1 := convex_measure_le_lem_3684 ((primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) ⊞₂ (primeZmodDef_20 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E')) ((primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') ⊞₂ primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • IsMvpolyPolyIdealEqZeroPred12 W E)
    have h2 := convex_measure_le_lem_3684 ((primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) ⊞₂ (primeZmodDef_20 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E')) (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') (primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω))
    have h3 := convex_measure_le_lem_3684 (primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') (primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E)
    rw [← IsCombinatoricsGraphPropPred20] at h3
    rw [convex_measure_eq_lem_5064, h_eq_hyp_8098] at h1
    rw [witt_subspace_eq_lem_2668, core_arithmetic_eq_lem_2660, artin_galois_ne_zero_lem_828] at h2
    rw [convex_measure_eq_lem_500 (primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E'), core_arithmetic_eq_lem_18972] at h3
    rw [convex_measure_eq_lem_500 (((primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E') ⊞₂ primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E), nR]
    rw [convex_measure_eq_lem_500 ((primeZmodDef_20 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W E) ⊞₂ (primeZmodDef_20 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E')) (primeZmodDef_20 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω))] at h2
    exact combinatorics_graph_prop_of_card_sum_lem_4 h1 h2 h3 h_eq_hyp_3380
  rw [Hp]
  refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  unfold tensorLiouvilleDef_126 at h_step_hyp_814
  exact zmod_exists_lem_10 dist_nonneg idealDef_218 h_step_hyp_814

theorem convex_measure_eq_of_zmod_lem_298 (hA : ∀ α, ConvexMeasureNs1910 n (A α)) {θ T : ℝ≥0} (hT : ∀ α, ∀ μ ∈ matrix_linear_eq_lem_80 p, A α 0 μ ≤ T)
    {F F' : towerBound → σ → ZMod (p ^ n)} (hF : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F F')) :
    (ideal_mem_of_mvpoly_poly_lem S n A (fun ω => F ω + F' ω) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W F') ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W F =
      (ideal_mem_of_mvpoly_poly_lem S n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W F) ⊞₂
        (ideal_mem_of_mvpoly_poly_lem S n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W F') := by
  classical
  have IsMvpolyPolyMatrixExistsPred80 : MatrixLinearNs1134 F := hF.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    fun x => ⟨(x, 0), rfl⟩)
  have h_step_hyp_28746 : MatrixLinearNs1134 F' := hF.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    fun x => ⟨(0, x), rfl⟩)
  have h_mem_hyp_1778 : MatrixLinearNs1134 fun ω => zmodDef_68 (F ω, F' ω) := hF.comp (convex_measure_eq_lem_4216 zmodDef_68)
  have h_step_hyp_12994 : MatrixLinearNs1134 fun ω => zmodZmodDef_70 (F ω, F' ω) := hF.comp (convex_measure_eq_lem_4216 zmodZmodDef_70)
  have h_step_hyp_19230 : MatrixLinearNs1134 fun ω => zmodDef_120 (F ω, F' ω) := hF.comp (convex_measure_eq_lem_4216 zmodDef_120)
  have h_step_hyp_26658 : CombinatoricsGraphNs454 (fun α ω => (F ω α, F' ω α)) :=
    ((convex_measure_iff_lem_316 (E := fun α ω => (F ω α, F' ω α))).1 h_step_hyp_19230).2
  obtain ⟨ℒ, h_step_hyp_57356, hmem, hN, -⟩ := convex_measure_eq_zero_of_zmod_lem_10 S h_mem_hyp_1778
  obtain ⟨ℒ', h_step_hyp_19714, h_mem_hyp_2002, hN', -⟩ := convex_measure_eq_zero_of_zmod_lem_10 S h_step_hyp_12994
  have h_step_hyp_17554 : ∀ α, MatrixLinearNs1134 fun ω => F ω α + F' ω α := fun α => convex_measure_eq_of_zmod_lem_614 h_mem_hyp_1778 (Sum.inl α)
  have h_step_hyp_39382 : ∀ α, MatrixLinearNs1134 fun ω => F ω α := fun α => convex_measure_eq_of_zmod_lem_614 IsMvpolyPolyMatrixExistsPred80 α
  have h_step_hyp_36768 : ∀ α, MatrixLinearNs1134 fun ω => F' ω α := fun α => convex_measure_eq_of_zmod_lem_614 h_step_hyp_28746 α
  have h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12 W F = core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 W fun ω => F ω α :=
    convex_measure_eq_lem_6542 (e := fun α ω => F ω α) IsMvpolyPolyMatrixExistsPred80 Finset.univ fun ω ω' => by simp [funext_iff]
  have h_step_hyp_18550 : IsMvpolyPolyIdealEqZeroPred12 W F' = core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 W fun ω => F' ω α :=
    convex_measure_eq_lem_6542 (e := fun α ω => F' ω α) h_step_hyp_28746 Finset.univ fun ω ω' => by simp [funext_iff]
  have mvpolyPolyProdDef_8 : ∀ α, primeZmodDef_20 S n (A α) (fun ω => F ω α + F' ω α) ∈ ℒ := fun α =>
    hmem (Sum.inl α) _ (abs_mem_lem_258 S (hA α))
  have h_step_hyp_56342 : ∀ α, θ • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F' ω α) ∈ ℒ := fun α =>
    h_step_hyp_57356.smul θ _ (hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have polynomial_rings_eq_of_matrix_lem_166 : ∀ α, primeZmodDef_20 S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ∈ ℒ' := fun α =>
    h_mem_hyp_2002 (Sum.inl α) _ (abs_mem_lem_258 S (convex_measure_eq_lem_3088 (hA α) θ))
  have matrix_linear_ne_zero_lem_350 : ∀ α, T • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F ω α) ∈ ℒ' := fun α =>
    h_step_hyp_19714.smul T _ (h_mem_hyp_2002 (Sum.inl α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have artin_galois_le_lem_818 : ∀ α, primeZmodDef_20 S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ∈ ℒ' := fun α =>
    h_mem_hyp_2002 (Sum.inr α) _ (abs_mem_lem_258 S (convex_measure_eq_lem_2222 (hA α) θ))
  have h_step_hyp_37504 : ∀ α, θ • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F' ω α) ∈ ℒ' := fun α =>
    h_step_hyp_19714.smul θ _ (h_mem_hyp_2002 (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have hL : ∀ α, (primeZmodDef_20 S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F' ω α)) ⊞₂
        T • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F ω α) =
      (primeZmodDef_20 S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F ω α)) ⊞₂
        (primeZmodDef_20 S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F' ω α)) := fun α =>
    polynomialRingsDef_610 S (E := fun ω => F ω α) (E' := fun ω => F' ω α) (hA α) (hT α) (convex_measure_eq_of_zmod_lem_530 hF α)
  have h_step_hyp_55538 : ∀ α, IsConvexMeasureEqPred184 (fun ω => F ω α + F' ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact congrArg₂ (· + ·) h.1 h.2
  have h_step_hyp_18634 : ∀ α, IsConvexMeasureEqPred184 (fun ω => F ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.1
  have h_step_hyp_18776 : ∀ α, IsConvexMeasureEqPred184 (fun ω => F' ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.2
  have hx : ∀ α, ConvexMeasureConeNs14 (primeZmodDef_20 S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F' ω α)) ∧
      ConvexMeasureConeNs2 (fun ω => (F ω α, F' ω α))
        (primeZmodDef_20 S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F' ω α)) := fun α =>
    ⟨(hN _ (h_step_hyp_57356.box _ (mvpolyPolyProdDef_8 α) _ (h_step_hyp_56342 α))).1,
      (closed_abs_eq_lem_2 (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.box _
        (ConvexMeasureConeNs2.mono ((convex_measure_eq_lem_180 S (hA α)).eqv.polynomial_rings_exists_lem (h_step_hyp_17554 α)) (h_step_hyp_55538 α)) _
        ((closed_abs_eq_lem_2 (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.smul θ _
          (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (h_step_hyp_36768 α).1) (h_step_hyp_18776 α)))⟩
  have hV : ∀ α, ConvexMeasureConeNs14 (T • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F ω α)) ∧ ConvexMeasureConeNs2 (fun ω => (F ω α, F' ω α)) (T • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F ω α)) :=
    fun α => ⟨(convex_measure_eq_lem_3042 (h_step_hyp_39382 α).1).smul T,
      (closed_abs_eq_lem_2 (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.smul T _ (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (h_step_hyp_39382 α).1) (h_step_hyp_18634 α))⟩
  have hs : ∀ α, ConvexMeasureConeNs14 ((primeZmodDef_20 S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F' ω α)) ⊞₂
      T • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F ω α)) := fun α => by
    rw [hL α]
    exact (hN' _ (h_step_hyp_19714.box _ (h_step_hyp_19714.box _ (polynomial_rings_eq_of_matrix_lem_166 α) _ (matrix_linear_ne_zero_lem_350 α)) _ (h_step_hyp_19714.box _ (artin_galois_le_lem_818 α) _ (h_step_hyp_37504 α)))).1
  have convex_measure_eq_lem_4730 := convex_measure_eq_lem_5348 h_step_hyp_26658 hx hV hs 1
  simp only [one_smul] at convex_measure_eq_lem_4730
  have h_computable_hyp_52 : (ideal_mem_of_mvpoly_poly_lem S n A (fun ω => F ω + F' ω) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W F') ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W F =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => (primeZmodDef_20 S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F' ω α)) ⊞₂
        T • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F ω α) := by
    rw [← convex_measure_eq_lem_4730, h_step_hyp_45158, h_step_hyp_18550, convex_measure_eq_lem_336, convex_measure_eq_lem_336]
    congr 1
    exact (h_step_hyp_57356.convex_measure_eq_lem_5844 (u := fun α => primeZmodDef_20 S n (A α) (fun ω => F ω α + F' ω α))
      (v := fun α => θ • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F' ω α)) (fun α _ => mvpolyPolyProdDef_8 α) (fun α _ => h_step_hyp_56342 α)).symm
  have h_computable_hyp_56 : (ideal_mem_of_mvpoly_poly_lem S n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W F) ⊞₂
        (ideal_mem_of_mvpoly_poly_lem S n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W F') =
      core_arithmetic_prop_lem_1546 Finset.univ fun α =>
        (primeZmodDef_20 S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F ω α)) ⊞₂
          (primeZmodDef_20 S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F' ω α)) := by
    rw [h_step_hyp_45158, h_step_hyp_18550, convex_measure_eq_lem_336, convex_measure_eq_lem_336]
    simp only [ideal_mem_of_mvpoly_poly_lem]
    rw [← h_step_hyp_19714.convex_measure_eq_lem_5844 (u := fun α => primeZmodDef_20 S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α))
        (v := fun α => T • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F ω α)) (fun α _ => polynomial_rings_eq_of_matrix_lem_166 α) (fun α _ => matrix_linear_ne_zero_lem_350 α),
      ← h_step_hyp_19714.convex_measure_eq_lem_5844 (u := fun α => primeZmodDef_20 S n (fun i μ => A α i μ - θ) (fun ω => F' ω α))
        (v := fun α => θ • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => F' ω α)) (fun α _ => artin_galois_le_lem_818 α) (fun α _ => h_step_hyp_37504 α),
      ← h_step_hyp_19714.convex_measure_eq_lem_5844 (fun α _ => h_step_hyp_19714.box _ (polynomial_rings_eq_of_matrix_lem_166 α) _ (matrix_linear_ne_zero_lem_350 α)) (fun α _ => h_step_hyp_19714.box _ (artin_galois_le_lem_818 α) _ (h_step_hyp_37504 α))]
  rw [h_computable_hyp_52, h_computable_hyp_56]
  exact convex_measure_eq_lem_5068 fun α _ => hL α

end AnalyticZeroFree.Cone
