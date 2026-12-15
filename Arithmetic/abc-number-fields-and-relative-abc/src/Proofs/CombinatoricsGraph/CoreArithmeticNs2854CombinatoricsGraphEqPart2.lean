import Proofs.WittSubspace.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2854WittSubspaceNs18
import Proofs.CombinatoricsGraph.ConvexMeasureNs1152CombinatoricsGraphEqPart2
import Proofs.CombinatoricsGraph.CoreArithmeticNs3364CombinatoricsGraphEqPart4
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13
import Proofs.CombinatoricsGraph.MatrixLinearNs370Conj
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLe
import Proofs.CoreArithmetic.IndepMatrixLinearMemPart2
import Proofs.CombinatoricsGraph.ConvexMeasureNs64CombinatoricsGraphSubsetPart2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

private theorem combinatorics_graph_eq_lem_1390 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (g : SchemesCurvesNs400) (z : W.M.F) :
    norm_integral_eq_of_measurable_lem (W.matrix_linear_eq_lem_120 g z).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 := by
  have e : (W.matrix_linear_eq_lem_120 g z).matrix_linear_eq_lem_3254 = W.matrix_linear_eq_lem_120 g z.matrix_linear_eq_lem_3254 := by rw [FilteredRingGrading.matrix_linear_eq_lem_3254, W.convex_measure_eq_lem_6816]; rfl
  rw [e, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, ← (W.convex_measure_eq_lem_2734 g).dist_eq z.matrix_linear_eq_lem_3254 0, W.convex_measure_eq_zero_lem_490]

private theorem combinatorics_graph_le_lem_3088 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (g : SchemesCurvesNs400) (z : W.M.F) :
    dist z (W.matrix_linear_eq_lem_120 g z) ≤ 2 * norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 := by
  have e : dist z (W.matrix_linear_eq_lem_120 g z) = dist z.matrix_linear_eq_lem_3254 (W.matrix_linear_eq_lem_120 g z.matrix_linear_eq_lem_3254) := by
    rw [← FilteredRingGrading.convex_measure_eq_lem_4590 z (W.matrix_linear_eq_lem_120 g z) (-z.integrable_integral_eq_of_tendsto_lem)]
    rfl
  have e0 : dist 0 (W.matrix_linear_eq_lem_120 g z.matrix_linear_eq_lem_3254) = norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 := by
    rw [← W.convex_measure_eq_zero_lem_490 g, (W.convex_measure_eq_lem_2734 g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.matrix_linear_eq_lem_3254 (W.matrix_linear_eq_lem_120 g z.matrix_linear_eq_lem_3254) ≤ dist z.matrix_linear_eq_lem_3254 0 + dist 0 (W.matrix_linear_eq_lem_120 g z.matrix_linear_eq_lem_3254) := dist_triangle _ _ _
    _ = 2 * norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 := by rw [e0, two_mul]; rfl

private theorem combinatorics_graph_eq_lem_6174 {A : ConvexMeasureReductionNs} (P : A.CoreArithmeticInjNs2) (y : A.M.F) :
    norm_integral_eq_of_measurable_lem (A.primeDef_126 P y).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  change norm_integral_eq_of_measurable_lem ((A.primeDef_126 P y).convex_measure_eq_lem_126 (-(A.primeDef_126 P y).integrable_integral_eq_of_tendsto_lem)) = norm_integral_eq_of_measurable_lem (y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem))
  rw [ConvexMeasureReductionNs.convex_measure_eq_lem_1674, ← ConvexMeasureReductionNs.convex_measure_eq_lem_7690, ConvexMeasureReductionNs.convex_measure_eq_lem_3584]

private def zmodDef_186 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ) (ψ : (𝒜 → ℤ) → 𝒜 → ℤ) :
    (𝒜 → ZMod q) →+ (𝒜 → ZMod q) where
  toFun u β := ∑ α, u α * (ψ (Pi.single α 1) β : ZMod q)
  map_zero' := by
    funext β
    simp
  map_add' u u' := by
    funext β
    simp [add_mul, Finset.sum_add_distrib]

private theorem zmod_eq_lem_666 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ∀ v v', ψ (v + v') = ψ v + ψ v') (v : 𝒜 → ℤ) :
    zmodDef_186 q ψ (fun α => (v α : ZMod q)) = fun β => (ψ v β : ZMod q) := by
  let f : (𝒜 → ℤ) →+ (𝒜 → ℤ) := AddMonoidHom.mk' ψ hψ
  have core_arithmetic_eq_lem_15176 : ψ v = ∑ α, v α • ψ (Pi.single α 1) := by
    change f v = ∑ α, v α • f (Pi.single α 1)
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_zsmul]
    congr 1
    funext β
    by_cases hb : β = α <;> simp [hb]
  funext β
  rw [core_arithmetic_eq_lem_15176]
  simp [zmodDef_186, Finset.sum_apply]

private theorem surj_prop_lem_10 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : CoreArithmeticEvalNs ψ) : Function.Surjective (zmodDef_186 q ψ) := by
  intro u
  choose k hk using fun α => ZMod.intCast_surjective (n := q) (u α)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hψ.2 k
  refine ⟨fun α => (v α : ZMod q), ?_⟩
  rw [zmod_eq_lem_666 q hψ.1, core_arithmetic_eq_lem_15176]
  exact funext hk

theorem combinatorics_graph_eq_lem_496 : IsCoreArithmeticEqPred830 := by
  intro hM hT h_step_hyp_29500 A n S 𝒜 _ _ F
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_22340, h_step_hyp_41474, h_step_hyp_3850, -⟩ :=
    Arithmetic2.E.core_arithmetic_eq_lem_19060
  refine ⟨?rep, ?mono, ?box, ?comp, ?move, ?sym⟩
  case rep =>
    intro σ _ _ w a y e p m h
    obtain ⟨B, hB, hw⟩ := h
    refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
    obtain ⟨hfr, hd⟩ := hw P hP h_le_hyp_15198
    exact ⟨S.IsConvexMeasureExistsPred2 w a P E, fun g hg => (h_step_hyp_29500 S P w E hP hfr hE.1).fix a g hg, hd E hE⟩
  case mono =>
    intro y e p m e' p' m' h he hp hm
    exact (hM S).mono h hm fun P _ hq E hE => by
      obtain ⟨x, hx, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
      exact ⟨x, hx, hd.trans he⟩
  case box =>
    intro y y' e e' p m m' h h' hy hy'
    obtain ⟨-, -, hC⟩ := hT S y y' hy hy'
    refine (hM S).mono ((hM S).and ((hM S).and h h') hC) le_rfl fun P _ hq E hE => ?_
    obtain ⟨⟨hq, hq'⟩, -, ht, -⟩ := hq
    obtain ⟨u, hu, d1⟩ := hq E hE
    obtain ⟨u', hu', d2⟩ := hq' E hE
    refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
    · change (A.tensor_liouville_le_lem_2 P).matrix_linear_eq_lem_120 g (u ⊞₂ u') = u ⊞₂ u'
      rw [ConvexMeasureNs210.convex_measure_eq_lem_4974]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have artin_galois_eq_lem_2998 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (A.primeDef_126 P y) (A.primeDef_126 P y') u u'
      have det_eq_lem_342 := dist_triangle (A.primeDef_126 P (y ⊞₂ y')) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P y') (u ⊞₂ u')
      linarith
  case comp =>
    intro y e p m φ hφ hL h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    obtain ⟨u, hu, d1⟩ := hq E hE
    refine ⟨FilteredRingGrading.comp φ hφ u, fun g hg => ?_, ?_⟩
    · have e0 := Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.ConvexMeasureNs1152.combinatorics_graph_eq_of_cont_lem_2
        (⟨((A.tensor_liouville_le_lem_2 P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
          (A.tensor_liouville_le_lem_2 P).M.Sub Unit →o (A.tensor_liouville_le_lem_2 P).M.Sub Unit) ((A.tensor_liouville_le_lem_2 P).prop_fld_1460 g Unit)
        (((A.tensor_liouville_le_lem_2 P).act.hom g).app Unit).map_top' hφ hL.continuous u
      exact e0.trans (congrArg (FilteredRingGrading.comp φ hφ) (hu g hg))
    · have e1 : A.primeDef_126 P (FilteredRingGrading.comp φ hφ y) = FilteredRingGrading.comp φ hφ (A.primeDef_126 P y) :=
        Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.ConvexMeasureNs1152.combinatorics_graph_eq_of_cont_lem_2 (A.zmodZmodDef P) (A.convex_measure_eq_lem_6836 P) (A.witt_subspace_eq_of_prime_lem_12 P) hφ
          hL.continuous y
      rw [e1]
      refine ((FilteredRingGrading.convex_measure_prop_lem_1816 hφ hL).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact d1
  case move =>
    intro φ ψ g y e p p' m hloc hoff hψ hψφ h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    have h_le_hyp_1368 := h_step_hyp_22340 _ (convexMeasureDef_90 g F) (matrix_linear_exists_lem_20 φ F) _ p p' (h_step_hyp_41474 _ F E p hE hloc g) hoff
    have h_exp_le_hyp_114 := h_step_hyp_3850 _ (matrix_linear_exists_lem_20 φ F) (fun α => convex_measure_eq_lem_1760 g (E α)) (p + p') F (zmodDef_186 _ ψ) h_le_hyp_1368
      (surj_prop_lem_10 _ hψ) fun ω => by
        rw [zmod_eq_lem_666 _ hψ.1]
        exact funext fun β => by
          rw [show (fun α => matrix_linear_exists_lem_20 φ F α ω) = φ fun α => F α ω from rfl, hψφ]
    obtain ⟨x, hx, hd⟩ := hq _ h_exp_le_hyp_114
    refine ⟨g⁻¹ • x, fun h hh => ?_, ?_⟩
    · have hk : (g * h * g⁻¹) • x = x := by
        refine hx _ fun β => ?_
        funext ω
        change zmodDef_186 _ ψ (fun α => convex_measure_eq_lem_1760 g (E α) ((g * h * g⁻¹).1.symm ω)) β =
          zmodDef_186 _ ψ (fun α => convex_measure_eq_lem_1760 g (E α) ω) β
        refine congrArg (fun v => zmodDef_186 _ ψ v β) (funext fun α => ?_)
        exact congrFun ((Arithmetic2.E.CoreArithmeticNs3364.combinatorics_graph_eq_lem_3830 g h (E α)).trans (congrArg (convex_measure_eq_lem_1760 g) (hh α))) ω
      rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
    · rw [show A.primeDef_126 P (g⁻¹ • y) = g⁻¹ • A.primeDef_126 P y from ConvexMeasureReductionNs.convex_measure_eq_lem_7158 P g⁻¹ y, _root_.dist_smul]
      exact hd
  case sym =>
    intro I g y e p m m' h hf
    refine (hM S).mono ((hM S).and h hf) le_rfl fun P _ ⟨hq, E, hE, hI⟩ => ?_
    obtain ⟨u, hu, hd⟩ := hq E hE
    have hr : A.primeDef_126 P (g • y) = g • A.primeDef_126 P y := ConvexMeasureReductionNs.convex_measure_eq_lem_7158 P g y
    have hd' : dist (g • A.primeDef_126 P y) (g • u) ≤ e := by rwa [_root_.dist_smul]
    refine ⟨_, fun ω α => convex_measure_eq_lem_1760 g (E α) ω, g • u, hI, fun h hh => ?_, fun g' _ => ?_, hr ▸ hd'⟩
    · have hk : ∀ α, convex_measure_eq_lem_1760 (g⁻¹ * h * g) (E α) = E α := fun α => by
        funext ω
        have e1 := congrFun (congrFun hh (g.1 ω)) α
        have hω : (g⁻¹ * h * g).1.symm ω = g.1.symm (h.1.symm (g.1 ω)) := by
          rw [Equiv.symm_apply_eq]
          simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        change E α ((g⁻¹ * h * g).1.symm ω) = E α ω
        rw [hω]
        simpa [convex_measure_eq_lem_1760] using e1
      rw [← mul_smul, show h * g = g * (g⁻¹ * h * g) by group, mul_smul, hu _ hk]
    · have hz := combinatorics_graph_le_lem_3088 (A.tensor_liouville_le_lem_2 P) g' (g • A.primeDef_126 P y)
      rw [show (A.tensor_liouville_le_lem_2 P).matrix_linear_eq_lem_120 g' (g • A.primeDef_126 P y) = g' • g • A.primeDef_126 P y from rfl] at hz
      have hc : norm_integral_eq_of_measurable_lem (g • A.primeDef_126 P y).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 :=
        (combinatorics_graph_eq_lem_1390 (A.tensor_liouville_le_lem_2 P) g (A.primeDef_126 P y)).trans (combinatorics_graph_eq_lem_6174 P y)
      have h1 := dist_triangle4 (g • u) (g • A.primeDef_126 P y) (g' • g • A.primeDef_126 P y) (g' • g • u)
      have h2 : dist (g' • g • A.primeDef_126 P y) (g' • g • u) ≤ e := by rwa [_root_.dist_smul]
      rw [dist_comm] at hd'
      linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176
open PlacedTensorLiouville.MatrixLinearNs370 (mvpoly_poly_eq_lem_28 ConvexMeasureNs752)

namespace CoreArithmeticNs1316
variable {Γ : Type}
theorem core_arithmetic_prop_lem_604 {E₁ E₂ E₃ E₄ : towerBound → Γ} (h : Indep (mvpoly_poly_eq_lem_28 E₄ E₃) (mvpoly_poly_eq_lem_28 E₂ E₁))
    (h_step_hyp_11176 : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : ConvexMeasureNs752 E₃ E₁) : ConvexMeasureNs752 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₄ E₃) (mvpoly_poly_eq_lem_28 E₂ E₁))
        (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₄ E₁) (mvpoly_poly_eq_lem_28 E₂ E₃)) := by
  have all : ∀ a b c d : Γ, card_abs_prod_le_lem (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      card_abs_prod_le_lem (fun ω => E₄ ω = a) * card_abs_prod_le_lem (fun ω => E₁ ω = b) *
               (card_abs_prod_le_lem (fun ω => E₂ ω = c) * card_abs_prod_le_lem fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, h_step_hyp_11176.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_
      ((all a d c b).symm.trans (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => by tauto)))
  ring

theorem core_arithmetic_eq_lem_12090 (g : SchemesCurvesNs400) (E : towerBound → Γ) : convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 g E) = E :=
  funext fun ω => congrArg E (g.1.symm_apply_apply ω)
end CoreArithmeticNs1316
open CoreArithmeticNs1316

theorem core_arithmetic_eq_lem_18372 : IsCoreArithmeticEqPred244 := by
  intro K _ W Γ E x δ loc fix MatrixLinearNs2798
  have statement_type_bridge : ∀ a b : SchemesCurvesNs400, convex_measure_eq_lem_1760 a E = convex_measure_eq_lem_1760 b E → a • x = b • x := fun a b e => by
    have := fix (b⁻¹ * a) ((congrArg (convex_measure_eq_lem_1760 b⁻¹) e).trans (core_arithmetic_eq_lem_12090 b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have IsMatrixLePred24 : ∀ a b : SchemesCurvesNs400, Indep (convex_measure_eq_lem_1760 a E) (convex_measure_eq_lem_1760 b E) → dist (b • x) (a • x) ≤ δ := fun a b h => by
    have h' := h.convex_measure_eq_lem_1760 b⁻¹
    rw [core_arithmetic_eq_lem_12090] at h'
    have := MatrixLinearNs2798 (b⁻¹ * a) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h => ?_, fun g g' h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_prop_lem_604 loc (loc.convex_measure_eq_lem_1760 h)
    obtain ⟨g, I', lin_indep_submodule_disjoint_exists_lem, convex_measure_eq_lem_6174⟩ := MatrixLinearNs370.disjoint_exists_lem_6 I ∅
    rw [Finset.union_empty] at lin_indep_submodule_disjoint_exists_lem
    have hg := convex_measure_eq_lem_6174.combinatorics_graph_prop_of_disjoint_lem (Finset.disjoint_empty_left _) (Z := E) (by rwa [Finset.empty_union])
    rw [Finset.empty_union] at hg
    have d₁ := MatrixLinearNs2798 g (MatrixLinearNs370.convex_measure_prop_of_disjoint_lem_2 hg hE lin_indep_submodule_disjoint_exists_lem)
    have d₂ := IsMatrixLePred24 g h (MatrixLinearNs370.convex_measure_prop_of_disjoint_lem_2 hg hh lin_indep_submodule_disjoint_exists_lem)
    linarith [dist_triangle_right x (h • x) (g • x)]
  · have h' : Indep (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 (g' * g) E) (convex_measure_eq_lem_1760 g' E)) (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) E) := h
    have h_step_hyp_1726 : dist x (g' • x) ≤ δ :=
      MatrixLinearNs2798 g' (h'.mono (MatrixLinearNs370.CombinatoricsGraphNs104.inj_eq_lem_156 _ _)
          (MatrixLinearNs370.CombinatoricsGraphNs104.inj_eq_lem_156 _ _))
    have h_step_hyp_46000 : dist (g • x) ((g' * g) • x) ≤ δ :=
      IsMatrixLePred24 _ g (h'.mono (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _)
          (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _))
    obtain ⟨γ, hγ⟩ := MatrixLinearNs370.conj' (h'.1.mvpoly_poly_eq_lem_28 h'.2.1)
        (((loc.convex_measure_eq_lem_1760 (g' * g)).mvpoly_poly_eq_lem_28 loc).mvpoly_poly_eq_lem_28 ((loc.convex_measure_eq_lem_1760 g).mvpoly_poly_eq_lem_28 (loc.convex_measure_eq_lem_1760 g')))
      (core_arithmetic_prop_lem_604 h' (h₂₁.convex_measure_eq_lem_1760 g') h₂₁ (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6550 loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x :=
      (mul_smul γ _ x).symm.trans (statement_type_bridge _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans
        (statement_type_bridge _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := statement_type_bridge _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : SchemesCurvesNs400) (y z : W.M.F), a • (y ⊞₂ z) = a • y ⊞₂ a • z := W.convex_measure_eq_lem_4974
    have diag : dist (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) =
        dist (x ⊞₂ g • x) (g' • x ⊞₂ (g' * g) • x) := by
      rw [← _root_.dist_smul γ (x ⊞₂ g • x), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (x ⊞₂ z) (g' • x ⊞₂ z) ≤ δ := fun z =>
      (convex_measure_eq_lem_7224 _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (y ⊞₂ g • x) (y ⊞₂ (g' * g) • x) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((convex_measure_eq_lem_7224 _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans h_step_hyp_1726
    have q := convexMeasureDef_116 (x ⊞₂ g • x) (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) (g' • x ⊞₂ (g' * g) • x)
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

namespace CoreArithmeticNs3594

theorem core_arithmetic_prop_lem_188 {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) {y : A.M.F} (hy : S.AbelianHeightsNs112 y) (g : SchemesCurvesNs400) :
    S.AbelianHeightsNs112 (g • y) :=
  ⟨hy.1.matrix_linear_eq_lem_120 g, CoreArithmeticNs1618.convex_measure_le_lem_210 hy.2.1 g, (A.convex_measure_eq_lem_2552 g hy.1).trans_le hy.2.2⟩

end CoreArithmeticNs3594

open CoreArithmeticNs3594 in
theorem core_arithmetic_eq_lem_14188 : IsCoreArithmeticEqPred2920 := by
  classical
  intro hM hT h_step_hyp_56438 A n S I y δ e m h_le_hyp_4390 h_step_hyp_22306
  have hK := hM S
  have h_cont_hyp_126 : ∀ (P : A.CoreArithmeticInjNs2) (k : SchemesCurvesNs400), A.primeDef_126 P (k • y) = k • A.primeDef_126 P y := fun P k => A.convex_measure_eq_lem_7158 P k y
  refine ⟨?_, fun h_card_lt_hyp h => ?_⟩
  · obtain ⟨WittSubspaceNs1172, hB1, h1⟩ := h_step_hyp_22306
    obtain ⟨N₀, hN₀⟩ := Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.ConvexMeasureNs64.SchemesCurvesNs32 S.W (fun P J => P ∉ WittSubspaceNs1172 →
        ∃ (Γ : Type) (V : towerBound → Γ) (w : (A.tensor_liouville_le_lem_2 P).M.F), DependsOn V (J : Set CombinatoricsGraphNs16) ∧
        Indep V (MatrixLinearNs370.IsPrimeLePred116 I) ∧
        (∀ h : SchemesCurvesNs400, convex_measure_eq_lem_1760 h V = V → h • w = w) ∧ (∀ g : SchemesCurvesNs400, Indep (convex_measure_eq_lem_1760 g V) V → dist w (g • w) ≤ δ) ∧
        dist (A.primeDef_126 P y) w ≤ e)
      (fun P J J' matrix_eq_zero_lem_168 hq hP => by
        obtain ⟨Γ, V, w, hE, h_prod_mem_hyp_4⟩ := hq hP
        exact ⟨Γ, V, w, Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.ConvexMeasureNs64.combinatorics_graph_prop_lem_912 hE matrix_eq_zero_lem_168, h_prod_mem_hyp_4⟩)
      (fun P hP => by
        by_cases h_le_hyp_15198 : P ∈ WittSubspaceNs1172
        · exact ⟨∅, fun h => absurd h_le_hyp_15198 h⟩
        · obtain ⟨Γ, V, w, h_step_hyp_26658, h_prod_mem_hyp_4⟩ := h1 P hP h_le_hyp_15198
          obtain ⟨J, matrix_eq_zero_lem_168⟩ := h_step_hyp_26658.1
          exact ⟨J, fun _ => ⟨Γ, V, w, matrix_eq_zero_lem_168, h_step_hyp_26658, h_prod_mem_hyp_4⟩⟩)
    obtain ⟨g, K', hK', h_step_hyp_10822⟩ := MatrixLinearNs370.disjoint_exists_lem_6 ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have core_arithmetic_eq_lem_3242 : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have has_deriv_eq_lem_62 : Disjoint K' ((I ∪ N₀) \ I) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have zmodZmodDef_144 : Arithmetic2.E.CoreArithmeticNs48.IsDisjointExistsPred12 I g := ⟨(I ∪ N₀) \ I ∪ K', core_arithmetic_eq_lem_3242, (MatrixLinearNs370.CombinatoricsGraphNs702.renaming h_step_hyp_10822).1⟩
    refine ⟨g, zmodZmodDef_144, ?_⟩
    obtain ⟨-, -, h_le_hyp_5486⟩ := hT S y (g • y) h_le_hyp_4390 (core_arithmetic_prop_lem_188 S h_le_hyp_4390 g)
    have h_step_hyp_34042 : S.ConvexMeasureNs2124 m fun P => ∃ (Γ : Type) (V : towerBound → Γ) (w : (A.tensor_liouville_le_lem_2 P).M.F),
        DependsOn V (N₀ : Set CombinatoricsGraphNs16) ∧ Indep V (MatrixLinearNs370.IsPrimeLePred116 I) ∧
        (∀ h : SchemesCurvesNs400, convex_measure_eq_lem_1760 h V = V → h • w = w) ∧
        (∀ g : SchemesCurvesNs400, Indep (convex_measure_eq_lem_1760 g V) V → dist w (g • w) ≤ δ) ∧ dist (A.primeDef_126 P y) w ≤ e :=
      ⟨WittSubspaceNs1172, hB1, fun P hP h_le_hyp_15198 => hN₀ P hP h_le_hyp_15198⟩
    refine hK.mono (hK.and h_step_hyp_34042 h_le_hyp_5486) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, h_le_hyp_8370, h_step_hyp_26658, hfix, matrix_linear_mem_of_ideal_lem_42, hdist⟩, -, h2b, -⟩ := hQ
    rw [h_cont_hyp_126 Q g] at h2b
    have h_step_hyp_62644 : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
      Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.ConvexMeasureNs64.combinatorics_graph_prop_lem_912 h_le_hyp_8370 (Finset.subset_union_right.trans hsub)
    have h_eq_hyp_3916 := Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.Indep.disjoint_eq_lem_28 V I ((I ∪ N₀) \ I) K' g core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62 h_step_hyp_62644 h_step_hyp_10822 h_step_hyp_26658
    refine ⟨Γ × Γ, MatrixLinearNs370.mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g V) V, w ⊞₂ g • w, h_eq_hyp_3916.2, fun h hh => ?_,
      fun g' => (h_step_hyp_56438 (A.tensor_liouville_le_lem_2 Q) V w δ h_step_hyp_26658.1 hfix matrix_linear_mem_of_ideal_lem_42).2 g g' h_eq_hyp_3916.1, ?_⟩
    · have hA : convex_measure_eq_lem_1760 h (convex_measure_eq_lem_1760 g V) = convex_measure_eq_lem_1760 g V := congrArg (fun F : towerBound → Γ × Γ => fun ω => (F ω).1) hh
      have hB : convex_measure_eq_lem_1760 h V = V := congrArg (fun F : towerBound → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have h_step_hyp_46626 : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          change convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 h (convex_measure_eq_lem_1760 g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := ConvexMeasureNs210.convex_measure_eq_lem_4974 (A.tensor_liouville_le_lem_2 Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, h_step_hyp_46626]
    · have prod_prop_lem := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (A.primeDef_126 Q y) (g • A.primeDef_126 Q y) w (g • w)
      have mvpoly_poly_eq_lem_1986 := _root_.dist_smul g (A.primeDef_126 Q y) w
      have det_eq_lem_342 := dist_triangle (A.primeDef_126 Q (y ⊞₂ g • y)) (A.primeDef_126 Q y ⊞₂ g • A.primeDef_126 Q y) (w ⊞₂ g • w)
      linarith
  ·
    obtain ⟨-, -, h_le_hyp_5486⟩ := hT S y (h • y) h_le_hyp_4390 (core_arithmetic_prop_lem_188 S h_le_hyp_4390 h)
    obtain ⟨P, h_step_hyp_48220, ⟨Γ, V, x, h_step_hyp_26658, hfix, matrix_linear_mem_of_ideal_lem_42, hdist⟩, -, -, h_step_hyp_37684, -⟩ :=
      hK.card_exists_fld (hK.and h_step_hyp_22306 h_le_hyp_5486) h_card_lt_hyp
    rw [h_cont_hyp_126 P h] at h_step_hyp_37684
    have hx := (h_step_hyp_56438 (A.tensor_liouville_le_lem_2 P) V x δ h_step_hyp_26658.1 hfix matrix_linear_mem_of_ideal_lem_42).1 h
    have a1 := dist_triangle4 (A.primeDef_126 P y) x (h • x) (h • A.primeDef_126 P y)
    have mvpoly_poly_eq_lem_1986 := _root_.dist_smul h x (A.primeDef_126 P y)
    have polynomial_rings_eq_lem_4406 := dist_comm x (A.primeDef_126 P y)
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

namespace CoreArithmeticNs3658

private theorem core_arithmetic_eq_lem_3290 {L : Type*} [CoreArithmeticExtendNs4 L] (u v : FilteredRingGrading L) :
    u.matrix_linear_eq_lem_3254 ⊞₂ v.matrix_linear_eq_lem_3254 = (u ⊞₂ v).matrix_linear_eq_lem_3254 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090,
    FilteredRingGrading.convex_measure_eq_lem_364, FilteredRingGrading.convex_measure_eq_lem_1062, neg_add_rev]

private theorem core_arithmetic_le_lem_674 {A : ConvexMeasureReductionNs} (g : SchemesCurvesNs400) (y : A.M.F) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y ⊞₂ g • y).matrix_linear_eq_lem_3254 ≤ 2 * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  have hg : dist (g • y).matrix_linear_eq_lem_3254 0 = dist y.matrix_linear_eq_lem_3254 0 := by
    change dist (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).matrix_linear_eq_lem_3254 0 = _
    rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, A.toConvexMeasureNs210.convex_measure_eq_lem_6816]
    change dist (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem))) 0 = _
    calc _ = dist (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem))) (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g 0) := by
          rw [A.toConvexMeasureNs210.convex_measure_eq_zero_lem_490]
      _ = _ := (A.toConvexMeasureNs210.convex_measure_eq_lem_2734 g).dist_eq _ _
  have hb := CoreArithmeticNs3666.convex_measure_eq_lem_7224 y.matrix_linear_eq_lem_3254 (g • y).matrix_linear_eq_lem_3254 0 0
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_2852] at hb
  unfold CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem
  rw [← core_arithmetic_eq_lem_3290]
  linarith

private theorem core_arithmetic_eq_lem_23510 (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring

end CoreArithmeticNs3658

open CoreArithmeticNs3658 in
theorem core_arithmetic_le_lem_4572 : IsCoreArithmeticEqPred870 := by
  intro hT h_step_hyp_56438 A n S I Φ j₀ h a₀ a₁ a' μ hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.witt_subspace_eq_of_mvpoly_poly_lem_350.nonneg
  have matrix_linear_eq_lem_4014 : 0 ≤ S.coreArithmeticDef_2634 := by unfold CoreArithmeticNs106.coreArithmeticDef_2634; positivity
  have polynomial_rings_mem_of_separable_val_lem : 0 ≤ S.mvpoly_poly_eq_lem_4 := Real.sqrt_nonneg _
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨polynomial_rings_eq_lem_7266, ly, CoreArithmeticNs834⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.AbelianHeightsNs112 y := ⟨polynomial_rings_eq_lem_7266, ly.mono hρ, by linarith⟩
    have matrix_linear_mem_of_ideal_lem_42 := (h_step_hyp_56438 S I y δ e m low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.mvpoly_poly_eq_lem_4 := by linarith
    have hle := hΦ.le y _ low hε fun l => matrix_linear_mem_of_ideal_lem_42 (h l)
    have linear_recurrence_eq_lem_486 : a₁ * (2 * δ + 2 * e + S.mvpoly_poly_eq_lem_4) ≤ a₁ * (2 * δ + 2 * (e + S.mvpoly_poly_eq_lem_4)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨polynomial_rings_eq_lem_7266, ly, CoreArithmeticNs834⟩ := hy
    have CoreArithmeticNs646 : 0 ≤ A.D y := A.convex_measure_eq_zero_lem_348 polynomial_rings_eq_lem_7266
    have h_le_hyp_13792 : ρ ≤ S.CombinatoricsGraphNs470 := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have h_le_hyp_5268 : 2 ^ j * (2 * ρ) ≤ S.CombinatoricsGraphNs470 := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have val_fld_5152 : 2 ^ j * ((2 * D + S.coreArithmeticDef_2634) + S.coreArithmeticDef_2634) ≤ S.AbelianHeightsNs490 := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.coreArithmeticDef_2634) + S.coreArithmeticDef_2634) = 2 ^ (j + 1) * (D + S.coreArithmeticDef_2634) := by ring
      rw [e2]; exact hD
    have h_eq_hyp_8532 : D + S.coreArithmeticDef_2634 ≤ S.AbelianHeightsNs490 := by nlinarith
    have low : S.AbelianHeightsNs112 y := ⟨polynomial_rings_eq_lem_7266, ly.mono h_le_hyp_13792, by linarith⟩
    obtain ⟨⟨g, hoff, h_step_hyp_37800⟩, -⟩ := h_step_hyp_56438 S I y δ e m low hsym
    have fg : A.ConvexMeasureReductionNs2 (g • y) := polynomial_rings_eq_lem_7266.matrix_linear_eq_lem_120 g
    have matrixLinearDef_900 : ConvexMeasureNs2026.ConvexMeasureNs836 (g • y) ρ := Heights.CoreArithmeticNs1618.convex_measure_le_lem_210 ly g
    have Dg : A.D (g • y) = A.D y := A.convex_measure_eq_lem_2552 g polynomial_rings_eq_lem_7266
    have h_step_hyp_9668 : S.AbelianHeightsNs112 (g • y) := ⟨fg, matrixLinearDef_900.mono h_le_hyp_13792, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low h_step_hyp_9668
    have hb := hΦ.box y (g • y) low h_step_hyp_9668
    have hi := hΦ.inv g y hoff low
    have mvpolyPolyDef_976 : ConvexMeasureNs2026.ConvexMeasureNs836 (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box matrixLinearDef_900
    have CombinatoricsGraphNs140 : A.D (y ⊞₂ g • y) ≤ 2 * D + S.coreArithmeticDef_2634 := by linarith
    have matrix_linear_eq_zero_lem_1192 : 0 ≤ 2 * e + S.mvpoly_poly_eq_lem_4 := by linarith
    have prop_fld_1140 : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.coreArithmeticDef_1400 + ((j : ℝ) + 1) * S.coreArithmeticDef_1400 < S.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + S.coreArithmeticDef_2634) (√2 * δ) (2 * e + S.mvpoly_poly_eq_lem_4) (m + S.coreArithmeticDef_1400)
      ⟨polynomial_rings_eq_lem_7266.box fg, mvpolyPolyDef_976, CombinatoricsGraphNs140⟩ h_le_hyp_5268 val_fld_5152 h_step_hyp_37800 prop_fld_1140 matrix_linear_eq_zero_lem_1192 hm'
    rw [core_arithmetic_eq_lem_23510] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254
    have hY : 0 ≤ Y := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have linear_recurrence_eq_lem_486 : (a₀ + j * a') * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y ⊞₂ g • y).matrix_linear_eq_lem_3254 ≤ (a₀ + j * a') * (2 * Y) :=
      mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_674 g y) hc
    have linear_recurrence_eq_lem_500 : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

end
