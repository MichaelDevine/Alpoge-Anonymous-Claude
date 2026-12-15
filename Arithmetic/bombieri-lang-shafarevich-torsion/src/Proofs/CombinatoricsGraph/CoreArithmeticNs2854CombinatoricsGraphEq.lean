import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart3
import Proofs.CombinatoricsGraph.ConvexMeasureNs1152CombinatoricsGraphEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs3364CombinatoricsGraphEqPart2
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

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
