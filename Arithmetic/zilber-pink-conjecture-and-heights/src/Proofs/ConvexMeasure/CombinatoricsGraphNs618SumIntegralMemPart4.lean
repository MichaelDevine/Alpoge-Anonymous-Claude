module
public import Proofs.ConvexMeasure.ConvexMeasureNs198TwoConvexMeasureNs90
public import Proofs.ConvexMeasure.ConvexMeasureNs198MeasurableLogEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegralMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs524

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] (D : ConvexMeasureNs90 W)

theorem sum_integral_mem_of_zmod_lem_8 {e e' : towerBound → ZMod p} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) {Δ : Type} {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : Indep (mvpoly_poly_eq_lem_28 e e') Z) (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, ConvexMeasureNs1140 p (d v)) (hc : ∀ v, ConvexMeasureNs1140 p (c v)) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z (y v)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => (D.zmod_eq_of_measurable_lem_2 (d v) (absZmodDef_14 e e' v) ⊞₂ (D.zmod_eq_of_measurable_lem_2 (c v) e ⊞₂ D.zmod_eq_of_measurable_lem_2 (c v) e')) ⊞₂ y v) s) ^ 2 =
      ∫ μ, (2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
          ((μ.toNNReal * zmodZmodDef_106 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂D.m +
        norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 := by
  classical
  set E : Fin 2 → towerBound → ZMod p := ![e, e']
  have h_step_hyp_336 : MatrixLinearNs1134 fun ω α => E α ω := by
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 he (finTwoArrowEquiv (ZMod p)).symm
    convert h using 2 with ω
    funext α
    fin_cases α <;> simp [E, mvpoly_poly_eq_lem_28]
  obtain ⟨B, h_step_hyp_35894, h_mem_hyp_3366⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 he IsConvexMeasureExistsPred82
  have hB : B.Is fun ω α => E α ω := by
    unfold WittSubspaceNs122.Is at h_step_hyp_35894 ⊢
    rw [← h_step_hyp_35894]
    ext a b
    change (fun α => E α a) = (fun α => E α b) ↔ mvpoly_poly_eq_lem_28 e e' a = mvpoly_poly_eq_lem_28 e e' b
    constructor
    · intro h
      exact Prod.ext (congrFun h 0) (congrFun h 1)
    · intro h
      have h1 : e a = e b := congrArg Prod.fst h
      have h2 : e' a = e' b := congrArg Prod.snd h
      funext α
      fin_cases α <;> simp [E, h1, h2]
  obtain ⟨B', hm, hF, -, hH⟩ := D.sum_zmod_ne_zero_lem_4 h_step_hyp_336 hB
  have h_step_hyp_6684 : ∀ v : OnePoint (ZMod p), IsSuppSubsetPred2 p 2 (absZmodDef_34 v) := by
    intro v l hl
    rw [Finsupp.mem_support_iff] at hl
    rw [Finset.mem_range]
    by_contra h2
    apply hl
    have h0 : l ≠ 0 := by omega
    have h1 : l ≠ 1 := by omega
    induction v using OnePoint.rec with
    | infty => simp [absZmodDef_34, PlacedTensorLiouville.MatrixLinearNs370.e, Finsupp.single_apply, Ne.symm h1]
    | coe s => simp [absZmodDef_34, PlacedTensorLiouville.MatrixLinearNs370.e, Finsupp.single_apply, Ne.symm h0, Ne.symm h1]
  have matrixLinearDef_1242 : ∀ γ, ConvexMeasureNs1140 p γ → ∀ v, B'.F γ (absZmodDef_34 v) = D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v) := by
    intro γ hγ v
    rw [hF γ (absZmodDef_34 v) hγ (matrix_linear_ne_zero_of_zmod_lem_20 v) (h_step_hyp_6684 v)]
    congr 1
    funext ω
    induction v using OnePoint.rec with
    | infty => simp [absZmodDef_34, absZmodDef_14, Fin.sum_univ_two, E, PlacedTensorLiouville.MatrixLinearNs370.e]
    | coe s => simp [absZmodDef_34, absZmodDef_14, Fin.sum_univ_two, E, PlacedTensorLiouville.MatrixLinearNs370.e, ZMod.natCast_zmod_val]
  have hV : ∀ γ, ConvexMeasureNs1140 p γ → ConvexMeasureFrameNs.V B' γ = D.zmod_eq_of_measurable_lem_2 γ e ⊞₂ D.zmod_eq_of_measurable_lem_2 γ e' := by
    intro γ hγ
    unfold ConvexMeasureFrameNs.V
    have i0 : IsSuppSubsetPred2 p 2 (PlacedTensorLiouville.MatrixLinearNs370.e p 0) := by
      intro l hl
      simp [PlacedTensorLiouville.MatrixLinearNs370.e, Finsupp.support_single_ne_zero] at hl
      simp [hl]
    have core_arithmetic_le_lem_4728 : IsSuppSubsetPred2 p 2 (PlacedTensorLiouville.MatrixLinearNs370.e p 1) := by
      intro l hl
      simp [PlacedTensorLiouville.MatrixLinearNs370.e, Finsupp.support_single_ne_zero] at hl
      simp [hl]
    rw [hF γ _ hγ (matrix_linear_ne_zero_lem 0) i0, hF γ _ hγ (matrix_linear_ne_zero_lem 1) core_arithmetic_le_lem_4728]
    congr 2 <;> funext ω <;> simp [Fin.sum_univ_two, E, PlacedTensorLiouville.MatrixLinearNs370.e]
  have hunif : ∀ s : OnePoint (ZMod p), MatrixLinearNs1134 (absZmodDef_14 (p := p) e e' s) := by
    intro s
    induction s using OnePoint.rec with
    | infty => exact CombinatoricsGraphNs104.convex_measure_eq_lem_7358 he
    | coe s =>
      let f : ZMod p × ZMod p →+ ZMod p :=
        AddMonoidHom.fst _ _ + (AddMonoidHom.mulLeft ((s.val : ZMod p))).comp (AddMonoidHom.snd _ _)
      have hf : Function.Surjective f := fun a => ⟨(a, 0), by simp [f]⟩
      have h := MatrixLinearNs1134.comp he (convex_measure_prop_of_surj_lem_8 f hf)
      convert h using 1
      funext ω
      simp [f, absZmodDef_14, mvpoly_poly_eq_lem_28]
  have hon : ∀ s : OnePoint (ZMod p), ∀ γ, ConvexMeasureNs1140 p γ →
      ConvexMeasureConeNs14 (D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' s)) ∧ B.ArtinGaloisNs2186 (D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' s)) := by
    intro s γ hγ
    have hu : MatrixLinearNs1134 fun ω (_ : Unit) => absZmodDef_14 (p := p) e e' s ω := by
      have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (hunif s) (Equiv.funUnique Unit (ZMod p)).symm
      convert h using 2 with ω
      funext u
      simp
    obtain ⟨𝒦, -, hmem, hK, -⟩ := D.flat (E := fun (_ : Unit) => absZmodDef_14 (p := p) e e' s) hu
    have hx := hK _ (hmem γ () hγ)
    refine ⟨hx.1, ConvexMeasureConeNs2.on hx.2 ?_⟩
    unfold WittSubspaceNs122.IsConvexMeasureLePred136
    rw [← h_step_hyp_35894]
    intro a b hab
    change mvpoly_poly_eq_lem_28 e e' a = mvpoly_poly_eq_lem_28 e e' b at hab
    have h1 : e a = e b := congrArg Prod.fst hab
    have h2 : e' a = e' b := congrArg Prod.snd hab
    change (fun _ : Unit => absZmodDef_14 (p := p) e e' s a) = fun _ : Unit => absZmodDef_14 (p := p) e e' s b
    induction s using OnePoint.rec with
    | infty => simp [absZmodDef_14, h2]
    | coe s => simp [absZmodDef_14, h1, h2]
  have sumDef_264 : ∀ s : OnePoint (ZMod p), (∀ l, 2 ≤ l → absZmodDef_42 s (Finsupp.single l 1) = 0) ∧ absZmodDef_42 s ≠ 0 := by
    intro s
    refine ⟨fun l hl => ?_, fun h => ?_⟩
    · have h0 : l ≠ 0 := by omega
      have h1 : l ≠ 1 := by omega
      induction s using OnePoint.rec with
      | infty => simp [absZmodDef_42, IsZmodEventuallyPred, Finsupp.single_apply, Ne.symm h0]
      | coe s => simp [absZmodDef_42, IsZmodEventuallyPred, Finsupp.single_apply, Ne.symm h0, Ne.symm h1]
    · have h1 := (matrix_linear_iff_of_zmod_lem_2 (s := s) (t := OnePoint.infty)).1 (by rw [h]; rfl)
      have h2 := (matrix_linear_iff_of_zmod_lem_2 (s := s) (t := ((0 : ZMod p) : OnePoint (ZMod p)))).1 (by rw [h]; rfl)
      rw [h1] at h2
      exact OnePoint.infty_ne_coe _ h2
  have hpos : ∀ v ∈ N, ∀ γ, ConvexMeasureNs1140 p γ → ConvexMeasureFrameNs.MatrixLinearProductsNs B' γ (y v) := by
    intro v core_arithmetic_eq_lem_15176 γ hγ s
    have hoff : B.MatrixLinearNs2764 W (y v) := ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (hy v core_arithmetic_eq_lem_15176) h_mem_hyp_3366
    constructor
    · have h := hon s γ hγ
      change 0 ≤ tensorLiouvilleDef_126 (y v) (B'.F γ (absZmodDef_34 s))
      rw [matrixLinearDef_1242 γ hγ s, convex_measure_eq_lem_500, disjoint_eq_zero_lem_6 h.1 h.2 hoff]
    · have h := hH γ (absZmodDef_42 s) hγ (sumDef_264 s).1 (sumDef_264 s).2
      change 0 ≤ tensorLiouvilleDef_126 (y v) (B'.H γ (absZmodDef_42 s))
      rw [convex_measure_eq_lem_500, disjoint_eq_zero_lem_6 h.1 h.2 hoff]
  have h_mem_hyp_2010 : zmodDef_6 p N (fun v => (D.zmod_eq_of_measurable_lem_2 (d v) (absZmodDef_14 e e' v) ⊞₂ (D.zmod_eq_of_measurable_lem_2 (c v) e ⊞₂ D.zmod_eq_of_measurable_lem_2 (c v) e')) ⊞₂ y v) s =
      zmodDef_6 p N (fun v => (ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B' (d v) v ⊞₂ ConvexMeasureFrameNs.V B' (c v)) ⊞₂ y v) s := by
    congr 1
    funext v
    rw [hV (c v) (hc v)]
    change _ = (B'.F (d v) (absZmodDef_34 v) ⊞₂ _) ⊞₂ y v
    rw [matrixLinearDef_1242 (d v) (hd v) v]
  rw [h_mem_hyp_2010, sum_integral_mem_of_zmod_lem_2 B' N d c hd hc hpos s, hm]

end AnalyticZeroFree.Cone
