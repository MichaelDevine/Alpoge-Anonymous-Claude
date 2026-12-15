module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs344ConeConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
import Proofs.ConvexMeasure.ConvexMeasureNs990ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace PolynomialRingsNs52

section Split

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem convex_measure_eq_lem_7584 (θ : ℝ≥0) (ξ : ConvexMeasureNs1988 w Γ) (y : ConvexMeasureNs1988 w Δ) (A : towerBound → Γ) (X : towerBound → Δ)
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X)) :
    core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (ξ.Y A ⊞₂ y.Y X) =
      core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (ξ.Y A) ⊞₂ core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (y.Y X) := by
  have hA : MatrixLinearNs1134 A := h.computable_eq_lem_10
  have h_det_hyp_82 : MatrixLinearNs1134 X := h.snd
  have hb := convex_measure_le_lem_2700 hA h.mvpoly_poly_val_le_lem (ξ.fix A hA) (y.fix X h_det_hyp_82) θ (convex_measure_mem_lem_406 w.A.prod (ξ.mean A hA))
    (convex_measure_mem_lem_406 w.A.prod (convex_measure_eq_zero_lem_702 θ ξ A hA))
  have hpr : absDef_564 (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (y.Y X)) = 0 :=
    (convex_measure_iff_lem_368 _).1 (convex_measure_mem_lem_406 w.A.prod (convex_measure_eq_zero_lem_702 θ y X h_det_hyp_82))
  rw [hpr, show norm_integral_eq_of_measurable_lem (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hb
  have h2 := le_antisymm hb (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem convex_measure_eq_lem_6902 {Γ₂ Δ₂ : Type} [Fintype Γ₂] [Fintype Δ₂] (ξ : ConvexMeasureNs1988 w (Γ × Γ₂)) (y : ConvexMeasureNs1988 w (Δ × Δ₂))
    (A₁ : towerBound → Γ) (A₂ : towerBound → Γ₂) (X₁ : towerBound → Δ) (X₂ : towerBound → Δ₂)
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A₁ A₂) (mvpoly_poly_eq_lem_28 X₁ X₂))) :
    absDef_484 (mvpoly_poly_eq_lem_28 A₁ X₁) (ξ.Y (mvpoly_poly_eq_lem_28 A₁ A₂) ⊞₂ y.Y (mvpoly_poly_eq_lem_28 X₁ X₂)) =
      absDef_484 A₁ (ξ.Y (mvpoly_poly_eq_lem_28 A₁ A₂)) ⊞₂ absDef_484 X₁ (y.Y (mvpoly_poly_eq_lem_28 X₁ X₂)) := by
  have hN := convex_measure_mem_lem_406 w.A.prod (ξ.mean _ h.computable_eq_lem_10)
  have hN₀ := convex_measure_mem_lem_406 w.A.prod (CoreArithmeticNs24.core_arithmetic_eq_zero_lem_502 A₁ (ξ.mean _ h.computable_eq_lem_10))
  have hd := convex_measure_le_lem_634 h.mvpoly_poly_val_le_lem (Z := A₁) (Z' := X₁) (fun ω ω' e => congrArg Prod.fst e)
    (fun ω ω' e => congrArg Prod.fst e) (ξ.fix _ h.computable_eq_lem_10) (y.fix _ h.snd) hN hN₀
  have hpr : absDef_564 (absDef_484 X₁ (y.Y (mvpoly_poly_eq_lem_28 X₁ X₂))) = 0 :=
    (convex_measure_iff_lem_368 _).1 (convex_measure_mem_lem_406 w.A.prod (CoreArithmeticNs24.core_arithmetic_eq_zero_lem_502 X₁ (y.mean _ h.snd)))
  rw [hpr, show norm_integral_eq_of_measurable_lem (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hd
  have h2 := le_antisymm hd (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem convex_measure_eq_lem_774 (y : ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 (y.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) = y.Y X := by
  obtain ⟨B, hB⟩ := CombinatoricsGraphVarNs.matrix_linear_eq_lem_10900 hX
  have hfy := y.fix X hX
  have h_mem_hyp_1680 : ConvexMeasureConeNs2 X (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) := convex_measure_eq_lem_6708 hX.1
  have hu : ConvexMeasureConeNs2 X (y.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) := (closed_abs_eq_lem_2 X).1.box _ hfy _ h_mem_hyp_1680
  rw [abs_le_lem_1736 hB hu 1, ← WittSubspaceNs122.Is.top (W := w.A.toConvexMeasureNs210) hB]
  have complex_analytic_eq_lem_858 : B.top w.A.toConvexMeasureNs210 ⊞₂ B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 = 0 := WittSubspaceNs122.matrix_linear_eq_lem_3368 B
  have hp : ConvexMeasureNs1122 (B.top w.A.toConvexMeasureNs210) (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (y.Y X) :=
    ConvexMeasureNs878.convex_measure_eq_zero_lem_62 (ConvexMeasureNs878.convex_measure_eq_lem_4428 hB hfy)
  have h1 := (ConvexMeasureNs1122.convex_measure_eq_lem_7110 complex_analytic_eq_lem_858 hp 0 1).2
  rw [zero_add, one_smul, one_smul, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at h1
  rw [one_smul, h1]
  exact CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem_2 (closed_abs_eq_lem_2 X).1 (closed_abs_eq_lem_2 X).2 hfy (fun v _ => le_rfl) (convex_measure_eq_zero_lem_266 _).ge

theorem convex_measure_eq_lem_4378 {X : towerBound → Γ} {W : towerBound → Δ} (hX : Loc X) (hW : Loc W) (h_le_hyp_4652 : Indep X W)
    {u u' p : w.A.M.F} (hu : ConvexMeasureConeNs2 X u) (hu' : ConvexMeasureConeNs2 X u') (hp : ConvexMeasureConeNs2 W p) (hu0 : u.integrable_integral_eq_of_tendsto_lem = 0)
    (h_ne_zero_hyp_1544 : u'.integrable_integral_eq_of_tendsto_lem = 0) (hp0 : p.integrable_integral_eq_of_tendsto_lem = 0) :
    dist (u ⊞₂ p) (u' ⊞₂ p) = dist u u' := by
  have hN := convex_measure_mem_lem_406 w.A.prod hu0
  have hN' := convex_measure_mem_lem_406 w.A.prod h_ne_zero_hyp_1544
  have h_ne_zero_hyp_1820 : ConvexMeasureConeNs14 (u ⊞₂ u') := convex_measure_mem_lem_406 w.A.prod (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hu0, h_ne_zero_hyp_1544, add_zero])
  obtain ⟨hd, -, -⟩ := convex_measure_eq_lem_7626 h_le_hyp_4652 hN hN' h_ne_zero_hyp_1820 hu hu' hp hp
  rw [dist_self] at hd
  have h2 : dist (u ⊞₂ p) (u' ⊞₂ p) ^ 2 = dist u u' ^ 2 := by rw [hd]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2

end Split

private theorem convex_measure_eq_zero_lem_1094 {Θ : Type} [Fintype Θ] (θ : ℝ≥0) (X : towerBound → Θ) (hX : MatrixLinearNs1134 X) :
    core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (0 : w.A.M.F) = 0 := by
  have hm : (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (0 : w.A.M.F)).integrable_integral_eq_of_tendsto_lem = 0 := convex_measure_eq_zero_lem_702 θ (ArtinDedekindLSeries.PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Θ) X hX
  have hc : Loc (fun _ : towerBound => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hf : ConvexMeasureConeNs2 (fun _ : towerBound => ()) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (0 : w.A.M.F)) :=
    convex_measure_le_lem_1146 hc ((closed_abs_eq_lem_2 _).1.zero) θ
  have h1 : absDef_484 (fun _ : towerBound => ()) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (0 : w.A.M.F)) = core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ 0 :=
    CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem_2 (closed_abs_eq_lem_2 _).1 (closed_abs_eq_lem_2 _).2 hf (fun v _ => le_rfl) (convex_measure_eq_zero_lem_266 _).ge
  rw [convex_measure_iff_lem_194] at h1
  rw [← h1]
  exact (convex_measure_iff_lem_368 _).1 (convex_measure_mem_lem_406 w.A.prod hm)

private theorem convex_measure_eq_lem_7028 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {X : towerBound → ∀ α, Γ α} (hX : MatrixLinearNs1134 X) {b : σ} {s : Finset σ} (hb : b ∉ s) :
    Indep (fun ω => X ω b) (fun ω (β : s) => X ω β) := by
  obtain ⟨g, I, hd, h_lin_indep_not_hyp⟩ := CombinatoricsGraphNs454.disjoint_exists_lem_48 ((convex_measure_iff_lem_316 (E := fun α ω => X ω α)).1 hX).2
  have h1 : DependsOn (convex_measure_eq_lem_1760 g (fun ω => X ω b)) (I b : Set CombinatoricsGraphNs16) := h_lin_indep_not_hyp b
  have h2 : DependsOn (convex_measure_eq_lem_1760 g (fun ω (β : s) => X ω β)) ((s.biUnion I : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
    intro ω ω' h
    funext β
    exact h_lin_indep_not_hyp β fun n hn => h n (by simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨β, β.2, hn⟩)
  have hdisj : Disjoint (I b) (s.biUnion I) := by
    rw [Finset.disjoint_biUnion_right]
    intro β hβ
    exact hd fun e => hb (e ▸ hβ)
  have hi := (convex_measure_prop_of_disjoint_lem_2 h1 h2 hdisj).convex_measure_eq_lem_1760 g⁻¹
  rwa [← CombinatoricsGraphNs104.witt_subspace_eq_lem_1874, ← CombinatoricsGraphNs104.witt_subspace_eq_lem_1874, inv_mul_cancel] at hi

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Φ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Φ α)]

theorem convex_measure_eq_lem_3404 (θ : ℝ≥0) (F : ∀ α, ConvexMeasureNs1988 w (Γ α)) (X : towerBound → ∀ α, Γ α) (hX : MatrixLinearNs1134 X) :
    (card_prop_lem_8 θ (ConvexMeasureNs1988.coreArithmeticDef_34 F)).Y X = (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => card_prop_lem_8 θ (F α)).Y X := by
  classical
  show core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (ConvexMeasureNs1988.IsConvexMeasureEqPred134 F X) = ConvexMeasureNs1988.IsConvexMeasureEqPred134 (fun α => card_prop_lem_8 θ (F α)) X
  unfold ConvexMeasureNs1988.IsConvexMeasureEqPred134
  set E : ∀ α, towerBound → Γ α := fun α o => X o α with hE
  have h_step_hyp_42946 := (convex_measure_iff_lem_316 (E := E)).1 hX
  set x : σ → w.A.M.F := fun α => (F α).Y (E α) with hx
  set x' : σ → w.A.M.F := fun α => core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (x α) with hx'
  show core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (core_arithmetic_prop_lem_1546 Finset.univ x) = core_arithmetic_prop_lem_1546 Finset.univ x'
  have hN : ∀ α, ConvexMeasureConeNs14 (x α) ∧ ConvexMeasureConeNs2 (E α) (x α) := fun α =>
    ⟨convex_measure_mem_lem_406 w.A.prod ((F α).mean _ (h_step_hyp_42946.1 α)), (F α).fix _ (h_step_hyp_42946.1 α)⟩
  have hN' : ∀ α, ConvexMeasureConeNs14 (x' α) ∧ ConvexMeasureConeNs2 (E α) (x' α) := fun α =>
    ⟨convex_measure_mem_lem_406 w.A.prod (convex_measure_eq_zero_lem_702 θ (F α) _ (h_step_hyp_42946.1 α)), convex_measure_prop_lem_1802 θ (F α) _ (h_step_hyp_42946.1 α)⟩
  obtain ⟨K, hK, h_le_hyp_10896, -⟩ := convex_measure_mem_lem_294 h_step_hyp_42946.2 hN
  obtain ⟨K', hK', h_step_hyp_59416, h_step_hyp_28206⟩ := convex_measure_mem_lem_294 h_step_hyp_42946.2 hN'
  have key : ∀ s : Finset σ, core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (core_arithmetic_prop_lem_1546 s x) = core_arithmetic_prop_lem_1546 s x' := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [core_arithmetic_prop_lem_1546] using convex_measure_eq_zero_lem_1094 θ X hX
    | @insert b s hb ih =>
      rw [convex_measure_eq_lem_5106 hK hb (fun i _ => h_le_hyp_10896 i), convex_measure_eq_lem_5106 hK' hb (fun i _ => h_step_hyp_59416 i)]
      have hind : Indep (fun ω => X ω b) (fun ω (β : s) => X ω β) := convex_measure_eq_lem_7028 hX hb
      have hfix : ConvexMeasureConeNs2 (fun ω (β : s) => X ω β) (core_arithmetic_prop_lem_1546 s x) := by
        intro g hg
        rw [abs_eq_lem_178]
        exact ConvexMeasureNs878.convex_measure_eq_lem_5068 fun β hβ =>
          ((hN β).2.mono (fun ω ω' e => congrFun e ⟨β, hβ⟩)) g hg
      have hb' := convex_measure_le_lem_2700 (h_step_hyp_42946.1 b) hind (hN b).2 hfix θ (hN b).1 (hN' b).1
      have hpr : absDef_564 (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (core_arithmetic_prop_lem_1546 s x)) = 0 := by
        rw [ih]
        exact (convex_measure_iff_lem_368 _).1 (h_step_hyp_28206 _ ((ConvexMeasureNs344.convex_measure_mem_lem_456 hK').core_arithmetic_prop_lem_1546 fun i _ => h_step_hyp_59416 i))
      rw [hpr, show norm_integral_eq_of_measurable_lem (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hb'
      have h2 := le_antisymm hb' (sq_nonneg _)
      rw [dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2), ih]
  exact key Finset.univ

def IsConvexMeasureEqPred198 : (∀ α, Γ α) × (∀ α, Φ α) ≃ ∀ α, Γ α × Φ α := (Equiv.arrowProdEquivProdArrow _ _ _).symm

theorem convex_measure_eq_lem_2932 [∀ α, Nonempty (Φ α)] (F : ∀ α, ConvexMeasureNs1988 w (Γ α × Φ α)) (X : towerBound → ∀ α, Γ α) (hX : MatrixLinearNs1134 X) :
    (push (tensorLiouvilleDef_10 IsConvexMeasureEqPred198 (convex_measure_eq_lem_4216 IsConvexMeasureEqPred198) (ConvexMeasureNs1988.coreArithmeticDef_34 F))).Y X = (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => push (F α)).Y X := by
  classical
  obtain ⟨U, hU, hUX⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, Φ α) hX.1
  have h_le_hyp_10292 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U) := convex_measure_iff_lem_102.2 ⟨hX, hU, hUX.symm⟩
  have hV : MatrixLinearNs1134 fun ω α => (X ω α, U ω α) := convex_measure_eq_lem_5558 (convex_measure_eq_lem_4216 IsConvexMeasureEqPred198) (mvpoly_poly_eq_lem_28 X U) h_le_hyp_10292
  have h_step_hyp_53682 := (convex_measure_iff_lem_316 (E := fun α ω => (X ω α, U ω α))).1 hV
  rw [matrix_linear_eq_lem_12342 _ X U h_le_hyp_10292]
  have hR : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => push (F α)).Y X =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => absDef_484 (fun o => X o α) ((F α).Y fun o => (X o α, U o α)) := by
    show core_arithmetic_prop_lem_1546 _ _ = _
    exact ConvexMeasureNs878.convex_measure_eq_lem_5068 fun α _ => matrix_linear_eq_lem_12342 (F α) _ _ (h_step_hyp_53682.1 α)
  rw [hR]
  exact ConvexMeasureNs990.convex_measure_eq_lem_5184 _ X U hV fun α => ⟨(F α).mean _ (h_step_hyp_53682.1 α), (F α).fix _ (h_step_hyp_53682.1 α)⟩

end Pi

end PolynomialRingsNs52

end ArtinDedekindLSeries
