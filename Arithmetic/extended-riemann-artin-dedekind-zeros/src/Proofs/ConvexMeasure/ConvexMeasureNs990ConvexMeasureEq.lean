module
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs344ConeConvexMeasureEqPart2
import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs990

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Φ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Φ α)]

private theorem convex_measure_eq_lem_7028 {Θ : σ → Type} [∀ α, Fintype (Θ α)] {V : towerBound → ∀ α, Θ α} (hV : MatrixLinearNs1134 V) {b : σ}
    {s : Finset σ} (hb : b ∉ s) : Indep (fun ω => V ω b) (fun ω (β : s) => V ω β) := by
  obtain ⟨g, I, hd, h_lin_indep_not_hyp⟩ := CombinatoricsGraphNs454.disjoint_exists_lem_48 ((convex_measure_iff_lem_316 (E := fun α ω => V ω α)).1 hV).2
  have h1 : DependsOn (convex_measure_eq_lem_1760 g (fun ω => V ω b)) (I b : Set CombinatoricsGraphNs16) := h_lin_indep_not_hyp b
  have h2 : DependsOn (convex_measure_eq_lem_1760 g (fun ω (β : s) => V ω β)) ((s.biUnion I : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
    intro ω ω' h
    funext β
    exact h_lin_indep_not_hyp β fun n hn => h n (by simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨β, β.2, hn⟩)
  have hdisj : Disjoint (I b) (s.biUnion I) := by
    rw [Finset.disjoint_biUnion_right]
    intro β hβ
    exact hd fun e => hb (e ▸ hβ)
  have hi := (convex_measure_prop_of_disjoint_lem_2 h1 h2 hdisj).convex_measure_eq_lem_1760 g⁻¹
  rwa [← CombinatoricsGraphNs104.witt_subspace_eq_lem_1874, ← CombinatoricsGraphNs104.witt_subspace_eq_lem_1874, inv_mul_cancel] at hi

private theorem convex_measure_eq_zero_lem_418 {Θ : Type} (Z : towerBound → Θ) : absDef_484 Z (0 : w.A.M.F) = 0 :=
  CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem_2 (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 (closed_abs_eq_lem_2 Z).1.zero (fun v _ => le_rfl) (convex_measure_eq_zero_lem_266 _).ge

theorem convex_measure_eq_lem_5184 (y : σ → w.A.M.F) (X : towerBound → ∀ α, Γ α) (U : towerBound → ∀ α, Φ α)
    (h_le_hyp_10292 : MatrixLinearNs1134 fun ω α => (X ω α, U ω α))
    (hy : ∀ α, (y α).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (fun ω => (X ω α, U ω α)) (y α)) :
    absDef_484 X (core_arithmetic_prop_lem_1546 Finset.univ y) = core_arithmetic_prop_lem_1546 Finset.univ fun α => absDef_484 (fun ω => X ω α) (y α) := by
  classical
  have hV := (convex_measure_iff_lem_316 (E := fun α ω => (X ω α, U ω α))).1 h_le_hyp_10292
  set z : σ → w.A.M.F := fun α => absDef_484 (fun ω => X ω α) (y α) with hz
  have hfst : ∀ α, IsConvexMeasureEqPred184 (fun ω => X ω α) (fun ω => (X ω α, U ω α)) := fun α ω ω' e => congrArg Prod.fst e
  have h_le_hyp_5110 : ∀ α, ConvexMeasureConeNs14 (y α) ∧ ConvexMeasureConeNs2 (fun ω => (X ω α, U ω α)) (y α) := fun α =>
    ⟨convex_measure_mem_lem_406 w.A.prod (hy α).1, (hy α).2⟩
  have h_le_hyp_13008 : ∀ α, ConvexMeasureConeNs14 (z α) ∧ ConvexMeasureConeNs2 (fun ω => (X ω α, U ω α)) (z α) := fun α =>
    ⟨convex_measure_mem_lem_406 w.A.prod (CoreArithmeticNs24.core_arithmetic_eq_zero_lem_502 _ (hy α).1), (CoreArithmeticNs24.convex_measure_le_lem_1530 _ (y α)).mono (hfst α)⟩
  obtain ⟨K, hK, h_le_hyp_10896, -⟩ := convex_measure_mem_lem_294 hV.2 h_le_hyp_5110
  obtain ⟨K', hK', h_step_hyp_59416, h_step_hyp_28206⟩ := convex_measure_mem_lem_294 hV.2 h_le_hyp_13008
  have key : ∀ s : Finset σ, absDef_484 (fun ω (β : s) => X ω β) (core_arithmetic_prop_lem_1546 s y) = core_arithmetic_prop_lem_1546 s z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [core_arithmetic_prop_lem_1546] using convex_measure_eq_zero_lem_418 (w := w) (fun ω (β : (∅ : Finset σ)) => X ω β)
    | @insert b s hb ih =>
      rw [convex_measure_eq_lem_5106 hK hb (fun i _ => h_le_hyp_10896 i), convex_measure_eq_lem_5106 hK' hb (fun i _ => h_step_hyp_59416 i)]
      have hc : absDef_484 (fun ω (β : ↥(insert b s : Finset σ)) => X ω β) (y b ⊞₂ core_arithmetic_prop_lem_1546 s y) =
          absDef_484 (mvpoly_poly_eq_lem_28 (fun ω => X ω b) (fun ω (β : s) => X ω β)) (y b ⊞₂ core_arithmetic_prop_lem_1546 s y) := by
        refine convex_measure_eq_lem_4194 (fun ω ω' e => ?_) (fun ω ω' e => ?_) _
        · have e1 := congrArg Prod.fst e
          have e2 := congrArg Prod.snd e
          simp only at e1 e2
          funext ⟨β, hβ⟩
          rcases Finset.mem_insert.1 hβ with h | h
          · subst h
            exact e1
          · exact congrFun e2 ⟨β, h⟩
        · refine Prod.ext ?_ ?_
          · exact congrFun e ⟨b, Finset.mem_insert_self b s⟩
          · funext β
            exact congrFun e ⟨β, Finset.mem_insert_of_mem β.2⟩
      rw [hc]
      have hind : Indep (fun ω => (X ω b, U ω b)) (fun ω (β : s) => (X ω β, U ω β)) :=
        convex_measure_eq_lem_7028 h_le_hyp_10292 hb
      have hfix : ConvexMeasureConeNs2 (fun ω (β : s) => (X ω β, U ω β)) (core_arithmetic_prop_lem_1546 s y) := by
        intro g hg
        rw [abs_eq_lem_178]
        exact ConvexMeasureNs878.convex_measure_eq_lem_5068 fun β hβ =>
          ((h_le_hyp_5110 β).2.mono (fun ω ω' e => congrFun e ⟨β, hβ⟩)) g hg
      have hd := convex_measure_le_lem_634 hind (Z := fun ω => X ω b) (Z' := fun ω (β : s) => X ω β) (hfst b)
        (fun ω ω' e => funext fun β => congrArg Prod.fst (congrFun e β)) (h_le_hyp_5110 b).2 hfix (h_le_hyp_5110 b).1 (h_le_hyp_13008 b).1
      have hpr : absDef_564 (absDef_484 (fun ω (β : s) => X ω β) (core_arithmetic_prop_lem_1546 s y)) = 0 := by
        rw [ih]
        exact (convex_measure_iff_lem_368 _).1 (h_step_hyp_28206 _ ((ConvexMeasureNs344.convex_measure_mem_lem_456 hK').core_arithmetic_prop_lem_1546 fun i _ => h_step_hyp_59416 i))
      rw [hpr, show norm_integral_eq_of_measurable_lem (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hd
      have h2 := le_antisymm hd (sq_nonneg _)
      rw [dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2), ih]
  have hu := key Finset.univ
  rw [← hu]
  refine convex_measure_eq_lem_4194 (fun ω ω' e => ?_) (fun ω ω' e => ?_) _
  · funext β
    exact congrFun e ⟨β, Finset.mem_univ β⟩
  · funext β
    exact congrFun e β

end ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs990
