import Proofs.ConvexMeasure.ExplicitBoundsConvexMeasure228
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIff
import Proofs.ConvexMeasure.ConvexMeasurePiNsPiConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLe
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEq

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds
open PlacedTensorLiouville PlacedTensorLiouville.Heights

def DisjointStruct4 : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset CombinatoricsGraphNs16) (w : τ → ℝ),
  ∃ (V : τ → convexMeasureDef_228) (I' : Finset CombinatoricsGraphNs16), Disjoint I I' ∧ IsZmodEqPred36 V w I'

def ExpDisjointAbsStruct : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → convexMeasureDef_228)
  (z : σ → ℝ) (π π' : ℝ) (V Y : τ → convexMeasureDef_228) (w N : τ → ℝ) (I I' : Finset CombinatoricsGraphNs16),
  IsZmodEqPred36 V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set CombinatoricsGraphNs16)) →
  (∀ α, DependsOn (Z α) (I : Set CombinatoricsGraphNs16)) → IsConvexMeasureLePred44 Z z π → (∀ β, 0 ≤ N β) →
  card_abs_prod_le_lem (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  IsConvexMeasureLePred44 (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w)
    (π + π' + ∑ β, 2 * N β / Real.exp (w β))

open Classical in
private theorem convex_measure_eq_lem_654 {τ : Type} [Fintype τ] {w : τ → ℝ}
    {E : towerBound → ∀ β, ConvexMeasurePiNs.box (w β)} (hE : MatrixLinearNs370.MatrixLinearNs1134 E) :
    CoreArithmeticInjNs2.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => expDef_50 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := measurable_eq_lem_70 (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [ConvexMeasurePiNs.card_mem_lem_52]
  by_cases hx : ∀ β, x β ∈ ConvexMeasurePiNs.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : CoreArithmeticInjNs2.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

open Classical in
theorem convex_measure_eq_lem_6106 : DisjointStruct4 := by
  intro τ _ I w
  have : Nonempty (∀ β, ConvexMeasurePiNs.box (w β)) := ⟨fun β => ⟨0, ConvexMeasurePiNs.exp_abs_iff_lem _⟩⟩
  obtain ⟨E, J, hd, hE, h_lin_indep_not_hyp⟩ := MatrixLinearNs370.ConvexMeasureNs1308.disjoint_exists_lem_58 (∀ β, ConvexMeasurePiNs.box (w β)) I
  exact ⟨fun β ω => (E ω β : ℤ), J, hd,
    fun β _ _ h => congrArg (fun e => ((e β : ConvexMeasurePiNs.box (w β)) : ℤ)) (h_lin_indep_not_hyp h),
    convex_measure_eq_lem_654 hE⟩

private theorem convex_measure_eq_lem_5542 {α τ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] [Fintype τ] (μ : Measure (α × (τ → ℤ))) [IsProbabilityMeasure μ] (w N : τ → ℝ)
    (hN : ∀ β, 0 ≤ N β) :
    absMeasurableDef (((Measure.pi fun β => expDef_50 (w β)).prod μ).map fun c => (c.1 + c.2.2, c.2))
             ((Measure.pi fun β => expDef_50 (w β)).prod μ) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|} := by
  refine convex_measure_le_lem_4314 (Measure.pi fun β => expDef_50 (w β)) (Measure.pi fun β => expDef_50 (w β)) μ
    (fun v x => x + v.2) _
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v core_arithmetic_eq_lem_15176 => ?_
  have e : (Measure.pi fun β => expDef_50 (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (expDef_50 (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β)
      fun _ => Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (sum_le_lem_1118 _ _).trans
    (Finset.sum_le_sum fun β _ => (exp_abs_le_lem_48 (w β) (v.2 β)).trans ?_)
  gcongr
  exact not_lt.1 fun h => core_arithmetic_eq_lem_15176 ⟨β, h⟩

theorem convex_measure_eq_lem_4884 : ExpDisjointAbsStruct := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY IsConvexMeasureExistsPred82 hc hN h_step_hyp_23802
  set IsArtinGaloisMemPred14 : towerBound → σ → ℤ := fun ω α => Z α ω
  set IsMatrixLinearExistsPred544 : towerBound → τ → ℤ := fun ω β => Y β ω
  set IsFinrankSumSubmoduleIffPred : towerBound → τ → ℤ := fun ω β => V β ω
  set P := Measure.pi fun β => expDef_50 (w β)
  set μ := CoreArithmeticInjNs2.map fun ω => (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω)
  have derivDef_74 : DependsOn IsArtinGaloisMemPred14 (I : Set CombinatoricsGraphNs16) := fun _ _ h => funext fun α => IsConvexMeasureExistsPred82 α h
  have detDef_12 : DependsOn IsMatrixLinearExistsPred544 (I : Set CombinatoricsGraphNs16) := fun _ _ h => funext fun β => hY β h
  have IsMvpolyPolyDerivEqPred2 : DependsOn IsFinrankSumSubmoduleIffPred (I' : Set CombinatoricsGraphNs16) := fun _ _ h => funext fun β => hV.1 β h
  have dA : DependsOn (fun ω => (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω)) (I : Set CombinatoricsGraphNs16) := fun _ _ h =>
    Prod.ext (derivDef_74 h) (detDef_12 h)
  have abelianHeightsDef_64 : Loc fun ω => (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω) := ⟨I, dA⟩
  have hind : CoreArithmeticInjNs2.map (fun ω => (IsFinrankSumSubmoduleIffPred ω, (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω))) = P.prod μ := by
    rw [(convex_measure_prop_of_measurable_lem_78 (MatrixLinearNs370.convex_measure_prop_of_disjoint_lem_2 IsMvpolyPolyDerivEqPred2 dA hd.symm)).map_prod_eq_prod_map_map
      (measurable_eq_lem_70 ⟨I', IsMvpolyPolyDerivEqPred2⟩).aemeasurable (measurable_eq_lem_70 abelianHeightsDef_64).aemeasurable]
    exact congrArg (·.prod μ) hV.2
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (MatrixLinearNs370.Loc.mvpoly_poly_eq_lem_28 ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2
  have h_measurable_hyp_78 : Measurable fun ω => (IsFinrankSumSubmoduleIffPred ω, (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω)) :=
    measurable_eq_lem_70 (MatrixLinearNs370.Loc.mvpoly_poly_eq_lem_28 ⟨I', IsMvpolyPolyDerivEqPred2⟩ abelianHeightsDef_64)
  have e1 : convexMeasureDef_236 (Sum.elim Z fun β ω => V β ω + Y β ω) =
      ((P.prod μ).map fun c => (c.1 + c.2.2, c.2)).map g := by
    rw [← hind, Measure.map_map Measurable.of_discrete h_measurable_hyp_78,
      Measure.map_map Measurable.of_discrete (Measurable.of_discrete.comp h_measurable_hyp_78)]
    unfold convexMeasureDef_236
    congr 1
    funext ω i
    cases i <;> rfl
  have e2 : (P.prod μ).map g = ((CoreArithmeticInjNs2.map IsArtinGaloisMemPred14).prod P).map h := by
    have h_eq_hyp_2662 : CoreArithmeticInjNs2.map IsArtinGaloisMemPred14 = μ.map Prod.fst := by
      rw [Measure.map_map measurable_fst (measurable_eq_lem_70 abelianHeightsDef_64)]
      rfl
    have hfst := Measure.map_prod_map μ P measurable_fst measurable_id
    rw [Measure.map_id] at hfst
    rw [h_eq_hyp_2662, hfst, ← Measure.prod_swap, Measure.map_map Measurable.of_discrete
      Measurable.of_discrete, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have matrix_linear_eq_lem_9940 : Measure.pi (fun i => expDef_50 (Sum.elim z w i)) =
      ((Measure.pi fun α => expDef_50 (z α)).prod P).map h := by
    rw [ConvexMeasurePiNs.convex_measure_eq_lem_4532]
    congr 1
    funext i
    cases i <;> rfl
  have h4 := convex_measure_le_lem_218 (CoreArithmeticInjNs2.map IsArtinGaloisMemPred14) (Measure.pi fun α => expDef_50 (z α)) P P
  rw [abs_eq_zero_lem_432, add_zero] at h4
  have h_ideal_norm_ideal_lt_hyp : μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|} ≤ π' := by
    rw [map_measureReal_apply (measurable_eq_lem_70 abelianHeightsDef_64) MeasurableSet.of_discrete]
    exact h_step_hyp_23802
  rw [e1, matrix_linear_eq_lem_9940]
  calc _ ≤ _ := convex_measure_le_lem_2026 _ ((P.prod μ).map g) _
    _ ≤ (∑ β, 2 * N β / Real.exp (w β) + μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|}) + π := by
      refine add_le_add ((discr_measurable_le_lem _ _ g).trans (convex_measure_eq_lem_5542 μ w N hN)) ?_
      rw [e2]
      exact (discr_measurable_le_lem _ _ h).trans (h4.trans hc.2)
    _ ≤ _ := by linarith

end ExplicitBounds
