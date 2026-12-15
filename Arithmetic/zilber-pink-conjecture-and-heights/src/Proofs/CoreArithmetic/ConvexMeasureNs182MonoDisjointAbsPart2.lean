module

public import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIffPart2

import Proofs.CoreArithmetic.ConvexMeasureNs182SpaceCoreArithmeticMemPart2

@[expose] public section

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs182

open CoreArithmeticNs176

variable {X : Type} [MulAction convexMeasureDef_312 X]

def IsMonoDisjointAbsEqPred (X : Type) [MulAction convexMeasureDef_312 X] (Q : convexMeasureDef_312 → Finset CombinatoricsGraphNs16 → Prop) (J : Finset CombinatoricsGraphNs16) : Set X :=
  {y | ∀ (g : convexMeasureDef_312) (I' : Finset CombinatoricsGraphNs16), Q g I' → Renaming g.1 I' → Disjoint I' J → g • y = y}

theorem mono_eq_lem_64 (Q : convexMeasureDef_312 → Finset CombinatoricsGraphNs16 → Prop) : Monotone (IsMonoDisjointAbsEqPred X Q) :=
  fun _ _ hle _ hy g I' hq hg hoff => hy g I' hq hg (Finset.disjoint_of_subset_right hle hoff)

def IsDisjointSubsetPred (Q : convexMeasureDef_312 → Finset CombinatoricsGraphNs16 → Prop) (A : Finset CombinatoricsGraphNs16) : Prop :=
  ∀ (σ g : convexMeasureDef_312) (S I' I'' : Finset CombinatoricsGraphNs16), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem disjoint_mem_lem_10 {σ g : convexMeasureDef_312} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  rw [smul_smul, show g * σ = σ * (σ⁻¹ * g * σ) by group, mul_smul, h]

theorem core_arithmetic_mem_of_disjoint_lem_2 {Q : convexMeasureDef_312 → Finset CombinatoricsGraphNs16 → Prop} {A J J' : Finset CombinatoricsGraphNs16} (hQ : IsDisjointSubsetPred Q A)
    {σ : convexMeasureDef_312} (hσ : CombinatoricsGraphNs702 σ J J') (hA : Disjoint A (J ∪ J')) {y : X} (hy : y ∈ IsMonoDisjointAbsEqPred X Q J) :
    σ • y ∈ IsMonoDisjointAbsEqPred X Q J' := by
  intro g I' hq hg hoff
  obtain ⟨I'', h_step_hyp_60338, matrix_eq_zero_lem_168, hAI⟩ := disjoint_exists_lem_34 hσ hg
  exact disjoint_mem_lem_10 (hy _ I''
    (hQ σ g _ I' I'' hσ.renaming.1 hA (fun B hB => hAI B (hA.mono_left hB)) hq) h_step_hyp_60338 (matrix_eq_zero_lem_168 hoff))

variable [MetricSpace X] [CoreArithmeticNs176 X] [IsIsometricSMul convexMeasureDef_312 X]

theorem core_arithmetic_prop_lem_3196 {o : X} (ho : ∀ g : convexMeasureDef_312, g • o = o) (Q : convexMeasureDef_312 → Finset CombinatoricsGraphNs16 → Prop)
    (J : Finset CombinatoricsGraphNs16) : ConvexMeasureNs650 (IsMonoDisjointAbsEqPred X Q J) := by
  have h_closed_hyp_32 : IsMonoDisjointAbsEqPred X Q J = ⋂ (g) (I') (_ : Q g I' ∧ Renaming g.1 I' ∧ Disjoint I' J),
      {y : X | g • y = y} := by
    ext; simp [IsMonoDisjointAbsEqPred]
  rw [h_closed_hyp_32]
  exact ⟨isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (isometry_smul X g).continuous continuous_id,
    ConvexMeasureNs668.convex_measure_eq_lem_38 fun g => ConvexMeasureNs668.convex_measure_eq_lem_38 fun _ => ConvexMeasureNs668.convex_measure_eq_lem_38 fun _ =>
      abs_eq_lem_1400 (isometry_smul X g) isometry_id, ⟨o, by simp [ho]⟩⟩

theorem core_arithmetic_eq_of_disjoint_lem_8 {o : X} (ho : ∀ g : convexMeasureDef_312, g • o = o) {Q : convexMeasureDef_312 → Finset CombinatoricsGraphNs16 → Prop}
    {A : Finset CombinatoricsGraphNs16} (hQ : IsDisjointSubsetPred Q A) {u : X}
    (hu : ∀ (g : convexMeasureDef_312) (I' : Finset CombinatoricsGraphNs16), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : Disjoint J A) : proj (IsMonoDisjointAbsEqPred X Q J) u = proj (IsMonoDisjointAbsEqPred X Q ∅) u := by
  have cc := core_arithmetic_prop_lem_3196 ho Q
  set D : Set X := ⋃ K : Finset CombinatoricsGraphNs16, IsMonoDisjointAbsEqPred X Q (K \ A)
  have hD := (tendsto_eq_of_mono_lem (fun K => cc (K \ A))
    (fun _ _ h => mono_eq_lem_64 Q (Finset.sdiff_subset_sdiff h le_rfl)) u).1
  have hsub : ∀ K, Disjoint K A → IsMonoDisjointAbsEqPred X Q K ⊆ D := fun K hK y hy =>
    Set.mem_iUnion.2 ⟨K, by rwa [Finset.sdiff_eq_self_of_disjoint hK]⟩
  have core_arithmetic_prop_lem_2620 : proj (closure D) u ∈ IsMonoDisjointAbsEqPred X Q ∅ := by
    intro g I' hq hg _
    refine core_arithmetic_mem_of_closed_lem hD (isClosed_eq (isometry_smul X g).continuous continuous_id) u ?_
    rintro y ⟨_, ⟨K, rfl⟩, hy⟩
    obtain ⟨σ, K', hK', hσ⟩ := disjoint_exists_lem_6 (K \ A) (A ∪ I')
    simp only [Finset.disjoint_union_right] at hK'
    have hA : Disjoint A (K \ A ∪ K') :=
      Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, hK'.2.1.symm⟩
    have hmem := core_arithmetic_mem_of_disjoint_lem_2 hQ hσ hA hy
    refine ⟨σ • y, hsub K' hK'.2.1 hmem, hmem g I' hq hg hK'.2.2.symm, ?_⟩
    conv_lhs => rw [← hu σ _ hσ.renaming.1 hA, dist_smul]
  have key : ∀ K, Disjoint K A → proj (IsMonoDisjointAbsEqPred X Q K) u = proj (closure D) u := fun K hK =>
    convex_measure_eq_lem_2110 (cc K) hD ((hsub K hK).trans subset_closure)
      (mono_eq_lem_64 Q (Finset.empty_subset K) core_arithmetic_prop_lem_2620)
  rw [key J matrix_eq_zero_lem_168, key ∅ (Finset.disjoint_empty_left A)]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs182
