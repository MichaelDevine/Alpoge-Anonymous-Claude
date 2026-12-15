module

public import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIff
import Proofs.CoreArithmetic.ConvexMeasureNs182SpaceCoreArithmeticMem

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs182
open CoreArithmeticNs176

variable {X : Type} [MulAction convexMeasureDef_312 X]

def IsMonoDisjointAbsEqPred (X : Type) [MulAction convexMeasureDef_312 X] (Q : convexMeasureDef_312 → Finset CombinatoricsGraphNs16 → Prop) (J : Finset CombinatoricsGraphNs16) : Set X :=
  {y | ∀ (g : convexMeasureDef_312) (I' : Finset CombinatoricsGraphNs16), Q g I' → Renaming g.1 I' → Disjoint I' J → g • y = y}

theorem mono_eq_lem_64 (Q : convexMeasureDef_312 → Finset CombinatoricsGraphNs16 → Prop) : Monotone (IsMonoDisjointAbsEqPred X Q) :=
  fun _ _ matrix_eq_zero_lem_168 _ hy g I' hQ hg hd => hy g I' hQ hg (hd.mono_right matrix_eq_zero_lem_168)

def IsDisjointSubsetPred (Q : convexMeasureDef_312 → Finset CombinatoricsGraphNs16 → Prop) (A : Finset CombinatoricsGraphNs16) : Prop :=
  ∀ (σ g : convexMeasureDef_312) (S I' I'' : Finset CombinatoricsGraphNs16), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem disjoint_mem_lem_10 {σ g : convexMeasureDef_312} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  rw [← mul_smul, ← mul_inv_cancel_left σ (g * σ), mul_smul, ← mul_assoc, h]

theorem core_arithmetic_mem_of_disjoint_lem_2 {Q : convexMeasureDef_312 → Finset CombinatoricsGraphNs16 → Prop} {A J J' : Finset CombinatoricsGraphNs16} (hQ : IsDisjointSubsetPred Q A) {σ : convexMeasureDef_312}
    (hσ : CombinatoricsGraphNs702 σ J J') (hA : Disjoint A (J ∪ J')) {y : X} (hy : y ∈ IsMonoDisjointAbsEqPred X Q J) : σ • y ∈ IsMonoDisjointAbsEqPred X Q J' := by
  intro g I' q hg hd
  obtain ⟨I'', hg', matrix_eq_zero_lem_168, hB⟩ := disjoint_exists_lem_34 hσ hg
  exact disjoint_mem_lem_10 (hy _ I'' (hQ σ g _ I' I'' hσ.renaming.1 hA (fun B hBA => hB B (hA.mono_left hBA)) q)
    hg' (matrix_eq_zero_lem_168 hd))

variable [MetricSpace X] [CoreArithmeticNs176 X] [IsIsometricSMul convexMeasureDef_312 X]

theorem core_arithmetic_prop_lem_3196 {o : X} (ho : ∀ g : convexMeasureDef_312, g • o = o) (Q : convexMeasureDef_312 → Finset CombinatoricsGraphNs16 → Prop) (J : Finset CombinatoricsGraphNs16) :
    ConvexMeasureNs650 (IsMonoDisjointAbsEqPred X Q J) := by
  refine ⟨?_, fun x hx y hy t ht g I' q hg hd => ?_, o, fun g _ _ _ _ => ho g⟩
  · simp only [IsMonoDisjointAbsEqPred, Set.ofPred_forall]
    refine isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
  · rw [convex_measure_eq_lem_5964 g x y ht, hx g I' q hg hd, hy g I' q hg hd]

theorem core_arithmetic_eq_of_disjoint_lem_8 {o : X} (ho : ∀ g : convexMeasureDef_312, g • o = o) {Q : convexMeasureDef_312 → Finset CombinatoricsGraphNs16 → Prop} {A : Finset CombinatoricsGraphNs16}
    (hQ : IsDisjointSubsetPred Q A) {u : X}
    (hu : ∀ (g : convexMeasureDef_312) (I' : Finset CombinatoricsGraphNs16), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : Disjoint J A) : proj (IsMonoDisjointAbsEqPred X Q J) u = proj (IsMonoDisjointAbsEqPred X Q ∅) u := by
  have cc := core_arithmetic_prop_lem_3196 ho Q
  let D : Set X := ⋃ J : Finset CombinatoricsGraphNs16, IsMonoDisjointAbsEqPred X Q (J \ A)
  have hD : ConvexMeasureNs650 (closure D) :=
    (tendsto_eq_of_mono_lem (fun J => cc (J \ A))
      (fun _ _ h => mono_eq_lem_64 Q (Finset.sdiff_subset_sdiff h le_rfl)) u).1
  have sub : ∀ J, Disjoint J A → IsMonoDisjointAbsEqPred X Q J ⊆ D := fun J matrix_eq_zero_lem_168 =>
    Set.subset_iUnion_of_subset J (by rw [Finset.sdiff_eq_self_of_disjoint matrix_eq_zero_lem_168])
  have fixed : proj (closure D) u ∈ IsMonoDisjointAbsEqPred X Q ∅ := fun g I' q hg _ => by
    refine core_arithmetic_mem_of_closed_lem (L := {y | g • y = y}) hD
      (isClosed_eq (isometry_smul X g).continuous continuous_id) u fun y hy => ?_
    obtain ⟨J, hy⟩ := Set.mem_iUnion.1 hy
    obtain ⟨σ, J', core_arithmetic_eq_lem_5888, hσ⟩ := disjoint_exists_lem_6 (J \ A) (A ∪ I')
    simp only [Finset.disjoint_union_right] at core_arithmetic_eq_lem_5888
    have hA : Disjoint A (J \ A ∪ J') := Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, core_arithmetic_eq_lem_5888.2.1.symm⟩
    have mem := core_arithmetic_mem_of_disjoint_lem_2 hQ hσ hA hy
    refine ⟨σ • y, sub J' core_arithmetic_eq_lem_5888.2.1 mem, mem g I' q hg core_arithmetic_eq_lem_5888.2.2.symm, le_of_eq ?_⟩
    rw [← dist_smul σ u y, hu σ _ hσ.renaming.1 hA]
  have statement_type_bridge : ∀ J, Disjoint J A → proj (IsMonoDisjointAbsEqPred X Q J) u = proj (closure D) u := fun J matrix_eq_zero_lem_168 =>
    convex_measure_eq_lem_2110 (cc J) hD ((sub J matrix_eq_zero_lem_168).trans subset_closure) (mono_eq_lem_64 Q (Finset.empty_subset J) fixed)
  rw [statement_type_bridge J matrix_eq_zero_lem_168, statement_type_bridge ∅ (Finset.disjoint_empty_left A)]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs182
