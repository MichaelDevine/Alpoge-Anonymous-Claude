module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville106Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleLawsConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs674LogLe810Part2
import Proofs.TensorLiouville.ConvexMeasureNs674TensorLiouvilleNs36Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

theorem TensorLiouvilleNs128.convex_measure_eq_lem_780 {F : Flat} (Z : TensorLiouvilleNs128 F) (I : Finset matrixDef_658) (E : Finset ℝ) :
    IsTensorLiouvilleEqPred54 I E (convexMeasureDef_412 Z.F) := by
  intro _ _ _ _ _ _ _ _ _ _
  exact PlacedTensorLiouville.convex_measure_eq_lem_780 Z.mass _ Z.F

theorem TensorLiouvilleNs128.tensor_liouville_prop_lem_28 {F : Flat} (Z : TensorLiouvilleNs128 F) (I : Finset matrixDef_658) (E : Finset ℝ) :
    SumStruct120 I E (convexMeasureDef_412 Z.F) := by
  intro ρ _ _ x β hx
  beta_reduce
  rw [convex_measure_eq_lem_5310]
  refine (matrix_sum_eq_lem_192 Z.mass (fun j => Z.F (x j)) β).trans ?_
  simp [ConvexMeasureNs674.abs_eq_zero_lem_88 Z.normal (hx _).1 (hx _).2.1]

theorem tensor_liouville_exists_of_prime_lem_2 (J : MatrixStruct66 matrixDef_658)
    (h : ∀ (I : Finset matrixDef_658) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) →
      ∃ Δ : ℕ → MatrixStruct66 matrixDef_658,
      (∀ ℓ ∈ P, TensorLiouvilleStruct6 I E (Δ ℓ) J ℓ ∧ IsTensorLiouvilleEqPred54 I E (Δ ℓ) ∧ SumStruct120 I E (Δ ℓ)) ∧ LogSumStruct8 I E J P Δ) :
    ∃ Δ, PolynomialRingsNs2322 ConvexMeasureNs406.Chain2 J Δ := by
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter (Finset matrixDef_658 × Finset ℝ × Finset ℕ),
      ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a :=
    ⟨.of atTop, fun a₀ => Ultrafilter.of_le atTop (eventually_ge_atTop a₀)⟩
  choose Δ hΔ using fun a : Finset matrixDef_658 × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, ConvexMeasureNs674.tensor_liouville_eq_of_prime_lem_2 (U := U) (I := fun a => a.1)
    ⟨fun I₀ => (hU (I₀, ∅, ∅)).mono fun a ha => ha.1,
      fun E₀ hE => (hU (∅, E₀, ∅)).mono fun a ha e he => mem_filter.2 ⟨ha.2.1 he, hE e he⟩,
      fun a e he => (mem_filter.1 he).2⟩
    (fun ℓ hℓ => (hU (∅, ∅, {ℓ})).mono fun a ha => mem_filter.2 ⟨ha.2.2 (mem_singleton_self ℓ), hℓ⟩)
    (fun a => (hΔ a).1) fun a => (hΔ a).2⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction
