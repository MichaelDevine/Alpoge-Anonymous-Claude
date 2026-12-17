module

public import Proofs.Matrix.MatrixTendstoEventually11
import Proofs.Convex.ConvexMeasurableMeasureEq3
import Proofs.Measure.MeasureIntegralFinsetLe2
import Proofs.Matrix.MatrixPrimeTendstoDefs2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65

theorem AuxNs3874.aux_lem_3318 {F : Flat} (Z : AuxNs3874 F) (I : Finset auxDef_9505) (E : Finset ℝ) :
    auxDef_8683 I E (integralCardDef Z.F) := by
  intro _ _ _ _ _ _ _ _ _ _
  exact aux_sym_4249.aux_lem_3318 Z.mass _ Z.F

theorem AuxNs3874.of_finset_lem_36 {F : Flat} (Z : AuxNs3874 F) (I : Finset auxDef_9505) (E : Finset ℝ) :
    sumDef_174 I E (integralCardDef Z.F) := by
  intro ρ _ _ x β hx
  beta_reduce
  rw [aux_eq_lem_11755]
  refine (matrix_sum_eq_lem_22 Z.mass (fun j => Z.F (x j)) β).trans ?_
  simp [AuxNs2201.aux_eq_zero_lem_505 Z.normal (hx _).1 (hx _).2.1]

theorem exists_of_prime_finset_lem (J : auxDef_6965 auxDef_9505)
    (h : ∀ (I : Finset auxDef_9505) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) →
      ∃ Δ : ℕ → auxDef_6965 auxDef_9505,
      (∀ ℓ ∈ P, AuxStruct60 I E (Δ ℓ) J ℓ ∧ auxDef_8683 I E (Δ ℓ) ∧ sumDef_174 I E (Δ ℓ)) ∧ logFinsetSumDef_16 I E J P Δ) :
    ∃ Δ, AuxNs6835 aux_sym_1917.AuxNs423 J Δ := by
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter (Finset auxDef_9505 × Finset ℝ × Finset ℕ),
      ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a :=
    ⟨.of atTop, fun a₀ => Ultrafilter.of_le atTop (eventually_ge_atTop a₀)⟩
  choose Δ hΔ using fun a : Finset auxDef_9505 × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, AuxNs2201.of_prime_eventually_lem (U := U) (I := fun a => a.1)
    ⟨fun I₀ => (hU (I₀, ∅, ∅)).mono fun a ha => ha.1,
      fun E₀ hE => (hU (∅, E₀, ∅)).mono fun a ha e he => mem_filter.2 ⟨ha.2.1 he, hE e he⟩,
      fun a e he => (mem_filter.1 he).2⟩
    (fun ℓ hℓ => (hU (∅, ∅, {ℓ})).mono fun a ha => mem_filter.2 ⟨ha.2.2 (mem_singleton_self ℓ), hℓ⟩)
    (fun a => (hΔ a).1) fun a => (hΔ a).2⟩

end aux_sym_4249.AuxNs65
