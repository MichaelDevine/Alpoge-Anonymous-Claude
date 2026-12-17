module

public import Proofs.Matrix.MatrixTendstoEventually2
import Proofs.Convex.ConvexMeasurableMeasureEq2
import Proofs.Measure.MeasureIntegralFinsetLe
import Proofs.Matrix.MatrixPrimeTendstoDefs

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65

theorem AuxNs3874.aux_lem_3318 {F : Flat} (Z : AuxNs3874 F) (I : Finset auxDef_9505) (E : Finset ℝ) :
    auxDef_8683 I E (integralCardDef Z.F) := fun s s' hs hs' => aux_sym_4249.aux_lem_3318 Z.mass _ Z.F s s' hs hs'

theorem AuxNs3874.of_finset_lem_36 {F : Flat} (Z : AuxNs3874 F) (I : Finset auxDef_9505) (E : Finset ℝ) :
    sumDef_174 I E (integralCardDef Z.F) := fun x β hx => by
  refine (aux_eq_lem_11755 Z.F _).trans ((matrix_sum_eq_lem_22 Z.mass (fun j => Z.F (x j)) β).trans (sum_congr rfl fun j _ => ?_))
  rw [AuxNs2201.aux_eq_zero_lem_505 Z.normal (hx j).1 (hx j).2.1, zero_add]

theorem exists_of_prime_finset_lem (J : auxDef_6965 auxDef_9505)
    (h : ∀ (I : Finset auxDef_9505) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∃ Δ : ℕ → auxDef_6965 auxDef_9505,
      (∀ ℓ ∈ P, AuxStruct60 I E (Δ ℓ) J ℓ ∧ auxDef_8683 I E (Δ ℓ) ∧ sumDef_174 I E (Δ ℓ)) ∧ logFinsetSumDef_16 I E J P Δ) :
    ∃ Δ, AuxNs6835 aux_sym_1917.AuxNs423 J Δ := by
  let U : Ultrafilter (Finset auxDef_9505 × Finset ℝ × Finset ℕ) := Ultrafilter.of atTop
  have aux_sym_960 : ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a := fun a₀ =>
    (eventually_ge_atTop a₀).filter_mono (Ultrafilter.of_le _)
  have ex : AuxNs2201.AuxNs950 U (fun a => a.1) fun a => a.2.1.filter (0 < ·) :=
    { names := fun I₀ => (aux_sym_960 (I₀, ∅, ∅)).mono fun _ le => le.1
      levels := fun E₀ pos => (aux_sym_960 (∅, E₀, ∅)).mono fun _ le e he => mem_filter.2 ⟨le.2.1 he, pos e he⟩
      pos := fun _ _ he => (mem_filter.1 he).2 }
  choose Δ aux_sym_8607 star using fun a : Finset auxDef_9505 × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, AuxNs2201.of_prime_eventually_lem ex (fun ℓ hℓ => (aux_sym_960 (∅, ∅, {ℓ})).mono fun _ le =>
    mem_filter.2 ⟨le.2.2 (mem_singleton_self ℓ), hℓ⟩) aux_sym_8607 star⟩

end aux_sym_4249.AuxNs65
