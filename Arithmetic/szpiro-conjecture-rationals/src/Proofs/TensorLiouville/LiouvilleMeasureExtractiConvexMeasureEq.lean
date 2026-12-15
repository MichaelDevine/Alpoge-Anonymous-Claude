module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville106
import Proofs.ConvexMeasure.PlacedTensorLiouvilleLawsConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs674LogLe810
import Proofs.TensorLiouville.ConvexMeasureNs674TensorLiouvilleNs36

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

theorem TensorLiouvilleNs128.convex_measure_eq_lem_780 {F : Flat} (Z : TensorLiouvilleNs128 F) (I : Finset matrixDef_658) (E : Finset ℝ) :
    IsTensorLiouvilleEqPred54 I E (convexMeasureDef_412 Z.F) := fun s s' hs hs' => PlacedTensorLiouville.convex_measure_eq_lem_780 Z.mass _ Z.F s s' hs hs'

theorem TensorLiouvilleNs128.tensor_liouville_prop_lem_28 {F : Flat} (Z : TensorLiouvilleNs128 F) (I : Finset matrixDef_658) (E : Finset ℝ) :
    SumStruct120 I E (convexMeasureDef_412 Z.F) := fun x β hx => by
  refine (convex_measure_eq_lem_5310 Z.F _).trans ((matrix_sum_eq_lem_192 Z.mass (fun j => Z.F (x j)) β).trans (sum_congr rfl fun j _ => ?_))
  rw [ConvexMeasureNs674.abs_eq_zero_lem_88 Z.normal (hx j).1 (hx j).2.1, zero_add]

theorem tensor_liouville_exists_of_prime_lem_2 (J : MatrixStruct66 matrixDef_658)
    (h : ∀ (I : Finset matrixDef_658) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∃ Δ : ℕ → MatrixStruct66 matrixDef_658,
      (∀ ℓ ∈ P, TensorLiouvilleStruct6 I E (Δ ℓ) J ℓ ∧ IsTensorLiouvilleEqPred54 I E (Δ ℓ) ∧ SumStruct120 I E (Δ ℓ)) ∧ LogSumStruct8 I E J P Δ) :
    ∃ Δ, PolynomialRingsNs2322 ConvexMeasureNs406.Chain2 J Δ := by
  let U : Ultrafilter (Finset matrixDef_658 × Finset ℝ × Finset ℕ) := Ultrafilter.of atTop
  have mvpoly_poly_eventually_lem_2 : ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a := fun a₀ =>
    (eventually_ge_atTop a₀).filter_mono (Ultrafilter.of_le _)
  have ex : ConvexMeasureNs674.TensorLiouvilleNs36 U (fun a => a.1) fun a => a.2.1.filter (0 < ·) :=
    { names := fun I₀ => (mvpoly_poly_eventually_lem_2 (I₀, ∅, ∅)).mono fun _ le => le.1
      levels := fun E₀ pos => (mvpoly_poly_eventually_lem_2 (∅, E₀, ∅)).mono fun _ le e he => mem_filter.2 ⟨le.2.1 he, pos e he⟩
      pos := fun _ _ he => (mem_filter.1 he).2 }
  choose Δ log_exp_le_of_norm_lem_12 star using fun a : Finset matrixDef_658 × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, ConvexMeasureNs674.tensor_liouville_eq_of_prime_lem_2 ex (fun ℓ hℓ => (mvpoly_poly_eventually_lem_2 (∅, ∅, {ℓ})).mono fun _ le =>
    mem_filter.2 ⟨le.2.2 (mem_singleton_self ℓ), hℓ⟩) log_exp_le_of_norm_lem_12 star⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction
