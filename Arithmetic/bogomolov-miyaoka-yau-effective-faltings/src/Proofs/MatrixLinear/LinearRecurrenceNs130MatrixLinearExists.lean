import Proofs.CoreArithmetic.LinearRecurrenceNs130EchelonDerivEq10
import Proofs.CoreArithmetic.LinearRecurrenceNs130CoreArithmetic1122

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

private theorem matrix_linear_exists_of_surj_lem_4 (cl : LinearRecurrenceNs64) {g : ℕ} {R : Type} [CommRing R] {C₀ : CoreArithmeticNs2430 R g}
    (ρ : R →+* ℂ) (hρ : Function.Surjective ρ) (core_arithmetic_eq_lem_15176 : (C₀.map ρ).CoreArithmeticModelNs) {y : ℂ⸨X⸩} (hy : y ∈ (C₀.map ρ).ring) :
    ∃ y₀ ∈ C₀.ring, IsTensorLiouvilleEqPred8 ρ y₀ = y := by
  rw [(cl g ℂ _ core_arithmetic_eq_lem_15176).1] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact ⟨C₀.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add y z _ _ hy hz =>
    obtain ⟨y₀, hy, rfl⟩ := hy
    obtain ⟨z₀, hz, rfl⟩ := hz
    exact ⟨y₀ + z₀, add_mem hy hz, map_add _ _ _⟩
  | smul c y _ hy =>
    obtain ⟨y₀, hy, rfl⟩ := hy
    obtain ⟨c₀, rfl⟩ := hρ c
    exact ⟨c₀ • y₀, artin_galois_mem_lem_26 c₀ hy, core_arithmetic_eq_lem_6704 ρ c₀ y₀⟩

private theorem witt_subspace_eq_of_coeff_lem_6 {g k : ℕ} {R : Type} [CommRing R] (C₀ : CoreArithmeticNs2430 R g) (ρ : R →+* ℂ) (a : Fin k → R) :
    (shift C₀ k a).map ρ = shift (C₀.map ρ) k (fun j => ρ (a j)) := by
  rw [← convex_measure_eq_lem_66, shift, map_add, map_sum]
  simp only [core_arithmetic_eq_lem_6704]
  rfl

theorem convex_measure_prop_lem_20 (cl : LinearRecurrenceNs64) (fa : AbelianHeightsStateNs) {g k : ℕ} {C : ℂ → CoreArithmeticNs2430 ℂ g} {r : ℝ} (hr : (0 : ℂ) ∈ ball 0 r)
    (hd : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (core_arithmetic_eq_lem_15176 : ∀ s ∈ ball (0 : ℂ) r, (C s).card_le_of_prime_lem_16 = (C 0).card_le_of_prime_lem_16 ∧ (C s).CoreArithmeticModelNs) (hk : 2 * g ≤ k) (a : Fin k → ℂ)
    (h : Fin k → (C 0).ring) : ∃ (C₀ : CoreArithmeticNs2430 (coreArithmeticDef_1122 r) g) (φ₀ f₀ : (coreArithmeticDef_1122 r)⸨X⸩)
      (h₀ : Fin k → (coreArithmeticDef_1122 r)⸨X⸩), C₀.CoreArithmeticModelNs ∧ φ₀ ∈ C₀.ring ∧ f₀ ∈ C₀.ring ∧ CoreArithmeticEchelonNs2 k φ₀ ∧ CoreArithmeticEchelonNs2 (k + 1) f₀ ∧
      (∀ i, h₀ i ∈ C₀.ring) ∧ (∀ p : ball (0 : ℂ) r, C₀.map (mvpolyPolyDef_778 p) = C p ∧ φ₀.map (mvpolyPolyDef_778 p) = shift (C p) k a ∧
        f₀.map (mvpolyPolyDef_778 p) = (C p).f (k + 1)) ∧ ∀ i, (h₀ i).map (mvpolyPolyDef_778 ⟨0, hr⟩) = (h i).1 := by
  have : Nonempty (ball (0 : ℂ) r) := ⟨⟨0, hr⟩⟩
  obtain ⟨C₀, hC₀, mvpoly_poly_coeff_eq_lem_106⟩ := fa g _ (coreArithmeticDef_1122 r) (C 0).card_le_of_prime_lem_16 (fun p : ball (0 : ℂ) r => C p)
    (fun p => (core_arithmetic_eq_lem_15176 p p.2).symm) fun j w => ⟨_, hd j w, fun _ => rfl⟩
  replace mvpoly_poly_coeff_eq_lem_106 : ∀ p : ball (0 : ℂ) r, C₀.map (mvpolyPolyDef_778 p) = C p := mvpoly_poly_coeff_eq_lem_106
  obtain ⟨-, -, -, hshift, -⟩ := cl g _ C₀ hC₀
  obtain ⟨hφ, hφ'⟩ := (hshift k hk _).2 ⟨fun j => algebraMap ℂ _ (a j), rfl⟩
  obtain ⟨hf, hf'⟩ := (hshift (k + 1) (by omega) (C₀.f (k + 1))).2 ⟨0, by simp [shift]⟩
  have hlift : ∀ i, ∃ y₀ ∈ C₀.ring, IsTensorLiouvilleEqPred8 (mvpolyPolyDef_778 ⟨0, hr⟩) y₀ = (h i).1 := fun i =>
    matrix_linear_exists_of_surj_lem_4 cl _ (fun c => ⟨algebraMap ℂ _ c, rfl⟩) (mvpoly_poly_coeff_eq_lem_106 _ ▸ (core_arithmetic_eq_lem_15176 0 hr).2) (mvpoly_poly_coeff_eq_lem_106 _ ▸ (h i).2)
  choose h₀ hmem hh₀ using hlift
  refine ⟨C₀, _, _, h₀, hC₀, hφ, hf, hφ', hf', hmem, fun p => ⟨mvpoly_poly_coeff_eq_lem_106 p, ?_, ?_⟩, hh₀⟩
  · rw [witt_subspace_eq_of_coeff_lem_6, mvpoly_poly_coeff_eq_lem_106]
    rfl
  · rw [← mvpoly_poly_coeff_eq_lem_106]
    rfl

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
