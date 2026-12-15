import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq
import Proofs.CombinatoricsGraph.LinearRecurrenceNs130AbelianHeightsNs112

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2)

variable {P R : Type} [CommRing R] {g : ℕ} {ρ : P → R →+* ℂ} {C : CoreArithmeticNs2430 R g}

theorem core_arithmetic_mem_lem_1218 (cl : LinearRecurrenceNs64) (hρ : ∀ r, (∀ p, ρ p r = 0) → r = 0) (hC : C.CoreArithmeticModelNs) {y : R⸨X⸩}
    (hy : ∀ p, y.map (ρ p) ∈ (C.map (ρ p)).ring) : y ∈ C.ring := by
  obtain ⟨m, hm⟩ := core_arithmetic_iff_lem_604 y
  have h : y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j := by
    ext n
    refine sub_eq_zero.1 (hρ _ fun p => ?_)
    have h := (cl g ℂ _ ((cl g R C hC).2.2.2.2 ℂ (ρ p)).1).2.1 _ (hy p) m (hm.map (ρ p))
    have h' : IsTensorLiouvilleEqPred8 (ρ p) y = IsTensorLiouvilleEqPred8 (ρ p) (∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j) := by
      simp only [map_sum, core_arithmetic_eq_lem_6704]
      exact h
    rw [map_sub, sub_eq_zero]
    exact congrArg (HahnSeries.coeff · n) h'
  rw [h]
  exact C.ring.sum_mem fun j _ => artin_galois_mem_lem_26 _ (combinatorics_graph_le_lem_320 C j)

theorem coeff_mem_lem_200 (C : CoreArithmeticNs2430 R g) (i : Fin g) : ∃ η : R⸨X⸩, ∀ ρ : R →+* ℂ, IsTensorLiouvilleEqPred8 ρ η = IsConvexMeasureLePred (C.map ρ) i := by
  refine ⟨HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun n => (if n + 1 = Nat.nth (· ∈ C.card_le_of_prime_lem_16) i then 1 else 0) -
    (C.f (n + 1)).coeff (-(Nat.nth (· ∈ C.card_le_of_prime_lem_16) i : ℕ))), fun ρ => ?_⟩
  ext n
  simp only [convex_measure_eq_lem_66, HahnSeries.map_coeff, IsConvexMeasureLePred, PowerSeries.coeff_coe, apply_ite ρ, map_zero, map_one,
    PowerSeries.coeff_mk, map_sub]
  rfl

theorem abs_exists_lem_210 (ρ : R →+* ℂ) (n : ℤ) (c : R) : IsTensorLiouvilleEqPred8 ρ (HahnSeries.single n c) = HahnSeries.single n (ρ c) := by
  ext m
  rcases eq_or_ne m n with rfl | h
  · simp [convex_measure_eq_lem_66]
  · simp [convex_measure_eq_lem_66, h]

theorem core_arithmetic_exists_lem_434 (cl : LinearRecurrenceNs64) (hρ : ∀ r, (∀ p, ρ p r = 0) → r = 0) (hC : C.CoreArithmeticModelNs) {k : ℕ}
    (hk : IsUnit (k : R)) (D : R[X]) (i : Fin g) (φ a : ∀ p, (C.map (ρ p)).ring)
    (hφ : ∀ p, (φ p).1 = HahnSeries.single (-(k : ℤ)) 1)
    (ha : ∀ p, MatrixLinearCommNs (φ p) (a p) (D.map (ρ p)) (IsConvexMeasureLePred (C.map (ρ p)) i)) :
    ∃ a₀ ∈ C.ring, ∀ p, (a p).1 = a₀.map (ρ p) := by
  obtain ⟨η, hη⟩ := coeff_mem_lem_200 C i
  obtain ⟨c, hc⟩ := hk.exists_right_inv
  have h : ∀ p, (a p).1 = IsTensorLiouvilleEqPred8 (ρ p)
      (aeval (HahnSeries.single (-(k : ℤ)) 1 : R⸨X⸩) D * η * HahnSeries.single (k + 1 : ℤ) (-c)) := fun p => by
    have hc' : (k : ℂ) * ρ p c = 1 := by rw [← map_natCast (ρ p), ← map_mul, hc, map_one]
    have hd : deriv_sum_eq_of_coeff_lem (φ p).1 * HahnSeries.single (k + 1 : ℤ) (ρ p (-c)) = 1 := by
      rw [hφ, deriv_sum_eq_of_coeff_lem, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single, HahnSeries.single_mul_single]
      simp [hc']
    rw [map_mul, map_mul, mvpoly_poly_eq_lem_1858, abs_exists_lem_210, abs_exists_lem_210, map_one, hη, ← hφ p, ← mvpoly_poly_exists_lem_72, ← (ha p).2,
      mul_assoc, hd, mul_one]
  exact ⟨_, core_arithmetic_mem_lem_1218 cl hρ hC fun p => (h p).subst (a p).2, h⟩

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
