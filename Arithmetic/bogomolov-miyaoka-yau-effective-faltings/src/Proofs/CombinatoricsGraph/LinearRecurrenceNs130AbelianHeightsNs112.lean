import Proofs.CoreArithmetic.LinearRecurrenceNs130CoreArithmeticNs2444

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

abbrev AbelianHeightsNs112 (g : ℕ) (G : Finset ℕ) : Type := {j : Fin (2 * g) // j.1 ∉ G}

variable {R : Type} [CommRing R] {g k : ℕ} {C : CoreArithmeticNs2430 R g} {φ : R⸨X⸩}

theorem card_mem_lem_20 (hC : C.CoreArithmeticModelNs) : Fintype.card (AbelianHeightsNs112 g C.card_le_of_prime_lem_16) = g := by
  have : (Finset.univ.filter fun j : Fin (2 * g) => j.1 ∈ C.card_le_of_prime_lem_16).card = C.card_le_of_prime_lem_16.card :=
    Finset.card_bij (fun j _ => j.1) (fun _ hj => (Finset.mem_filter.1 hj).2) (fun _ _ _ _ => Fin.ext)
      fun i hi => ⟨⟨i, (hC.range i hi).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype, this, hC.card]
  omega

theorem combinatorics_graph_le_lem_320 (C : CoreArithmeticNs2430 R g) (j : ℕ) : C.f j ∈ C.ring := by
  exact Algebra.subset_adjoin ⟨j, rfl⟩

theorem combinatorics_graph_eq_lem_5658 (hL : LinearRecurrenceNs64) (hC : C.CoreArithmeticModelNs) {j : ℕ} (hj : 2 * g ≤ j) : CoreArithmeticEchelonNs2 j (C.f j) := by
  have hj' : j ∉ C.card_le_of_prime_lem_16 := fun h => by have := (hC.range j h).2; omega
  refine ⟨(hC.mvpoly_poly_submodule_exists_lem_28 j hj' j hj').trans (ite_eq_left rfl), fun n hn => (hL g R C hC).2.2.1 j n hn (by omega)⟩

theorem sum_exists_lem_350 (hL : LinearRecurrenceNs64) (hC : C.CoreArithmeticModelNs) (hk : 0 < k) (hφ : φ ∈ C.ring) (hm : CoreArithmeticEchelonNs2 k φ)
    {y : R⸨X⸩} (hy : y ∈ C.ring) : ∃ (r : AbelianHeightsNs112 g C.card_le_of_prime_lem_16 → R) (q : Fin k → R[X]),
      y = ∑ j, r j • C.f j.1 + ∑ a, aeval φ (q a) * C.f (2 * g + a) := by
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, CoreArithmeticEchelonNs4 ((2 * g + m : ℕ) - 1) y :=
    let ⟨m, h⟩ := core_arithmetic_iff_lem_604 y
    ⟨m + 1, h.mono (by omega)⟩
  induction m generalizing y with
  | zero =>
    refine ⟨fun j => y.coeff (-(j.1 : ℤ)), 0, ?_⟩
    have h := (hL g R C hC).2.1 y hy (2 * g) (hm'.mono (by omega))
    rw [Finset.sum_range_succ, hm' _ (by omega), zero_smul, add_zero, Finset.sum_range,
      ← Fintype.sum_subtype_add_sum_subtype (fun j : Fin (2 * g) => j.1 ∈ C.card_le_of_prime_lem_16),
      Finset.sum_eq_zero (fun j _ => by rw [hC.zero _ j.2, smul_zero]), zero_add] at h
    simpa using h
  | succ m ih =>
    let a₀ : Fin k := ⟨m % k, Nat.mod_lt m hk⟩
    have hz : CoreArithmeticEchelonNs2 (2 * g + m) (φ ^ (m / k) * C.f (2 * g + a₀)) := by
      have := (hm.pow (m / k)).mul (combinatorics_graph_eq_lem_5658 hL hC (Nat.le_add_right (2 * g) a₀))
      rwa [add_left_comm, Nat.div_add_mod'] at this
    have hz' : φ ^ (m / k) * C.f (2 * g + a₀) ∈ C.ring := mul_mem (pow_mem hφ _) (combinatorics_graph_le_lem_320 C _)
    obtain ⟨r, q, h⟩ := ih (sub_mem hy (artin_galois_mem_lem_26 _ hz')) (hz.coeff_eq_lem_314 (hm'.mono (by omega)))
    refine ⟨r, q + Pi.single a₀ (monomial (m / k) (y.coeff (-(2 * g + m : ℕ)))), ?_⟩
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    rw [← add_assoc, ← h, Fintype.sum_eq_single a₀ fun a ha => by rw [Pi.single_eq_of_ne ha, map_zero, zero_mul],
      Pi.single_eq_same, aeval_monomial, mul_assoc, core_arithmetic_eq_lem_13494, sub_add_cancel]

theorem combinatorics_graph_eq_zero_of_sum_lem_8 (hL : LinearRecurrenceNs64) (hC : C.CoreArithmeticModelNs) (hm : CoreArithmeticEchelonNs2 k φ) {r : AbelianHeightsNs112 g C.card_le_of_prime_lem_16 → R}
    {q : Fin k → R[X]} (h : ∑ j, r j • C.f j.1 + ∑ a, aeval φ (q a) * C.f (2 * g + a) = 0) : r = 0 ∧ q = 0 := by
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : CoreArithmeticEchelonNs4 ((2 * g : ℕ) - 1) (∑ j, r j • C.f j.1) := CoreArithmeticEchelonNs4.core_arithmetic_prop_lem_8 fun j _ => CoreArithmeticEchelonNs4.smul _ fun n hn =>
    (hL g R C hC).2.2.1 _ n (by have := j.1.2; omega) (by omega)
  have hq : q = 0 := by
    ext a e
    refine (core_arithmetic_eq_lem_21322 fun a => combinatorics_graph_eq_lem_5658 hL hC (Nat.le_add_right _ _)).witt_subspace_eq_zero_lem_10
      (m := (2 * g : ℕ) - 1) hm ?_ (by omega)
    rw [eq_neg_of_add_eq_zero_right h, ← zero_sub]
    exact CoreArithmeticEchelonNs4.mvpoly_poly_eq_lem_20.core_arithmetic_prop_lem_12 polynomial_rings_le_of_mvpoly_poly_lem_152
  refine ⟨funext fun i => ?_, hq⟩
  have := congrArg (·.coeff (-(i.1 : ℤ))) h
  simp only [hq, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, HahnSeries.coeff_sum,
    HahnSeries.coeff_smul, HahnSeries.coeff_zero] at this
  rwa [Fintype.sum_eq_single i fun j hj => ?_, hC.mvpoly_poly_submodule_exists_lem_28 _ i.2 _ i.2, ite_eq_left rfl, smul_eq_mul, mul_one] at this
  rw [hC.mvpoly_poly_submodule_exists_lem_28 _ j.2 _ i.2, ite_eq_right fun e => hj (Subtype.ext (Fin.ext e)).symm, smul_zero]

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
