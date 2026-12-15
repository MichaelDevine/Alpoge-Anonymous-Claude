import Proofs.CoreArithmetic.LinearRecurrenceNs130EchelonDerivEq10

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {g : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {C : CoreArithmeticNs2430 R g}

theorem submodule_mem_lem_218 (hC : C.CoreArithmeticModelNs) {x z : R⸨X⸩} (hx : x ∈ Submodule.span R (range C.f))
    (hz : z ∈ Submodule.span R (range C.f)) : x * z ∈ Submodule.span R (range C.f) := by
  induction hx, hz using Submodule.span_induction₂ with
  | mem_mem x z hx hz =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hz
    exact hC.mul i j
  | zero_left => rw [zero_mul]; exact Submodule.zero_mem _
  | zero_right => rw [mul_zero]; exact Submodule.zero_mem _
  | add_left x x' z _ _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
  | add_right x z z' _ _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
  | smul_left r x z _ _ h => rw [core_arithmetic_eq_lem_11760]; exact Submodule.smul_mem _ _ h
  | smul_right r x z _ _ h => rw [core_arithmetic_eq_lem_5292]; exact Submodule.smul_mem _ _ h

theorem submodule_abs_iff_lem_6 (hC : C.CoreArithmeticModelNs) (y : R⸨X⸩) : y ∈ C.ring ↔ y ∈ Submodule.span R (range C.f) := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span hx
    | algebraMap r =>
      rw [← mul_one (algebraMap R _ r), core_arithmetic_eq_lem_13494, ← hC.one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | add x z _ _ hx hz => exact Submodule.add_mem _ hx hz
    | mul x z _ _ hx hz => exact submodule_mem_lem_218 hC hx hz
  · induction hy using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | zero => exact C.ring.zero_mem
    | add x z _ _ hx hz => exact C.ring.add_mem hx hz
    | smul r x _ hx => exact artin_galois_mem_lem_26 r hx

theorem coeff_sum_eventually_of_submodule_lem (hC : C.CoreArithmeticModelNs) {y : R⸨X⸩} (hy : y ∈ Submodule.span R (range C.f)) :
    ∀ᶠ N in atTop, y = ∑ j ∈ Finset.range N, y.coeff (-(j : ℤ)) • C.f j := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    by_cases hi : i ∈ C.card_le_of_prime_lem_16
    · simp [hC.zero i hi]
    · filter_upwards [eventually_gt_atTop i] with N hN
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hN), hC.mvpoly_poly_submodule_exists_lem_28 i hi i hi, ite_eq_left rfl, one_smul]
      intro j _ coeff_ne_zero_of_val_lem
      by_cases hj : j ∈ C.card_le_of_prime_lem_16
      · rw [hC.zero j hj, smul_zero]
      · rw [hC.mvpoly_poly_submodule_exists_lem_28 i hi j hj, ite_eq_right coeff_ne_zero_of_val_lem, zero_smul]
  | zero => simp
  | add x z _ _ hx hz =>
    filter_upwards [hx, hz] with N hx hz
    simp only [HahnSeries.coeff_add, add_smul, Finset.sum_add_distrib, ← hx, ← hz]
  | smul r x _ hx =>
    filter_upwards [hx] with N hx
    simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← hx]

theorem coeff_sum_mem_lem_52 (hC : C.CoreArithmeticModelNs) {y : R⸨X⸩} (hy : y ∈ C.ring) {m : ℕ} (hm : CoreArithmeticEchelonNs4 m y) :
    y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j := by
  obtain ⟨N, h, hN⟩ := ((coeff_sum_eventually_of_submodule_lem hC ((submodule_abs_iff_lem_6 hC y).1 hy)).and
    (eventually_ge_atTop (m + 1))).exists
  refine h.trans (Finset.sum_subset (Finset.range_mono hN) fun j _ hj => ?_).symm
  rw [hm _ (by have := Finset.mem_range.not.1 hj; omega), zero_smul]

theorem coeff_eq_zero_lem_260 (hC : C.CoreArithmeticModelNs) (j : ℕ) (n : ℤ) (hj : n < -(j : ℤ)) (hg : n ≤ -(2 * g : ℕ)) :
    (C.f j).coeff n = 0 := by
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
  obtain rfl : n = -(i : ℤ) := by omega
  by_cases h : j ∈ C.card_le_of_prime_lem_16
  · rw [hC.zero j h, HahnSeries.coeff_zero]
  · rw [hC.mvpoly_poly_submodule_exists_lem_28 j h i fun h' => by have := (hC.range i h').2; omega, ite_eq_right (by omega)]

theorem matrix_linear_iff_lem_188 (hC : C.CoreArithmeticModelNs) {k : ℕ} (hk : 2 * g ≤ k) (y : R⸨X⸩) :
    (y ∈ C.ring ∧ CoreArithmeticEchelonNs2 k y) ↔ ∃ a, y = shift C k a := by
  have hf : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  refine ⟨fun ⟨hy, hm⟩ => ⟨fun j => y.coeff (-(j : ℕ)), ?_⟩, ?_⟩
  · refine (coeff_sum_mem_lem_52 hC hy hm.core_arithmetic_eq_lem_14618).trans ?_
    rw [Finset.sum_range_succ, hm.1, one_smul, add_comm, Finset.sum_range]
    rfl
  · rintro ⟨a, rfl⟩
    have hk' : k ∉ C.card_le_of_prime_lem_16 := fun h => by have := (hC.range k h).2; omega
    refine ⟨C.ring.add_mem (hf k) (C.ring.sum_mem fun j _ => artin_galois_mem_lem_26 _ (hf j)), CoreArithmeticEchelonNs2.coeff_ne_zero_lem_2
      ⟨by rw [hC.mvpoly_poly_submodule_exists_lem_28 k hk' k hk', ite_eq_left rfl], fun n hn => coeff_eq_zero_lem_260 hC k n hn (by omega)⟩
      (CoreArithmeticEchelonNs4.core_arithmetic_prop_lem_8 fun j _ => CoreArithmeticEchelonNs4.smul _ fun n hn => coeff_eq_zero_lem_260 hC j n ?_ (by omega))⟩
    have := j.2
    omega

theorem ideal_mem_of_mvpoly_poly_lem_50 (ρ : R →+* R') {y : R⸨X⸩} (hy : y ∈ Submodule.span R (range C.f)) :
    IsTensorLiouvilleEqPred8 ρ y ∈ Submodule.span R' (range (C.map ρ).f) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [map_add]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [core_arithmetic_eq_lem_6704]; exact Submodule.smul_mem _ _ hx

theorem artin_galois_prop_lem_444 (hC : C.CoreArithmeticModelNs) (ρ : R →+* R') : (C.map ρ).CoreArithmeticModelNs where
  card := hC.card
  range := hC.range
  one := (congrArg (IsTensorLiouvilleEqPred8 ρ) hC.one).trans (map_one _)
  zero j hj := (congrArg (IsTensorLiouvilleEqPred8 ρ) (hC.zero j hj)).trans (map_zero _)
  mvpoly_poly_submodule_exists_lem_28 j hj i hi := by
    refine (HahnSeries.map_coeff (C.f j) ρ _).trans ?_
    rw [hC.mvpoly_poly_submodule_exists_lem_28 j hj i hi, apply_ite ρ, map_one, map_zero]
  mul i j := (map_mul (IsTensorLiouvilleEqPred8 ρ) (C.f i) (C.f j)) ▸ ideal_mem_of_mvpoly_poly_lem_50 ρ (hC.mul i j)

theorem matrix_linear_eq_lem_13022 : LinearRecurrenceNs64 := by
  intro g R _ C hC
  exact ⟨submodule_abs_iff_lem_6 hC, fun _ hy _ hm => coeff_sum_mem_lem_52 hC hy hm, coeff_eq_zero_lem_260 hC,
    fun _ hk => matrix_linear_iff_lem_188 hC hk, fun _ _ ρ => ⟨artin_galois_prop_lem_444 hC ρ, fun y hy =>
      (submodule_abs_iff_lem_6 (artin_galois_prop_lem_444 hC ρ) _).2 (ideal_mem_of_mvpoly_poly_lem_50 ρ ((submodule_abs_iff_lem_6 hC y).1 hy))⟩⟩

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
