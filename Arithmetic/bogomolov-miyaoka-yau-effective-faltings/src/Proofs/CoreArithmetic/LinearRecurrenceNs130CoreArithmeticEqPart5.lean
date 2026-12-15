import Proofs.MatrixLinear.LinearRecurrenceNs130MvpolyPolyEq
import Proofs.MatrixLinear.LinearRecurrenceNs130MatrixLinear736
import Proofs.MatrixLinear.LinearRecurrenceNs130MatrixLinearFinite

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem core_arithmetic_eq_lem_10846 : IsArtinGaloisEqPred1010 := by
  intro cl convexMeasureDef_662 fl IsIntegralExistsPred dg g k C hC hn hk
  obtain ⟨e, he⟩ := sum_exists_lem cl hC
  have hA := convexMeasureDef_662.1 g C hC
  have val_fld_2332 : ∀ j, 2 * g ≤ j → j ∉ C.card_le_of_prime_lem_16 := fun j hj h => absurd (hC.range j h).2 (not_lt.2 hj)
  have h_step_hyp_18768 : ∀ j (hj : 2 * g ≤ j), CoreArithmeticEchelonNs2 j (e ⟨j, val_fld_2332 j hj⟩).1 := fun j hj => by
    simpa using sum_prop_lem_64 cl hC e he hj (val_fld_2332 j hj) 0
  obtain ⟨⟨b₀, hb₀⟩, -⟩ := fl _ g k _ _ hA (by omega) (h_step_hyp_18768 k (by omega)) (h_step_hyp_18768 (k + 1) (by omega))
  obtain ⟨a, ha⟩ := mvpoly_poly_eq_zero_lem_108 IsIntegralExistsPred e _ hb₀.mvpoly_poly_coeff_eq_zero_lem_16 ((Finset.range k).subtype (· ∉ C.card_le_of_prime_lem_16))
    ⟨k, val_fld_2332 k (by omega)⟩
  have hφ := sum_prop_lem_64 cl hC e he (by omega) (val_fld_2332 k (by omega)) a
  refine ⟨_, hφ, fun β => ?_⟩
  by_contra hβ
  obtain ⟨⟨b, hb⟩, -⟩ := fl _ g k _ _ hA (by omega) hφ (h_step_hyp_18768 (k + 1) (by omega))
  obtain ⟨hr, hd⟩ := dg _ k _ b β hb hn
  obtain ⟨x, x', h | h⟩ := hd (by omega)
  · have h₃ : Module.rank ℂ (C.ring ⧸ RingHom.ker x ^ 3 * RingHom.ker x ^ 0) = (2 + 1 : ℕ) := by
      rw [pow_zero, mul_one]
      exact (hr x x).1
    exact ha x x 3 0 2 h₃ (by simp)
      (submodule_eq_lem_16 cl convexMeasureDef_662 hC e he _ (submodule_eq_of_ideal_lem_4 h₃) (by omega) (by omega)) β (by simpa using h)
  · have h₄ : Module.rank ℂ (C.ring ⧸ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2) = (3 + 1 : ℕ) := (hr x x').2
    exact ha x x' 2 2 3 h₄ ((ncard_insert_le _ _).trans_lt (by simp))
      (submodule_eq_lem_16 cl convexMeasureDef_662 hC e he _ (submodule_eq_of_ideal_lem_4 h₄) (by omega) (by omega)) β h

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
